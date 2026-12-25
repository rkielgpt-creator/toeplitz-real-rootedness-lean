module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
@[expose] public section
namespace ToeplitzReduction
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 1000000
abbrev P := ℝ[X]
abbrev S := PowerSeries P

def rise (y : P) (k : ℕ) : P :=
  Nat.rec 1 (fun i v => v*(y+C (i:ℝ))) k

@[simp] theorem rise_zero (y : P) : rise y 0 = 1 := rfl
@[simp] theorem rise_succ (y : P) (k : ℕ) : rise y (k+1)=rise y k*(y+C (k:ℝ)) := rfl

theorem rise_left (y : P) (k : ℕ) : rise y (k+1) = y*rise (y+1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rise_succ,ih,rise_succ]
    push_cast
    simp only [Polynomial.C_add,Polynomial.C_1]
    ring

theorem rise_difference (y : P) (k : ℕ) :
    rise (y+1) (k+1)-rise y (k+1) = C ((k+1:ℕ):ℝ)*rise (y+1) k := by
  rw [rise_left y k,rise_succ]
  push_cast
  simp only [Polynomial.C_add,Polynomial.C_1]
  ring

/-- The coefficient-generating series of equations (1) and (7), respectively. -/
def seriesA (f : ℕ→ℝ) (y : P) : S :=
  PowerSeries.mk fun k => C (f k/(k.factorial:ℝ))*rise y k

def seriesB (f : ℕ→ℝ) (m : ℕ) (y : P) : S :=
  seriesA (fun k=>f (k+m)) (y+C (m:ℝ))

theorem difference_series (f : ℕ→ℝ) (y : P) :
    seriesA f (y+1)-seriesA f y = PowerSeries.X*seriesA (fun k=>f (k+1)) (y+1) := by
  apply PowerSeries.ext
  intro k
  rw [map_sub, show PowerSeries.X*seriesA (fun k=>f (k+1)) (y+1) = PowerSeries.X^1*seriesA (fun k=>f (k+1)) (y+1) by simp, PowerSeries.coeff_X_pow_mul']
  cases k with
  | zero => simp [seriesA]
  | succ k =>
    simp only [if_pos (Nat.succ_pos k), Nat.succ_sub_one, seriesA, PowerSeries.coeff_mk]
    rw [←mul_sub,rise_difference,←mul_assoc,←Polynomial.C_mul]
    congr 1
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero] <;> ring

theorem difference_B (f : ℕ→ℝ) (m : ℕ) (y : P) :
    seriesB f m (y+1)-seriesB f m y = PowerSeries.X*seriesB f (m+1) y := by
  unfold seriesB
  rw [show y+1+C (m:ℝ) = y+C (m:ℝ)+1 by ring, difference_series]
  have hf : (fun k : ℕ => f (k+1+m)) = (fun k => f (k+(m+1))) := by
    funext k
    rw [show k+1+m=k+(m+1) by omega]
  have hy : y+C (m:ℝ)+1 = y+C ((m+1:ℕ):ℝ) := by
    push_cast
    simp only [Polynomial.C_add,Polynomial.C_1]
    ring
  rw [hf,hy]

def delta (u : P→S) : ℕ→P→S
  | 0 => u
  | k+1 => fun y => delta u k (y+1)-delta u k y

theorem delta_A (f : ℕ→ℝ) (k : ℕ) (y : P) :
    delta (seriesA f) k y = PowerSeries.X^k*seriesB f k y := by
  induction k generalizing y with
  | zero => simp [delta,seriesB]
  | succ k ih =>
    simp only [delta]
    rw [ih,ih,←mul_sub,difference_B,pow_succ]
    ring

/-- The order-three determinant in equation (2), with central parameter y+2. -/
def F3 (f : ℕ→ℝ) (y : P) : S :=
  (!![seriesA f (y+2),seriesA f (y+3),seriesA f (y+4);
      seriesA f (y+1),seriesA f (y+2),seriesA f (y+3);
      seriesA f y,seriesA f (y+1),seriesA f (y+2)] : Matrix (Fin 3) (Fin 3) S).det

/-- Exact Toeplitz-to-Hankel forward-difference identity. -/
theorem F3_delta (f : ℕ→ℝ) (y : P) :
    F3 f y = - (!![delta (seriesA f) 0 y,delta (seriesA f) 1 y,delta (seriesA f) 2 y;
      delta (seriesA f) 1 y,delta (seriesA f) 2 y,delta (seriesA f) 3 y;
      delta (seriesA f) 2 y,delta (seriesA f) 3 y,delta (seriesA f) 4 y] : Matrix (Fin 3) (Fin 3) S).det := by
  simp [F3,Matrix.det_fin_three,delta]
  have h2 : y+1+1=y+2 := by ring
  have h3 : y+2+1=y+3 := by ring
  have h4 : y+3+1=y+4 := by ring
  simp only [h2,h3,h4]
  ring

theorem F3_reduction (f : ℕ→ℝ) (y : P) :
    F3 f y = -PowerSeries.X^6 * (!![seriesB f 0 y,seriesB f 1 y,seriesB f 2 y;
      seriesB f 1 y,seriesB f 2 y,seriesB f 3 y;
      seriesB f 2 y,seriesB f 3 y,seriesB f 4 y] : Matrix (Fin 3) (Fin 3) S).det := by
  rw [F3_delta]
  simp [delta_A,Matrix.det_fin_three]
  ring

theorem general_vanish (f : ℕ→ℝ) (y : P) (n : ℕ) (hn : n<6) :
    PowerSeries.coeff n (F3 f y)=0 := by
  rw [F3_reduction,neg_mul,map_neg,PowerSeries.coeff_X_pow_mul']
  simp [show ¬6≤n by omega]

def Graded (a : S) : Prop :=
  ∀ n, (PowerSeries.coeff n a).natDegree ≤ n

theorem graded_add {a b : S} (ha : Graded a) (hb : Graded b) : Graded (a+b) := by
  intro n
  rw [map_add]
  exact (natDegree_add_le _ _).trans (max_le (ha n) (hb n))

theorem graded_sub {a b : S} (ha : Graded a) (hb : Graded b) : Graded (a-b) := by
  intro n
  rw [map_sub]
  exact (natDegree_sub_le _ _).trans (max_le (ha n) (hb n))

theorem graded_neg {a : S} (ha : Graded a) : Graded (-a) := by
  intro n
  rw [map_neg,natDegree_neg]
  exact ha n

theorem graded_mul {a b : S} (ha : Graded a) (hb : Graded b) : Graded (a*b) := by
  intro n
  rw [PowerSeries.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨i,j⟩ h
  have h' := Finset.mem_antidiagonal.mp h
  exact (natDegree_mul_le_of_le (ha i) (hb j)).trans (by omega)

theorem rise_degree (y : P) (hy : y.natDegree≤1) (k : ℕ) :
    (rise y k).natDegree≤k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rise_succ]
    exact natDegree_mul_le_of_le ih (by rw [natDegree_add_C]; exact hy)

theorem seriesB_graded (f : ℕ→ℝ) (m : ℕ) (y : P) (hy : y.natDegree≤1) :
    Graded (seriesB f m y) := by
  intro n
  simp only [seriesB,seriesA,PowerSeries.coeff_mk]
  have hr := rise_degree (y+C (m:ℝ)) (by rw [natDegree_add_C]; exact hy) n
  exact (natDegree_mul_le_of_le (by simp : (C (f (n+m)/(n.factorial:ℝ))).natDegree≤0) hr).trans (by omega)

theorem graded_det3 (a : Matrix (Fin 3) (Fin 3) S) (h : ∀ i j, Graded (a i j)) :
    Graded a.det := by
  rw [Matrix.det_fin_three]
  have hm (i j k l u v : Fin 3) : Graded (a i j*a k l*a u v) :=
    graded_mul (graded_mul (h i j) (h k l)) (h u v)
  exact graded_sub (graded_add (graded_add (graded_sub (graded_sub (hm 0 0 1 1 2 2) (hm 0 0 1 2 2 1)) (hm 0 1 1 0 2 2)) (hm 0 1 1 2 2 0)) (hm 0 2 1 0 2 1)) (hm 0 2 1 1 2 0)


theorem general_degree (f : ℕ→ℝ) (y : P) (hy : y.natDegree≤1) (n : ℕ) (hn : 6≤n) :
    (PowerSeries.coeff n (F3 f y)).natDegree≤n-6 := by
  rw [F3_reduction,neg_mul,map_neg,natDegree_neg,PowerSeries.coeff_X_pow_mul',if_pos hn]
  apply graded_det3
  intro i j
  fin_cases i <;> fin_cases j <;> exact seriesB_graded f _ y hy

/-- Equation (2) uses the coefficient multiplied by n!, and y=x−2. -/
def normalizedCoefficient (f : ℕ→ℝ) (n : ℕ) : P :=
  C (n.factorial:ℝ) * PowerSeries.coeff n (F3 f (X-C 2))

theorem normalized_vanish (f : ℕ→ℝ) (n : ℕ) (hn : n<6) :
    normalizedCoefficient f n=0 := by
  rw [normalizedCoefficient,general_vanish f _ n hn,mul_zero]

theorem normalized_degree (f : ℕ→ℝ) (n : ℕ) (hn : 6≤n) :
    (normalizedCoefficient f n).natDegree≤n-6 := by
  unfold normalizedCoefficient
  have hy : (X-C (2:ℝ)).natDegree≤1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  have h := general_degree f _ hy n hn
  exact (natDegree_mul_le_of_le (by simp : (C (n.factorial:ℝ)).natDegree≤0) h).trans (by omega)

end
end ToeplitzReduction
