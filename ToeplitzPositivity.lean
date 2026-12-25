module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Direct total nonnegativity of finite-binomial Toeplitz kernels.
A nonnegative upper-bidiagonal update preserves every ordered minor.
The proof expands rows independently, so no total-positivity classification
theorem is needed.
-/

namespace ToeplitzPalomar
open Matrix Finset
open scoped BigOperators

private theorem det_rows {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    M.det = ∑ σ : Equiv.Perm (Fin k), (↑(Equiv.Perm.sign σ) : ℤ) * ∏ j, M j (σ j) := by
  rw [← Matrix.det_transpose M]
  simp [Matrix.det_apply', Matrix.transpose_apply]

private theorem row_choice {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℤ) :
    (A+B).det = ∑ f : Fin k → Bool, (Matrix.of fun i j => if f i then B i j else A i j).det := by
  classical
  simp only [det_rows, Matrix.add_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  calc
    ∏ i, (A i (σ i) + B i (σ i)) =
      ∏ i, ∑ b : Bool, (if b then B i (σ i) else A i (σ i)) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [Fintype.sum_bool, add_comm]
    _ = ∑ f : Fin k → Bool, ∏ i, (if f i then B i (σ i) else A i (σ i)) :=
      Fintype.prod_sum _

def step (c : ℤ) (M : Matrix ℕ ℕ ℤ) : Matrix ℕ ℕ ℤ :=
  fun i j => M i j + c * M (i+1) j

theorem step_nonneg {c : ℤ} (hc : 0 ≤ c) {M : Matrix ℕ ℕ ℤ}
    (hm : M.IsTotallyNonneg) : (step c M).IsTotallyNonneg := by
  classical
  intro k rows cols hrows hcols
  let A : Matrix (Fin k) (Fin k) ℤ := M.submatrix rows cols
  let B : Matrix (Fin k) (Fin k) ℤ := fun i j => c * M (rows i+1) (cols j)
  change 0 ≤ (A+B).det
  rw [row_choice]
  apply Finset.sum_nonneg
  intro b _
  let rs : Fin k → ℕ := fun i => rows i + (if b i then 1 else 0)
  let w : Fin k → ℤ := fun i => if b i then c else 1
  have he : (Matrix.of fun i j => if b i then B i j else A i j) =
      Matrix.of (fun i j => w i * (M.submatrix rs cols) i j) := by
    ext i j
    by_cases h : b i = true <;> simp [A,B,rs,w,h,Matrix.submatrix_apply]
  rw [he, Matrix.det_mul_column]
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => by dsimp [w]; split <;> positivity)
  · by_cases h : StrictMono rs
    · exact hm h hcols
    · simp only [StrictMono,not_forall,not_imp] at h
      obtain ⟨i,j,hij,hji⟩ := h
      have hr : rs i ≤ rs j := by
        have h0 := hrows hij
        dsimp [rs]
        split <;> split <;> omega
      have e : rs i = rs j := le_antisymm hr (le_of_not_gt hji)
      rw [Matrix.det_zero_of_row_eq (ne_of_lt hij) (by
        funext x
        simp [Matrix.submatrix_apply,e])]

def ker (f : ℕ → ℤ) : Matrix ℕ ℕ ℤ :=
  fun i j => if i ≤ j then f (j-i) else 0

def conv (c : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k+1 => f (k+1) + c*f k

theorem step_ker (c : ℤ) (f : ℕ → ℤ) :
    step c (ker f) = ker (conv c f) := by
  ext i j
  by_cases h : i ≤ j
  · by_cases h' : i = j
    · subst j
      simp [step,ker,conv]
    · have hi : i+1 ≤ j := by omega
      have e : j-i = j-(i+1)+1 := by omega
      simp [step,ker,h,hi,e,conv]
  · have h' : ¬ i+1 ≤ j := by omega
    simp [step,ker,h,h']

def gen : List ℤ → ℕ → ℤ
  | [] => fun k => if k=0 then 1 else 0
  | c :: cs => conv c (gen cs)

theorem ker_gen_nonneg (cs : List ℤ) (hc : ∀ c ∈ cs, 0 ≤ c) :
    (ker (gen cs)).IsTotallyNonneg := by
  induction cs with
  | nil =>
    have he : ker (gen []) = (1 : Matrix ℕ ℕ ℤ) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [ker,gen,Matrix.one_apply]
      · by_cases h' : i ≤ j
        · have h'' : j-i ≠ 0 := by omega
          simp [ker,gen,Matrix.one_apply,h,h',h'']
        · simp [ker,gen,Matrix.one_apply,h,h']
    rw [he]
    exact Matrix.IsTotallyNonneg.one
  | cons c cs ih =>
    change (ker (conv c (gen cs))).IsTotallyNonneg
    rw [← step_ker]
    exact step_nonneg (hc c (by simp)) (ih (fun x hx => hc x (by simp [hx])))

theorem gen_ones (n k : ℕ) : gen (List.replicate n 1) k = (Nat.choose n k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gen]
  | succ n ih =>
    rw [List.replicate_succ,gen]
    cases k with
    | zero => simp [conv,ih]
    | succ k => simp [conv,ih,Nat.choose_succ_succ,add_comm]

theorem gen_zero_of_lt (cs : List ℤ) {k : ℕ} (h : cs.length < k) : gen cs k = 0 := by
  induction cs generalizing k with
  | nil =>
    cases k with
    | zero => simp at h
    | succ k => simp [gen]
  | cons c cs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      simp [gen,conv,ih (k := k+1) (by omega),ih (k := k) (by omega)]

end ToeplitzPalomar
