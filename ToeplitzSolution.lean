module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import ToeplitzPositivity
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact order-three coefficient counterexamples

The published witness from Ryan Kielhorn's revised paper, DOI
10.5281/zenodo.21908709. The normalization is equation (3): the
coefficient of z^n is multiplied by n!, expressed by multinomial weights.
The input hypothesis is also formalized directly as nonnegativity of every
ordered Toeplitz minor; no classification theorem is assumed.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace ToeplitzPalomar
open Polynomial Finset Matrix

noncomputable section

def rising (x : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => rising x k * (x + C (k : ℤ))

def matrixRow (a b c : ℕ) : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![rising X a, rising (X+C 1) a, rising (X+C 2) a;
     rising (X-C 1) b, rising X b, rising (X+C 1) b;
     rising (X-C 2) c, rising (X-C 1) c, rising X c]

def coefficient (f : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
    C ((n.choose a : ℤ) * ((n-a).choose b : ℤ) * f a * f b * f (n-a-b)) *
      (matrixRow a b (n-a-b)).det

def mainInput (k : ℕ) : ℤ := (Nat.choose 11 k : ℤ)

def smallInput (k : ℕ) : ℤ := [1,35,430,2090,3025,1331][k]?.getD 0

def generating (f : ℕ → ℤ) (N : ℕ) : ℤ[X] :=
  ∑ k ∈ range (N+1), C (f k) * X^k

def cubic : ℤ[X] := C 883 * X^3 + C 5349 * X^2 + C 9926 * X + C 5880

def quadratic : ℤ[X] := C 17275 * X^2 + C 44983 * X + C 29496

def nonrealZero (p : ℤ[X]) : Prop :=
  ∃ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ z.im ≠ 0

theorem input_main : generating mainInput 11 = (1+X)^11 := by
  norm_num [generating, mainInput, Finset.sum_range_succ, Nat.choose]
  ring

theorem identity_main : coefficient mainInput 11 =
    C 15697281600 * (X+C 2) * (X+C 3) * cubic := by
  norm_num [coefficient, mainInput, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose, cubic]
  ring

private theorem cubic_has_nonreal : nonrealZero cubic := by
  classical
  by_contra! h
  let q : ℂ[X] := C 883 * X^3 + C 5349 * X^2 + C 9926 * X + C 5880
  have qmap : cubic.map (Int.castRingHom ℂ) = q := by simp [cubic, q, Polynomial.C_ofNat]
  have hdeg : q.natDegree = 3 := by
    dsimp [q]
    exact natDegree_cubic (by norm_num)
  have hnz : q ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    omega
  have hs : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = 3 := hs.natDegree_eq_card_roots.symm.trans hdeg
  obtain ⟨u,v,w,hr⟩ := Multiset.card_eq_three.mp hcard
  have real_root (z : ℂ) (hz : z ∈ q.roots) : z = (z.re : ℂ) := by
    have he : q.eval z = 0 := (mem_roots hnz).mp hz
    have he' : cubic.eval₂ (Int.castRingHom ℂ) z = 0 := by
      rw [← eval_map, qmap]
      exact he
    have hi : z.im = 0 := by
      by_contra hne
      exact h ⟨z,he',hne⟩
    apply Complex.ext <;> simp [hi]
  have hu := real_root u (by simp [hr])
  have hv := real_root v (by simp [hr])
  have hw := real_root w (by simp [hr])
  have hl : q.leadingCoeff = 883 := by
    dsimp [q]
    exact leadingCoeff_cubic (by norm_num)
  have hf := hs.eq_prod_roots
  rw [hr, hl] at hf
  have fac : q = C (883:ℂ) * (X - C u) * (X - C v) * (X - C w) := by
    simpa [mul_assoc] using hf
  let qr : ℝ[X] := C 883 * X^3 + C 5349 * X^2 + C 9926 * X + C 5880
  have qrmap : qr.map Complex.ofRealHom = q := by simp [qr, q, Polynomial.C_ofNat]
  have facR : qr = C (883:ℝ) * (X - C u.re) * (X - C v.re) * (X - C w.re) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [qrmap]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    change q = C (883:ℂ) * (X-C (u.re : ℂ)) * (X-C (v.re : ℂ)) * (X-C (w.re : ℂ))
    rw [← hu, ← hv, ← hw]
    exact fac
  have eval_fac (x : ℝ) :
      883*x^3 + 5349*x^2 + 9926*x + 5880 =
      883*(x-u.re)*(x-v.re)*(x-w.re) := by
    have he := congrArg (fun p : ℝ[X] => p.eval x) facR
    simpa [qr] using he
  have e0 := eval_fac 0
  have e1 := eval_fac 1
  have em := eval_fac (-1)
  have h0 : (5880:ℝ) = -883*u.re*v.re*w.re := by nlinarith only [e0]
  have h1 : (5349:ℝ) = -883*(u.re+v.re+w.re) := by nlinarith only [e0,e1,em]
  have h2 : (9926:ℝ) = 883*(u.re*v.re+u.re*w.re+v.re*w.re) := by nlinarith only [e0,e1,em]
  have hd : (18:ℝ)*883*5349*9926*5880 - 4*5349^3*5880 +
        5349^2*9926^2 - 4*883*9926^3 - 27*883^2*5880^2 =
      883^4*(u.re-v.re)^2*(u.re-w.re)^2*(v.re-w.re)^2 := by
    rw [h0,h1,h2]
    ring
  have hp : (0:ℝ) ≤ 883^4*(u.re-v.re)^2*(u.re-w.re)^2*(v.re-w.re)^2 := by
    positivity
  norm_num at hd
  linarith

theorem nonreal_main : nonrealZero (coefficient mainInput 11) := by
  obtain ⟨z,hz,hi⟩ := cubic_has_nonreal
  refine ⟨z,?_,hi⟩
  rw [identity_main]
  simp [hz]

theorem input_small : generating smallInput 5 = (1+X)^2 * (1+C 11 * X)^3 := by
  norm_num [generating, smallInput, Finset.sum_range_succ]
  ring

theorem identity_small : coefficient smallInput 9 =
    C 30187080000 * (X+C 2) * quadratic := by
  norm_num [coefficient, smallInput, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose, quadratic]
  ring

theorem nonreal_small : nonrealZero (coefficient smallInput 9) := by
  let s : ℝ := Real.sqrt 14703311
  have hs : s^2 = 14703311 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity)]
  have hsp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let z : ℂ := ⟨-44983/34550, s/34550⟩
  have hz : quadratic.eval₂ (Int.castRingHom ℂ) z = 0 := by
    apply Complex.ext
    · norm_num [quadratic, z, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith only [hs]
    · norm_num [quadratic, z, pow_two, Complex.mul_re, Complex.mul_im]
      ring
  refine ⟨z,?_,?_⟩
  · rw [identity_small]
    simp [hz]
  · change s/34550 ≠ 0
    positivity

theorem input_main_pf : (ker mainInput).IsTotallyNonneg := by
  have eq : mainInput = gen (List.replicate 11 1) := by
    funext k
    change (Nat.choose 11 k : ℤ) = gen (List.replicate 11 1) k
    exact (gen_ones 11 k).symm
  rw [eq]
  exact ker_gen_nonneg _ (by simp)

theorem input_small_pf : (ker smallInput).IsTotallyNonneg := by
  have eq : smallInput = gen [1,1,11,11,11] := by
    funext k
    by_cases hk : k ≤ 5
    · interval_cases k <;> norm_num [smallInput,gen,conv]
    · have hzero : gen [1,1,11,11,11] k = 0 := gen_zero_of_lt _ (by simp; omega)
      rw [hzero]
      have hn : ([1,35,430,2090,3025,1331] : List ℤ)[k]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [smallInput,hn]
  rw [eq]
  exact ker_gen_nonneg _ (by norm_num)

end
end ToeplitzPalomar
