module
public import ToeplitzSolution
@[expose] public section
namespace ToeplitzPalomar
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def diagonal (N : ℕ) : ℤ[X] := coefficient (fun k => (Nat.choose N k : ℤ)) N

theorem diagonal_vanish (N : ℕ) (h : N < 6) : diagonal N = 0 := by
  interval_cases N <;> norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose] <;> ring

theorem diagonal_six : diagonal 6 = C 352800 := by
  norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose]
  ring

theorem diagonal_seven : diagonal 7 = C 17781120 * (X+C 2) := by
  norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose]
  ring

theorem diagonal_eight : diagonal 8 = C 15240960 * (X+C 2) * (C 41*X+C 81) := by
  norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose]
  ring

theorem diagonal_nine : diagonal 9 = C 239500800 * (X+C 2) * (C 79*X^2+C 322*X+C 318) := by
  norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose]
  ring

theorem diagonal_ten : diagonal 10 = C 164656800 * (X+C 2) * (X+C 3) * (C 3197*X^2+C 10941*X+C 9244) := by
  norm_num [diagonal, coefficient, matrixRow, Matrix.det_fin_three, rising, Finset.sum_range_succ, Nat.choose]
  ring

def NegativeRealZeros (p : ℤ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → z.im = 0 ∧ z.re < 0

theorem linear_negative_real {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (z : ℂ) (h : (a:ℂ)*z+(b:ℂ)=0) : z.im=0 ∧ z.re<0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  constructor
  · exact him.resolve_left ha.ne'
  · by_contra! hn
    nlinarith [mul_nonneg ha.le hn]

theorem quadratic_negative_real {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0≤b^2-4*a*c) (z : ℂ)
    (h : (a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ)=0) : z.im=0 ∧ z.re<0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have hi : z.im=0 := by
    by_contra hne
    have hfac : z.im*(2*a*z.re+b)=0 := by nlinarith only [him]
    have hlin := (mul_eq_zero.mp hfac).resolve_left hne
    have hs : 0 < a^2*z.im^2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hne)
    have hd' : b^2-4*a*c = -(4*a^2*z.im^2) := by
      calc
        b^2-4*a*c = (2*a*z.re+b)^2 - 4*a*(a*(z.re^2-z.im^2)+b*z.re+c) - 4*a^2*z.im^2 := by ring
        _ = _ := by rw [hlin, show a*(z.re^2-z.im^2)+b*z.re+c=0 by nlinarith only [hre]]; ring
    linarith
  refine ⟨hi,?_⟩
  by_contra! hn
  rw [hi] at hre
  nlinarith [mul_nonneg ha.le (sq_nonneg z.re),mul_nonneg hb.le hn]

theorem diagonal_six_to_ten (N : ℕ) (h₁ : 6 ≤ N) (h₂ : N ≤ 10) :
    NegativeRealZeros (diagonal N) := by
  interval_cases N
  · rw [diagonal_six]
    constructor
    · intro h
      have := congrArg (fun p : ℤ[X] => p.eval 0) h
      norm_num at this
    · intro z hz
      norm_num at hz
  · rw [diagonal_seven]
    constructor
    · intro h
      have := congrArg (fun p : ℤ[X] => p.eval 0) h
      norm_num at this
    · intro z hz
      simp at hz
      exact linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)
  · rw [diagonal_eight]
    constructor
    · intro h
      have := congrArg (fun p : ℤ[X] => p.eval 0) h
      norm_num at this
    · intro z hz
      simp at hz
      rcases hz with hz|hz
      · exact linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)
      · exact linear_negative_real (a:=41) (b:=81) (by norm_num) (by norm_num) z (by simpa using hz)
  · rw [diagonal_nine]
    constructor
    · intro h
      have := congrArg (fun p : ℤ[X] => p.eval 0) h
      norm_num at this
    · intro z hz
      simp at hz
      rcases hz with hz|hz
      · exact linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)
      · exact quadratic_negative_real (a:=79) (b:=322) (c:=318) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z (by simpa using hz)
  · rw [diagonal_ten]
    constructor
    · intro h
      have := congrArg (fun p : ℤ[X] => p.eval 0) h
      norm_num at this
    · intro z hz
      simp at hz
      rcases hz with (hz|hz)|hz
      · exact linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)
      · exact linear_negative_real (a:=1) (b:=3) (by norm_num) (by norm_num) z (by simpa using hz)
      · exact quadratic_negative_real (a:=3197) (b:=10941) (c:=9244) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z (by simpa using hz)

theorem diagonal_eleven_nonreal : nonrealZero (diagonal 11) := nonreal_main

end
end ToeplitzPalomar
