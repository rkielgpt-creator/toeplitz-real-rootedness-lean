module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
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
  sorry

theorem identity_main : coefficient mainInput 11 =
    C 15697281600 * (X+C 2) * (X+C 3) * cubic := by
  sorry

theorem nonreal_main : nonrealZero (coefficient mainInput 11) := by
  sorry

theorem input_small : generating smallInput 5 = (1+X)^2 * (1+C 11 * X)^3 := by
  sorry

theorem identity_small : coefficient smallInput 9 =
    C 30187080000 * (X+C 2) * quadratic := by
  sorry

theorem nonreal_small : nonrealZero (coefficient smallInput 9) := by
  sorry

def ker (f : ℕ → ℤ) : Matrix ℕ ℕ ℤ :=
  fun i j => if i ≤ j then f (j-i) else 0

theorem input_main_pf : (ker mainInput).IsTotallyNonneg := by
  sorry

theorem input_small_pf : (ker smallInput).IsTotallyNonneg := by
  sorry

def diagonal (N : ℕ) : ℤ[X] := coefficient (fun k => (Nat.choose N k : ℤ)) N

theorem diagonal_vanish (N : ℕ) (h : N < 6) : diagonal N = 0 := by
  sorry

theorem diagonal_six : diagonal 6 = C 352800 := by
  sorry

theorem diagonal_seven : diagonal 7 = C 17781120 * (X+C 2) := by
  sorry

theorem diagonal_eight : diagonal 8 = C 15240960 * (X+C 2) * (C 41*X+C 81) := by
  sorry

theorem diagonal_nine : diagonal 9 = C 239500800 * (X+C 2) * (C 79*X^2+C 322*X+C 318) := by
  sorry

theorem diagonal_ten : diagonal 10 = C 164656800 * (X+C 2) * (X+C 3) * (C 3197*X^2+C 10941*X+C 9244) := by
  sorry

def NegativeRealZeros (p : ℤ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → z.im = 0 ∧ z.re < 0

theorem diagonal_six_to_ten (N : ℕ) (h₁ : 6 ≤ N) (h₂ : N ≤ 10) :
    NegativeRealZeros (diagonal N) := by
  sorry

theorem diagonal_eleven_nonreal : nonrealZero (diagonal 11) := by
  sorry

def paramInput (b : ℤ) (k : ℕ) : ℤ :=
  [1,3*b+2,3*b^2+6*b+1,b^3+6*b^2+3*b,2*b^3+3*b^2,b^3][k]?.getD 0

def A (b : ℤ) : ℤ := b^6+18*b^5+99*b^4+244*b^3+264*b^2+132*b+27
def B (b : ℤ) : ℤ := b^6+54*b^5+351*b^4+856*b^3+966*b^2+456*b+81
def Cb (b : ℤ) : ℤ := 36*b^5+288*b^4+708*b^3+828*b^2+360*b+60


def delta (b : ℤ) : ℤ :=
  b^12-36*b^11-126*b^10+1796*b^9+14109*b^8+45624*b^7+
  92086*b^6+124044*b^5+116274*b^4+67296*b^3+21564*b^2+3312*b+81


theorem parametric_generating (b : ℤ) :
    generating (paramInput b) 5 = (1+X)^2*(1+C b*X)^3 := by
  sorry

theorem parametric_factorization (b : ℤ) :
    coefficient (paramInput b) 9 = C (60480*b^3)*(X+C 2)*
      (C (A b)*X^2+C (B b)*X+C (Cb b)) := by
  sorry

theorem positive_ABC {b : ℤ} (h : 0<b) : 0<A b ∧ 0<B b ∧ 0<Cb b := by
  sorry

theorem parametric_discriminant (b : ℤ) : B b^2-4*A b*Cb b = delta b := by
  sorry

theorem parametric_pf {b : ℤ} (hb : 0≤b) : (ker (paramInput b)).IsTotallyNonneg := by
  sorry

theorem initial_parametric_discriminants (b : ℤ) (h1 : 1≤b) (h9 : b≤9) : 0<delta b := by
  sorry

theorem failing_parametric_discriminants (b : ℤ) (h : b=10 ∨ b=11 ∨ b=12 ∨ b=15 ∨ b=20) :
    delta b<0 := by
  sorry

theorem parametric_initial_real (b : ℤ) (h1 : 1≤b) (h9 : b≤9) :
    NegativeRealZeros (coefficient (paramInput b) 9) := by
  sorry

theorem parametric_failure (b : ℤ)
    (h : b=10 ∨ b=11 ∨ b=12 ∨ b=15 ∨ b=20) :
    nonrealZero (coefficient (paramInput b) 9) := by
  sorry
def Hurwitz (p : ℤ[X]) : Prop :=
  ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z=0 → z.re<0


theorem input_main_hurwitz : Hurwitz (coefficient mainInput 11) := by
  sorry

theorem input_small_hurwitz : Hurwitz (coefficient smallInput 9) := by
  sorry

/-- All nonreal roots of the actual polynomial, counted with their multiplicities. -/
noncomputable def nonrealRootMultiset (p : ℤ[X]) : Multiset ℂ := by
  classical
  exact ((p.map (Int.castRingHom ℂ)).roots).filter (fun z=>z.im≠0)

/-- The binomial witness has exactly one nonreal conjugate pair, each simple. -/
theorem main_exact_nonreal_pair : ∃ z : ℂ, z.im≠0 ∧
    nonrealRootMultiset (coefficient mainInput 11)=z ::ₘ {starRingEnd ℂ z} := by
  sorry

/-- The smaller witness has exactly one nonreal conjugate pair, each simple. -/
theorem small_exact_nonreal_pair : ∃ z : ℂ, z.im≠0 ∧
    nonrealRootMultiset (coefficient smallInput 9)=z ::ₘ {starRingEnd ℂ z} := by
  sorry


end
end ToeplitzPalomar

namespace ToeplitzReduction
open Polynomial Finset Matrix
noncomputable section
abbrev P := ℝ[X]
abbrev S := PowerSeries P

def rise (y : P) (k : ℕ) : P :=
  Nat.rec 1 (fun i v => v*(y+C (i:ℝ))) k

def seriesA (f : ℕ→ℝ) (y : P) : S :=
  PowerSeries.mk fun k => C (f k/(k.factorial:ℝ))*rise y k

def seriesB (f : ℕ→ℝ) (m : ℕ) (y : P) : S :=
  seriesA (fun k=>f (k+m)) (y+C (m:ℝ))

def F3 (f : ℕ→ℝ) (y : P) : S :=
  (!![seriesA f (y+2),seriesA f (y+3),seriesA f (y+4);
      seriesA f (y+1),seriesA f (y+2),seriesA f (y+3);
      seriesA f y,seriesA f (y+1),seriesA f (y+2)] : Matrix (Fin 3) (Fin 3) S).det

theorem F3_reduction (f : ℕ→ℝ) (y : P) :
    F3 f y = -PowerSeries.X^6 * (!![seriesB f 0 y,seriesB f 1 y,seriesB f 2 y;
      seriesB f 1 y,seriesB f 2 y,seriesB f 3 y;
      seriesB f 2 y,seriesB f 3 y,seriesB f 4 y] : Matrix (Fin 3) (Fin 3) S).det := by
  sorry

theorem general_vanish (f : ℕ→ℝ) (y : P) (n : ℕ) (hn : n<6) :
    PowerSeries.coeff n (F3 f y)=0 := by
  sorry

theorem general_degree (f : ℕ→ℝ) (y : P) (hy : y.natDegree≤1) (n : ℕ) (hn : 6≤n) :
    (PowerSeries.coeff n (F3 f y)).natDegree≤n-6 := by
  sorry

def normalizedCoefficient (f : ℕ→ℝ) (n : ℕ) : P :=
  C (n.factorial:ℝ) * PowerSeries.coeff n (F3 f (X-C 2))

theorem normalized_vanish (f : ℕ→ℝ) (n : ℕ) (hn : n<6) :
    normalizedCoefficient f n=0 := by
  sorry

theorem normalized_degree (f : ℕ→ℝ) (n : ℕ) (hn : 6≤n) :
    (normalizedCoefficient f n).natDegree≤n-6 := by
  sorry

end
end ToeplitzReduction

namespace ToeplitzReduction
open Polynomial Finset Matrix
noncomputable section

/-- Literal equivalence of the determinant coefficient in equation (2) and
the multinomial determinant expansion in equation (3). -/
theorem normalizedCoefficient_eq_integer_expansion (f : ℕ→ℤ) (n : ℕ) :
    normalizedCoefficient (fun k=>(f k:ℝ)) n =
      (ToeplitzPalomar.coefficient f n).map (Int.castRingHom ℝ) := by
  sorry

end
end ToeplitzReduction
