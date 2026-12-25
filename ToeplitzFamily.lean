module
public import ToeplitzDiagonal
@[expose] public section
namespace ToeplitzPalomar
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- Coefficients of (1+z)^2 (1+bz)^3, extended by zero. -/
def paramInput (b : ℤ) (k : ℕ) : ℤ :=
  [1,3*b+2,3*b^2+6*b+1,b^3+6*b^2+3*b,2*b^3+3*b^2,b^3][k]?.getD 0

def A (b : ℤ) : ℤ := b^6+18*b^5+99*b^4+244*b^3+264*b^2+132*b+27
def B (b : ℤ) : ℤ := b^6+54*b^5+351*b^4+856*b^3+966*b^2+456*b+81
def Cb (b : ℤ) : ℤ := 36*b^5+288*b^4+708*b^3+828*b^2+360*b+60

theorem parametric_generating (b : ℤ) :
    generating (paramInput b) 5 = (1+X)^2*(1+C b*X)^3 := by
  norm_num [generating,paramInput,Finset.sum_range_succ]
  push_cast
  try simp only [Polynomial.C_add,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_ofNat]
  ring

theorem parametric_factorization (b : ℤ) :
    coefficient (paramInput b) 9 = C (60480*b^3)*(X+C 2)*
      (C (A b)*X^2+C (B b)*X+C (Cb b)) := by
  norm_num [coefficient,paramInput,matrixRow,Matrix.det_fin_three,rising,Finset.sum_range_succ,Nat.choose,A,B,Cb]
  try simp only [Polynomial.C_add,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_ofNat]
  ring

theorem positive_ABC {b : ℤ} (h : 0<b) : 0<A b ∧ 0<B b ∧ 0<Cb b := by
  unfold A B Cb
  exact ⟨by positivity, by positivity, by positivity⟩

def delta (b : ℤ) : ℤ :=
  b^12-36*b^11-126*b^10+1796*b^9+14109*b^8+45624*b^7+
  92086*b^6+124044*b^5+116274*b^4+67296*b^3+21564*b^2+3312*b+81

theorem parametric_discriminant (b : ℤ) : B b^2-4*A b*Cb b = delta b := by
  unfold A B Cb delta
  ring

theorem parametric_pf {b : ℤ} (hb : 0≤b) : (ker (paramInput b)).IsTotallyNonneg := by
  have eq : paramInput b = gen [1,1,b,b,b] := by
    funext k
    by_cases hk : k ≤ 5
    · interval_cases k <;> norm_num [paramInput,gen,conv] <;> ring
    · have hz : gen [1,1,b,b,b] k = 0 := gen_zero_of_lt _ (by simp; omega)
      rw [hz]
      have hn : ([1,3*b+2,3*b^2+6*b+1,b^3+6*b^2+3*b,2*b^3+3*b^2,b^3] : List ℤ)[k]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [paramInput,hn]
  rw [eq]
  exact ker_gen_nonneg _ (by simp [hb])

theorem initial_parametric_discriminants (b : ℤ) (h1 : 1≤b) (h9 : b≤9) : 0<delta b := by
  interval_cases b <;> norm_num [delta]

theorem failing_parametric_discriminants (b : ℤ) (h : b=10 ∨ b=11 ∨ b=12 ∨ b=15 ∨ b=20) :
    delta b<0 := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [delta]

@[simp] theorem castRingHom_eq (x : ℤ) : Int.castRingHom ℂ x = (x:ℂ) := rfl

theorem parametric_initial_real (b : ℤ) (h1 : 1≤b) (h9 : b≤9) :
    NegativeRealZeros (coefficient (paramInput b) 9) := by
  have hb : 0 < b := by omega
  obtain ⟨ha,hbb,hc⟩ := positive_ABC hb
  have hd := initial_parametric_discriminants b h1 h9
  rw [parametric_factorization]
  constructor
  · intro h
    have hzero := congrArg (fun p : ℤ[X]=>p.eval 0) h
    simp at hzero
    rcases hzero with hzero|hzero <;> omega
  · intro z hz
    have hb' : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
    simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,castRingHom_eq] at hz
    have hc' : ((60480*b^3:ℤ):ℂ) ≠ 0 := by exact_mod_cast (show 60480*b^3≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb.ne'))
    rcases mul_eq_zero.mp hz with hiza|hquad
    · rcases mul_eq_zero.mp hiza with hconst|hlin
      · exact False.elim (hc' hconst)
      · exact linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hlin)
    · apply quadratic_negative_real (a:=(A b:ℝ)) (b:=(B b:ℝ)) (c:=(Cb b:ℝ))
      · exact_mod_cast ha
      · exact_mod_cast hbb
      · exact_mod_cast hc
      · exact_mod_cast (parametric_discriminant b ▸ hd.le)
      · simpa only [Complex.ofReal_intCast] using hquad

theorem quadratic_nonreal_of_discriminant_neg {a b c : ℤ} (ha : 0<a)
    (hd : b^2-4*a*c<0) :
    nonrealZero (C a*X^2+C b*X+C c) := by
  let u : ℝ := a
  let v : ℝ := b
  let w : ℝ := c
  let s : ℝ := Real.sqrt (4*u*w-v^2)
  have hu : 0<u := by dsimp [u]; exact_mod_cast ha
  have hdisc : 0<4*u*w-v^2 := by
    dsimp [u,v,w]
    exact_mod_cast (show 0<4*a*c-b^2 by linarith)
  have hs : s^2=4*u*w-v^2 := Real.sq_sqrt hdisc.le
  have hsp : 0<s := Real.sqrt_pos.mpr hdisc
  let z : ℂ := ⟨-v/(2*u),s/(2*u)⟩
  refine ⟨z,?_,?_⟩
  · have he : (u:ℂ)*z^2+(v:ℂ)*z+(w:ℂ)=0 := by
      apply Complex.ext
      · simp [z,pow_two,Complex.mul_re,Complex.mul_im]
        field_simp [hu.ne']
        nlinarith only [hs]
      · simp [z,pow_two,Complex.mul_re,Complex.mul_im]
        field_simp [hu.ne']
        ring
    simpa only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,castRingHom_eq,u,v,w,Complex.ofReal_intCast] using he
  · change s/(2*u)≠0
    positivity

theorem parametric_failure (b : ℤ)
    (h : b=10 ∨ b=11 ∨ b=12 ∨ b=15 ∨ b=20) :
    nonrealZero (coefficient (paramInput b) 9) := by
  have hb : 0<b := by rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hdisc := failing_parametric_discriminants b h
  rw [←parametric_discriminant b] at hdisc
  obtain ⟨z,hz,hi⟩ := quadratic_nonreal_of_discriminant_neg (positive_ABC hb).1 hdisc
  refine ⟨z,?_,hi⟩
  rw [parametric_factorization]
  rw [eval₂_mul,hz,mul_zero]

end
end ToeplitzPalomar
