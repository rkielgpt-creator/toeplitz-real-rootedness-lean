module
public import ToeplitzFamily
@[expose] public section
namespace ToeplitzPalomar
open Polynomial Finset Matrix
noncomputable section

def Hurwitz (p : ℤ[X]) : Prop :=
  ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z=0 → z.re<0

theorem quadratic_hurwitz {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (z : ℂ) (h : (a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ)=0) : z.re<0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  by_contra! hn
  by_cases hi : z.im=0
  · rw [hi] at hre
    nlinarith [mul_nonneg ha.le (sq_nonneg z.re),mul_nonneg hb.le hn]
  · have hf : z.im*(2*a*z.re+b)=0 := by nlinarith only [him]
    have hh := (mul_eq_zero.mp hf).resolve_left hi
    nlinarith [mul_nonneg ha.le hn]

theorem cubic_hurwitz {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hab : a*d < b*c) (z : ℂ)
    (h : (a:ℂ)*z^3+(b:ℂ)*z^2+(c:ℂ)*z+(d:ℂ)=0) : z.re<0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_succ,pow_two,Complex.mul_re,Complex.mul_im] at hre him
  by_contra! hn
  by_cases hi : z.im=0
  · rw [hi] at hre
    nlinarith [mul_nonneg ha.le (pow_nonneg hn 3),mul_nonneg hb.le (sq_nonneg z.re),
      mul_nonneg hc.le hn]
  · have hf : z.im*(a*(3*z.re^2-z.im^2)+2*b*z.re+c)=0 := by nlinarith only [him]
    have hh := (mul_eq_zero.mp hf).resolve_left hi
    have he : a*(z.re^3-3*z.re*z.im^2)+b*(z.re^2-z.im^2)+c*z.re+d=0 := by
      nlinarith only [hre]
    have hx : 0 = -(8*a^2*z.re^3)-(8*a*b*z.re^2)-(2*a*c+2*b^2)*z.re+a*d-b*c := by
      calc
        0 = a*(a*(z.re^3-3*z.re*z.im^2)+b*(z.re^2-z.im^2)+c*z.re+d)-
            (3*a*z.re+b)*(a*(3*z.re^2-z.im^2)+2*b*z.re+c) := by rw [he,hh]; ring
        _ = _ := by ring
    have hnon1 : 0≤8*a^2*z.re^3 := by positivity
    have hnon2 : 0≤8*a*b*z.re^2 := by positivity
    have hnon3 : 0≤(2*a*c+2*b^2)*z.re := by positivity
    linarith

theorem input_main_hurwitz : Hurwitz (coefficient mainInput 11) := by
  intro z hz
  rw [identity_main] at hz
  simp only [cubic,eval₂_mul,eval₂_add,eval₂_pow,eval₂_C,eval₂_X,castRingHom_eq,Int.cast_ofNat,mul_eq_zero] at hz
  rcases hz with (((hz|hz)|hz)|hz)
  · norm_num at hz
  · exact (linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)).2
  · exact (linear_negative_real (a:=1) (b:=3) (by norm_num) (by norm_num) z (by simpa using hz)).2
  · exact cubic_hurwitz (a:=883) (b:=5349) (c:=9926) (d:=5880)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z (by simpa using hz)

theorem input_small_hurwitz : Hurwitz (coefficient smallInput 9) := by
  intro z hz
  rw [identity_small] at hz
  simp only [quadratic,eval₂_mul,eval₂_add,eval₂_pow,eval₂_C,eval₂_X,castRingHom_eq,Int.cast_ofNat,mul_eq_zero] at hz
  rcases hz with ((hz|hz)|hz)
  · norm_num at hz
  · exact (linear_negative_real (a:=1) (b:=2) (by norm_num) (by norm_num) z (by simpa using hz)).2
  · exact quadratic_hurwitz (a:=17275) (b:=44983) (c:=29496)
      (by norm_num) (by norm_num) (by norm_num) z (by simpa using hz)

end
end ToeplitzPalomar
