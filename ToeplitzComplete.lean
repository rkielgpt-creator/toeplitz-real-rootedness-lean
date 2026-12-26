module
public import ToeplitzHurwitz
public import ToeplitzReduction
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

namespace ToeplitzPalomar
open Polynomial Finset Matrix Set
noncomputable section
/-- All nonreal roots of the actual polynomial, counted with their multiplicities. -/
noncomputable def nonrealRootMultiset (p : ℤ[X]) : Multiset ℂ := by
  classical
  exact ((p.map (Int.castRingHom ℂ)).roots).filter (fun z=>z.im≠0)

private theorem int_polynomial_eval_conjugate (p : ℤ[X]) (z : ℂ) :
    p.eval₂ (Int.castRingHom ℂ) (starRingEnd ℂ z)=starRingEnd ℂ (p.eval₂ (Int.castRingHom ℂ) z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add,eval₂_add,hp,hq,map_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,map_mul,map_pow]
    simp

private theorem nonreal_ne_conjugate (z : ℂ) (h : z.im≠0) : z≠starRingEnd ℂ z := by
  intro he
  have hh := congrArg Complex.im he
  change z.im = -z.im at hh
  exact h (by linarith)

private theorem nonreal_ne_real (z : ℂ) (h : z.im≠0) (r : ℝ) : z≠(r:ℂ) := by
  intro he
  rw [he,Complex.ofReal_im] at h
  exact h rfl

/-- The binomial witness has exactly one nonreal conjugate pair, each simple. -/
theorem main_exact_nonreal_pair : ∃ z : ℂ, z.im≠0 ∧
    nonrealRootMultiset (coefficient mainInput 11)=z ::ₘ {starRingEnd ℂ z} := by
  classical
  obtain ⟨z,hz,hi⟩ := nonreal_main
  let q : ℂ[X] := (coefficient mainInput 11).map (Int.castRingHom ℂ)
  let c : ℂ[X] := C 883*X^3+C 5349*X^2+C 9926*X+C 5880
  let cz : ℂ := starRingEnd ℂ z
  have he : q=C 15697281600*(X+C 2)*(X+C 3)*c := by
    simp [q,c,identity_main,cubic,Polynomial.C_ofNat]
  have hq0 : q≠0 := by
    intro hh
    have h := congrArg (fun p : ℂ[X]=>p.eval 0) hh
    rw [he] at h
    norm_num [c] at h
  have hcz : q.eval cz=0 := by
    dsimp [q,cz]
    rw [eval_map,int_polynomial_eval_conjugate, hz,map_zero]
  have hz' : q.eval z=0 := by simpa [q,eval_map] using hz
  have hci : cz.im≠0 := by change -z.im≠0; exact neg_ne_zero.mpr hi
  have hncz : z≠cz := nonreal_ne_conjugate z hi
  let g : ℝ→ℝ := fun t=>883*t^3+5349*t^2+9926*t+5880
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hends : (0:ℝ)∈Icc (g (-4)) (g (-3)) := by norm_num [g]
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc (by norm_num : (-4:ℝ)≤ -3) hg.continuousOn hends
  have huu : u≠ -3 := by intro hh; rw [hh] at hgu; norm_num [g] at hgu
  have hu2 : u≠ -2 := by intro hh; rw [hh] at hu; linarith [hu.2]
  have hcu : c.eval (u:ℂ)=0 := by
    change 883*u^3+5349*u^2+9926*u+5880=0 at hgu
    have hh : (883:ℂ)*(u:ℂ)^3+5349*(u:ℂ)^2+9926*(u:ℂ)+5880=0 := by exact_mod_cast hgu
    simpa [c] using hh
  have hur : q.eval (u:ℂ)=0 := by rw [he]; simp [hcu]
  have hr2 : q.eval (-2)=0 := by rw [he]; norm_num
  have hr3 : q.eval (-3)=0 := by rw [he]; norm_num
  have hdeg : q.natDegree≤5 := by
    rw [he]
    have hc : c.natDegree=3 := natDegree_cubic (by norm_num)
    have h1 : (C (15697281600:ℂ)*(X+C 2)).natDegree≤1 := by
      exact natDegree_mul_le_of_le (by simp : (C (15697281600:ℂ)).natDegree≤0) (show (X+C (2:ℂ)).natDegree≤1 from (natDegree_X_add_C (2:ℂ)).le)
    have h2 : (C (15697281600:ℂ)*(X+C 2)*(X+C 3)).natDegree≤2 :=
      natDegree_mul_le_of_le h1 (show (X+C (3:ℂ)).natDegree≤1 from (natDegree_X_add_C (3:ℂ)).le)
    exact natDegree_mul_le_of_le h2 hc.le
  let S : Multiset ℂ := z ::ₘ cz ::ₘ (u:ℂ) ::ₘ (-2) ::ₘ {-3}
  have hS : S.Nodup := by
    have hz2 : z≠(-2:ℂ) := by simpa using nonreal_ne_real z hi (-2)
    have hz3 : z≠(-3:ℂ) := by simpa using nonreal_ne_real z hi (-3)
    have hc2 : cz≠(-2:ℂ) := by simpa using nonreal_ne_real cz hci (-2)
    have hc3 : cz≠(-3:ℂ) := by simpa using nonreal_ne_real cz hci (-3)
    have hu2' : (u:ℂ)≠(-2:ℂ) := by exact_mod_cast hu2
    have hu3' : (u:ℂ)≠(-3:ℂ) := by exact_mod_cast huu
    simp [S,hncz,nonreal_ne_real z hi u,nonreal_ne_real cz hci u,hz2,hz3,hc2,hc3,hu2',hu3']
  have hle : S≤q.roots := by
    apply (Multiset.le_iff_subset hS).2
    intro v hv
    apply (mem_roots hq0).2
    simp only [S,Multiset.mem_cons,Multiset.mem_singleton] at hv
    rcases hv with h|h|h|h|h <;> subst v <;> assumption
  have hcard : q.roots.card≤S.card := by
    simpa [S] using ((Polynomial.card_roots' q).trans hdeg)
  have hroots : q.roots=S := (Multiset.eq_of_le_of_card_le hle hcard).symm
  refine ⟨z,hi,?_⟩
  change q.roots.filter (fun w=>w.im≠0)=z ::ₘ {cz}
  rw [hroots]
  simp [S,hi,hci,Multiset.filter_singleton]

/-- The smaller witness has exactly one nonreal conjugate pair, each simple. -/
theorem small_exact_nonreal_pair : ∃ z : ℂ, z.im≠0 ∧
    nonrealRootMultiset (coefficient smallInput 9)=z ::ₘ {starRingEnd ℂ z} := by
  classical
  obtain ⟨z,hz,hi⟩ := nonreal_small
  let q : ℂ[X] := (coefficient smallInput 9).map (Int.castRingHom ℂ)
  let c : ℂ[X] := C 17275*X^2+C 44983*X+C 29496
  let cz : ℂ := starRingEnd ℂ z
  have he : q=C 30187080000*(X+C 2)*c := by
    simp [q,c,identity_small,quadratic,Polynomial.C_ofNat]
  have hq0 : q≠0 := by
    intro hh
    have h := congrArg (fun p : ℂ[X]=>p.eval 0) hh
    rw [he] at h
    norm_num [c] at h
  have hz' : q.eval z=0 := by simpa [q,eval_map] using hz
  have hcz : q.eval cz=0 := by
    dsimp [q,cz]
    rw [eval_map,int_polynomial_eval_conjugate,hz,map_zero]
  have hci : cz.im≠0 := by change -z.im≠0; exact neg_ne_zero.mpr hi
  have hncz : z≠cz := nonreal_ne_conjugate z hi
  have hr2 : q.eval (-2)=0 := by rw [he]; norm_num
  have hdeg : q.natDegree≤3 := by
    rw [he]
    have hc : c.natDegree=2 := natDegree_quadratic (by norm_num)
    have h1 : (C (30187080000:ℂ)*(X+C 2)).natDegree≤1 := by
      exact natDegree_mul_le_of_le (by simp : (C (30187080000:ℂ)).natDegree≤0) (show (X+C (2:ℂ)).natDegree≤1 from (natDegree_X_add_C (2:ℂ)).le)
    exact natDegree_mul_le_of_le h1 hc.le
  let S : Multiset ℂ := z ::ₘ cz ::ₘ {-2}
  have hS : S.Nodup := by
    have hz2 : z≠(-2:ℂ) := by simpa using nonreal_ne_real z hi (-2)
    have hc2 : cz≠(-2:ℂ) := by simpa using nonreal_ne_real cz hci (-2)
    simp [S,hncz,hz2,hc2]
  have hle : S≤q.roots := by
    apply (Multiset.le_iff_subset hS).2
    intro v hv
    apply (mem_roots hq0).2
    simp only [S,Multiset.mem_cons,Multiset.mem_singleton] at hv
    rcases hv with h|h|h <;> subst v <;> assumption
  have hcard : q.roots.card≤S.card := by
    simpa [S] using ((Polynomial.card_roots' q).trans hdeg)
  have hroots : q.roots=S := (Multiset.eq_of_le_of_card_le hle hcard).symm
  refine ⟨z,hi,?_⟩
  change q.roots.filter (fun w=>w.im≠0)=z ::ₘ {cz}
  rw [hroots]
  simp [S,hi,hci,Multiset.filter_singleton]


end
end ToeplitzPalomar

namespace ToeplitzReduction
open Polynomial Finset Matrix
noncomputable section

private theorem triple_coeff (A B C : S) (n : ℕ) :
    PowerSeries.coeff n (A*B*C)=∑ a∈range (n+1),∑ b∈range (n-a+1),
      PowerSeries.coeff a A*PowerSeries.coeff b B*PowerSeries.coeff (n-a-b) C := by
  rw [mul_assoc,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum,mul_assoc]

private theorem determinant_coeff (A : Matrix (Fin 3) (Fin 3) S) (n : ℕ) :
    PowerSeries.coeff n A.det =
      ∑ a∈range (n+1),∑ b∈range (n-a+1),
        (!![PowerSeries.coeff a (A 0 0),PowerSeries.coeff a (A 0 1),PowerSeries.coeff a (A 0 2);
          PowerSeries.coeff b (A 1 0),PowerSeries.coeff b (A 1 1),PowerSeries.coeff b (A 1 2);
          PowerSeries.coeff (n-a-b) (A 2 0),PowerSeries.coeff (n-a-b) (A 2 1),
          PowerSeries.coeff (n-a-b) (A 2 2)] : Matrix (Fin 3) (Fin 3) P).det := by
  simp [Matrix.det_fin_three,triple_coeff,Finset.sum_add_distrib,Finset.sum_sub_distrib]

private theorem cast_rising (y : ℤ[X]) (k : ℕ) :
    (ToeplitzPalomar.rising y k).map (Int.castRingHom ℝ)=
      rise (y.map (Int.castRingHom ℝ)) k := by
  induction k with
  | zero => simp [ToeplitzPalomar.rising]
  | succ k ih =>
    simp [ToeplitzPalomar.rising,rise_succ,ih,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C]

private theorem normalized_scalar (f : ℕ→ℤ) {n a b : ℕ} (ha : a≤n) (hb : b≤n-a) :
    (n.factorial:ℝ)*((f a:ℝ)/(a.factorial:ℝ))*((f b:ℝ)/(b.factorial:ℝ))*
          ((f (n-a-b):ℝ)/((n-a-b).factorial:ℝ)) =
      (n.choose a:ℝ)*((n-a).choose b:ℝ)*(f a:ℝ)*(f b:ℝ)*(f (n-a-b):ℝ) := by
  rw [Nat.cast_choose ℝ ha,Nat.cast_choose ℝ hb]
  field_simp [Nat.factorial_ne_zero] <;> ring

/-- Literal equivalence of the determinant coefficient in equation (2) and
the multinomial determinant expansion in equation (3). -/
theorem normalizedCoefficient_eq_integer_expansion (f : ℕ→ℤ) (n : ℕ) :
    normalizedCoefficient (fun k=>(f k:ℝ)) n =
      (ToeplitzPalomar.coefficient f n).map (Int.castRingHom ℝ) := by
  unfold normalizedCoefficient F3
  rw [determinant_coeff]
  simp only [Finset.mul_sum,ToeplitzPalomar.coefficient,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,map_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a≤n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' : b≤n-a := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have hsc := normalized_scalar f ha' hb'
  have hx0 : (X-(2:P))+2=X := by ring
  have hx1 : (X-(2:P))+3=X+1 := by ring
  have hx2 : (X-(2:P))+4=X+2 := by ring
  have hx3 : (X-(2:P))+1=X-1 := by ring
  simp [Matrix.det_fin_three,seriesA,ToeplitzPalomar.matrixRow,cast_rising]
  simp only [Polynomial.C_ofNat,Polynomial.C_1,hx0,hx1,hx2,hx3]
  have he : C (n.factorial:ℝ)*C ((f a:ℝ)/(a.factorial:ℝ))*
      C ((f b:ℝ)/(b.factorial:ℝ))*C ((f (n-a-b):ℝ)/((n-a-b).factorial:ℝ)) =
      C ((n.choose a:ℝ)*((n-a).choose b:ℝ)*(f a:ℝ)*(f b:ℝ)*(f (n-a-b):ℝ)) := by
    simpa [← Polynomial.C_mul] using congrArg Polynomial.C hsc
  simp only [map_natCast,map_intCast,map_mul] at he
  linear_combination (rise X a * rise X b * rise X (n-a-b) -
    rise X a * rise (X+1) b * rise (X-1) (n-a-b) -
    rise (X+1) a * rise (X-1) b * rise X (n-a-b) +
    rise (X+1) a * rise (X+1) b * rise (X-2) (n-a-b) +
    rise (X+2) a * rise (X-1) b * rise (X-1) (n-a-b) -
    rise (X+2) a * rise X b * rise (X-2) (n-a-b)) * he

end
end ToeplitzReduction

