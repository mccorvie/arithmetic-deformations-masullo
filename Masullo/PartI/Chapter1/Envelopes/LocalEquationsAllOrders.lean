module

public import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
public import Masullo.PartI.Chapter1.Envelopes.LocalEquationsExact
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! The all-orders clauses of Complete Proposition I.1.2.4.3, p. 35.
The algebra `B⁺` is the subalgebra of the common cyclotomic localization defined by
`Ambient.allOrders`. The locally regular case uses finite polynomial presentations. -/

public section
noncomputable section

namespace Masullo.ADII

open TauCeti
open scoped TensorProduct nonZeroDivisors
local notation "S" => Polynomial ℤ

universe u v
variable {P : Type u} [CommRing P] [Algebra S P]

section Functoriality

variable {P' : Type u} [CommRing P'] [Algebra S P']
variable {P'' : Type u} [CommRing P''] [Algebra S P'']
variable {L : Ambient P} {J : Ideal P} {L' : Ambient P'} {J' : Ideal P'}
variable {L'' : Ambient P''} {J'' : Ideal P''}

private theorem leao334_fraction_mem (L : Ambient P) {J : Ideal P} {x : P}
    (hx : x ∈ J ⊔ Ideal.span {algebraMap S P h}) {m : ℕ} (hm : 1 < m)
    (hmixed : 2 ≤ m.primeFactors.card) : L.adamsFraction x hm ∈ L.allOrders J := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨s, hs⟩ := Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl m) hm.ne'
  have hs' : (Polynomial.X : S) ^ m - 1 = Polynomial.cyclotomic m ℤ * (s * h) := by
    rw [← mul_assoc, ← hs, h, geom_sum_mul]
  let ψ := L.special.adamsRingHom hm.ne_bot
  have hq : ψ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ m :=
    (congrFun (L.special.coe_adamsRingHom hm.ne_bot) _).trans (L.adams_q m hm.ne_bot)
  have hh : ψ (algebraMap S P h) =
      algebraMap S P (Polynomial.cyclotomic m ℤ) * algebraMap S P (s * h) := by
    calc
      _ = algebraMap S P ((Polynomial.X : S) ^ m - 1) := by
        rw [h, map_sub, map_one, map_sub ψ, map_one ψ, hq, map_sub, map_pow, map_one]
      _ = _ := by rw [hs', map_mul]
  let i := algebraMap P (Localization (adamsDenoms P))
  let d := algebraMap S P (Polynomial.cyclotomic m ℤ)
  have hu : IsUnit (i d) := IsLocalization.map_units _ (⟨d, cyclotomic_mem_adamsDenoms P hm⟩ :
    adamsDenoms P)
  have he : L.adamsFraction (y + algebraMap S P h * b) hm =
      L.adamsFraction y hm + i (algebraMap S P (s * h) * ψ b) := by
    apply hu.mul_left_cancel
    rw [mul_add, L.cyclotomic_mul_adamsFraction, ← map_mul, ← mul_assoc, ← hh, ← map_mul,
      L.cyclotomic_mul_adamsFraction]
    simp only [← L.special.coe_adamsRingHom hm.ne_bot, map_add, map_mul, i, ψ]
  rw [he]
  exact add_mem (L.adamsFraction_mem_allOrders hy hm hmixed) (Subalgebra.algebraMap_mem _ _)

private theorem leao334_map_fraction (f : PresentationMap L J L' J') (x : P)
    {m : ℕ} (hm : 1 < m) :
    f.adamsMap (L.adamsFraction x hm) = L'.adamsFraction (f.toRingHom x) hm := by
  let d := algebraMap S P' (Polynomial.cyclotomic m ℤ)
  have hu : IsUnit (algebraMap P' (Localization (adamsDenoms P')) d) :=
    IsLocalization.map_units _ (⟨d, cyclotomic_mem_adamsDenoms P' hm⟩ : adamsDenoms P')
  apply hu.mul_left_cancel
  change algebraMap P' (Localization (adamsDenoms P'))
    (algebraMap S P' (Polynomial.cyclotomic m ℤ)) * _ = _
  rw [L'.cyclotomic_mul_adamsFraction, ← f.over, ← f.adamsMap_algebraMap, ← map_mul,
    L.cyclotomic_mul_adamsFraction, f.adamsMap_algebraMap]
  exact congrArg (algebraMap P' (Localization (adamsDenoms P')))
    (f.toPreLambdaHom.map_adams m x)

private theorem leao334_map_mem (f : PresentationMap L J L' J')
    {x : Localization (adamsDenoms P)} (hx : x ∈ L.allOrders J) :
    f.adamsMap x ∈ L'.allOrders J' := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, rfl⟩ | ⟨a, ha, m, hm, hmix, rfl⟩
    · rw [← f.multiplication_natural]
      exact (L'.toAllOrders J' (f.tensorMap b)).property
    · rw [leao334_map_fraction]
      exact leao334_fraction_mem L' (f.carries (Ideal.mem_sup_left ha)) hm hmix
  | algebraMap a =>
    rw [f.adamsMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private theorem leao334_adamsMap_eq_id {K : Ideal P} (f : PresentationMap L J L K)
    (hf : f.toRingHom = RingHom.id P) : f.adamsMap = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (adamsDenoms P)
  exact RingHom.ext fun x => by
    change f.adamsMap (algebraMap P (Localization (adamsDenoms P)) x) = _
    rw [f.adamsMap_algebraMap, hf, RingHom.id_apply, RingHom.comp_apply, RingHom.id_apply]

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Adjoining `h` to the presenting ideal
leaves the all-orders subalgebra of the cyclotomic localization unchanged. -/
theorem Ambient.allOrders_sup_h (L : Ambient P) (J : Ideal P) :
    L.allOrders (J ⊔ Ideal.span {algebraMap S P h}) = L.allOrders J := by
  let K := J ⊔ Ideal.span {algebraMap S P h}
  have hK : K ⊔ Ideal.span {algebraMap S P h} = K := sup_eq_left.mpr le_sup_right
  have key (I I' : Ideal P)
      (hi : I ⊔ Ideal.span {algebraMap S P h} ≤ I' ⊔ Ideal.span {algebraMap S P h}) :
      L.allOrders I ≤ L.allOrders I' := by
    let f : PresentationMap L I L I' :=
      { toPreLambdaHom := PreLambdaHom.id _
        over := fun _ => by simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]
        carries := fun x hx => by
          change (PreLambdaHom.id L.lambda).toRingHom x ∈ (I' ⊔ Ideal.span {algebraMap S P h} : Ideal P)
          simpa only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq] using hi hx }
    intro x hx
    have hm := leao334_map_mem f hx
    have hf : f.toRingHom = RingHom.id P := RingHom.ext fun _ => by
      simp only [f, PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, RingHom.id_apply, id_eq]
    rw [leao334_adamsMap_eq_id f hf, RingHom.id_apply] at hm
    exact hm
  exact le_antisymm (key K J hK.le) (key J K le_sup_left)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. A map of presentations induces a ring
homomorphism on the all-orders algebras by restriction of its map on cyclotomic localizations. -/
def PresentationMap.allOrdersMap (f : PresentationMap L J L' J') :
    L.allOrders J →+* L'.allOrders J' :=
  (f.adamsMap.comp (L.allOrders J).val.toRingHom).codRestrict _
    (fun z => leao334_map_mem f z.property)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The induced homomorphism applies the map of
cyclotomic localizations to the underlying fraction. -/
theorem PresentationMap.allOrdersMap_val (f : PresentationMap L J L' J') (z : L.allOrders J) :
    (f.allOrdersMap z : Localization (adamsDenoms P')) = f.adamsMap z := by
  rfl

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The induced map on coefficients is the
given map of ambient algebras. -/
theorem PresentationMap.allOrdersMap_algebraMap (f : PresentationMap L J L' J') (x : P) :
    f.allOrdersMap (algebraMap P (L.allOrders J) x) =
      algebraMap P' (L'.allOrders J') (f.toRingHom x) :=
  Subtype.ext (f.adamsMap_algebraMap x)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The induced map on `B⁺` restricts to
the induced map on `B`. -/
theorem PresentationMap.allOrdersMap_toAllOrders (f : PresentationMap L J L' J') (b : L.Bf J) :
    f.allOrdersMap (L.toAllOrders J b) = L'.toAllOrders J' (f.tensorMap b) :=
  Subtype.ext ((f.multiplication_natural b).symm)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The identity of a presentation induces the
identity of `B⁺`. -/
theorem PresentationMap.allOrdersMap_id (L : Ambient P) (J : Ideal P) :
    (PresentationMap.id L J).allOrdersMap = RingHom.id (L.allOrders J) := by
  refine RingHom.ext fun z => Subtype.ext ?_
  have hf : (PresentationMap.id L J).toRingHom = RingHom.id P := RingHom.ext fun _ => by
    simp only [PresentationMap.id, PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id,
      RingHom.id_apply, id_eq]
  rw [PresentationMap.allOrdersMap_val, leao334_adamsMap_eq_id _ hf]
  rfl

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Induced maps on the all-orders algebras
respect composition of maps of presentations. -/
theorem PresentationMap.allOrdersMap_comp (g : PresentationMap L' J' L'' J'')
    (f : PresentationMap L J L' J') :
    (g.comp f).allOrdersMap = g.allOrdersMap.comp f.allOrdersMap := by
  have he : (g.comp f).adamsMap = g.adamsMap.comp f.adamsMap := by
    apply IsLocalization.ringHom_ext (adamsDenoms P)
    refine RingHom.ext fun x => ?_
    change (g.comp f).adamsMap (algebraMap P (Localization (adamsDenoms P)) x) =
      g.adamsMap (f.adamsMap (algebraMap P (Localization (adamsDenoms P)) x))
    rw [PresentationMap.adamsMap_algebraMap, f.adamsMap_algebraMap, g.adamsMap_algebraMap]
    simp only [PresentationMap.comp, PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_comp,
      Function.comp_apply]
  refine RingHom.ext fun z => Subtype.ext ?_
  rw [RingHom.comp_apply, PresentationMap.allOrdersMap_val, g.allOrdersMap_val,
    f.allOrdersMap_val, he, RingHom.comp_apply]

end Functoriality

section Truncation

-- The denominator and Bézout argument from IntegralSpecialFibre works without Setup.
private theorem leao334_h_dvd {s : S} : h ∣ s ↔ s.eval 1 = 0 := by
  have := Polynomial.dvd_iff_isRoot (p := s) (a := (1 : ℤ))
  rwa [map_one] at this

private theorem leao334_mem_level {A : Type*} [CommRing A] {t z : A} {a : ℕ} :
    z ∈ level t a ↔ t ^ a ∣ z := by
  rw [level, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- For `m` with two distinct prime divisors `t_m(1) = 1`, so `t_m` is `1` modulo `h`. -/
private theorem leao334_cyclotomic_one_mod {m : ℕ} (h2 : 2 ≤ m.primeFactors.card) :
    ∃ r : S, Polynomial.cyclotomic m ℤ = 1 + h * r := by
  have hne : m ≠ 1 := by
    rintro rfl
    simp at h2
  have hpp : ¬ IsPrimePow m := by
    intro hp
    obtain ⟨p, k, hp, hk, rfl⟩ := hp
    rw [Nat.primeFactors_prime_pow hk.ne' hp.nat_prime, Finset.card_singleton] at h2
    omega
  have he : (Polynomial.cyclotomic m ℤ - 1).eval 1 = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_one_cyclotomic_of_not_isPrimePow hne hpp,
      Polynomial.eval_one, sub_self]
  obtain ⟨r, hr⟩ := leao334_h_dvd.mpr he
  exact ⟨r, by rw [← hr]; ring⟩

/-- Every element of `B⁺` is carried into `B` by a scalar congruent to `1` modulo `h`. -/
private theorem leao334_allOrders_denom (L : Ambient P) (J : Ideal P) (z : L.allOrders J) :
    ∃ (r : P) (b : L.Bf J),
      algebraMap P (L.allOrders J) (1 + algebraMap S P h * r) * z = L.toAllOrders J b := by
  obtain ⟨z, hz⟩ := z
  have key : ∃ (r : P) (b : L.Bf J),
      algebraMap P (Localization (adamsDenoms P)) (1 + algebraMap S P h * r) * z =
        L.multiplication J b := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨b, rfl⟩ | ⟨x, -, m, hm, h2, rfl⟩
      · exact ⟨0, b, by rw [mul_zero, add_zero, map_one, one_mul]⟩
      · obtain ⟨r, hr⟩ := leao334_cyclotomic_one_mod h2
        refine ⟨algebraMap S P r, algebraMap P _ (L.lambda.adams m x), ?_⟩
        rw [AlgHom.commutes, ← L.cyclotomic_mul_adamsFraction x hm, hr, map_add, map_one, map_mul,
          map_add (algebraMap S P), map_one (algebraMap S P), map_mul (algebraMap S P), map_add,
          map_one, map_mul]
    | algebraMap a =>
      exact ⟨0, algebraMap P _ a, by rw [mul_zero, add_zero, map_one, one_mul, AlgHom.commutes]⟩
    | add z w _ _ hz hw =>
      obtain ⟨r, b, hb⟩ := hz
      obtain ⟨r', b', hb'⟩ := hw
      refine ⟨r + r' + algebraMap S P h * r * r',
        algebraMap P _ (1 + algebraMap S P h * r') * b +
          algebraMap P _ (1 + algebraMap S P h * r) * b', ?_⟩
      rw [map_add (L.multiplication J), map_mul (L.multiplication J), map_mul (L.multiplication J),
        AlgHom.commutes, AlgHom.commutes, ← hb, ← hb',
        show 1 + algebraMap S P h * (r + r' + algebraMap S P h * r * r') =
          (1 + algebraMap S P h * r) * (1 + algebraMap S P h * r') by ring, map_mul]
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨r, b, hb⟩ := hz
      obtain ⟨r', b', hb'⟩ := hw
      refine ⟨r + r' + algebraMap S P h * r * r', b * b', ?_⟩
      rw [map_mul (L.multiplication J), ← hb, ← hb',
        show 1 + algebraMap S P h * (r + r' + algebraMap S P h * r * r') =
          (1 + algebraMap S P h * r) * (1 + algebraMap S P h * r') by ring, map_mul]
      ring
  obtain ⟨r, b, hb⟩ := key
  exact ⟨r, b, Subtype.ext hb⟩

private theorem leao334_coprime {A : Type*} [CommRing A] (t r : A) (a : ℕ) :
    IsCoprime (t ^ a) (1 + t * r) :=
  IsCoprime.pow_left ⟨-r, 1, by ring⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The inclusion `B ⊂ B⁺` is an isomorphism
modulo every power of `h`. The denominator calculation applies to any ambient algebra and ideal. -/
theorem Ambient.toAllOrders_trunc_bijective (L : Ambient P) (J : Ideal P) (a : ℕ) :
    Function.Bijective (truncMap (T := L.Bf J) (T' := CommAlgCat.of P (L.allOrders J))
      (L.toAllOrders J) a) := by
  let t := algebraMap P (L.Bf J) (algebraMap S P h)
  let t' := algebraMap P (L.allOrders J) (algebraMap S P h)
  have ht : L.toAllOrders J t = t' := (L.toAllOrders J).commutes _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hb : L.toAllOrders J b ∈ level t' a := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨z, hz⟩ := leao334_mem_level.mp hb
    obtain ⟨r, c, hc⟩ := leao334_allOrders_denom L J z
    have hbc : (1 + t * algebraMap P (L.Bf J) r) * b = t ^ a * c := by
      apply L.toAllOrders_injective J
      have h1 : L.toAllOrders J (1 + t * algebraMap P (L.Bf J) r) =
          algebraMap P (L.allOrders J) (1 + algebraMap S P h * r) := by
        rw [map_add, map_one, map_mul, ht, AlgHom.commutes, map_add, map_one, map_mul]
      rw [map_mul, h1, hz, map_mul, map_pow, ht, ← hc]
      ring
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (leao334_mem_level.mpr
      ((leao334_coprime t _ a).dvd_of_dvd_mul_left ⟨c, hbc⟩))
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, b, hb⟩ := leao334_allOrders_denom L J z
    obtain ⟨v, u, huv⟩ := leao334_coprime (algebraMap S P h) r a
    refine ⟨Ideal.Quotient.mk _ (algebraMap P _ u * b), ?_⟩
    change Ideal.Quotient.mk (level t' a) (L.toAllOrders J (algebraMap P _ u * b)) =
      Ideal.Quotient.mk (level t' a) z
    rw [Ideal.Quotient.eq, leao334_mem_level]
    refine ⟨-(algebraMap P (L.allOrders J) v * z), ?_⟩
    have h1 : algebraMap P (L.allOrders J) v * t' ^ a +
        algebraMap P (L.allOrders J) u *
          algebraMap P (L.allOrders J) (1 + algebraMap S P h * r) = 1 := by
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add, huv, map_one]
    rw [map_mul, AlgHom.commutes, ← hb]
    linear_combination z * h1

end Truncation

section LocallyRegular

variable {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. For a finite polynomial presentation
of a smooth `S`-algebra, the ordinary divided power envelope `C` is the special fibre
of `B⁺`. The isomorphism extends the special-fibre comparison on `B`. -/
theorem Presentation.local_allOrders_fibre (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    ∃ e : trunc (CommAlgCat.of P (U.toAmbient.allOrders U.J)) 1 ≃ₐ[P] U.C,
      e.toRingHom.comp ((reduction (CommAlgCat.of P (U.toAmbient.allOrders U.J)) 1).comp
        (U.toAmbient.toAllOrders U.J).toRingHom) =
          U.localRhoB poly := by
  obtain ⟨e⟩ := local_integral_fiber U poly
  let i := truncMap (T := U.toAmbient.Bf U.J)
    (T' := CommAlgCat.of P (U.toAmbient.allOrders U.J)) (U.toAmbient.toAllOrders U.J) 1
  let E := AlgEquiv.ofBijective i (U.toAmbient.toAllOrders_trunc_bijective U.J 1)
  refine ⟨E.symm.trans e, RingHom.ext fun x => ?_⟩
  rw [U.localRhoB_eq poly e]
  exact congrArg e (E.symm_apply_apply (reduction (U.toAmbient.Bf U.J) 1 x))

private theorem leao334_rationalMap_comp {A B D : Type*}
    [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    rationalMap (g.comp f) = (rationalMap g).comp (rationalMap f) := by
  apply Algebra.TensorProduct.ext'
  intro r x
  simp only [rationalMap, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
    RingHom.toIntAlgHom_apply, RingHom.comp_apply]

private theorem leao334_rationalMap_bijective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Bijective f) : Function.Bijective (rationalMap f) := by
  let e := RingEquiv.ofBijective f hf
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ) e.toIntAlgEquiv).bijective

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. In the locally regular polynomial case
the map from `P/h^a P` to `B⁺/h^a B⁺` is an isomorphism after rationalization. -/
theorem Presentation.local_allOrders_rational_trunc (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (a : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := CommAlgCat.of P (U.toAmbient.allOrders U.J)) (Algebra.ofId _ _) (a + 1)).toRingHom) := by
  let B := U.toAmbient.Bf U.J
  let D := CommAlgCat.of P (U.toAmbient.allOrders U.J)
  let i := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) (a + 1)
  let j := truncMap (toCompletion B) (a + 1)
  let k := truncMap (T := B) (T' := D) (U.toAmbient.toAllOrders U.J) (a + 1)
  let f := truncMap (T := CommAlgCat.of P P) (T' := completed B) (Algebra.ofId _ _) (a + 1)
  let g := truncMap (T := CommAlgCat.of P P) (T' := D) (Algebra.ofId _ _) (a + 1)
  have hf : j.toRingHom.comp i.toRingHom = f.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction (completed B) _) ((toCompletion B).commutes b)
  have hg : k.toRingHom.comp i.toRingHom = g.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction D _) ((U.toAmbient.toAllOrders U.J).commutes b)
  have hj := leao334_rationalMap_bijective j.toRingHom (local_completion_trunc U poly a)
  have hk := leao334_rationalMap_bijective k.toRingHom
    (U.toAmbient.toAllOrders_trunc_bijective U.J (a + 1))
  have hfi : Function.Bijective (rationalMap (j.toRingHom.comp i.toRingHom)) :=
    hf.symm ▸ local_rational_trunc U poly a
  rw [leao334_rationalMap_comp] at hfi
  change Function.Bijective (rationalMap g.toRingHom)
  rw [← hg, leao334_rationalMap_comp]
  exact hk.comp ((hj.of_comp_iff' _).mp hfi)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Multiplication by `h` is injective on
`B⁺`. This uses flatness of the ambient algebra over `S`. -/
theorem Ambient.allOrders_h_regular (L : Ambient P) (J : Ideal P) :
    Function.Injective (algebraMap P (L.allOrders J) (algebraMap S P h) * ·) := by
  have hh : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  let : Module.Flat S P := L.flat
  have hP : IsLeftRegular (algebraMap S P h) := fun x y he =>
    Module.Flat.isSMulRegular_of_isRegular (M := P) hh (by
      simpa only [Algebra.smul_def] using he)
  have hloc := IsLocalization.map_nonZeroDivisors_le (adamsDenoms P)
    (Localization (adamsDenoms P))
    ⟨_, (isLeftRegular_iff_isRegular.mp hP).mem_nonZeroDivisors, rfl⟩
  intro x y hxy
  apply Subtype.ext
  exact (isRegular_iff_mem_nonZeroDivisors.mpr hloc).left (congrArg Subtype.val hxy)

/-- Torsion-freeness of `A/t` passes to every `A/t^a` when `t` is regular. -/
private theorem leao334_torsionFree_pow {A : Type*} [CommRing A] {t : A}
    (ht : ∀ z, t * z = 0 → z = 0) (h1 : ∀ (n : ℕ) (z : A), n ≠ 0 → t ∣ n * z → t ∣ z)
    {a : ℕ} (ha : 1 ≤ a) : ∀ (n : ℕ) (z : A), n ≠ 0 → t ^ a ∣ n * z → t ^ a ∣ z := by
  induction a, ha using Nat.le_induction with
  | base => simpa only [pow_one] using h1
  | succ a _ ih =>
    intro n z hn hz
    obtain ⟨w, rfl⟩ := h1 n z hn ((dvd_pow_self t a.succ_ne_zero).trans hz)
    obtain ⟨v, hv⟩ := hz
    have hw : (n : A) * w = t ^ a * v := by
      rw [← sub_eq_zero]
      apply ht
      rw [mul_sub, sub_eq_zero]
      linear_combination hv
    rw [pow_succ']
    exact mul_dvd_mul_left t (ih n w hn ⟨v, hw⟩)

private theorem leao334_quotient_torsionFree_iff {A : Type*} [CommRing A] (t : A) (a : ℕ) :
    IsAddTorsionFree (A ⧸ level t a) ↔
      ∀ (n : ℕ) (z : A), n ≠ 0 → t ^ a ∣ n * z → t ^ a ∣ z := by
  constructor
  · intro H n z hn hz
    rw [← leao334_mem_level, ← Ideal.Quotient.eq_zero_iff_mem] at hz ⊢
    let := H
    refine eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) ?_
    rw [smul_zero, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul]
    exact hz
  · intro H
    refine ⟨fun n hn x y _ hxy => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.mpr (leao334_mem_level.mpr (H n _ hn (leao334_mem_level.mp ?_)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, map_sub, ← nsmul_eq_mul, smul_sub,
      sub_eq_zero]
    exact hxy

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. For a finite polynomial presentation of a
smooth `S`-algebra, the quotients of `B⁺` by positive powers of `h` have no integer torsion. -/
theorem Presentation.local_allOrders_trunc_isAddTorsionFree (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (a : ℕ) :
    IsAddTorsionFree (trunc (CommAlgCat.of P (U.toAmbient.allOrders U.J)) (a + 1)) := by
  obtain ⟨e, -⟩ := U.local_allOrders_fibre poly
  obtain ⟨f, hf, -⟩ := local_integral_fiber_embedding U poly
  let T := CommAlgCat.of P (U.toAmbient.allOrders U.J)
  let t := algebraMap P T (algebraMap S P h)
  have hreg (z : T) (hz : t * z = 0) : z = 0 :=
    U.toAmbient.allOrders_h_regular U.J (hz.trans (mul_zero t).symm)
  have ht : IsAddTorsionFree (trunc T 1) := by
    let g := f.comp e.toRingHom
    refine ⟨fun n hn x y _ hxy => (hf.comp e.injective) ?_⟩
    have hq : (n : ℚ) • g x = (n : ℚ) • g y := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, hxy]
    exact (smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)) hq
  have h1 := (leao334_quotient_torsionFree_iff t 1).mp ht
  simp only [pow_one] at h1
  exact (leao334_quotient_torsionFree_iff t (a + 1)).mpr
    (leao334_torsionFree_pow hreg h1 (Nat.le_add_left 1 a))

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The augmentation of the locally regular
all-orders algebra is reduction modulo `h` followed by the augmentation of the ordinary
divided power envelope. It extends the augmentation on `B`. -/
theorem Presentation.local_allOrders_augmentation (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    ∃ e : trunc (CommAlgCat.of P (U.toAmbient.allOrders U.J)) 1 ≃ₐ[P] U.C,
      (U.specialAug.comp
        (e.toRingHom.comp (reduction (CommAlgCat.of P (U.toAmbient.allOrders U.J)) 1))).comp
          (U.toAmbient.toAllOrders U.J).toRingHom = U.localAugmentationB poly := by
  obtain ⟨e, he⟩ := U.local_allOrders_fibre poly
  refine ⟨e, ?_⟩
  rw [RingHom.comp_assoc, RingHom.comp_assoc, he,
    U.localAugmentationB_eq poly]

end LocallyRegular

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. In the toric presentation `T ↦ -1` of
`S` over `S[T]`, the enlargement of the ideal by `h` is strict and leaves `B⁺` unchanged.
The order-six fraction witnesses that `B ⊂ B⁺` is strict, and every positive truncation
in the comparison is nontrivial. -/
theorem localAllOrders_witness :
    ∃ U : Presentation (Polynomial S) S,
      (∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S)) ∧
      U.ε Polynomial.X = -1 ∧ algebraMap S (Polynomial S) h ∉ U.J ∧
      U.toAmbient.allOrders (U.J ⊔ Ideal.span {algebraMap S (Polynomial S) h}) =
        U.toAmbient.allOrders U.J ∧
      (∃ z : U.toAmbient.allOrders U.J,
        (z : Localization (adamsDenoms (Polynomial S))) =
          U.toAmbient.adamsFraction (Polynomial.X + 1) (m := 6) (by norm_num) ∧
        z ∉ Set.range (U.toAmbient.toAllOrders U.J)) ∧
      ∀ a : ℕ,
        Nontrivial (trunc (U.toAmbient.Bf U.J) (a + 1)) ∧
        Nontrivial (trunc (CommAlgCat.of (Polynomial S) (U.toAmbient.allOrders U.J)) (a + 1)) ∧
        Function.Bijective (truncMap (T := U.toAmbient.Bf U.J)
          (T' := CommAlgCat.of (Polynomial S) (U.toAmbient.allOrders U.J))
          (U.toAmbient.toAllOrders U.J) (a + 1)) := by
  obtain ⟨U, -, hε, -, -, z, hz, hnot, -, -, -, -, ha⟩ := integralSpecialFibre_witness
  refine ⟨U.toPresentation, ⟨1, ⟨MvPolynomial.uniqueAlgEquiv S (Fin 1)⟩⟩, hε, ?_,
    U.toAmbient.allOrders_sup_h _, ⟨z, hz, hnot⟩, fun a => ?_⟩
  · intro hm
    have he : U.ε (algebraMap S (Polynomial S) h) = 0 := RingHom.mem_ker.mp hm
    rw [U.ε.commutes, Algebra.algebraMap_self_apply, h] at he
    exact (Polynomial.X_sub_C_ne_zero (1 : ℤ)) (by simpa only [map_one] using he)
  · obtain ⟨hB, hD⟩ := ha (a + 1) (Nat.le_add_left 1 a)
    exact ⟨hB, hD, U.toAmbient.toAllOrders_trunc_bijective _ _⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. For the toric map `T ↦ T³` in each
direction between the ideals `(T + 1)` and `(T + q)` enlarged by `h`, the composite
acts on coefficients by `T ↦ T⁹` and gives a nonidentity endomorphism of `B⁺`. -/
theorem allOrdersMap_comp_witness :
    ∃ (L : Ambient (Polynomial S)) (J J' : Ideal (Polynomial S))
      (f : PresentationMap L J L J') (g : PresentationMap L J' L J),
      J = Ideal.span {Polynomial.X + 1} ∧ J' = Ideal.span {Polynomial.X + Polynomial.C Polynomial.X} ∧
      ¬ J ≤ J' ∧ f.toRingHom Polynomial.X = Polynomial.X ^ 3 ∧
      g.toRingHom Polynomial.X = Polynomial.X ^ 3 ∧
      (g.allOrdersMap.comp f.allOrdersMap) (algebraMap (Polynomial S) (L.allOrders J) Polynomial.X) =
        algebraMap (Polynomial S) (L.allOrders J) (Polynomial.X ^ 9) ∧
      (g.comp f).allOrdersMap = g.allOrdersMap.comp f.allOrdersMap ∧
      (g.comp f).allOrdersMap ≠ RingHom.id (L.allOrders J) := by
  obtain ⟨L, J, J', f, g, hJ, hJ', hle, hf, hg, -, -, hne⟩ := tensorMap_comp_witness
  refine ⟨L, J, J', f, g, hJ, hJ', hle, hf, hg, ?_, g.allOrdersMap_comp f, fun he => hne ?_⟩
  · rw [RingHom.comp_apply, f.allOrdersMap_algebraMap, g.allOrdersMap_algebraMap, hf, map_pow, hg,
      ← pow_mul]
  · refine RingHom.ext fun b => L.toAllOrders_injective J ?_
    rw [← (g.comp f).allOrdersMap_toAllOrders b, he, RingHom.id_apply, RingHom.id_apply]

end Masullo.ADII
