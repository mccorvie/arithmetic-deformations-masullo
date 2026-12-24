module

public import Masullo.AppendixB.CohomologyCMExample
public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import Masullo.AppendixB.CohomologyDetection_Imports

/-! Complete (2026-12-13), Appendix B, §B.4, pp. 610–612 (TeX lines 52616–52830).
Proposition B.4.1.1, Theorem B.4.2.1 and Examples B.4.2.2–3. The geometric conclusions
are conditional on the comparisons packaged in `RealizesB4`. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII Opposite
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Arithmetic deductions used in §B.4 -/

section ArithmeticInputs

open scoped Pointwise in
private theorem geomFrobAt_of_arithFrobeniusAbove
    {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {v : HeightOneSpectrum (𝓞 F)} {τ : Gal(Ω/F)} (hτ : IsFrobeniusAbove τ v) :
    ∃ Q, IsGeomFrobAt F Ω v Q τ⁻¹ := by
  obtain ⟨P, hP, hPv, hτP⟩ := hτ
  let j : 𝓞 Ω →+* integralClosure (𝓞 F) Ω :=
    (algebraMap (𝓞 Ω) Ω).codRestrict (integralClosure (𝓞 F) Ω) fun x ↦
      x.isIntegral_coe.tower_top
  have hunder : (P.comap j).under (𝓞 F) = P.under (𝓞 F) := by
    ext a
    exact Iff.rfl
  refine ⟨P.comap j, hP.comap j, ⟨hPv.over.trans hunder.symm⟩, ?_⟩
  rw [inv_inv]
  intro x
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  exact hτP (j x)

private theorem exists_geomFrobAt
    {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (v : HeightOneSpectrum (𝓞 F)) : ∃ (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)),
      IsGeomFrobAt F Ω v Q σ := by
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAbove (Ω := Ω) v
  obtain ⟨Q, hQ⟩ := geomFrobAt_of_arithFrobeniusAbove hτ
  exact ⟨Q, τ⁻¹, hQ⟩

open scoped Pointwise in
/-- Paper: Complete Proposition B.4.1.1, proof, p. 610.
Using Chebotarev on finite Galois quotients (cited as [Mil, Ch. V, Theorem 3.23]), the geometric Frobenius elements at primes `v ∤ ℓ` form a dense subset of `Gal(Ω/F)`
in the Krull topology. -/
theorem chebotarev_geomFrob_dense (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime] :
    Dense { σ : Gal(Ω/F) |
      ∃ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 Ω)),
        ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) ∧ IsGeomFrobAt F Ω v Q σ } := by
  classical
  let T := {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})}
  have hℓ : (ℓ : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hT : T.Finite := (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hℓ)).subset
    fun v hv ↦ Ideal.dvd_span_singleton.mpr (by
      simpa only [eq_intCast, Int.cast_natCast] using
        (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp Fact.out)).mp hv)
  refine dense_iff_inter_open.mpr fun W hW ⟨g, hg⟩ ↦ ?_
  have hW' : IsOpen ((fun τ : Gal(Ω/F) ↦ (g⁻¹ * τ)⁻¹) ⁻¹' W) :=
    hW.preimage (continuous_const_mul g⁻¹).inv
  have h1 : (1 : Gal(Ω/F)) ∈ (fun τ : Gal(Ω/F) ↦ (g⁻¹ * τ)⁻¹) ⁻¹' W := by
    simpa only [Set.mem_preimage, mul_one, inv_inv] using hg
  obtain ⟨E, hE, hnormal, hEW⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω _).mp
    (hW'.mem_nhds h1)
  have : NumberField E := NumberField.of_module_finite F E
  have : IsGalois F E := {}
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet F E
    (ConjClasses.mk (AlgEquiv.restrictNormalHom E g⁻¹))).sdiff hT).nonempty
  obtain ⟨Q, τ, hQ, hQv, hτ⟩ := exists_geomFrobAt (Ω := Ω) v
  have : (Q.under (𝓞 E)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 F) (B := 𝓞 E) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτE := IsArithFrobAt.restrictNormal (M := E) hτ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτE
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom E τ⁻¹) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom E g⁻¹) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω c
  have hrestrict : AlgEquiv.restrictNormalHom E (γ * τ⁻¹ * γ⁻¹) =
      AlgEquiv.restrictNormalHom E g⁻¹ := by
    rw [map_mul, map_mul, map_inv (AlgEquiv.restrictNormalHom E) γ, hc]
  have hker : (g⁻¹)⁻¹ * (γ * τ⁻¹ * γ⁻¹) ∈ E.fixingSubgroup :=
    E.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp hrestrict
  have hWmem := hEW hker
  have hfrob : IsArithFrobAt (𝓞 F) τ⁻¹ Q := hτ
  have hconj := hfrob.conj γ
  have hprime : (γ • Q : Ideal (𝓞 Ω)).IsPrime := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact hQ.comap _
  have hover : (γ • Q : Ideal (𝓞 Ω)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_smul (𝓞 F) (g := γ) (P := Q)).symm⟩
  refine ⟨(γ * τ⁻¹ * γ⁻¹)⁻¹, ?_, v, γ • Q, hvT, hprime, hover, ?_⟩
  · simpa only [Set.mem_preimage, inv_inv, inv_mul_cancel_left] using hWmem
  · rw [inv_inv]
    exact hconj

-- Tau Ceti works with number fields in Type 0. Shrink the base and the finite extension
-- together, then identify the resulting class field by its completely split primes.
section FiniteClassFields

section Transport

variable {K L F E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra K L] [Algebra F E]

private theorem narrow_comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) :
    (Q.comap (RingOfIntegers.mapRingEquiv g)).LiesOver (p.comap (RingOfIntegers.mapRingEquiv f)) ↔
      Q.LiesOver p := by
  have hu : (Q.comap (RingOfIntegers.mapRingEquiv g)).under (𝓞 K) =
      (Q.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv f) := by
    ext a
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q)
      (RingHom.congr_fun (RingEquiv.algebraMap_comp_mapRingEquiv f g he) a).symm)
  exact ⟨fun h ↦ ⟨Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective
    (h.over.trans hu)⟩, fun h ↦ ⟨(congrArg _ h.over).trans hu.symm⟩⟩

private theorem narrow_primesOver (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) :
    (p.primesOver (𝓞 E)).ncard =
      ((p.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard := by
  let e := RingOfIntegers.mapRingEquiv g
  refine Set.ncard_congr (fun Q _ ↦ Q.comap e)
    (fun Q hQ ↦ ⟨hQ.1.comap e, (narrow_comap_over_iff f g he p Q).mpr hQ.2⟩)
    (fun _ _ _ _ h ↦ Ideal.comap_injective_of_surjective e e.surjective h) ?_
  rintro q ⟨hq, hover⟩
  have h := Ideal.comap_map_of_bijective e e.bijective (I := q)
  exact ⟨q.map e, ⟨Ideal.map_isPrime_of_equiv e, (narrow_comap_over_iff f g he p _).mp
    (h.symm ▸ hover)⟩, h⟩

end Transport

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

-- Compare the splitting test with the small narrow Hilbert class field.
private theorem narrow_split_transport {k : Type} [Field k] [NumberField k]
    (f : k ≃+* F) (H : IntermediateField F Ω) [NumberField H] [IsAbelianGalois F H]
    (g : TauCeti.ClassFieldTheory.narrowHilbertClassField k ≃+* H)
    (he : ∀ c, g (algebraMap k _ c) = algebraMap F H (f c)) :
    IsSignedRayField 1 Set.univ H := by
  let L := TauCeti.ClassFieldTheory.narrowHilbertClassField k
  refine ⟨Module.Finite.of_restrictScalars_finite ℚ F H, inferInstance, fun v _ ↦ ?_⟩
  let e := RingOfIntegers.mapRingEquiv f
  let p := v.asIdeal.comap e
  have hp : p.IsPrime := v.isPrime.comap e
  have hp0 : p ≠ ⊥ := by
    intro h
    apply v.ne_bot
    exact (Ideal.map_comap_of_surjective e e.surjective v.asIdeal).symm.trans
      ((congrArg (Ideal.map e) h).trans Ideal.map_bot)
  have hd : Module.finrank F H = Module.finrank k L := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (RingEquiv.algAutCongr f g he).toEquiv.symm
  rw [narrow_primesOver f g he, hd,
    TauCeti.ClassFieldTheory.ncard_primesOver_narrowHilbertClassField_eq_finrank_iff k p hp0]
  have span (a : 𝓞 k) : p = Ideal.span {a} ↔ Ideal.span {e a} = v.asIdeal := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun ha ↦ (congrArg (Ideal.map e) ha.symm).trans
      (Ideal.map_comap_of_surjective e e.surjective v.asIdeal),
      fun ha ↦ (congrArg (Ideal.comap e) ha.symm).trans
        (Ideal.comap_map_of_bijective e e.bijective)⟩
  constructor
  · rintro ⟨a, ha, heq⟩
    have hpos : IsTotallyPositive (a : k) := isTotallyPositive_iff.mpr fun w hw ↦ ha ⟨w, hw⟩
    refine ⟨e a, (span a).mp heq, ?_, fun w _ ↦
      isTotallyPositive_iff.mp (hpos.map f.toRingHom) w.val w.property⟩
    rw [Submonoid.coe_one, Ideal.one_eq_top]
    exact Submodule.mem_top
  · rintro ⟨b, hb, -, hpos⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    have h : IsTotallyPositive (f (a : k)) :=
      isTotallyPositive_iff.mpr fun w hw ↦ hpos ⟨w, hw⟩ trivial
    have h' : IsTotallyPositive (f.symm (f (a : k))) := h.map f.symm.toRingHom
    rw [RingEquiv.symm_apply_apply] at h'
    exact ⟨a, fun w ↦ isTotallyPositive_iff.mp h' w.val w.property, (span a).mpr hb⟩

private theorem exists_overfield_embedding (E : IntermediateField F Ω) [NumberField E]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra E L] [IsScalarTower F E L] :
    ∃ b : L →ₐ[F] Ω, E ≤ b.fieldRange := by
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let i := IsAlgClosed.lift (R := E) (S := L) (M := Ω)
  let b := i.restrictScalars F
  exact ⟨b, fun x hx ↦ ⟨algebraMap E L ⟨x, hx⟩, i.commutes ⟨x, hx⟩⟩⟩

private theorem small_narrow_contains {k : Type} [Field k] [NumberField k] (f : k ≃+* F)
    (E : IntermediateField F Ω) [NumberField E]
    (j : E →+* TauCeti.ClassFieldTheory.narrowHilbertClassField k)
    (hj : ∀ x, j (algebraMap F E x) = algebraMap k _ (f.symm x)) :
    E ≤ narrowHilbertClassField F Ω := by
  let L := TauCeti.ClassFieldTheory.narrowHilbertClassField k
  let : Algebra E L := j.toAlgebra
  let : Algebra F L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x ↦ (hj x).symm
  obtain ⟨b, hb⟩ := exists_overfield_embedding E L
  let t := b.equivFieldRange.toRingEquiv
  have : NumberField b.fieldRange := NumberField.of_ringEquiv L _ t
  have he (c : k) : t (algebraMap k L c) = algebraMap F b.fieldRange (f c) := by
    rw [← b.equivFieldRange.commutes (f c)]
    exact congrArg b.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply c).symm)
  have := IsAbelianGalois.of_equiv_equiv f t (RingHom.ext fun c ↦ (he c).symm)
  have eq : b.fieldRange = narrowHilbertClassField F Ω :=
    (existsUnique_isSignedRayField F Ω 1 Set.univ).unique (narrow_split_transport f _ t he)
      (rayClassField_spec F Ω 1 Set.univ)
  rw [← eq]
  exact hb

private theorem finite_le_narrow (E : IntermediateField F Ω) [NumberField E] [IsAbelianGalois F E]
    (hu : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) :
    E ≤ narrowHilbertClassField F Ω := by
  have : Small.{0} F := Module.Finite.small ℚ F
  have : Small.{0} E := Module.Finite.small ℚ E
  let k := Shrink.{0} F
  let l := Shrink.{0} E
  let f : k ≃+* F := Shrink.ringEquiv F
  let g : l ≃+* E := Shrink.ringEquiv E
  have : NumberField k := NumberField.of_ringEquiv F k f.symm
  have : NumberField l := NumberField.of_ringEquiv E l g.symm
  let : Algebra k l :=
    (g.symm.toRingHom.comp ((algebraMap F E).comp f.toRingHom)).toAlgebra
  have hc : (algebraMap k l).comp f.symm.toRingHom = g.symm.toRingHom.comp (algebraMap F E) :=
    RingHom.ext fun x ↦ congrArg g.symm (congrArg (algebraMap F E) (f.apply_symm_apply x))
  have := IsAbelianGalois.of_equiv_equiv f.symm g.symm hc
  have hu' := (RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
    f.symm g.symm hc).mp hu
  let L := TauCeti.ClassFieldTheory.narrowHilbertClassField k
  let ι := IsAlgClosed.lift (R := k) (S := l) (M := SeparableClosure k)
  have hle := (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff ι).mpr hu'
  let j : l →ₐ[k] L := (IntermediateField.inclusion hle).comp ι.equivFieldRange.toAlgHom
  refine small_narrow_contains f E (j.toRingHom.comp g.symm.toRingHom) fun x ↦ ?_
  exact (congrArg j (RingHom.congr_fun hc x).symm).trans (j.commutes (f.symm x))

end FiniteClassFields

section InertiaLifting

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

private theorem finite_inertia_lift (E L : FiniteGaloisIntermediateField F Ω) (h : E ≤ L)
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] (τ : Gal(E/F))
    (hτ : τ ∈ (Q.under (𝓞 E)).inertia Gal(E/F)) :
    ∃ σ : Gal(Ω/F), AlgEquiv.restrictNormalHom E σ = τ ∧
      AlgEquiv.restrictNormalHom L σ ∈ (Q.under (𝓞 L)).inertia Gal(L/F) := by
  have : NumberField E := NumberField.of_module_finite F E
  have : NumberField L := NumberField.of_module_finite F L
  let j := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp h)
  let : Algebra E L := j.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun a ↦ (j.commutes a).symm
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← Ideal.under_under (A := 𝓞 E) (B := 𝓞 L) Q,
    ← NumberField.map_inertia_restrictNormalHom (K := F) (M := E)] at hτ
  obtain ⟨γ, hγ, rfl⟩ := hτ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω γ
  exact ⟨σ, IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E L σ, hγ⟩

private theorem integer_in_subfield (L : FiniteGaloisIntermediateField F Ω)
    (x : 𝓞 Ω) (hx : (x : Ω) ∈ L.toIntermediateField) :
    ∃ y : 𝓞 L, algebraMap (𝓞 L) (𝓞 Ω) y = x := by
  have h : IsIntegral ℤ (⟨x, hx⟩ : L) :=
    (isIntegral_algHom_iff (L.toIntermediateField.val.restrictScalars ℤ)
      L.toIntermediateField.val.injective).mp x.isIntegral_coe
  exact ⟨⟨⟨x, hx⟩, h⟩, rfl⟩

-- Each finite list of integral elements lies in a finite Galois extension containing E.
-- Compactness makes it possible to impose the inertia congruences for all elements at once.
private theorem absolute_inertia_lift (E : FiniteGaloisIntermediateField F Ω)
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] (τ : Gal(E/F))
    (hτ : τ ∈ (Q.under (𝓞 E)).inertia Gal(E/F)) :
    ∃ σ : Gal(Ω/F), AlgEquiv.restrictNormalHom E σ = τ ∧
      ∀ x : 𝓞 Ω, RingOfIntegers.mapAlgEquiv σ x - x ∈ Q := by
  classical
  let s := {σ : Gal(Ω/F) | AlgEquiv.restrictNormalHom E σ = τ}
  have hs : IsCompact s := (isClosed_eq
    (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField) continuous_const).isCompact
  let t := fun x : 𝓞 Ω ↦ {σ : Gal(Ω/F) | σ • x - x ∈ Q}
  have ht (x : 𝓞 Ω) : IsClosed (t x) := by
    let L := FiniteGaloisIntermediateField.adjoin F {(x : Ω)}
    obtain ⟨y, hy⟩ := integer_in_subfield L x
      (FiniteGaloisIntermediateField.subset_adjoin F _ (Set.mem_singleton _))
    let U := {γ : Gal(L/F) | γ • y - y ∈ Q.under (𝓞 L)}
    have eq : t (algebraMap (𝓞 L) (𝓞 Ω) y) =
        (AlgEquiv.restrictNormalHom L : Gal(Ω/F) →* Gal(L/F)) ⁻¹' U := by
      ext σ
      simp only [t, Set.mem_ofPred_eq, Set.mem_preimage, U, Ideal.mem_under, map_sub,
        AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, algebraMap_restrictNormal_smul]
    rw [← hy, eq]
    exact (Set.toFinite U).isClosed.preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  suffices (s ∩ ⋂ x, t x).Nonempty by
    obtain ⟨σ, hσ, h⟩ := this
    exact ⟨σ, hσ, Set.mem_iInter.mp h⟩
  apply hs.inter_iInter_nonempty t ht
  intro a
  let b := a.image (fun x : 𝓞 Ω ↦ (x : Ω))
  let L := E ⊔ FiniteGaloisIntermediateField.adjoin F (b : Set Ω)
  obtain ⟨σ, hσ, hL⟩ := finite_inertia_lift E L le_sup_left Q τ hτ
  refine ⟨σ, hσ, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
  have hxL : (x : Ω) ∈ L.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff (FiniteGaloisIntermediateField.adjoin F (b : Set Ω)) L).mp
      le_sup_right
      (FiniteGaloisIntermediateField.subset_adjoin F (b : Set Ω)
        (Finset.mem_image_of_mem (fun z : 𝓞 Ω ↦ (z : Ω)) hx))
  obtain ⟨y, hy⟩ := integer_in_subfield L x hxL
  have hm := Ideal.mem_inertia.mp hL y
  rw [Ideal.mem_under, map_sub, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply,
    algebraMap_restrictNormal_smul, hy] at hm
  exact hm

private theorem finite_kernel_le_narrow {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ)
    (hab : IsAbelianRep ρ)
    (hu : ∀ v : HeightOneSpectrum (𝓞 F), IsUnramifiedAt F Ω v ρ)
    (E : FiniteGaloisIntermediateField F Ω) (hle : ρ.action.ker ≤ E.fixingSubgroup) :
    E.toIntermediateField ≤ narrowHilbertClassField F Ω := by
  have : NumberField E := NumberField.of_module_finite F E
  have hc : IsMulCommutative Gal(E/F) := by
    apply isMulCommutative_iff.mpr
    intro a b
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω b
    rw [← map_mul, ← map_mul, MonoidHom.eq_iff, E.toIntermediateField.restrictNormalHom_ker]
    exact hle ((MonoidHom.eq_iff _).mp (by rw [map_mul, map_mul, hab]))
  have : IsAbelianGalois F E := {}
  apply finite_le_narrow
  intro w
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot]
  apply eq_bot_iff.mpr
  intro τ hτ
  have := w.isMaximal
  obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) w.asIdeal
  have := hQ.isPrime
  have heq : w.asIdeal = Q.under (𝓞 E) := hover.over
  rw [heq] at hτ
  obtain ⟨σ, rfl, hσ⟩ := absolute_inertia_lift E Q τ hτ
  let v : HeightOneSpectrum (𝓞 F) := ⟨w.asIdeal.under (𝓞 F), inferInstance,
    Ideal.under_ne_bot _ w.ne_bot⟩
  have hv : Q.LiesOver v.asIdeal :=
    ⟨(congrArg (Ideal.under (𝓞 F)) heq).trans (Ideal.under_under Q)⟩
  exact (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff σ E).mp
    (hle (MonoidHom.mem_ker.mpr (hu v Q hQ.isPrime hv σ hσ)))

end InertiaLifting

/-- Paper: Complete Theorem B.4.2.1, proof, p. 612.
Using the finite quotients of the compact abelian image and global class field theory
(cited as [Mil, Ch. V, Example 1.8(b) and Remark 3.8]), every continuous abelian `ℓ`-adic Galois representation of `Gal(Ω/F)` that
is unramified at every finite place `v ∈ M_F` factors through the narrow ideal class group
`Cl^+(F)`. -/
theorem globalCFT_unramified_abelian_factorsThrough_narrowClassGroup
    (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : LAdicGaloisRep F Ω ℓ)
    (hab : IsAbelianRep ρ)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F), IsUnramifiedAt F Ω v ρ) :
    FactorsThroughNarrowClassGroup F Ω ρ := by
  have hc : IsClosed (ρ.action.ker : Set Gal(Ω/F)) := by
    have h : (ρ.action.ker : Set Gal(Ω/F)) = ⋂ x, {σ | ρ.action σ x = x} := by
      ext σ
      exact ⟨fun h ↦ Set.mem_iInter.mpr fun x ↦ DFunLike.congr_fun (MonoidHom.mem_ker.mp h) x,
        fun h ↦ MonoidHom.mem_ker.mpr (LinearEquiv.ext fun x ↦ Set.mem_iInter.mp h x)⟩
    rw [h]
    exact isClosed_iInter fun x ↦ isClosed_eq (ρ.continuous_orbit x) continuous_const
  let K := IntermediateField.fixedField ρ.action.ker
  have hK : K.fixingSubgroup = ρ.action.ker :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨ρ.action.ker, hc⟩ : ClosedSubgroup Gal(Ω/F))
  have : IsGalois F K := (InfiniteGalois.normal_iff_isGalois K).mp
    (by rw [hK]; infer_instance)
  rw [factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker, ← hK]
  apply IntermediateField.fixingSubgroup_antitone
  intro x hx
  let E := FiniteGaloisIntermediateField.adjoin F {x}
  have hle : E.toIntermediateField ≤ K :=
    IntermediateField.normalClosure_le_iff_of_normal.mpr
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx))
  exact finite_kernel_le_narrow ρ hab hunram E (hK ▸ IntermediateField.fixingSubgroup_antitone hle)
    (FiniteGaloisIntermediateField.subset_adjoin F {x} (Set.mem_singleton x))

section PeriodicCoordinates

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

open scoped Pointwise in
-- Prescribe a Frobenius on a finite Galois extension and avoid a finite set of places.
private theorem periodic_frobenius (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] (g : Gal(Ω/F)) {T : Set (HeightOneSpectrum (𝓞 F))} (hT : T.Finite) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)),
      v ∉ T ∧ Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q ∧
      g⁻¹ * σ ∈ E.fixingSubgroup := by
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet F E
    (ConjClasses.mk (AlgEquiv.restrictNormalHom E g))).sdiff hT).nonempty
  obtain ⟨Q, τ, hQ, hQv, hτ⟩ := exists_geomFrobAt (Ω := Ω) v
  have : (Q.under (𝓞 E)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 F) (B := 𝓞 E) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτE := IsArithFrobAt.restrictNormal (M := E) hτ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτE
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom E τ⁻¹) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom E g) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω c
  have hrestrict : AlgEquiv.restrictNormalHom E (γ * τ⁻¹ * γ⁻¹) =
      AlgEquiv.restrictNormalHom E g := by
    rw [map_mul, map_mul, map_inv (AlgEquiv.restrictNormalHom E) γ, hc]
  have hker : g⁻¹ * (γ * τ⁻¹ * γ⁻¹) ∈ E.fixingSubgroup :=
    E.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp hrestrict
  have hfrob : IsArithFrobAt (𝓞 F) τ⁻¹ Q := hτ
  have hconj := hfrob.conj γ
  have hprime : (γ • Q : Ideal (𝓞 Ω)).IsPrime := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact hQ.comap _
  have hover : (γ • Q : Ideal (𝓞 Ω)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_smul (𝓞 F) (g := γ) (P := Q)).symm⟩
  exact ⟨v, γ • Q, γ * τ⁻¹ * γ⁻¹, hvT, hprime, hover, hconj, hker⟩

-- If g fixes the ray field, choose a prime trivial in DR, with Frobenius agreeing
-- with g on z and residue characteristic prime to the specified denominator.
private theorem periodic_split_prime (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (g : Gal(Ω/F))
    (hg : g ∈ (rayClassField F Ω I S).fixingSubgroup) (z : Ω) (d : ℤ) (hd : d ≠ 0) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)),
      DeligneRibetRel I S (primeIdeal v) 1 ∧ Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q ∧
      σ z = g z ∧ (d : 𝓞 Ω) ∉ Q := by
  let H := rayClassField F Ω I S
  have : FiniteDimensional F H := (rayClassField_spec F Ω I S).1
  have : IsAbelianGalois F H := (rayClassField_spec F Ω I S).2.1
  let L := FiniteGaloisIntermediateField.adjoin F {z}
  let E := H ⊔ L.toIntermediateField
  have h0 : (d : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hd
  obtain ⟨v, Q, σ, hv, hQ, hover, hf, hk⟩ := periodic_frobenius E g
    ((Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).union
      (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr h0)))
  have hσ : σ ∈ H.fixingSubgroup := by
    have h := IntermediateField.fixingSubgroup_antitone (show H ≤ E from le_sup_left) hk
    simpa only [mul_inv_cancel_left] using H.fixingSubgroup.mul_mem hg h
  have hmem : z ∈ E := (show L.toIntermediateField ≤ E from le_sup_right)
    (FiniteGaloisIntermediateField.subset_adjoin F {z} (Set.mem_singleton _))
  have hz := (E.mem_fixingSubgroup_iff _).mp hk z hmem
  refine ⟨v, Q, σ, ?_, hQ, hover, hf, ?_, ?_⟩
  · obtain ⟨hker, hact⟩ := (existsUnique_deligneRibetGaloisHom F Ω I S).exists.choose_spec
    have h := hact v (fun h ↦ hv (Or.inl h)) Q hQ hover σ hf
    rw [MonoidHom.mem_ker.mp (hker.symm ▸ hσ), Units.val_one] at h
    exact (DeligneRibet.mk_eq_mk_iff I S _ _).mp (h.symm.trans (map_one _).symm)
  · exact g.symm_apply_eq.mp hz
  · intro h
    apply hv
    right
    apply Ideal.dvd_span_singleton.mpr
    rw [hover.over, Ideal.mem_under, map_intCast]
    exact h

-- Clearing a single denominator on finitely many generators extends an affine point.
private theorem spread_coordinates {B : Type u} [CommRing B]
    (φ : B →+* Ω) (d : ℤ) (hd : (d : Ω) ≠ 0)
    (s : Finset B) (hs : Algebra.adjoin ℤ (s : Set B) = ⊤)
    (hi : ∀ b ∈ s, IsIntegral ℤ ((d : Ω) * φ b)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (𝓞 Ω) R) (_ : IsLocalization.Away (d : 𝓞 Ω) R)
      (ι : R →+* Ω) (θ : B →+* R), Function.Injective ι ∧
      (∀ x : 𝓞 Ω, ι (algebraMap (𝓞 Ω) R x) = (x : Ω)) ∧ ι.comp θ = φ := by
  let D := (d : 𝓞 Ω)
  let R := Localization.Away D
  let j := algebraMap (𝓞 Ω) Ω
  have hD : IsUnit (j D) := by rw [map_intCast]; exact isUnit_iff_ne_zero.mpr hd
  let ι : R →+* Ω := IsLocalization.Away.lift D hD
  have hj (x : 𝓞 Ω) : ι (algebraMap (𝓞 Ω) R x) = j x := IsLocalization.Away.lift_eq D hD _
  have hinj : Function.Injective ι := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers D) ι).mpr
    intro a b
    rw [hj, hj]
    exact ⟨fun h ↦ (hj a).symm.trans ((congrArg ι h).trans (hj b)),
      fun h ↦ congrArg _ (RingOfIntegers.coe_injective h)⟩
  have hmem (b : B) : φ b ∈ ι.range := by
    have hb : b ∈ Algebra.adjoin ℤ (s : Set B) := hs.symm ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem a ha =>
      let y : 𝓞 Ω := ⟨_, hi a ha⟩
      let t : Rˣ := (IsLocalization.Away.algebraMap_isUnit (S := R) D).unit
      refine ⟨↑t⁻¹ * algebraMap (𝓞 Ω) R y, ?_⟩
      rw [map_mul, hj]
      have he : j y = ι (t : R) * φ a := by rw [IsUnit.unit_spec, hj, map_intCast]; rfl
      rw [he, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    | algebraMap r => exact ⟨r, by rw [map_intCast, eq_intCast, map_intCast]⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hex (b : B) : ∃ a, ι a = φ b := hmem b
  choose θ hθ using hex
  let ψ : B →+* R :=
    { toFun := θ
      map_zero' := hinj (by rw [hθ, map_zero, map_zero])
      map_one' := hinj (by rw [hθ, map_one, map_one])
      map_add' := fun a b ↦ hinj (by rw [hθ, map_add, map_add, hθ, hθ])
      map_mul' := fun a b ↦ hinj (by rw [hθ, map_mul, map_mul, hθ, hθ]) }
  exact ⟨R, inferInstance, inferInstance, inferInstance, ι, ψ, hinj, hj, RingHom.ext hθ⟩

private theorem periodic_appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

private theorem periodic_section_pow_eq {Z Y X : Scheme.{u}} (k : Z ⟶ Y) (π : Y ⟶ X) {q : ℕ}
    {Φ : Y ⟶ Y} (hΦ : IsPowerFrobenius q Φ) (h : k ≫ Φ ≫ π = k ≫ π) (U : X.Opens)
    (hU : ⊤ ≤ (k ≫ π) ⁻¹ᵁ U) (s : Γ(X, U)) :
    ((k ≫ π).appLE U ⊤ hU s) ^ q = (k ≫ π).appLE U ⊤ hU s := by
  obtain ⟨h1, h2⟩ := hΦ
  have hV : (⊤ : Z.Opens) ≤ k ⁻¹ᵁ (π ⁻¹ᵁ U) := hU
  have e1 : (k ≫ π).appLE U ⊤ hU = π.appLE U (π ⁻¹ᵁ U) le_rfl ≫ k.appLE (π ⁻¹ᵁ U) ⊤ hV :=
    (Scheme.Hom.appLE_comp_appLE k π U (π ⁻¹ᵁ U) ⊤ le_rfl hV).symm
  have hΦU : π ⁻¹ᵁ U ≤ Φ ⁻¹ᵁ (π ⁻¹ᵁ U) :=
    fun y (hy : y ∈ π ⁻¹ᵁ U) ↦ show Φ y ∈ π ⁻¹ᵁ U by rw [h1 y]; exact hy
  have hkΦ : (⊤ : Z.Opens) ≤ (k ≫ Φ) ⁻¹ᵁ (π ⁻¹ᵁ U) := hV.trans (fun z hz ↦ hΦU hz)
  have e2 : (k ≫ π).appLE U ⊤ hU = π.appLE U (π ⁻¹ᵁ U) le_rfl ≫
      Φ.appLE (π ⁻¹ᵁ U) (π ⁻¹ᵁ U) hΦU ≫ k.appLE (π ⁻¹ᵁ U) ⊤ hV := by
    rw [Scheme.Hom.appLE_comp_appLE k Φ, Scheme.Hom.appLE_comp_appLE (k ≫ Φ) π]
    exact periodic_appLE_congr (by rw [Category.assoc]; exact h.symm) _ _ _ _
  conv_rhs => rw [e2]
  rw [e1, CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, h2, map_pow]

/-- A map from an affine scheme into an affine open is determined by its pullback of sections. -/
private theorem periodic_SpecMap_appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat.{u}} (f : Spec R ⟶ X) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    Spec.map (f.appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom) ≫ hU.fromSpec = f := by
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU (isAffineOpen_top _), ← Category.assoc]
  convert Category.id_comp _ using 2
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id]

/-- Sections on an affine open, pulled back along a map from an affine scheme. -/
private theorem periodic_appLE_SpecMap_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat.{u}} (θ : Γ(X, U) ⟶ R) (e : ⊤ ≤ (Spec.map θ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map θ ≫ hU.fromSpec).appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom = θ := by
  apply Spec.map_injective
  rw [← cancel_mono hU.fromSpec]
  exact periodic_SpecMap_appLE_fromSpec hU _ e

-- On the special fibre, the sections of a fixed point satisfy the residue power equation.
private theorem periodic_special_power (X : FullLambdaScheme F)
    {U : X.scheme.Opens} (hU : IsAffineOpen U) (v : HeightOneSpectrum (𝓞 F))
    {K : Type u} [CommRing K] (θ : Γ(X.scheme, U) ⟶ CommRingCat.of K)
    (β : 𝓞 F ⧸ v.asIdeal →+* K)
    (hbase : (Spec.map θ ≫ hU.fromSpec) ≫ (X.scheme ↘ specA F) =
      Spec.map (CommRingCat.ofHom β) ≫ specResidueToSpecA F v)
    (hfix : (Spec.map θ ≫ hU.fromSpec) ≫ (X.lambda.psi (primeIdeal v)).asHom.left =
      Spec.map θ ≫ hU.fromSpec) (b : Γ(X.scheme, U)) :
    θ b ^ Ideal.absNorm v.asIdeal = θ b := by
  let k : Spec (CommRingCat.of K) ⟶ residueFiber F X.scheme v := pullback.lift _ _ hbase
  let π : residueFiber F X.scheme v ⟶ X.scheme := pullback.fst _ _
  have hθ : k ≫ π = Spec.map θ ≫ hU.fromSpec := pullback.lift_fst _ _ _
  have hΦ : residueFiberEndo F (X.lambda.psi (primeIdeal v)) v ≫ π =
      π ≫ (X.lambda.psi (primeIdeal v)).asHom.left := pullback.lift_fst _ _ _
  have hh : k ≫ residueFiberEndo F (X.lambda.psi (primeIdeal v)) v ≫ π = k ≫ π := by
    rw [hΦ]
    exact (Category.assoc k π _).symm.trans
      ((congrArg (· ≫ (X.lambda.psi (primeIdeal v)).asHom.left) hθ).trans
        (hfix.trans hθ.symm))
  have hle : ⊤ ≤ (Spec.map θ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    intro z _
    have : hU.fromSpec (Spec.map θ z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at this
    exact this
  have h := periodic_section_pow_eq k π (X.lambda.frobenius v) hh U (hθ ▸ hle) b
  rw [periodic_appLE_congr hθ U ⊤ _ hle] at h
  have h2 := congrArg (Scheme.ΓSpecIso _).hom.hom h
  rw [map_pow] at h2
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
      ((Spec.map θ ≫ hU.fromSpec).appLE U ⊤ hle b)) = θ b :=
    congrArg (fun f ↦ f b) (periodic_appLE_SpecMap_fromSpec hU θ hle)
  rwa [h3] at h2

-- The extension of the point to the localization is still fixed, by separation.
private theorem periodic_spread_fixed (X : FullLambdaScheme F)
    {U : X.scheme.Opens} (hU : IsAffineOpen U) (v : HeightOneSpectrum (𝓞 F))
    {R : Type u} [CommRing R] (ι : R →+* Ω) (hi : Function.Injective ι)
    (θ : Γ(X.scheme, U) →+* R) (φ : Γ(X.scheme, U) →+* Ω) (hc : ι.comp θ = φ)
    (hfix : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫
        (X.lambda.psi (primeIdeal v)).asHom.left =
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec)
    {K : Type u} [CommRing K] (e : R →+* K) :
    (Spec.map (CommRingCat.ofHom (e.comp θ)) ≫ hU.fromSpec) ≫
        (X.lambda.psi (primeIdeal v)).asHom.left =
      Spec.map (CommRingCat.ofHom (e.comp θ)) ≫ hU.fromSpec := by
  have : IsSeparated (X.scheme ↘ specA F) := X.separated
  have : IsDomain R := hi.isDomain ι
  have : IsDominant (Spec.map (CommRingCat.ofHom ι)) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ι).mpr
      (((RingHom.injective_iff_ker_eq_bot ι).mp hi).le.trans bot_le)⟩
  let g := Spec.map (CommRingCat.ofHom θ) ≫ hU.fromSpec
  let ψ : X.scheme ⟶ X.scheme := (X.lambda.psi (primeIdeal v)).asHom.left
  have hw : ψ ≫ (X.scheme ↘ specA F) = X.scheme ↘ specA F :=
    Over.w (X.lambda.psi (primeIdeal v)).asHom
  have heq : g ≫ ψ = g := by
    apply ext_of_isDominant_of_isSeparated (X.scheme ↘ specA F)
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hw)) (Spec.map (CommRingCat.ofHom ι))
    have h : Spec.map (CommRingCat.ofHom ι) ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
      dsimp only [g]
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [h]
    exact hfix
  have h : Spec.map (CommRingCat.ofHom (e.comp θ)) ≫ hU.fromSpec =
      Spec.map (CommRingCat.ofHom e) ≫ g := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact (congrArg (· ≫ ψ) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (Spec.map (CommRingCat.ofHom e) ≫ ·) heq).trans h.symm))

private theorem periodic_reduction_power (X : FullLambdaScheme F)
    {U : X.scheme.Opens} (hU : IsAffineOpen U) (v : HeightOneSpectrum (𝓞 F))
    {R : Type u} [CommRing R] [Algebra (𝓞 Ω) R] (ι : R →+* Ω) (hi : Function.Injective ι)
    (hj : ∀ x : 𝓞 Ω, ι (algebraMap (𝓞 Ω) R x) = (x : Ω))
    (θ : Γ(X.scheme, U) →+* R) (φ : Γ(X.scheme, U) →+* Ω) (hc : ι.comp θ = φ)
    (hbase : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫ (X.scheme ↘ specA F) =
      specOmegaToSpecA F Ω)
    (hfix : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫
        (X.lambda.psi (primeIdeal v)).asHom.left =
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec)
    (Q : Ideal (𝓞 Ω)) [hover : Q.LiesOver v.asIdeal]
    (e : R →+* 𝓞 Ω ⧸ Q) (he : ∀ a, e (algebraMap (𝓞 Ω) R a) = Ideal.Quotient.mk Q a)
    (b : Γ(X.scheme, U)) :
    e (θ b) ^ Ideal.absNorm v.asIdeal = e (θ b) := by
  let α := Spec.preimage (hU.fromSpec ≫ (X.scheme ↘ specA F))
  have hα : Spec.map α = hU.fromSpec ≫ (X.scheme ↘ specA F) := Spec.map_preimage _
  have hφα : α ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap (𝓞 F) F) ≫ CommRingCat.ofHom (algebraMap F Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hα]
    exact (Category.assoc _ _ _).symm.trans hbase
  let β := Ideal.quotientMap Q (algebraMap (𝓞 F) (𝓞 Ω)) (le_of_eq hover.over)
  refine periodic_special_power X hU v (CommRingCat.ofHom (e.comp θ)) β ?_
    (periodic_spread_fixed X hU v ι hi θ φ hc hfix e) b
  have heq : α ≫ CommRingCat.ofHom (e.comp θ) =
      CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal) ≫ CommRingCat.ofHom β := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    have h : θ (α.hom a) = algebraMap (𝓞 Ω) R (algebraMap (𝓞 F) (𝓞 Ω) a) := by
      apply hi
      rw [hj, ← RingHom.comp_apply, hc]
      exact congrArg (fun k ↦ k.hom a) hφα
    exact (congrArg e h).trans (he _)
  have := congrArg Spec.map heq
  rw [Spec.map_comp, Spec.map_comp, hα] at this
  exact (Category.assoc _ _ _).trans this

-- A residue fixed by the norm power forces d(z' - z) into Q. If the difference
-- were nonzero, multiplying by the integral element d/(z' - z) would put d² in Q.
private theorem periodic_detect_difference (v : HeightOneSpectrum (𝓞 F))
    (Q : Ideal (𝓞 Ω)) [hQ : Q.IsPrime] [hover : Q.LiesOver v.asIdeal]
    (σ : Gal(Ω/F)) (hf : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q)
    (d : ℤ) (hd : (d : 𝓞 Ω) ∉ Q) {z z' : Ω} (hz : σ z = z')
    (hi : IsIntegral ℤ ((d : Ω) * z)) (hi' : IsIntegral ℤ ((d : Ω) * (z' - z)⁻¹))
    {R : Type u} [CommRing R] [Algebra (𝓞 Ω) R] (ι : R →+* Ω) (hinj : Function.Injective ι)
    (hj : ∀ x : 𝓞 Ω, ι (algebraMap (𝓞 Ω) R x) = (x : Ω))
    (e : R →+* 𝓞 Ω ⧸ Q) (he : ∀ a, e (algebraMap (𝓞 Ω) R a) = Ideal.Quotient.mk Q a)
    (b : R) (hb : ι b = z) (hpow : e b ^ Ideal.absNorm v.asIdeal = e b) : z' = z := by
  let w : 𝓞 Ω := ⟨_, hi⟩
  let D := (d : 𝓞 Ω)
  let j := Ideal.Quotient.mk Q
  let τ := RingOfIntegers.mapAlgEquiv σ
  have hF (a : 𝓞 Ω) : j (τ a) = j a ^ Ideal.absNorm v.asIdeal := by
    have h := hf.mk_apply a
    rw [← hover.over] at h
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact h
  have hD : τ D = D := map_intCast τ d
  have hw : j w = j D * e b := by
    have hr : algebraMap (𝓞 Ω) R w = algebraMap (𝓞 Ω) R D * b := by
      apply hinj
      rw [map_mul, hj, hj, hb]
      exact congrArg (· * z) (map_intCast (algebraMap (𝓞 Ω) Ω) d).symm
    exact (he w).symm.trans ((congrArg e hr).trans
      ((map_mul e _ _).trans (congrArg (· * e b) (he D))))
  have hmem : τ w - w ∈ Q := by
    apply Ideal.Quotient.eq.mp
    rw [hF, hw, mul_pow, hpow, ← hF, hD]
  by_contra hne
  let t : 𝓞 Ω := ⟨_, hi'⟩
  have heq : (τ w - w) * t = D ^ 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul, map_sub, map_pow, map_intCast]
    have hτ : algebraMap (𝓞 Ω) Ω (τ w) = (d : Ω) * z' :=
      (map_mul σ _ _).trans (by rw [map_intCast, hz])
    rw [hτ]
    exact (by
      rw [← mul_sub, mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), mul_one, sq] :
        ((d : Ω) * z' - d * z) * (d * (z' - z)⁻¹) = (d : Ω) ^ 2)
  exact hd (hQ.mem_of_pow_mem 2 (heq ▸ Q.mul_mem_right t hmem))

-- Test a chart coordinate against each automorphism fixing the ray field. Clear
-- denominators before choosing Frobenius so that the point specializes in this chart
-- and a nonzero difference from its conjugate stays nonzero after specialization.
private theorem periodic_coordinate_mem_ray (X : FullLambdaScheme F)
    {U : X.scheme.Opens} (hU : IsAffineOpen U) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (φ : Γ(X.scheme, U) →+* Ω)
    (hbase : (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫ (X.scheme ↘ specA F) =
      specOmegaToSpecA F Ω)
    (hfix : ∀ v : HeightOneSpectrum (𝓞 F), DeligneRibetRel I S (primeIdeal v) 1 →
      (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) ≫ (X.lambda.psi (primeIdeal v)).asHom.left =
        Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec)
    [Algebra.FiniteType ℤ Γ(X.scheme, U)] (b : Γ(X.scheme, U)) :
    φ b ∈ rayClassField F Ω I S := by
  classical
  rw [← InfiniteGalois.fixedField_fixingSubgroup (rayClassField F Ω I S)]
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  have : Algebra.IsAlgebraic ℤ F := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ F)
  have : Algebra.IsAlgebraic ℤ Ω := Algebra.IsAlgebraic.trans ℤ F Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ Γ(X.scheme, U)).out
  let z := φ b
  let z' := g z
  obtain ⟨d, hd, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (insert z (insert ((z' - z)⁻¹) (s.image φ)))
  simp only [zsmul_eq_mul] at hi
  obtain ⟨R, _, _, _, ι, θ, hinj, hj, hc⟩ := spread_coordinates φ d (Int.cast_ne_zero.mpr hd)
    s hs fun a ha ↦ hi _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem φ ha)))
  obtain ⟨v, Q, σ, hrel, hQ, hover, hf, hz, hdQ⟩ := periodic_split_prime I S g hg z d hd
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := 𝓞 F) Q
    (hover.over ▸ v.isMaximal)
  let : Field (𝓞 Ω ⧸ Q) := Ideal.Quotient.field Q
  have hu : IsUnit (Ideal.Quotient.mk Q (d : 𝓞 Ω)) :=
    isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr hdQ)
  let e : R →+* 𝓞 Ω ⧸ Q := IsLocalization.Away.lift (d : 𝓞 Ω) hu
  have he (a) : e (algebraMap (𝓞 Ω) R a) = Ideal.Quotient.mk Q a :=
    IsLocalization.Away.lift_eq _ hu _
  exact periodic_detect_difference v Q σ hf d hdQ hz (hi _ (Finset.mem_insert_self ..))
    (hi _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))) ι hinj hj e he (θ b)
    (RingHom.congr_fun hc b)
    (periodic_reduction_power X hU v ι hinj hj θ φ hc hbase (hfix v hrel) Q e he b)

private theorem periodic_pointField_le_of_coordinates {X : Scheme.{u}} [X.Over (specA F)]
    (x : GeomPoint F Ω X) {B : Type u} [CommRing B] (φ : B →+* Ω)
    (p : Spec (CommRingCat.of B) ⟶ X) (hp : Spec.map (CommRingCat.ofHom φ) ≫ p = x.val)
    (H : IntermediateField F Ω) (h : ∀ b, φ b ∈ H) : geomPointField F x ≤ H := by
  let φ' : B →+* H := φ.codRestrict H h
  let y := Spec.map (CommRingCat.ofHom φ') ≫ p
  let a := Scheme.SpecToEquivOfField H X y
  have ha : Spec.map a.2 ≫ X.fromSpecResidueField a.1 = y :=
    (Scheme.SpecToEquivOfField H X).symm_apply_apply y
  let i : CommRingCat.of H ⟶ CommRingCat.of Ω := CommRingCat.ofHom (algebraMap H Ω)
  have hx : x.val = (Scheme.SpecToEquivOfField Ω X).symm ⟨a.1, a.2 ≫ i⟩ := by
    refine hp.symm.trans (Eq.symm ?_)
    exact (congrArg (· ≫ X.fromSpecResidueField a.1) (Spec.map_comp a.2 i)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Spec.map i ≫ ·) ha).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p)
          (Spec.map_comp (CommRingCat.ofHom φ') i).symm))))
  rw [geomPointField, hx, Equiv.apply_symm_apply]
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨b, rfl⟩
  exact (a.2.hom b).property

private theorem periodic_locallyOfFiniteType_fromSpec {X S : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : X ⟶ S) [LocallyOfFiniteType f] :
    LocallyOfFiniteType (hU.fromSpec ≫ f) := inferInstance

private theorem periodic_pointField_le_ray (X : FullLambdaScheme F)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (x : GeomPoint F Ω X.scheme) (hx : x ∈ periodicGeomPoints F Ω X.lambda I S) :
    geomPointField F x ≤ rayClassField F Ω I S := by
  let z : specOmega Ω := (⊥ : PrimeSpectrum Ω)
  obtain ⟨i, y, hy⟩ := X.scheme.affineCover.exists_eq (x.val z)
  let U := (X.scheme.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hxU : ⊤ ≤ x.val ⁻¹ᵁ U := by
    intro z' _
    have hz : z' = z := Subsingleton.elim (α := PrimeSpectrum Ω) z' z
    rw [hz]
    exact ⟨y, hy⟩
  let α : CommRingCat.of (𝓞 F) ⟶ Γ(X.scheme, U) :=
    Spec.preimage (hU.fromSpec ≫ (X.scheme ↘ specA F))
  let : Algebra (𝓞 F) Γ(X.scheme, U) := α.hom.toAlgebra
  have ht : LocallyOfFiniteType (Spec.map α) := by
    have h' : LocallyOfFiniteType (X.scheme ↘ specA F) := X.locallyOfFiniteType
    rw [Spec.map_preimage]
    exact @periodic_locallyOfFiniteType_fromSpec _ _ _ hU _ h'
  have ht' : Algebra.FiniteType (𝓞 F) Γ(X.scheme, U) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  have : Algebra.FiniteType ℤ Γ(X.scheme, U) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (𝓞 F)) ht'
  let φ : Γ(X.scheme, U) ⟶ CommRingCat.of Ω :=
    x.val.appLE U ⊤ hxU ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom
  have hφ : Spec.map φ ≫ hU.fromSpec = x.val :=
    periodic_SpecMap_appLE_fromSpec hU (R := CommRingCat.of Ω) x.val hxU
  refine periodic_pointField_le_of_coordinates x φ.hom hU.fromSpec hφ _
    (periodic_coordinate_mem_ray X hU I S φ.hom
      ((congrArg (· ≫ (X.scheme ↘ specA F)) hφ).trans x.property) ?_)
  intro v hv
  have : IsSeparated (X.scheme ↘ specA F) := X.separated
  have h := (mem_periodicGeomPoints_iff F Ω X.lambda I S x).mp hx _ _ hv
  have h1 : (X.lambda.psi 1).asHom.left = 𝟙 X.scheme :=
    congrArg (fun f : End (X.scheme.asOver (specA F)) ↦ f.asHom.left) (map_one _)
  exact (congrArg (· ≫ (X.lambda.psi (primeIdeal v)).asHom.left) hφ).trans
    (h.trans ((congrArg (x.val ≫ ·) h1).trans ((Category.comp_id x.val).trans hφ.symm)))

end PeriodicCoordinates

/-- Paper: Complete Example B.4.2.3, p. 612.
The periodic field of a full `Λ`-scheme is contained in the maximal abelian extension. The
proof obligation is the pointwise abelianity of the fields of periodic geometric points, using
the paper’s citation to [BdS3, Theorem 8.4(2) and §12.1], followed by the supremum bound. -/
theorem periodicField_le_maxAbelian (F Ω : Type u) [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (𝒳 : FullLambdaScheme F) :
    periodicField F Ω 𝒳.lambda ≤ maxAbelian F Ω := by
  refine iSup_le fun I ↦ iSup_le fun S ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
  have : FiniteDimensional F (rayClassField F Ω I S) := (rayClassField_spec F Ω I S).1
  have : IsAbelianGalois F (rayClassField F Ω I S) := (rayClassField_spec F Ω I S).2.1
  exact (periodic_pointField_le_ray 𝒳 I S x hx).trans (le_maxAbelian _)

end ArithmeticInputs

/-! ### Section B.4.1: The Galois action (Proposition B.4.1.1 and display (B.4.1.3)) -/

section GaloisAction

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Paper: Complete Proposition B.4.1.1 (`B:prop:abelian`), p. 610 (second assertion).
For the cohomological data in `CohomologyRealization`, identified with the geometric fibres by
`RealizesB4`, the operator `ψ_v^*` on `V_ℓ^i` agrees with geometric Frobenius at every prime
`Q ∣ v` of `𝓞_Ω` for each finite prime `v ∤ ℓ`. As in the print, `ψ_v^*` specializes to the pullback
along the reduction of `ψ_v`, which is `(Frob_{q_v})^*` by the full `Λ` congruence, and geometric
Frobenius specializes to the geometric Frobenius of `k̄_v / k_v`, which acts as `(Frob_{q_v})^*`.
The identifications in `RealizesB4` fix the meaning of `V_ℓ^i`. The proof does not use them.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem etaleCoh_psiPullback_eq_geomFrob {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles) (i : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/F)) (hσ : IsGeomFrobAt F Ω v Q σ) :
    ((coh.etaleCoh i).action σ).toLinearMap = coh.psiPullback i (primeIdeal v) := by
  obtain ⟨g, hg⟩ := exists_isGeomFrobGaloisMap F 𝒳.scheme v
  refine LinearMap.ext fun x ↦
    (coh.specializationIso i v hv Q hσ.1 hσ.2.1).injective ?_
  have hG := coh.specializationIso_galois i v hv Q σ hσ g hg x
  have hψ := coh.specializationIso_psiPullback i v hv Q hσ.1 hσ.2.1 (primeIdeal v) x
  rw [coh.specialPullback_geomFrob_eq_specialFrob v i hg] at hG
  rw [coh.specialPullback_lift_eq_specialFrob v i] at hψ
  exact hG.trans hψ.symm

/-- Paper: Complete Proposition B.4.1.1 (`B:prop:abelian`), p. 610 (first assertion).
Given the cohomological data and geometric identifications in `CohomologyRealization` and
`RealizesB4`, the image of `G_F = Gal(Ω/F)` on each `V_ℓ^i = H^i_ét(V, ℚ_ℓ)` is abelian
for a smooth projective full `Λ_{𝓞_F}`-scheme with geometrically connected fibres.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem etaleCoh_galoisAction_abelian {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles) (i : ℕ) :
    IsAbelianRep (coh.etaleCoh i) := by
  intro σ τ
  ext x
  have h := Continuous.ext_on (chebotarev_geomFrob_dense F Ω ℓ)
    ((coh.etaleCoh i).continuous_orbit ((coh.etaleCoh i).action τ x))
    (((coh.etaleCoh i).action τ).toLinearMap.continuous_of_finiteDimensional.comp
      ((coh.etaleCoh i).continuous_orbit x)) (fun γ ⟨v, Q, hv, hγ⟩ ↦ by
        have hψ := etaleCoh_psiPullback_eq_geomFrob F Ω ℓ coh _hc i v hv Q γ hγ
        have hcomm := coh.psiPullback_galois_comm i (primeIdeal v) τ x
        rw [← hψ] at hcomm
        exact hcomm.symm)
  exact congrFun h σ

/-- Paper: Complete Proposition B.4.1.1 (`B:prop:abelian`), p. 610 (third assertion).
Given the specialization and special-fibre purity inputs in `CohomologyRealization`, with
the geometric identifications in `RealizesB4`, all complex eigenvalues of `ψ_v^*` on `V_ℓ^i`
have absolute value `q_v^{i/2}` for every finite prime `v ∤ ℓ` ([Del2, Theorem 1.6]). Purity is
assumed for `(Frob_{q_v})^*` and reaches `ψ_v^*` through the full `Λ` congruence.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem etaleCoh_psiPullback_pure {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles) (i : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})) :
    IsPureOfWeight (Ideal.absNorm v.asIdeal) i (coh.psiPullback i (primeIdeal v)) := by
  obtain ⟨Q, σ, hσ⟩ := exists_geomFrobAt (Ω := Ω) v
  let sp := coh.specializationIso i v hv Q hσ.1 hσ.2.1
  have hψ (x : (coh.etaleCoh i).carrier) :
      sp (coh.psiPullback i (primeIdeal v) x) = coh.specialFrob v i (sp x) := by
    rw [← coh.specialPullback_lift_eq_specialFrob v i]
    exact coh.specializationIso_psiPullback i v hv Q hσ.1 hσ.2.1 (primeIdeal v) x
  have hconj : sp.conj (coh.psiPullback i (primeIdeal v)) = coh.specialFrob v i := by
    apply LinearMap.ext
    intro x
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hψ (sp.symm x)
  have hchar := sp.charpoly_conj (coh.psiPullback i (primeIdeal v))
  rw [hconj] at hchar
  intro j z hz
  exact coh.specialFrob_pure i v hv j z (hchar.symm ▸ hz)

end GaloisAction

section PeriodRingComparison

/-- Paper: Complete §B.4.1, p. 610. The restriction `Y = 𝒳 ×_{Spec 𝓞_F} Spec 𝓞_F[1/N]` of `𝒳` to
`𝓞_F[1/N]`. -/
@[expose] def awayDiscScheme (F : Type) [Field F] [NumberField F]
    (𝒳 : SmoothProjectiveFullLambdaScheme F) (N : ℕ+) : Scheme.{0} :=
  pullback (𝒳.scheme ↘ specA F)
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (Localization.Away ((N : ℤ) : 𝓞 F)))))

/-- Paper: Complete §B.4.1, p. 610. The structure morphism `Y ⟶ Spec ℤ[1/N]` viewing
`Y = 𝒳_{𝓞_F[1/N]}` as a `ℤ[1/N]`-scheme. -/
@[expose] def awayDiscToSpecZ (F : Type) [Field F] [NumberField F]
    (𝒳 : SmoothProjectiveFullLambdaScheme F) (N : ℕ+) :
    awayDiscScheme F 𝒳 N ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ))) :=
  let hunit : IsUnit ((algebraMap (𝓞 F) (Localization.Away ((N : ℤ) : 𝓞 F))).comp
      (Int.castRingHom (𝓞 F)) (N : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit ((N : ℤ) : 𝓞 F)
  let baseHom : Localization.Away (N : ℤ) →+* Localization.Away ((N : ℤ) : 𝓞 F) :=
    IsLocalization.Away.lift (N : ℤ) hunit
  pullback.snd (𝒳.scheme ↘ specA F)
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (Localization.Away ((N : ℤ) : 𝓞 F))))) ≫
    Spec.map (CommRingCat.ofHom baseHom)

section LocalizedBase

private theorem localizedBase_finite_etale (F : Type) [Field F] [NumberField F]
    {N : ℤ} (hN : NumberField.discr F ∣ N)
    {A R : Type} [CommRing A] [Algebra ℤ A] [IsLocalization.Away N A]
    [CommRing R] [Algebra (𝓞 F) R] [IsLocalization.Away (algebraMap ℤ (𝓞 F) N) R]
    (f : A →+* R) :
    IsFinite (Spec.map (CommRingCat.ofHom f)) ∧ Etale (Spec.map (CommRingCat.ofHom f)) := by
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  let := f.toAlgebra
  have hf : Module.Finite A R := .of_isLocalization ℤ (𝓞 F) (.powers N)
  have he : Algebra.Etale A R :=
    NumberField.etale_localizationLocalization_of_discr_dvd F (𝓞 F) hN
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hf),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr he)⟩

private theorem smooth_proper_pullback_comp {X S T U : Scheme.{0}}
    (p : X ⟶ S) (g : T ⟶ S) (k : T ⟶ U) (hs : Smooth p) (hp : IsProper p)
    (hf : IsFinite k) (he : Etale k) :
    Smooth (pullback.snd p g ≫ k) ∧ IsProper (pullback.snd p g ≫ k) :=
  ⟨inferInstance, inferInstance⟩

end LocalizedBase

/-- Paper: Complete §B.4.1, p. 610. When `N` is divisible by the discriminant of `F`, the base
`Spec 𝓞_F[1/N] ⟶ Spec ℤ[1/N]` is finite étale, so `Y = 𝒳_{𝓞_F[1/N]}` is smooth and proper over
`Spec ℤ[1/N]`. -/
theorem awayDiscScheme_smooth_and_proper (F : Type) [Field F] [NumberField F]
    (𝒳 : SmoothProjectiveFullLambdaScheme F) (N : ℕ+) (hN : NumberField.discr F ∣ (N : ℤ)) :
    Smooth (awayDiscToSpecZ F 𝒳 N) ∧ IsProper (awayDiscToSpecZ F 𝒳 N) := by
  let f : Localization.Away (N : ℤ) →+* Localization.Away ((N : ℤ) : 𝓞 F) :=
    IsLocalization.Away.lift (N : ℤ)
      (g := (algebraMap (𝓞 F) (Localization.Away ((N : ℤ) : 𝓞 F))).comp (Int.castRingHom (𝓞 F)))
      (IsLocalization.Away.algebraMap_isUnit ((N : ℤ) : 𝓞 F))
  obtain ⟨hf, he⟩ := localizedBase_finite_etale F hN f
  have hp : IsProper (𝒳.scheme ↘ specA F) := 𝒳.projective.isProper
  have hs : Smooth (𝒳.scheme ↘ specA F) := 𝒳.smooth
  exact smooth_proper_pullback_comp (𝒳.scheme ↘ specA F)
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) (Localization.Away ((N : ℤ) : 𝓞 F)))))
    (Spec.map (CommRingCat.ofHom f)) hs hp hf he

-- TODO(later): B:eq:period-etale for awayDiscToSpecZ F X N (Complete pp. 610–611).
-- Take disc(F) ∣ N, ℓ ∤ N, C = ℂ_[ℓ] and primitive compatible ε. Identify
-- completedExt p C LA (periodMapDp p C ε hε), for p = ⟨ℓ, hℓ⟩, on
-- constBaseLift (awayDiscToSpecZ F X N) with RΓ of AΩ on the ℓ-adic completion over 𝓞_C
-- (Definition A.7.6.11 and Lemma A.7.6.12). After inverting μ = [ε] - 1,
-- compare equivariantly for ψ_v with the integral étale cohomology of Y_C.
-- Each ψ_v preserves the F ↪ C summands. After extending the embedding to Ω,
-- the integral ℤ_ℓ pullback extends to A_inf[1/μ]. The ℚ_ℓ pullback extends
-- after also inverting ℓ.

end PeriodRingComparison

/-! ### Section B.4.2: Hodge–Tate weights and the cycle map (Theorem B.4.2.1) -/

section CyclotomicInertia

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (ℓ : ℕ) [Fact ℓ.Prime]

private theorem eq_of_rootOfUnity_reductions {R : Type*} [CommRing R] [IsDomain R]
    (Q : Ideal R) [Q.IsPrime] (n : ℕ) (hn : (n : R) ∉ Q) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hred : Ideal.Quotient.mk Q x = Ideal.Quotient.mk Q y) : x = y := by
  let s := ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)
  have hn0 : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero]; exact Q.zero_mem)
  have hs : Ideal.Quotient.mk Q s ≠ 0 := by
    dsimp only [s]
    simp only [map_sum, map_mul, map_pow, hred, geom_sum₂_self]
    have hunit : IsUnit (Ideal.Quotient.mk Q y) :=
      IsUnit.of_pow_eq_one (by rw [← map_pow, hy, map_one]) hn0
    exact mul_ne_zero
      (by rw [← map_natCast (Ideal.Quotient.mk Q)]; exact Ideal.Quotient.eq_zero_iff_mem.not.mpr hn)
      (pow_ne_zero _ hunit.ne_zero)
  have hprod : s * (x - y) = 0 := by
    rw [geom_sum₂_mul, hx, hy, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left fun h ↦ hs (h ▸ map_zero _))

private theorem cyclotomic_eq_one_on_inertia_away
    (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
    (Q : Ideal (𝓞 Ω)) [hQ : Q.IsPrime] [hQv : Q.LiesOver v.asIdeal] (σ : Gal(Ω/F))
    (hσ : ∀ x : 𝓞 Ω, RingOfIntegers.mapAlgEquiv σ x - x ∈ Q) :
    galoisCyclotomicChar F Ω ℓ σ = 1 := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hℓ : (ℓ : 𝓞 Ω) ∉ Q := by
    intro h
    have cover := Ideal.under_under (A := ℤ) (B := 𝓞 F) Q
    rw [← hQv.over] at cover
    apply hv
    rw [Ideal.liesOver_iff, cover, ← Ideal.liesOver_iff]
    exact (Ideal.liesOver_span_iff hQ.ne_top hp).mpr (by
      simpa only [eq_intCast, Int.cast_natCast] using h)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero (ℓ : Ω) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
  let g := MulSemiringAction.toRingAut Gal(Ω/F) Ω σ
  have hχ : cyclotomicCharacter Ω ℓ g = 1 := by
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero => exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    | succ n =>
      let m := ℓ ^ n.succ
      have hp' : ℓ.Prime := Fact.out
      have hm : 1 < m := one_lt_pow₀ hp'.one_lt (Nat.succ_ne_zero n)
      have hmQ : (m : 𝓞 Ω) ∉ Q := by
        rw [Nat.cast_pow]
        exact fun h ↦ hℓ (hQ.mem_of_pow_mem _ h)
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
      let x : 𝓞 Ω := ⟨ζ, hζ.isIntegral (zero_lt_one.trans hm)⟩
      let y : 𝓞 Ω := RingOfIntegers.mapAlgEquiv σ x
      have hx : x ^ m = 1 := Subtype.ext hζ.pow_eq_one
      have hy : y ^ m = 1 := by rw [← map_pow, hx, map_one]
      have hred : Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q x :=
        Ideal.Quotient.eq.mpr (hσ x)
      have hfix : g ζ = ζ := congrArg Subtype.val
        (eq_of_rootOfUnity_reductions Q m hmQ hy hx hred)
      have hspec := cyclotomicCharacter.spec ℓ g ζ hζ.pow_eq_one
      have : Fact (1 < m) := ⟨hm⟩
      have : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
      rw [hfix] at hspec
      apply ZMod.val_injective m
      rw [Units.val_one, map_one, ZMod.val_one]
      exact hζ.pow_inj (ZMod.val_lt _) hm (hspec.symm.trans (pow_one ζ).symm)
  rw [galoisCyclotomicChar, MonoidHom.comp_apply, MonoidHom.comp_apply, hχ, map_one]

end CyclotomicInertia

section HodgeWeightHelpers

open Cardinal in
open scoped Cardinal in
private theorem padicCoefficientEmbedsInComplex (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type) [Field L] [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L] :
    Nonempty (L →+* ℂ) := by
  have hupper : #ℚ_[ℓ] ≤ 𝔠 := calc
    #ℚ_[ℓ] ≤ #(PadicSeq ℓ) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by
      rw [mk_arrow, lift_id, lift_id, mk_eq_aleph0 ℚ, mk_nat, aleph0_power_aleph0]
  have hpadic : #ℚ_[ℓ] = 𝔠 :=
    hupper.antisymm (continuum_le_cardinal_of_nontriviallyNormedField _)
  have hL : #(AlgebraicClosure L) = 𝔠 := by
    apply le_antisymm
    · have h := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (AlgebraicClosure L)
      simpa only [hpadic, max_eq_left aleph0_le_continuum] using h
    · exact continuum_le_cardinal_of_module ℚ_[ℓ] _
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure L ≃ ℂ) :=
    Cardinal.eq.mp (hL.trans Cardinal.mk_complex.symm)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  have hbig : ℵ₀ < #(AlgebraicClosure L) := by rw [hL]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨j⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    hbig ⟨e⟩
  exact ⟨j.toRingHom.comp (algebraMap L (AlgebraicClosure L))⟩

private theorem exists_prime_over_rational_prime (F : Type) [Field F] [NumberField F]
    (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal := hpI.isMaximal_span_singleton
  obtain ⟨Q, hQ, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F)
    (Ideal.span {(p : ℤ)})
  refine ⟨⟨Q, hQ.isPrime, ?_⟩, hQl⟩
  rintro rfl
  have h := hQl.over
  rw [Ideal.under_bot, Ideal.span_singleton_eq_bot] at h
  exact hpI.ne_zero h

end HodgeWeightHelpers

/-! ### Characters whose infinity type is a power of the norm -/

section NormInfinityType

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[ℓ] L]

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. The quotient `ψ · χ_ℓ^s` of a character
`ψ : Gal(Ω/F) → Lˣ` by the Tate power `χ_ℓ^{-s}`. -/
@[expose] def tatePowerQuotient (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*} [NormedField L] [NormedAlgebra ℚ_[ℓ] L]
    (ψ : Gal(Ω/F) →* Lˣ) (s : ℤ) : Gal(Ω/F) →* Lˣ :=
  ψ * ((Units.map (algebraMap ℚ_[ℓ] L).toMonoidHom).comp
    ((zpowGroupHom s).comp (galoisCyclotomicChar F Ω ℓ)))

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. The value of `ψ · χ_ℓ^s` at `σ`. -/
theorem tatePowerQuotient_apply (ψ : Gal(Ω/F) →* Lˣ) (s : ℤ) (σ : Gal(Ω/F)) :
    (tatePowerQuotient F Ω ℓ ψ s σ : L) =
      (ψ σ : L) * algebraMap ℚ_[ℓ] L ((galoisCyclotomicChar F Ω ℓ σ ^ s : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) := by
  rfl

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. If a continuous character `ψ` has the `s`-th
power of the norm as infinity type, its quotient by the Tate power factors through a ray class
group: for some finite modulus `𝔪`, `ψ · χ_ℓ^s` is trivial on the Galois group of the ray class
field of `𝔪` and all real places. -/
theorem HasNormInfinityType.exists_rayClassField_le_ker {ψ : Gal(Ω/F) →* Lˣ} {s : ℤ}
    (hcont : Continuous fun σ : Gal(Ω/F) ↦ (ψ σ : L)) (h : HasNormInfinityType F Ω ψ s) :
    ∃ 𝔪 : (Ideal (𝓞 F))⁰,
      (rayClassField F Ω 𝔪 Set.univ).fixingSubgroup ≤ (tatePowerQuotient F Ω ℓ ψ s).ker := by
  obtain ⟨𝔪, Φ, hΦ, hray⟩ := h
  refine ⟨𝔪, fun g hg ↦ ?_⟩
  let ε := tatePowerQuotient F Ω ℓ ψ s
  have hε : Continuous fun σ : Gal(Ω/F) ↦ (ε σ : L) :=
    hcont.mul ((continuous_algebraMap ℚ_[ℓ] L).comp
      (galoisCyclotomicChar_pow_continuous F Ω ℓ s))
  by_contra hne
  have hgε : (ε g : L) ≠ 1 := fun h1 ↦ hne (MonoidHom.mem_ker.mpr (Units.ext h1))
  -- The inequality persists on a coset of the Galois group of a finite normal extension.
  have hW : IsOpen {τ : Gal(Ω/F) | (ε (g * τ) : L) ≠ 1} :=
    isOpen_ne_fun (hε.comp (continuous_const_mul g)) continuous_const
  obtain ⟨E₀, hE₀, hnormal, hEW⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω _).mp
    (hW.mem_nhds (show (ε (g * 1) : L) ≠ 1 by rwa [mul_one]))
  let H := rayClassField F Ω 𝔪 Set.univ
  have : FiniteDimensional F H := (rayClassField_spec F Ω 𝔪 Set.univ).1
  have : IsAbelianGalois F H := (rayClassField_spec F Ω 𝔪 Set.univ).2.1
  have : IsGalois F E₀ := {}
  let E := H ⊔ E₀
  have hℓ : (ℓ : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨v, Q, σ, hv, hQ, hover, hf, hk⟩ := periodic_frobenius E g
    ((Ideal.finite_factors (nonZeroDivisors.coe_ne_zero 𝔪)).union
      (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hℓ)))
  have hv𝔪 : ¬ v.asIdeal ∣ 𝔪.val := fun h ↦ hv (Or.inl h)
  have hvℓ : ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := fun h ↦
    hv (Or.inr (Ideal.dvd_span_singleton.mpr (by
      simpa only [eq_intCast, Int.cast_natCast] using
        (Ideal.liesOver_span_iff v.isPrime.ne_top
          (Nat.prime_iff_prime_int.mp Fact.out)).mp h)))
  have hσH : σ ∈ H.fixingSubgroup := by
    have h := IntermediateField.fixingSubgroup_antitone (show H ≤ E from le_sup_left) hk
    simpa only [mul_inv_cancel_left] using H.fixingSubgroup.mul_mem hg h
  -- The prime `v` is trivial in the ray class group, so its norm computes the value of `ψ`.
  have hprinc : IsRayPrincipal 𝔪 (Set.univ : Set {τ : InfinitePlace F // τ.IsReal})
      (FractionalIdeal.mk0 F (primeIdeal v)) := by
    obtain ⟨hker, hact⟩ := (existsUnique_deligneRibetGaloisHom F Ω 𝔪 Set.univ).exists.choose_spec
    have h := hact v hv𝔪 Q hQ hover σ hf
    rw [MonoidHom.mem_ker.mp (hker.symm ▸ hσH), Units.val_one] at h
    obtain ⟨D, J, a', b', -, hD, hI, ha, hb, hr⟩ :=
      (DeligneRibet.mk_eq_mk_iff 𝔪 Set.univ _ _).mp (h.symm.trans (map_one _).symm)
    obtain rfl : D = 1 := Subtype.ext (by
      rw [hD, OneMemClass.coe_one, Ideal.one_eq_top, top_sup_eq])
    rw [one_mul] at hI ha hb
    rw [← hb, map_one, div_one, ← ha, ← hI] at hr
    exact hr
  have hgeom : IsGeomFrobAt F Ω v Q σ⁻¹ := ⟨hQ, hover, by rwa [inv_inv]⟩
  have hψσ : (ψ σ⁻¹ : L) = (Ideal.absNorm v.asIdeal : L) ^ s :=
    (hΦ v hv𝔪 Q σ⁻¹ hgeom).trans (hray (primeIdeal v) hprinc)
  have hχ := galoisCyclotomicChar_geomFrob F Ω ℓ v hvℓ Q σ⁻¹ hgeom
  have hq : (Ideal.absNorm v.asIdeal : L) ≠ 0 := by
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hεσ : ε σ⁻¹ = 1 := by
    refine Units.ext ((tatePowerQuotient_apply ψ s σ⁻¹).trans ?_)
    have hχs : ((galoisCyclotomicChar F Ω ℓ σ⁻¹ ^ s : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) =
        (Ideal.absNorm v.asIdeal : ℚ_[ℓ]) ^ (-s) := by
      rw [← hχ, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, neg_one_mul, neg_neg]
    rw [hψσ, hχs, map_zpow₀, map_natCast, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, Units.val_one]
  have hmem : (ε (g * (g⁻¹ * σ)) : L) ≠ 1 :=
    hEW (IntermediateField.fixingSubgroup_antitone (show E₀ ≤ E from le_sup_right) hk)
  rw [mul_inv_cancel_left] at hmem
  exact hmem (by rw [← inv_inv σ, map_inv, hεσ, inv_one, Units.val_one])

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. A continuous character whose infinity type is
the `s`-th power of the norm differs from the Tate power `χ_ℓ^{-s}` by a character of finite
order, since the quotient factors through a finite ray class group. -/
theorem HasNormInfinityType.tatePowerQuotient_finiteOrder {ψ : Gal(Ω/F) →* Lˣ} {s : ℤ}
    (hcont : Continuous fun σ : Gal(Ω/F) ↦ (ψ σ : L)) (h : HasNormInfinityType F Ω ψ s) :
    ∃ n : ℕ, 0 < n ∧ ∀ σ : Gal(Ω/F), tatePowerQuotient F Ω ℓ ψ s σ ^ n = 1 := by
  obtain ⟨𝔪, h𝔪⟩ := h.exists_rayClassField_le_ker (ℓ := ℓ) hcont
  let H := rayClassField F Ω 𝔪 Set.univ
  have : FiniteDimensional F H := (rayClassField_spec F Ω 𝔪 Set.univ).1
  have : IsAbelianGalois F H := (rayClassField_spec F Ω 𝔪 Set.univ).2.1
  refine ⟨Nat.card Gal(H/F), Nat.card_pos, fun σ ↦ ?_⟩
  rw [← map_pow]
  refine MonoidHom.mem_ker.mp (h𝔪 ?_)
  rw [← H.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
  exact pow_card_eq_one'

/-- Paper: Complete Theorem B.4.2.1, proof, p. 611. When `F` contains no CM subfield, any
continuous abelian `ℚ_ℓ`-representation of `Gal(Ω/F)` that is de Rham at all `w ∣ ℓ` has, over a
finite extension `L / ℚ_ℓ`, character constituents `ε_j · χ_ℓ^{-s_j}` with each `ε_j` of finite
order and each `s_j ∈ ℤ`, realizing the Hodge–Tate weight multiplicities at every `w ∣ ℓ`.
Local algebraicity and the theorem of Weil and Artin are the inputs in `PadicHodgeTheory`. The
finite order of `ε_j` is derived from them. -/
theorem PadicHodgeTheory.abelian_deRham_noCM_constituents (PHT : PadicHodgeTheory F Ω ℓ)
    (hnoCM : ¬ ContainsCMSubfield F) (ρ : LAdicGaloisRep F Ω ℓ) (hab : IsAbelianRep ρ)
    (hdR : ∀ (w : HeightOneSpectrum (𝓞 F)) (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})),
      PHT.IsDeRhamAt w hw ρ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[ℓ] L) (_ : FiniteDimensional ℚ_[ℓ] L)
      (s : Fin (Module.finrank ℚ_[ℓ] ρ.carrier) → ℤ)
      (ε : Fin (Module.finrank ℚ_[ℓ] ρ.carrier) → (Gal(Ω/F) →* Lˣ)),
      (∀ j, ∃ n : ℕ, 0 < n ∧ ∀ σ : Gal(Ω/F), (ε j σ) ^ n = 1) ∧
      (∀ σ : Gal(Ω/F),
        (LinearMap.charpoly (ρ.action σ).toLinearMap).map (algebraMap ℚ_[ℓ] L) =
          ∏ j : Fin (Module.finrank ℚ_[ℓ] ρ.carrier),
            (Polynomial.X - Polynomial.C
              ((ε j σ : L) *
                algebraMap ℚ_[ℓ] L
                  ((galoisCyclotomicChar F Ω ℓ σ ^ (-(s j)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ])))) ∧
      (∀ (w : HeightOneSpectrum (𝓞 F)) (hw : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}))
        (k : ℤ), PHT.htWeightMult w hw ρ k = (Finset.univ.filter fun j ↦ s j = k).card) := by
  obtain ⟨L, _, _, hL, s, ψ, hcont, hinf, hchar, hweights⟩ :=
    PHT.abelian_deRham_noCM_normInfinityType hnoCM ρ hab hdR
  refine ⟨L, inferInstance, inferInstance, hL, s, fun j ↦ tatePowerQuotient F Ω ℓ (ψ j) (s j),
    fun j ↦ (hinf j).tatePowerQuotient_finiteOrder (hcont j), fun σ ↦ (hchar σ).trans ?_, hweights⟩
  refine Finset.prod_congr rfl fun j _ ↦ congrArg (Polynomial.X - Polynomial.C ·) ?_
  rw [tatePowerQuotient_apply, mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, map_one, mul_one]

end NormInfinityType

section HodgeTateAndCycles

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611 (first assertion, Hodge numbers).
Under the comparison and character-theoretic inputs in `PadicHodgeTheory` and
`CohomologyRealization`, with the identifications in `RealizesB4`, the geometric generic fibre
`V = 𝒳_{F̄}` has diagonal Hodge numbers when `F` contains no CM subfield.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem diagonalHodgeNumbers_of_noCMSubfield {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles)
    (hnoCM : ¬ ContainsCMSubfield F) :
    coh.HasDiagonalHodgeNumbers := by
  classical
  intro a b hab
  let i := a + b
  let ρ := coh.etaleCoh i
  obtain ⟨L, _, _, _, s, ε, hε, hchar, hweights⟩ :=
    PHT.abelian_deRham_noCM_constituents hnoCM ρ
      (etaleCoh_galoisAction_abelian F Ω ℓ coh _hc i)
      (fun w hw ↦ PHT.crystalline_imp_deRham w hw ρ (coh.crystalline_at_ell i w hw))
  obtain ⟨j⟩ := padicCoefficientEmbedsInComplex ℓ L
  obtain ⟨σ, v, Q, hv, hσ⟩ := (chebotarev_geomFrob_dense F Ω ℓ).nonempty
  let q := Ideal.absNorm v.asIdeal
  have hq : 1 < q := by
    have hpos := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have hne : q ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    exact lt_of_le_of_ne hpos hne.symm
  have hψ := etaleCoh_psiPullback_eq_geomFrob F Ω ℓ coh _hc i v hv Q σ hσ
  have hpure : IsPureOfWeight q i (ρ.action σ).toLinearMap :=
    hψ ▸ etaleCoh_psiPullback_pure F Ω ℓ coh _hc i v hv
  have hχ := galoisCyclotomicChar_geomFrob F Ω ℓ v hv Q σ hσ
  have hs (k : Fin (Module.finrank ℚ_[ℓ] ρ.carrier)) : (s k : ℝ) = (i : ℝ) / 2 := by
    let c : ℚ_[ℓ] := ((galoisCyclotomicChar F Ω ℓ σ ^ (-(s k)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ])
    let z := j ((ε k σ : L) * algebraMap ℚ_[ℓ] L c)
    have hz : ((LinearMap.charpoly (ρ.action σ).toLinearMap).map
        (j.comp (algebraMap ℚ_[ℓ] L))).IsRoot z := by
      rw [← Polynomial.map_map, hchar σ, Polynomial.map_prod, Polynomial.isRoot_prod]
      exact ⟨k, Finset.mem_univ _, by
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, z, c]⟩
    have hnorm := hpure (j.comp (algebraMap ℚ_[ℓ] L)) z hz
    obtain ⟨n, hn, hnε⟩ := hε k
    have hnormε : ‖j (ε k σ : L)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hnε σ, Units.val_one, map_one]) hn.ne'
    have hc : c = (q : ℚ_[ℓ]) ^ s k := by
      rw [← hχ, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, neg_mul, one_mul]
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    apply (Real.rpow_right_inj (zero_lt_one.trans hq') hq'.ne').mp
    simpa only [z, hc, map_mul, Complex.norm_mul, hnormε, one_mul, map_zpow₀,
      map_natCast, Complex.norm_zpow, Complex.norm_natCast, Real.rpow_intCast] using hnorm
  obtain ⟨w, hw⟩ := exists_prime_over_rational_prime F ℓ Fact.out
  have hweight := coh.htWeightMult_eq_hodgeNumber i w hw (a : ℤ)
  rw [ite_eq_left (by exact ⟨by omega, by dsimp only [i]; omega⟩), Int.toNat_natCast,
    Nat.add_sub_cancel_left, hweights] at hweight
  rw [← hweight]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ hab ?_)
  have heq := hs k
  rw [hk, Int.cast_natCast, Nat.cast_add] at heq
  exact_mod_cast (show (a : ℝ) = b by linarith)

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611. Given the joint geometric inputs
for the chosen functor and embedding, the coherent cohomology `H^b(V_ℂ, Ω^a)` vanishes
for `a ≠ b` when `F` has no CM subfield.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem hodge_vanishing_of_jointInputs (F Ω : Type) [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (ℓ : ℕ) [Fact ℓ.Prime] (ι : Ω →+* ℂ)
    (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]) (hJ : JointGeometricInputs F Ω ℓ ι H)
    (hnoCM : ¬ ContainsCMSubfield F) (X : SmoothProjectiveFullLambdaScheme F) (a b : ℕ)
    (hab : a ≠ b) :
    let p := complexGenericFiberMap F Ω X ι
    Subsingleton ((ModuleCat.restrictScalars.{0}
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop).hom).obj
      (((Stacks.Cohomology.sectionsFunctor _ ⊤).rightDerived b).obj
        (p.relativeDifferentialForms (a : ℤ)))) := by
  obtain ⟨PHT, hPHT⟩ := hJ
  obtain ⟨coh, cycles, ⟨hc⟩⟩ := hPHT X
  obtain ⟨hfinite, hdim⟩ := hc.hodge a b
  exact Module.finrank_zero_iff.mp
    (hdim.symm.trans (diagonalHodgeNumbers_of_noCMSubfield F Ω ℓ coh hc hnoCM a b hab))

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611. Unconditional form of the diagonal Hodge
statement: for a number field `F` with no CM subfield and `X` a smooth projective full-`Λ`-scheme over
`F`, the coherent cohomology `H^b(V_ℂ, Ω^a)` vanishes for `a ≠ b`. Same conclusion as
`hodge_vanishing_of_jointInputs`, without the auxiliary prime `ℓ`, the cohomology theory `H`, or the
joint geometric inputs `hJ`.
Forward proof: the geometric inputs of `JointGeometricInputs` are supplied by the paper's proof
(Proposition B.4.1.1 and the `ℓ`-adic comparison theorems); this statement is derived from
`hodge_vanishing_of_jointInputs` once they are available. -/
theorem hodge_vanishing_of_noCMSubfield (F Ω : Type) [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (ι : Ω →+* ℂ)
    (hnoCM : ¬ ContainsCMSubfield F) (X : SmoothProjectiveFullLambdaScheme F) (a b : ℕ)
    (hab : a ≠ b) :
    let p := complexGenericFiberMap F Ω X ι
    Subsingleton ((ModuleCat.restrictScalars.{0}
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop).hom).obj
      (((Stacks.Cohomology.sectionsFunctor _ ⊤).rightDerived b).obj
        (p.relativeDifferentialForms (a : ℤ)))) := by
  sorry

section OddDegree

private theorem odd_betti_finrank_eq_zero {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    (hdiag : coh.HasDiagonalHodgeNumbers) (r : ℕ) :
    Module.finrank ℚ (coh.bettiCoh (2 * r + 1)) = 0 := by
  rw [← (coh.sum_hodgeNumber_eq_betti_finrank (2 * r + 1)).1]
  refine Finset.sum_eq_zero fun a ha ↦ hdiag a (2 * r + 1 - a) ?_
  have ha' := Finset.mem_range.mp ha
  omega

private theorem odd_etale_subsingleton {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    (hdiag : coh.HasDiagonalHodgeNumbers) (r : ℕ) :
    Subsingleton (coh.etaleCoh (2 * r + 1)).carrier :=
  Module.finrank_zero_iff.mp ((coh.sum_hodgeNumber_eq_betti_finrank (2 * r + 1)).2.symm.trans
    (odd_betti_finrank_eq_zero F Ω ℓ coh hdiag r))

end OddDegree

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611 (first assertion, odd degrees).
With the character-theoretic, purity, and geometric comparison inputs in `PadicHodgeTheory`,
`CohomologyRealization`, and `RealizesB4`, if `F` contains no CM subfield, then
`V_ℓ^{2r+1} = 0` for all `r : ℕ`.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem oddEtaleCoh_subsingleton_of_noCMSubfield {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles)
    (hnoCM : ¬ ContainsCMSubfield F) (r : ℕ) :
    Subsingleton (coh.etaleCoh (2 * r + 1)).carrier := by
  exact odd_etale_subsingleton F Ω ℓ coh
    (diagonalHodgeNumbers_of_noCMSubfield F Ω ℓ coh _hc hnoCM) r

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611 (second assertion).
Over any number field `F`, if `V` has diagonal Hodge numbers, then the Galois action on the Tate
twist `V_ℓ^{2r}(r) = H^{2r}_ét(V, ℚ_ℓ(r))` factors through the narrow ideal class group
`Cl^+(F)`, given the local and geometric inputs in `PadicHodgeTheory`, `CohomologyRealization`,
and `RealizesB4`.
Deviation: stated over the accepted stand-in `CohomologyRealization` (with `RealizesB4`) for the
printed `ℓ`-adic étale cohomology `H^i_ét(V, ℚ_ℓ)` and its Galois, specialization, purity, and
`p`-adic Hodge comparison interfaces, which supplies those representations and comparisons as
bundled inputs. -/
theorem evenTwistedEtaleCoh_factorsThrough_narrowClassGroup {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles)
    (hdiag : coh.HasDiagonalHodgeNumbers) (r : ℕ) :
    FactorsThroughNarrowClassGroup F Ω ((coh.etaleCoh (2 * r)).twist r) := by
  let ρ := coh.etaleCoh (2 * r)
  refine globalCFT_unramified_abelian_factorsThrough_narrowClassGroup F Ω (ρ.twist r) ?_ ?_
  · have hab : IsAbelianRep ρ := etaleCoh_galoisAction_abelian F Ω ℓ coh _hc (2 * r)
    intro σ τ
    rw [← map_mul, ← map_mul]
    apply LinearEquiv.ext
    intro x
    refine (ρ.twist_action_apply r (σ * τ) x).trans
      (Eq.trans ?_ (ρ.twist_action_apply r (τ * σ) x).symm)
    rw [map_mul, map_mul, map_mul, map_mul, hab σ τ,
      mul_comm (galoisCyclotomicChar F Ω ℓ σ)]
  · intro v
    by_cases hv : v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})
    · have hcrys := coh.crystalline_at_ell (2 * r) v hv
      apply PHT.crystalline_weight_zero_unramified v hv _
        (PHT.crystalline_twist v hv ρ r hcrys)
      intro k hk
      rw [PHT.htWeightMult_twist v hv ρ r k (PHT.crystalline_imp_deRham v hv ρ hcrys),
        coh.htWeightMult_eq_hodgeNumber]
      split
      · rename_i h
        apply hdiag
        omega
      · rfl
    · intro Q hQ hQv σ hσ
      have hχ := cyclotomic_eq_one_on_inertia_away F Ω ℓ v hv Q σ hσ
      have h : ρ.action σ = 1 := coh.unramified_away_from_ell (2 * r) v hv Q hQ hQv σ hσ
      apply LinearEquiv.ext
      intro x
      refine (ρ.twist_action_apply r σ x).trans ?_
      rw [hχ, one_zpow, Units.val_one, one_smul, h]
      rfl

/-- Paper: Complete Theorem B.4.2.1 (`B:thm:hodge`), p. 611 (third assertion).
Given the local theory and geometric comparisons in `PadicHodgeTheory`, `CohomologyRealization`,
and `RealizesB4`, assume that `V` has diagonal Hodge numbers and the rational Tate conjecture
over the narrow Hilbert class field `F^+` holds in every codimension. Then odd Betti cohomology
vanishes and `cl_B^r : CH^r(𝒳_{F^+})_ℚ → H^{2r}_B(V_ℂ, ℚ)` is surjective for every `r`.
Deviation: stated over the accepted stand-ins `CohomologyRealization` and `GeometricCycleClasses`
(with `RealizesB4`) for the printed `ℓ`-adic étale cohomology and Betti/`ℓ`-adic cycle class maps
`cl_B^r`, `cl_ℓ^r`, which supply the cohomology/comparison interfaces and normalized cycle-class
maps as bundled inputs. -/
theorem bettiCoh_spanned_by_cycles_over_narrowHilbert {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles)
    (hdiag : coh.HasDiagonalHodgeNumbers)
    (htate : coh.RationalTateConjectureOverNarrowHilbert) :
    (∀ r : ℕ, Subsingleton (coh.bettiCoh (2 * r + 1))) ∧
    (∀ r : ℕ, Function.Surjective (coh.cycleMapBetti (narrowHilbertClassField F Ω) r)) := by
  refine ⟨fun r ↦ Module.finrank_zero_iff.mp (odd_betti_finrank_eq_zero F Ω ℓ coh hdiag r),
    fun r ↦ (LinearMap.baseChange_surjective_iff ℚ _ (A := ℚ_[ℓ])).mp ?_⟩
  let K := narrowHilbertClassField F Ω
  let W := (coh.etaleCoh (2 * r)).twist r
  let e := coh.bettiEtaleIso (2 * r)
  let b := (coh.cycleMapBetti K r).baseChange ℚ_[ℓ]
  have hker : K.fixingSubgroup ≤ W.action.ker :=
    (factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker F Ω W).mp
      (evenTwistedEtaleCoh_factorsThrough_narrowClassGroup F Ω ℓ coh _hc hdiag r)
  let incl := (W.fixedSubspace K.fixingSubgroup).subtype
  have hsurj : Function.Surjective incl := by
    intro x
    exact ⟨⟨x, (W.mem_fixedSubspace_iff _ x).mpr fun σ hσ ↦
      DFunLike.congr_fun (MonoidHom.mem_ker.mp (hker hσ)) x⟩, rfl⟩
  have heq : e.toLinearMap.comp b = incl.comp (coh.cycleMapEtale r) := by
    refine LinearMap.ext fun t ↦ TensorProduct.inductionOn
      (motive := fun u ↦ (e.toLinearMap.comp b) u = (incl.comp (coh.cycleMapEtale r)) u) t ?_ ?_
    · intro a z
      have ht : a ⊗ₜ[ℚ] z = a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_smul, map_smul]
      simp only [LinearMap.comp_apply, b, LinearMap.baseChange_tmul,
        LinearEquiv.coe_toLinearMap]
      exact congrArg (a • ·) (coh.bettiEtale_cycleMap_compat r z)
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
      rfl
  have h := hsurj.comp (htate r)
  rw [← LinearMap.coe_comp, ← heq] at h
  intro y
  obtain ⟨x, hx⟩ := h (e y)
  exact ⟨x, e.injective hx⟩

/-- Paper: Complete §B.4.2, remark after Theorem B.4.2.1, p. 612.
Under the diagonality assumption, on `G_{F^+} = Gal(F̄/F^+)` the untwisted Galois representation in
even degree `2r` is scalar with character `χ_ℓ^{-r}` and odd degrees vanish. The statement
formalizes the scalar action used for the paper’s connected Zariski closure bound.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties; accepted stand-in `GeometricCycleClasses` (`Masullo.AppendixB.GeometricCycleClasses`, Ruling C) axiomatizing algebraic cycle classes and their compatibility with the rational realizations rather than constructing cycle-class maps natively. -/
theorem untwisted_action_scalar_on_narrowHilbert {PHT : PadicHodgeTheory F Ω ℓ}
    {𝒳 : SmoothProjectiveFullLambdaScheme F}
    (coh : CohomologyRealization F Ω ℓ PHT 𝒳)
    {ι : Ω →+* ℂ} {H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]}
    {cycles : GeometricCycleClasses F Ω ℓ 𝒳 ι H}
    (_hc : RealizesB4 F Ω ℓ coh ι H cycles)
    (hdiag : coh.HasDiagonalHodgeNumbers) :
    (∀ r : ℕ, Subsingleton (coh.etaleCoh (2 * r + 1)).carrier) ∧
    (∀ (r : ℕ) (σ : Gal(Ω/F)), σ ∈ (narrowHilbertClassField F Ω).fixingSubgroup →
      ∀ x : (coh.etaleCoh (2 * r)).carrier,
        (coh.etaleCoh (2 * r)).action σ x =
          ((galoisCyclotomicChar F Ω ℓ σ ^ (-(r : ℤ)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • x) := by
  refine ⟨odd_etale_subsingleton F Ω ℓ coh hdiag, fun r σ hσ x ↦ ?_⟩
  let ρ := coh.etaleCoh (2 * r)
  have hker := (factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker F Ω
    (ρ.twist r)).mp (evenTwistedEtaleCoh_factorsThrough_narrowClassGroup F Ω ℓ coh _hc hdiag r)
  have hfix : (ρ.twist (r : ℤ)).action σ x = x :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp (hker hσ)) x
  have hsmul := (ρ.twist_action_apply (r : ℤ) σ x).symm.trans hfix
  let c := galoisCyclotomicChar F Ω ℓ σ
  calc
    ρ.action σ x = ((c ^ (-(r : ℤ)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) •
        (((c ^ (r : ℤ) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • ρ.action σ x) := by
      rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    _ = ((c ^ (-(r : ℤ)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • x := congrArg (_ • ·) hsmul

-- TODO(later): formalize the identity component of the algebraic Zariski closure on the
-- finite direct sum through degree 2d. The finite-index subgroup acts through the
-- one-dimensional algebraic torus t ↦ ⨁_r t⁻ʳ · id, so this component has dimension ≤ 1.

end HodgeTateAndCycles

/-! ### Examples B.4.2.2 and B.4.2.3 -/

section Examples

/-- Paper: Complete Example B.4.2.2, p. 612. The real quadratic field `ℚ(√2)` inside `ℚ̄`,
canonically defined by adjoining all square roots of `2`. -/
@[expose] def realQuadraticTwo : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ { α : AlgebraicClosure ℚ | α ^ 2 = 2 }

section QuadraticGeneration

private theorem realQuadraticTwo_eq_adjoin {α : AlgebraicClosure ℚ} (hα : α ^ 2 = 2) :
    realQuadraticTwo = IntermediateField.adjoin ℚ {α} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro β hβ
    have hβ' : β ^ 2 = 2 := hβ
    have hm := IntermediateField.mem_adjoin_simple_self ℚ α
    rcases eq_or_eq_neg_of_sq_eq_sq β α (hβ'.trans hα.symm) with rfl | rfl
    · exact hm
    · exact neg_mem hm
  · exact IntermediateField.adjoin_le_iff.mpr fun β hβ ↦
      IntermediateField.subset_adjoin ℚ _ ((Set.mem_singleton_iff.mp hβ).symm ▸ hα)

end QuadraticGeneration

/-- Paper: Complete Example B.4.2.2, p. 612. `ℚ(√2)` is a number field (of degree `2` over `ℚ`). -/
theorem realQuadraticTwo_numberField : NumberField realQuadraticTwo := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  rw [realQuadraticTwo_eq_adjoin hα]
  have := IntermediateField.adjoin.finiteDimensional (IsAlgebraic.isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α))
  exact NumberField.of_module_finite ℚ _

/-- Paper: Complete Example B.4.2.2, p. 612. The extension `ℚ(√2)/ℚ` has degree two. -/
theorem realQuadraticTwo_degree : Module.finrank ℚ realQuadraticTwo = 2 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  rw [realQuadraticTwo_eq_adjoin hα]
  apply TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (a := (2 : ℚ))
  · rwa [map_ofNat]
  · exact not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)

section QuadraticArithmetic

private theorem realQuadraticTwo_integralGenerator :
    ∃ a : 𝓞 realQuadraticTwo, a ^ 2 = 2 ∧
      minpoly ℤ a = Polynomial.X ^ 2 - Polynomial.C 2 ∧
      IntermediateField.adjoin ℚ {(a : realQuadraticTwo)} = ⊤ := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  let x : realQuadraticTwo := ⟨α, IntermediateField.subset_adjoin ℚ _ hα⟩
  have hx : x ^ 2 = algebraMap ℤ realQuadraticTwo (2 : ℤ) := by
    rw [map_ofNat]
    exact Subtype.ext hα
  let a := NumberField.integralSqrt hx
  have hax : (a : realQuadraticTwo) = x := NumberField.algebraMap_integralSqrt hx
  refine ⟨a, (NumberField.integralSqrt_sq hx).trans (map_ofNat _ 2),
    NumberField.minpoly_integralSqrt hx
      (not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)), ?_⟩
  apply IntermediateField.map_injective realQuadraticTwo.val
  rw [hax, IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
    IntermediateField.fieldRange_val]
  exact (realQuadraticTwo_eq_adjoin hα).symm

private theorem quadratic_unit_signature_injective {F : Type} [Field F] [NumberField F]
    (a : 𝓞 F) (ha : a ^ 2 = 2) (hgen : IntermediateField.adjoin ℚ {(a : F)} = ⊤)
    (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) = 1 + a) :
    Function.Injective (unitSignHom (F := F) Set.univ u) := by
  let S : Set {τ : InfinitePlace F // τ.IsReal} := Set.univ
  let sign := unitSignHom (F := F) S
  intro τ τ' h
  let f := InfinitePlace.embedding_of_isReal τ.val.property
  let g := InfinitePlace.embedding_of_isReal τ'.val.property
  have hsa : (a : F) ^ 2 = 2 := by
    rw [← map_pow, ha, map_ofNat]
  have hf : f (a : F) ^ 2 = 2 := by rw [← map_pow, hsa, map_ofNat]
  have hg : g (a : F) ^ 2 = 2 := by rw [← map_pow, hsa, map_ofNat]
  have hpos (w : S) : sign u w = 1 ↔
      0 < 1 + InfinitePlace.embedding_of_isReal w.val.property (a : F) := by
    rw [← Units.val_eq_one]
    have hval : (sign u w : SignType) =
        SignType.sign (InfinitePlace.embedding_of_isReal w.val.property ((u : 𝓞 F) : F)) := rfl
    have hsum : ((1 + a : 𝓞 F) : F) = 1 + (a : F) :=
      ((algebraMap (𝓞 F) F).map_add 1 a).trans (by rw [map_one])
    rw [hval, sign_eq_one_iff, hu, hsum, map_add, map_one]
  have hfg : f (a : F) = g (a : F) := by
    have hiff := (hpos τ).symm.trans (h ▸ hpos τ')
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hf.trans hg.symm) with heq | hneg
    · exact heq
    · have hfpos : 0 < 1 + f (a : F) ↔ 0 < f (a : F) := by
        constructor <;> intro hh <;> nlinarith
      have hgpos : 0 < 1 + g (a : F) ↔ 0 < g (a : F) := by
        constructor <;> intro hh <;> nlinarith
      have hsame : 0 < f (a : F) ↔ 0 < g (a : F) := hfpos.symm.trans (hiff.trans hgpos)
      by_cases hh : 0 < f (a : F)
      · nlinarith [hsame.mp hh]
      · have hh' := fun hp ↦ hh (hsame.mpr hp)
        have hx0 : f (a : F) = 0 := by linarith [le_of_not_gt hh, le_of_not_gt hh']
        rw [hx0, zero_pow (by decide)] at hf
        norm_num at hf
  have heq : f = g := by
    apply RingHom.ext
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ {(a : F)} := by rw [hgen]; exact trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.mp hx]
    | algebraMap q => rw [eq_ratCast, map_ratCast, map_ratCast]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  apply Subtype.ext
  apply Subtype.ext
  apply InfinitePlace.embedding_injective F
  ext x
  rw [← InfinitePlace.embedding_of_isReal_apply τ.val.property x,
    ← InfinitePlace.embedding_of_isReal_apply τ'.val.property x]
  exact congrArg Complex.ofReal (DFunLike.congr_fun heq x)

private theorem quadratic_signatures_generate {F : Type} [Field F] [NumberField F]
    (a : 𝓞 F) (ha : a ^ 2 = 2) (hgen : IntermediateField.adjoin ℚ {(a : F)} = ⊤)
    (hreal : InfinitePlace.nrRealPlaces F = 2)
    (u : (𝓞 F)ˣ) (hu : (u : 𝓞 F) = 1 + a) :
    Subgroup.closure {unitSignHom (F := F) Set.univ (-1), unitSignHom Set.univ u} = ⊤ := by
  classical
  let S : Set {τ : InfinitePlace F // τ.IsReal} := Set.univ
  let sign := unitSignHom (F := F) S
  have hsep : Function.Injective (sign u) :=
    quadratic_unit_signature_injective a ha hgen u hu
  have hneg : sign (-1) = -1 := by
    funext τ
    apply Units.ext
    simp [sign, unitSignHom, modulusSigns]
  have hcard : Fintype.card S = 2 := (Fintype.card_congr (Equiv.Set.univ _)).trans hreal
  let e : Fin 2 ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  have choices : ∀ p f : Fin 2 → SignTypeˣ, p 0 ≠ p 1 →
      f = 1 ∨ f = -1 ∨ f = p ∨ f = -1 * p := by decide
  rw [show unitSignHom (F := F) Set.univ (-1) = -1 from hneg]
  apply top_unique
  intro y _
  have h1 : (-1 : S → SignTypeˣ) ∈ Subgroup.closure {-1, sign u} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hu' : sign u ∈ Subgroup.closure {-1, sign u} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hexpr := choices (sign u ∘ e) (y ∘ e)
    (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective (hsep h)))
  have heinj : Function.Injective (fun s : S → SignTypeˣ ↦ s ∘ e) :=
    e.surjective.injective_comp_right
  have transfer (z : S → SignTypeˣ) (h : y ∘ e = z ∘ e)
      (hz : z ∈ Subgroup.closure {-1, sign u}) :
      y ∈ Subgroup.closure {-1, sign u} := (heinj h).symm ▸ hz
  rcases hexpr with h | h | h | h
  · exact transfer 1 h (Subgroup.one_mem _)
  · exact transfer (-1) h h1
  · exact transfer (sign u) h hu'
  · exact transfer (-1 * sign u) h (Subgroup.mul_mem _ h1 hu')

private theorem narrowClassGroup_subsingleton {F : Type} [Field F] [NumberField F]
    (hclass : NumberField.classNumber F = 1)
    (hsign : Function.Surjective (unitSignHom (F := F) Set.univ)) :
    Subsingleton (NarrowClassGroup F) := by
  let I : (Ideal (𝓞 F))⁰ := 1
  let S : Set {τ : InfinitePlace F // τ.IsReal} := Set.univ
  have : Subsingleton (ClassGroup (𝓞 F)) :=
    Fintype.card_le_one_iff_subsingleton.mp hclass.le
  have : Subsingleton (𝓞 F ⧸ I.val) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  have key (x : RayClassGroup I S) : x = 1 := by
    have hx : x ∈ (rayForget I S).ker := Subsingleton.elim _ _
    rw [← rayDelta_range] at hx
    obtain ⟨⟨b, s⟩, rfl⟩ := hx
    obtain ⟨u, hu⟩ := hsign s
    rw [← MonoidHom.mem_ker, rayDelta_ker]
    exact ⟨u, Prod.ext (Subsingleton.elim _ _) ((signedUnitHom_snd I S u).trans hu)⟩
  exact ⟨fun x y ↦ (key x).trans (key y).symm⟩

end QuadraticArithmetic

/-- Paper: Complete Example B.4.2.2 (`B:eg:realcoh`), p. 612 (arithmetic invariants).
For `F = ℚ(√2)`, the discriminant is `8` (giving Minkowski bound `√8/2 < 2`), the class group is
trivial (`h(F) = 1`), the units `-1` and `1 + √2` realize all real signatures (so `unitSignHom` is
surjective), the narrow class group is trivial (`#Cl^+(F) = 1`), and `F^+ = F`. -/
theorem realQuadraticTwo_classGroup_and_narrowClassGroup_trivial
    (Ω : Type) [Field Ω] [Algebra realQuadraticTwo Ω] [IsAlgClosure realQuadraticTwo Ω] :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    NumberField.discr realQuadraticTwo = 8 ∧
    NumberField.classNumber realQuadraticTwo = 1 ∧
    (∃ (a : 𝓞 realQuadraticTwo) (u : (𝓞 realQuadraticTwo)ˣ),
      a ^ 2 = 2 ∧ (u : 𝓞 realQuadraticTwo) = 1 + a ∧
      Subgroup.closure {unitSignHom (F := realQuadraticTwo) Set.univ (-1),
        unitSignHom (F := realQuadraticTwo) Set.univ u} = ⊤) ∧
    Function.Surjective (unitSignHom (F := realQuadraticTwo) Set.univ) ∧
    Nat.card (NarrowClassGroup realQuadraticTwo) = 1 ∧
    narrowHilbertClassField realQuadraticTwo Ω = ⊥ := by
  let := realQuadraticTwo_numberField
  obtain ⟨a, ha, hmin, hgen⟩ := realQuadraticTwo_integralGenerator
  have hgen' := IntermediateField.adjoin_eq_top_iff.mp hgen
  have hreal := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen' (by decide)
  have hdiscr : NumberField.discr realQuadraticTwo = 8 :=
    discr_eq_four_mul_of_mod_four_ne_one hmin hgen' Int.prime_two.squarefree (by decide)
  have hclass : NumberField.classNumber realQuadraticTwo = 1 := by
    apply NumberField.classNumber_eq_one_iff.mpr
    apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hdiscr, realQuadraticTwo_degree, IsTotallyReal.nrComplexPlaces_eq_zero]
    norm_num [Nat.factorial]
  have hnr : InfinitePlace.nrRealPlaces realQuadraticTwo = 2 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank realQuadraticTwo
    rwa [IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero, realQuadraticTwo_degree] at h
  let u : (𝓞 realQuadraticTwo)ˣ :=
    ⟨1 + a, a - 1, by linear_combination ha, by linear_combination ha⟩
  have hsg := quadratic_signatures_generate a ha hgen hnr u rfl
  let s := unitSignHom (F := realQuadraticTwo) Set.univ
  have hsr : Function.Surjective s := by
    intro y
    have hy : y ∈ Subgroup.closure {s (-1), s u} := by rw [hsg]; exact Subgroup.mem_top _
    exact (Subgroup.closure_le s.range).mpr
      (Set.insert_subset_iff.mpr ⟨⟨-1, rfl⟩, Set.singleton_subset_iff.mpr ⟨u, rfl⟩⟩) hy
  have : Subsingleton (NarrowClassGroup realQuadraticTwo) :=
    narrowClassGroup_subsingleton hclass hsr
  have hcard : Nat.card (NarrowClassGroup realQuadraticTwo) = 1 := Nat.card_unique
  refine ⟨hdiscr, hclass, ⟨a, u, ha, rfl, hsg⟩, hsr, hcard, ?_⟩
  apply IntermediateField.finrank_eq_one_iff.mp
  exact (rayClassField_finrank_eq_card realQuadraticTwo Ω 1 Set.univ).trans hcard

section QuadraticRealPlace

private theorem realQuadraticTwo_noCM :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    ¬ ContainsCMSubfield realQuadraticTwo := by
  let := realQuadraticTwo_numberField
  obtain ⟨a, _, hmin, hgen⟩ := realQuadraticTwo_integralGenerator
  have hreal := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin
    (IntermediateField.adjoin_eq_top_iff.mp hgen) (by decide)
  exact not_containsCMSubfield_of_exists_isReal _ ⟨Classical.choice inferInstance, hreal.isReal _⟩

end QuadraticRealPlace

/-- Paper: Complete Example B.4.2.2 (`B:eg:realcoh`), p. 612 (Galois representation).
With the local theory and geometric comparisons in `PadicHodgeTheory`, `CohomologyRealization`,
and `RealizesB4`, a smooth projective full `Λ`-scheme over `𝓞_{ℚ(√2)}` with geometrically
connected fibres has diagonal Hodge numbers and vanishing odd cohomology. The degree-`2r`
Galois representation is a direct sum of copies of `ℚ_ℓ(-r)`, with scalar action `χ_ℓ^{-r}`
on all of `Gal(Ω/F)`. -/
theorem realQuadraticTwo_etaleCoh_directSum_tateTwist
    (Ω : Type) [Field Ω] [Algebra realQuadraticTwo Ω] [IsAlgClosure realQuadraticTwo Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    ∀ (PHT : PadicHodgeTheory realQuadraticTwo Ω ℓ)
      (𝒳 : SmoothProjectiveFullLambdaScheme realQuadraticTwo)
      (coh : CohomologyRealization realQuadraticTwo Ω ℓ PHT 𝒳)
      (ι : Ω →+* ℂ) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ])
      (cycles : GeometricCycleClasses realQuadraticTwo Ω ℓ 𝒳 ι H),
      RealizesB4 realQuadraticTwo Ω ℓ coh ι H cycles →
      coh.HasDiagonalHodgeNumbers ∧
      (∀ r : ℕ, Subsingleton (coh.etaleCoh (2 * r + 1)).carrier) ∧
      (∀ (r : ℕ) (σ : Gal(Ω/realQuadraticTwo)) (x : (coh.etaleCoh (2 * r)).carrier),
        (coh.etaleCoh (2 * r)).action σ x =
          ((galoisCyclotomicChar realQuadraticTwo Ω ℓ σ ^ (-(r : ℤ)) : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) • x) := by
  let := realQuadraticTwo_numberField
  intro PHT 𝒳 coh ι H cycles hc
  have hdiag := diagonalHodgeNumbers_of_noCMSubfield realQuadraticTwo Ω ℓ coh hc
    realQuadraticTwo_noCM
  obtain ⟨hodd, hscalar⟩ :=
    untwisted_action_scalar_on_narrowHilbert realQuadraticTwo Ω ℓ coh hc hdiag
  rw [(realQuadraticTwo_classGroup_and_narrowClassGroup_trivial Ω).2.2.2.2.2,
    IntermediateField.fixingSubgroup_bot] at hscalar
  exact ⟨hdiag, hodd, fun r σ ↦ hscalar r σ (Subgroup.mem_top σ)⟩

/-- Paper: Complete Example B.4.2.2 (`B:eg:realcoh`), p. 612 (surface Lefschetz `(1,1)`).
With the local theory and geometric comparisons in `PadicHodgeTheory`, `CohomologyRealization`,
and `RealizesB4`, a smooth projective full `Λ`-scheme of relative dimension `2` over
`𝓞_{ℚ(√2)}` with geometrically connected fibres has `h^{0,2}(V_ℂ) = 0`. Rational divisor
classes over `ℚ(√2)` span `H^2_B(V_ℂ, ℚ)` by geometric Lefschetz spanning and averaging the
transferred classes using the trivial action on `V_ℓ^2(1)`.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties; accepted stand-in `GeometricCycleClasses` (`Masullo.AppendixB.GeometricCycleClasses`, Ruling C) axiomatizing algebraic cycle classes and their compatibility with the rational realizations rather than constructing cycle-class maps natively. -/
theorem realQuadraticTwo_surface_bettiH2_spanned_by_divisors
    (Ω : Type) [Field Ω] [Algebra realQuadraticTwo Ω] [IsAlgClosure realQuadraticTwo Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    ∀ (PHT : PadicHodgeTheory realQuadraticTwo Ω ℓ)
      (𝒳 : SmoothProjectiveFullLambdaScheme realQuadraticTwo)
      (coh : CohomologyRealization realQuadraticTwo Ω ℓ PHT 𝒳)
      (ι : Ω →+* ℂ) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ])
      (cycles : GeometricCycleClasses realQuadraticTwo Ω ℓ 𝒳 ι H),
      RealizesB4 realQuadraticTwo Ω ℓ coh ι H cycles →
      topologicalKrullDim (geomGenericFiber realQuadraticTwo Ω 𝒳.scheme) = 2 →
      coh.hodgeNumber 0 2 = 0 ∧ Function.Surjective (coh.cycleMapBetti ⊥ 1) := by
  let := realQuadraticTwo_numberField
  let F := realQuadraticTwo
  intro PHT 𝒳 coh ι H cycles hc _
  have hdiag := diagonalHodgeNumbers_of_noCMSubfield F Ω ℓ coh hc realQuadraticTwo_noCM
  have h02 := hdiag 0 2 (by decide)
  refine ⟨h02, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := coh.lefschetz_divisors.2 h02 x
  obtain ⟨S, w, hS, hwσ, hw⟩ := coh.cycleMapBetti_transfer ⊥ 1 z
  let W := (coh.etaleCoh 2).twist 1
  have hker := (factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker F Ω W).mp
    (evenTwistedEtaleCoh_factorsThrough_narrowClassGroup F Ω ℓ coh hc hdiag 1)
  rw [(realQuadraticTwo_classGroup_and_narrowClassGroup_trivial Ω).2.2.2.2.2] at hker
  have hfix (σ : Gal(Ω/F)) (hσ : σ ∈ S) (y : W.carrier) :
      W.action σ y = y :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp (hker (hwσ σ hσ))) y
  let e := coh.bettiEtaleIso 2
  have hw' : e ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] coh.cycleMapBetti ⊥ 1 w) =
      S.card • e ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] x) := by
    rw [hz] at hw
    refine hw.trans ((Finset.sum_congr rfl fun σ hσ ↦ hfix σ hσ _).trans ?_)
    exact Finset.sum_const (s := S) (e ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] x) : W.carrier)
  let t := (TensorProduct.mk ℚ ℚ_[ℓ] (coh.bettiCoh 2)) 1
  have ht : t (coh.cycleMapBetti ⊥ 1 w) = t (S.card • x) := by
    apply e.injective
    rw [map_nsmul, map_nsmul]
    exact hw'
  have he := Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := ℚ_[ℓ])
    (coh.bettiCoh 2) ht
  have hn : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  refine ⟨(S.card : ℚ)⁻¹ • w, ?_⟩
  rw [map_smul, he, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. A single good model of
`y² = x³ - x` over the third torsion field and its square work for every choice of algebraic
closure, Betti embedding, and prime. In every compatible realization the square has Hodge
numbers `h^{2,0} = 1` and `h^{1,1} = 4`, and divisor classes over any intermediate field,
including the algebraic closure, fail to span the six-dimensional Betti group in degree two.
A bilinear form on degree-two Betti cohomology giving the geometric intersection numbers on
the four named classes forces their independence. The geometric intersections give a matrix
of determinant `-4`. The witnessed realization supplies such a form, four-dimensional divisor
class spans over the ground field and algebraic closure, and a four-dimensional invariant space
in the twist. -/
theorem cmEllipticSquare_fullLambda_nonDiagonal_example :
    haveI : NumberField cmThreeTorsionField := cmThreeTorsionField_numberField
    let F := cmThreeTorsionField
    ∃ (E Y : SmoothProjectiveFullLambdaScheme F) (M : CMEllipticModel F E)
      (hY : Y.toFullLambdaScheme = fullLambdaProduct F E.toFullLambdaScheme E.toFullLambdaScheme),
      HasLambdaInvariantSection F Y.toFullLambdaScheme ∧
      ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ι : Ω →+* ℂ) (ℓ : ℕ) [Fact ℓ.Prime],
        (∀ (P : PadicHodgeTheory F Ω ℓ) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ])
          (c : CohomologyRealization F Ω ℓ P Y) (cycles : GeometricCycleClasses F Ω ℓ Y ι H),
          ∀ hc : RealizesB4 F Ω ℓ c ι H cycles,
          cycles.dimension = 2 ∧ c.hodgeNumber 2 0 = 1 ∧ c.hodgeNumber 1 1 = 4 ∧
          ¬ c.HasDiagonalHodgeNumbers ∧ Module.finrank ℚ (c.bettiCoh 2) = 6 ∧
          (∀ K : IntermediateField F Ω, ¬ Function.Surjective (c.cycleMapBetti K 1)) ∧
          ∀ (closed : ∀ a, IsClosedImmersion (cmSquareDivisorsOverGround F Ω M hY a))
            (B : c.bettiCoh 2 →ₗ[ℚ] c.bettiCoh 2 →ₗ[ℚ] ℚ),
            let D := fun a ↦ c.cycleMapBetti ⊥ 1 ((hc.chowIso ⊥ 1).symm
              (cmSquareDivisorClass F Ω M hY (cycles.fibre ⊥) cycles.dimension a (closed a)))
            (∀ a b, B (D a) (D b) = (cmSquareIntersectionNumber F Ω M hY a b : ℚ)) →
              LinearIndependent ℚ D) ∧
        (∃ closed : ∀ a, IsClosedImmersion (cmSquareDivisorsOverGround F Ω M hY a),
          CMSquareIntersectionNumbers F Ω M hY closed) ∧
        (∃ (P : PadicHodgeTheory F Ω ℓ) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ])
          (c : CohomologyRealization F Ω ℓ P Y) (cycles : GeometricCycleClasses F Ω ℓ Y ι H)
          (hc : RealizesB4 F Ω ℓ c ι H cycles)
          (closed : ∀ a, IsClosedImmersion (cmSquareDivisorsOverGround F Ω M hY a)),
          cycles.dimension = 2 ∧ c.hodgeNumber 2 0 = 1 ∧ c.hodgeNumber 1 1 = 4 ∧
          ¬ c.HasDiagonalHodgeNumbers ∧ Module.finrank ℚ (c.bettiCoh 2) = 6 ∧
          Module.finrank ℚ_[ℓ] (((c.etaleCoh 2).twist 1).fixedSubspace ⊤) = 4 ∧
          let D := fun a ↦ c.cycleMapBetti ⊥ 1 ((hc.chowIso ⊥ 1).symm
            (cmSquareDivisorClass F Ω M hY (cycles.fibre ⊥) cycles.dimension a (closed a)))
          (∃ B : c.bettiCoh 2 →ₗ[ℚ] c.bettiCoh 2 →ₗ[ℚ] ℚ,
            ∀ a b, B (D a) (D b) = (cmSquareIntersectionNumber F Ω M hY a b : ℚ)) ∧
          LinearIndependent ℚ D ∧
          cmSurfaceIntersectionMatrix.det = -4 ∧
          Module.finrank ℚ (LinearMap.range (c.cycleMapBetti ⊥ 1)) = 4 ∧
          Module.finrank ℚ (LinearMap.range (c.cycleMapBetti ⊤ 1)) = 4 ∧
          ¬ Function.Surjective (c.cycleMapBetti ⊤ 1)) := by
  sorry

section PointFieldMaps

private theorem geomPointField_le_of_comp
    {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {X Y : Scheme.{u}} [X.Over (specA F)] [Y.Over (specA F)]
    (x : GeomPoint F Ω X) (y : GeomPoint F Ω Y) (f : Y ⟶ X) (h : y.val ≫ f = x.val) :
    geomPointField F x ≤ geomPointField F y := by
  let g : Spec (CommRingCat.of Ω) ⟶ Y := y.val
  have hcomp := (Scheme.SpecToEquivOfField_apply_snd Ω X (g ≫ f)).trans
    ((Scheme.descResidueField_stalkClosedPointTo_comp f g).trans
      (congrArg (f.residueFieldMap (g (IsLocalRing.closedPoint Ω)) ≫ ·)
        (Scheme.SpecToEquivOfField_apply_snd Ω Y g).symm))
  rw [geomPointField, geomPointField, ← h]
  refine IntermediateField.adjoin_le_iff.mpr fun z ⟨b, hb⟩ ↦
    IntermediateField.subset_adjoin F _ ⟨(f.residueFieldMap (g (IsLocalRing.closedPoint Ω))).hom b, ?_⟩
  exact (congrArg (fun k ↦ k.hom b) hcomp).symm.trans hb

private theorem comp_endo_project {W X Y : Scheme.{u}} (x : W ⟶ X) (p : X ⟶ Y)
    (f : X ⟶ X) (g : Y ⟶ Y) (h : f ≫ p = p ≫ g) :
    (x ≫ f) ≫ p = (x ≫ p) ≫ g := by
  calc
    (x ≫ f) ≫ p = x ≫ (f ≫ p) := Category.assoc _ _ _
    _ = x ≫ (p ≫ g) := congrArg (x ≫ ·) h
    _ = (x ≫ p) ≫ g := (Category.assoc _ _ _).symm

end PointFieldMaps

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. If a full `Λ_A`-scheme `𝒴` admits a
`Λ`-invariant section `Spec A ⟶ 𝒴`, then every periodic point field of `𝒳` is contained in the
periodic field of `𝒳 ×_{Spec A} 𝒴`. -/
theorem periodicField_le_product_of_invariantSection
    (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (𝒳 𝒴 : FullLambdaScheme F) (hs : HasLambdaInvariantSection F 𝒴) :
    periodicField F Ω 𝒳.lambda ≤ periodicField F Ω (fullLambdaProduct F 𝒳 𝒴).lambda := by
  obtain ⟨s, hs, hψ⟩ := hs
  let X := fullLambdaProduct F 𝒳 𝒴
  let p : X.scheme ⟶ 𝒳.scheme := pullback.fst (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F)
  let q : X.scheme ⟶ 𝒴.scheme := pullback.snd (𝒳.scheme ↘ specA F) (𝒴.scheme ↘ specA F)
  have hproj (a : (Ideal (𝓞 F))⁰) :
      (X.lambda.psi a).asHom.left ≫ p = p ≫ (𝒳.lambda.psi a).asHom.left ∧
      (X.lambda.psi a).asHom.left ≫ q = q ≫ (𝒴.lambda.psi a).asHom.left :=
    (exists_fullLambdaProductStructure F 𝒳 𝒴).2.2.choose_spec a
  have : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
  have : IsSeparated (X.scheme ↘ specA F) := X.separated
  rw [periodicField, periodicField]
  refine iSup_le fun I ↦ iSup_le fun S ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
  let xΩ : specOmega Ω ⟶ 𝒳.scheme := x.val
  let sΩ := specOmegaToSpecA F Ω ≫ s
  have hxΩ : xΩ ≫ (𝒳.scheme ↘ specA F) = specOmegaToSpecA F Ω := x.property
  have hcompat : xΩ ≫ (𝒳.scheme ↘ specA F) = sΩ ≫ (𝒴.scheme ↘ specA F) :=
    hxΩ.trans ((Category.assoc _ _ _).trans (by rw [hs, Category.comp_id])).symm
  let yΩ : specOmega Ω ⟶ X.scheme := pullback.lift xΩ sΩ hcompat
  have hfst : yΩ ≫ p = xΩ := pullback.lift_fst _ _ _
  have hsnd : yΩ ≫ q = sΩ := pullback.lift_snd _ _ _
  let y : GeomPoint F Ω X.scheme :=
    ⟨yΩ, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (𝒳.scheme ↘ specA F)) hfst).trans hxΩ)⟩
  have hy : y ∈ periodicGeomPoints F Ω X.lambda I S := by
    apply (mem_periodicGeomPoints_iff F Ω X.lambda I S y).mpr
    intro b c hbc
    have hx' := (mem_periodicGeomPoints_iff F Ω 𝒳.lambda I S x).mp hx b c hbc
    have hp (a : (Ideal (𝓞 F))⁰) :
        (yΩ ≫ (X.lambda.psi a).asHom.left) ≫ p = xΩ ≫ (𝒳.lambda.psi a).asHom.left := by
      exact (comp_endo_project yΩ p _ _ (hproj a).1).trans
        (congrArg (· ≫ (𝒳.lambda.psi a).asHom.left) hfst)
    have hq (a : (Ideal (𝓞 F))⁰) :
        (yΩ ≫ (X.lambda.psi a).asHom.left) ≫ q = sΩ := by
      let k : 𝒴.scheme ⟶ 𝒴.scheme := (𝒴.lambda.psi a).asHom.left
      calc
        (yΩ ≫ (X.lambda.psi a).asHom.left) ≫ q = (yΩ ≫ q) ≫ k :=
          comp_endo_project yΩ q _ k (hproj a).2
        _ = sΩ ≫ k := congrArg (· ≫ k) hsnd
        _ = sΩ := (Category.assoc _ _ _).trans (congrArg (specOmegaToSpecA F Ω ≫ ·) (hψ a))
    exact pullback.hom_ext ((hp b).trans (hx'.trans (hp c).symm)) ((hq b).trans (hq c).symm)
  have hle : geomPointField F y ≤ periodicFieldAt F Ω X.lambda I S :=
    le_iSup₂ (f := fun (z : GeomPoint F Ω X.scheme)
      (_ : z ∈ periodicGeomPoints F Ω X.lambda I S) ↦ geomPointField F z) y hy
  exact (geomPointField_le_of_comp x y p hfst).trans (hle.trans
    (le_iSup₂ (f := periodicFieldAt F Ω X.lambda) I S))

/-- Paper: Complete Example B.4.2.3 (`B:eg:cm`), p. 612. If `𝒳` realizes `(Q4)` over `F`
(i.e. `F^ab ≤ F_Per(𝒳)`) and `𝒴` has a `Λ`-invariant section (such as `E^2` with its fixed origin
over `F = ℚ(i, E[3])`), then `𝒳 ×_{Spec A} 𝒴` also realizes `(Q4)` over `F`, and both periodic
fields equal `F^ab` (using `[BdS3, Theorem 8.4(2) and §12.1]`). -/
theorem product_realizes_questionQ4_of_invariantSection
    (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (𝒳 𝒴 : FullLambdaScheme F)
    (hQ4 : maxAbelian F Ω ≤ periodicField F Ω 𝒳.lambda)
    (hs : HasLambdaInvariantSection F 𝒴) :
    periodicField F Ω 𝒳.lambda = maxAbelian F Ω ∧
    periodicField F Ω (fullLambdaProduct F 𝒳 𝒴).lambda = maxAbelian F Ω := by
  exact ⟨le_antisymm (periodicField_le_maxAbelian F Ω 𝒳) hQ4,
    le_antisymm (periodicField_le_maxAbelian F Ω (fullLambdaProduct F 𝒳 𝒴))
      (hQ4.trans (periodicField_le_product_of_invariantSection F Ω 𝒳 𝒴 hs))⟩

end Examples


/-! ### Joint hypotheses and nontriviality -/

section ProjectiveLineWitness

attribute [local instance] MvPolynomial.gradedAlgebra

open Stacks.AlgebraicGeometry.ProjPolyChart in
/-- Paper: Complete §B.4.1, p. 610. The projective-line witness identifies the model over
the base and the power lift on both standard affine charts. On `D₊(X_i)` the chart coordinate
`X_j / X_i` is sent to its `N(𝔞)`-th power. -/
@[expose] def isP1 (F : Type) [Field F] [NumberField F]
    (X : SmoothProjectiveFullLambdaScheme F) : Prop :=
  ∃ e : X.scheme.asOver (specA F) ≅
      Over.mk (Masullo.ADIV.PrimeComparison.projectiveLineMap (𝓞 F)),
    ∀ (a : (Ideal (𝓞 F))⁰) (i : Fin 2),
      let chart := Spec.map (CommRingCat.ofHom (chartEquiv (𝓞 F) 1 i).symm.toRingHom) ≫
        (affineChartCover (𝓞 F) 1).openCover.f i ≫ e.inv.left
      let power := MvPolynomial.eval₂Hom
        (MvPolynomial.C : 𝓞 F →+* MvPolynomial {j : Fin 2 // j ≠ i} (𝓞 F))
        (fun j ↦ MvPolynomial.X j ^ Ideal.absNorm (a : Ideal (𝓞 F)))
      chart ≫ (X.lambda.psi a).asHom.left = Spec.map (CommRingCat.ofHom power) ≫ chart

end ProjectiveLineWitness

/-- Paper: Complete Theorem B.4.2.1, p. 611. Over `ℚ` at `ℓ = 3`, a single choice of the
cohomology functor admits joint geometric inputs, and the power-lift projective line is an instance
of the geometric hypotheses over this field with no CM subfield. -/
theorem jointGeometricInputs_rat_witness (ι : AlgebraicClosure ℚ →+* ℂ) :
    let Ω := AlgebraicClosure ℚ
    ¬ ContainsCMSubfield ℚ ∧
    (∃ X : SmoothProjectiveFullLambdaScheme ℚ, isP1 ℚ X) ∧
    ∃ H, JointGeometricInputs ℚ Ω 3 ι H := by
  sorry

section UnitLocalization

private theorem away_unit_iso {R : Type} [CommRing R] (r : R) (hr : IsUnit r) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := by
  let e := IsLocalization.atUnits R (.powers r) (S := Localization.Away r)
    (Submonoid.powers_le.mpr hr)
  have he : e.toRingEquiv.toRingHom = algebraMap R (Localization.Away r) :=
    RingHom.ext fun x ↦ e.commutes x
  rw [← he]
  exact (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_hom

private theorem pullback_iso_of_unit {X S T : Scheme.{0}} (p : X ⟶ S) (g : T ⟶ S)
    (hg : IsIso g) : Nonempty (pullback p g ≅ X) :=
  ⟨asIso (pullback.fst p g)⟩

end UnitLocalization

/-- Paper: Complete §B.4.1, p. 610. At `N = 1` and `ℓ = 3` the projective line
over the integers of `ℚ` witnesses the discriminant and good-prime hypotheses for the
localized base. The restriction map is an isomorphism. -/
theorem awayDisc_example :
    ∃ X : SmoothProjectiveFullLambdaScheme ℚ, isP1 ℚ X ∧
      NumberField.discr ℚ ∣ ((1 : ℕ+) : ℤ) ∧ ¬ 3 ∣ (1 : ℕ+).val ∧
      Nonempty (awayDiscScheme ℚ X 1 ≅ X.scheme) ∧
      Smooth (awayDiscToSpecZ ℚ X 1) ∧ IsProper (awayDiscToSpecZ ℚ X 1) := by
  let ι := IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)
  obtain ⟨X, hX⟩ := (jointGeometricInputs_rat_witness ι.toRingHom).2.1
  have hd : NumberField.discr ℚ ∣ ((1 : ℕ+) : ℤ) := by
    rw [NumberField.discr_rat]
    exact one_dvd _
  refine ⟨X, hX, hd, by decide, ?_, awayDiscScheme_smooth_and_proper ℚ X 1 hd⟩
  let r := (((1 : ℕ+) : ℤ) : 𝓞 ℚ)
  have hr : IsUnit r := by
    have h1 : (1 : ℕ+).val = 1 := rfl
    dsimp only [r]
    rw [h1, Nat.cast_one, Int.cast_one]
    exact isUnit_one
  exact pullback_iso_of_unit (X.scheme ↘ specA ℚ)
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (Localization.Away r)))) (away_unit_iso r hr)

section ProjectiveLineBetti

open Masullo.ADI.Scholze Stacks.AlgebraicGeometry.ProjPolyChart
open Masullo.ADIV.PrimeComparison (projectiveLineMap)

attribute [local instance] MvPolynomial.gradedAlgebra

-- Each affine chart of the source gives a chart of the target by postcomposition.
private theorem complexPointMap_continuous {Z W : Scheme.{0}} {f : Z ⟶ Spec (CommRingCat.of ℂ)}
    {g : W ⟶ Spec (CommRingCat.of ℂ)} (e : Z ⟶ W) [IsIso e] (he : e ≫ g = f) :
    @Continuous (ComplexPointSet f) (ComplexPointSet g)
      (complexPointTopology f) (complexPointTopology g)
      (fun x ↦ ⟨x.val ≫ e, (Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) he).trans x.property)⟩) := by
  refine continuous_iSup_dom.mpr fun A ↦ continuous_iSup_dom.mpr fun α ↦
    continuous_iSup_dom.mpr fun j ↦ continuous_iSup_dom.mpr fun hj ↦
    continuous_iSup_dom.mpr fun hj' ↦ continuous_coinduced_dom.mpr ?_
  apply continuous_iff_coinduced_le.mpr
  have h : (j ≫ e) ≫ g = Spec.map α :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) he).trans hj)
  refine le_iSup_of_le A (le_iSup_of_le α (le_iSup_of_le (j ≫ e)
    (le_iSup_of_le h (le_iSup_of_le (inferInstance : IsOpenImmersion (j ≫ e)) ?_))))
  exact le_of_eq (congrArg (fun k : ComplexPointSet (Spec.map α) → ComplexPointSet g ↦
    TopologicalSpace.coinduced k
      (TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace))
      (funext fun x ↦ Subtype.ext (Category.assoc x.val j e)))

private def complexPointIso {X Y : Over (Spec (CommRingCat.of ℂ))} (e : X ≅ Y) :
    complexPointSpace X.hom ≅ complexPointSpace Y.hom :=
  TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨x.val ≫ e.hom.left, (Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) (Over.w e.hom)).trans x.property)⟩
      invFun := fun x ↦ ⟨x.val ≫ e.inv.left, (Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) (Over.w e.inv)).trans x.property)⟩
      left_inv := fun x ↦ Subtype.ext ((Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) ((Over.forget _).mapIso e).hom_inv_id).trans
          (Category.comp_id _)))
      right_inv := fun x ↦ Subtype.ext ((Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) ((Over.forget _).mapIso e).inv_hom_id).trans
          (Category.comp_id _)))
      continuous_toFun := complexPointMap_continuous e.hom.left (Over.w e.hom)
      continuous_invFun := complexPointMap_continuous e.inv.left (Over.w e.inv) }

-- Dualize the isomorphism of integral singular chains, then pass to cohomology.
private theorem singularBetti_compare {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] ↥(singularCohomologyInt X n)) =
      Module.finrank ℚ (ℚ ⊗[ℤ] ↥(singularCohomologyInt Y n)) := by
  let C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)
  let a := C.mapIso e
  have h : Nonempty (singularCochainComplexInt Y ≅ singularCochainComplexInt X) := by
    refine ⟨HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (HomologicalComplex.Hom.isoApp a n).toLinearEquiv.dualMap.toModuleIso) ?_⟩
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst j
    dsimp only [singularCochainComplexInt, CochainComplex.of]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ ?_)
    exact congrArg f (congrArg (fun m ↦ m.hom x) (a.hom.comm (i + 1) i).symm)
  obtain ⟨b⟩ := h
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    (HomologicalComplex.homologyMapIso b n).toLinearEquiv).finrank_eq.symm

private def complexLineIso (R : Type) [CommRing R] (g : Spec (CommRingCat.of ℂ) ⟶
    Spec (CommRingCat.of R)) :
    (Over.pullback g).obj (Over.mk (projectiveLineMap R)) ≅
      (projectiveSpaceOver 1 (Spec (CommRingCat.of ℂ))).asOver (Spec (CommRingCat.of ℂ)) := by
  let S := Spec (CommRingCat.of R)
  let gr := polyGrading R 1
  have he : (GradedRing.projZeroRingHom' gr).comp
      (algebraMap R (MvPolynomial (Fin 2) R)) = algebraMap R (gr 0) := by
    ext t
    rw [RingHom.comp_apply, ← SetLike.GradeZero.coe_algebraMap gr t,
      GradedRing.projZeroRingHom'_apply_coe]
  have h : projCompare R 1 ≫ (projectiveSpaceOver 1 S ↘ S) = projectiveLineMap R := by
    refine (projCompare_fst R 1).trans ?_
    rw [projToSpecCoeff, he]
    rfl
  let a := @asIso _ _ _ _ (projCompare R 1)
    (Stacks.AlgebraicGeometry.ProjBaseChange.isIso_projCompare R 1)
  let e : Over.mk (projectiveLineMap R) ≅ (projectiveSpaceOver 1 S).asOver S :=
    Over.isoMk a h
  exact (Over.pullback g).mapIso e ≪≫ Over.isoMk (projectiveSpaceOverBaseChangeIso 1 g)
    (projectiveSpaceOverBaseChangeIso_hom_over 1 g)

-- Use only the additive structure on B so the ℤ-action in the tensor product
-- is the canonical one, including when B is a localization of ℤ.
private theorem rationalRank_of_integralBasis {B : Type} [AddCommGroup B]
    (u : ℤ ≃+ B) (M : ModuleCat.{0} ℤ) (n : ℕ) (e : (B ⊗[ℤ] M) ≃+ (Fin n → B)) :
    Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  let l : ℤ ≃ₗ[ℤ] B := u.toIntLinearEquiv
  let t := (TensorProduct.lid ℤ M).symm.trans
    (TensorProduct.congr l (LinearEquiv.refl ℤ M))
  let v := AddEquiv.piCongrRight (fun _ : Fin n ↦ u.symm)
  let b : M ≃ₗ[ℤ] (Fin n → ℤ) := ((t.toAddEquiv.trans e).trans v).toIntLinearEquiv
  let a := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) b
  exact (a.trans (TensorProduct.piScalarRight ℤ ℚ ℚ (Fin n))).finrank_eq.trans
    ((Module.finrank_pi ℚ).trans (Fintype.card_fin _))

private def awayUnitAddEquiv {R : Type} [CommRing R] (r : R) (hr : IsUnit r) :
    R ≃+ Localization.Away r :=
  (IsLocalization.atUnits R (.powers r) (S := Localization.Away r)
    (Submonoid.powers_le.mpr hr)).toAddEquiv

-- Apply Lemma A.7.5.4 at N = 1, where inverting N leaves ℤ unchanged.
private theorem lineProduct_betti_finrank (d j : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] ↥(bettiCoh (projLineBPow 1 d).hom j)) = lineBetti d j := by
  have h1 : IsUnit ((1 : ℕ+) : ℤ) := by
    rw [show (1 : ℕ+).val = 1 from rfl, Nat.cast_one]
    exact isUnit_one
  obtain ⟨e⟩ := (betti_lines 1 d j).2
  exact rationalRank_of_integralBasis (awayUnitAddEquiv _ h1)
    (bettiCoh (projLineBPow 1 d).hom j) (lineBetti d j) e.toAddEquiv

private theorem projectiveLine_betti_finrank {F Ω : Type} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] {X : SmoothProjectiveFullLambdaScheme F} (hX : isP1 F X)
    (ι : Ω →+* ℂ) (j : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] ↥(singularCohomologyInt
      (complexPointSpace (complexGenericFiberMap F Ω X ι)) j)) = lineBetti 1 j := by
  obtain ⟨e, _⟩ := hX
  let g := Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA F Ω
  let k := Spec.map (CommRingCat.ofHom (bettiToComplex 1))
  let a := (Over.pullback g).mapIso e ≪≫ complexLineIso (𝓞 F) g
  let b := (Over.pullback k).mapIso (productUniqueIso (fun _ : Fin 1 ↦ projLineB 1)) ≪≫
    complexLineIso (Localization.Away ((1 : ℕ+) : ℤ)) k
  exact (singularBetti_compare (complexPointIso (a ≪≫ b.symm)) j).trans
    (lineProduct_betti_finrank 1 j)

end ProjectiveLineBetti

/-- Paper: Complete §§B.4.1–B.4.2, pp. 610–612. The actual projective line over `ℚ(√2)`
has the power lifts and rank-one cohomology in degree two, with nonidentity Frobenius.
The witness supplies comparison and cycle class data for this projective line. -/
theorem projLine_realQuadraticTwo_cohomology_witness
    (Ω : Type) [Field Ω] [Algebra realQuadraticTwo Ω] [IsAlgClosure realQuadraticTwo Ω]
    (ι : Ω →+* ℂ) (ℓ : ℕ) [Fact ℓ.Prime] :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    let F := realQuadraticTwo
    ¬ ContainsCMSubfield F ∧
    ∃ (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]) (P : PadicHodgeTheory F Ω ℓ)
      (X : SmoothProjectiveFullLambdaScheme F) (c : CohomologyRealization F Ω ℓ P X)
      (cycles : GeometricCycleClasses F Ω ℓ X ι H),
      Nonempty (RealizesB4 F Ω ℓ c ι H cycles) ∧
      isP1 F X ∧ cycles.dimension = 1 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (X.lambda.psi (primeIdeal v)).asHom.left ≠ 𝟙 X.scheme) ∧
      Module.finrank ℚ_[ℓ] (c.etaleCoh 0).carrier = 1 ∧
      Module.finrank ℚ_[ℓ] (c.etaleCoh 1).carrier = 0 ∧
      Module.finrank ℚ_[ℓ] (c.etaleCoh 2).carrier = 1 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
        let id2 : (c.etaleCoh 2).carrier →ₗ[ℚ_[ℓ]] (c.etaleCoh 2).carrier := LinearMap.id
        c.psiPullback 2 (primeIdeal v) = (Ideal.absNorm v.asIdeal : ℚ_[ℓ]) • id2 ∧
        c.psiPullback 2 (primeIdeal v) ≠ id2) ∧
      c.hodgeNumber 0 0 = 1 ∧ c.hodgeNumber 1 1 = 1 ∧ c.HasDiagonalHodgeNumbers ∧
      c.RationalTateConjectureOverNarrowHilbert ∧ Module.finrank ℚ (c.bettiCoh 2) = 1 ∧
      Function.Surjective (c.cycleMapBetti (narrowHilbertClassField F Ω) 1) := by
  sorry

/-- Paper: Complete Example B.4.2.2, p. 612. The product of two power-lift projective
lines over `ℚ(√2)` witnesses the hypotheses of the surface statement, and its two rulings
span a two-dimensional Betti cohomology group in degree two.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties; accepted stand-in `GeometricCycleClasses` (`Masullo.AppendixB.GeometricCycleClasses`, Ruling C) axiomatizing algebraic cycle classes and their compatibility with the rational realizations rather than constructing cycle-class maps natively. -/
theorem surface_example (ι : AlgebraicClosure realQuadraticTwo →+* ℂ) :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    let F := realQuadraticTwo
    let Ω := AlgebraicClosure F
    ∃ (L X : SmoothProjectiveFullLambdaScheme F) (P : PadicHodgeTheory F Ω 3)
      (c : CohomologyRealization F Ω 3 P X) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[3])
      (cycles : GeometricCycleClasses F Ω 3 X ι H),
      isP1 F L ∧
      X.toFullLambdaScheme = fullLambdaProduct F L.toFullLambdaScheme L.toFullLambdaScheme ∧
      Nonempty (RealizesB4 F Ω 3 c ι H cycles) ∧ cycles.dimension = 2 ∧
      c.HasDiagonalHodgeNumbers ∧ c.hodgeNumber 0 2 = 0 ∧
      Module.finrank ℚ (c.bettiCoh 2) = 2 ∧ Function.Surjective (c.cycleMapBetti ⊥ 1) := by
  sorry

section TrivialRepresentation

private def trivialPadicRep (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] : LAdicGaloisRep F Ω ℓ where
  carrier := ℚ_[ℓ]
  addCommGroup := inferInstance
  module := inferInstance
  finite := inferInstance
  topologicalSpace := inferInstance
  t2 := inferInstance
  isTopologicalAddGroup := inferInstance
  continuousSMul := inferInstance
  action := 1
  continuous_orbit x := continuous_const (y := x)

end TrivialRepresentation

/-- Paper: Complete Theorem B.4.2.1, p. 612. The trivial one-dimensional representation at
`ℓ = 3` over `ℚ` witnesses abelianity, unramifiedness and narrow class group factorization. -/
theorem abelian_example :
    let Ω := AlgebraicClosure ℚ
    ∃ ρ : LAdicGaloisRep ℚ Ω 3, Module.finrank ℚ_[3] ρ.carrier = 1 ∧
      (∀ σ : Gal(Ω/ℚ), ρ.action σ = 1) ∧ IsAbelianRep ρ ∧
      (∀ v, IsUnramifiedAt ℚ Ω v ρ) ∧ FactorsThroughNarrowClassGroup ℚ Ω ρ := by
  let Ω := AlgebraicClosure ℚ
  let ρ := trivialPadicRep ℚ Ω 3
  exact ⟨ρ, Module.finrank_self ℚ_[3], fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ _ _ _ ↦ rfl, ⟨1, fun _ ↦ rfl⟩⟩

section RationalNarrowClass

private theorem rational_narrowClassGroup_subsingleton : Subsingleton (NarrowClassGroup ℚ) := by
  apply narrowClassGroup_subsingleton Rat.classNumber_eq
  intro f
  let τ : (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal}) :=
    ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  have ht (w : (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})) : w = τ :=
    Subtype.ext (Subtype.ext (Subsingleton.elim _ _))
  have hcases : ∀ u : SignTypeˣ, u = 1 ∨ u = -1 := by decide
  rcases hcases (f τ) with h | h
  · exact ⟨1, funext fun w ↦ by rw [ht w, map_one]; exact h.symm⟩
  · refine ⟨-1, funext fun w ↦ ?_⟩
    rw [ht w, h]
    exact Units.ext (by simp [unitSignHom, modulusSigns])

end RationalNarrowClass

section RationalFrobenius

private theorem rationalPrimeTwo :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = 2 ∧
      ¬ v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  have e : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
  have h := Ideal.absNorm_span_natCast (S := 𝓞 ℚ) 2
  rw [LinearEquiv.finrank_eq e, Module.finrank_self, pow_one, Nat.cast_ofNat] at h
  have hp : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [h]; exact Nat.prime_two)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(2 : 𝓞 ℚ)}, hp, by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero⟩
  refine ⟨v, h, fun hv ↦ ?_⟩
  have h3 := (Ideal.liesOver_span_iff v.isPrime.ne_top
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))).mp hv
  have h2 : (2 : 𝓞 ℚ) ∈ v.asIdeal := Ideal.subset_span (Set.mem_singleton _)
  norm_num only [eq_intCast, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] at h3
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
    ((by norm_num : (3 : 𝓞 ℚ) - 2 = 1) ▸ v.asIdeal.sub_mem h3 h2))

end RationalFrobenius

/-- Paper: Complete Proposition B.4.1.1, p. 610. At `v = 2` and `ℓ = 3` over `ℚ`,
geometric Frobenius has cyclotomic value `1/2` and acts by `2` on the line's degree-two
cohomology. This witnesses the good-prime, Frobenius, and purity hypotheses jointly.
Deviation: Uses the accepted stand-in `CohomologyRealization` (`Masullo.AppendixB.CohomologyRealization`, Ruling C) axiomatizing rational Betti, étale, and de Rham realizations with their comparison isomorphisms and Hodge filtration rather than constructing them natively for algebraic varieties; accepted stand-in `GeometricCycleClasses` (`Masullo.AppendixB.GeometricCycleClasses`, Ruling C) axiomatizing algebraic cycle classes and their compatibility with the rational realizations rather than constructing cycle-class maps natively. -/
theorem frobenius_example (ι : AlgebraicClosure ℚ →+* ℂ) :
    let Ω := AlgebraicClosure ℚ
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/ℚ))
      (X : SmoothProjectiveFullLambdaScheme ℚ) (P : PadicHodgeTheory ℚ Ω 3)
      (c : CohomologyRealization ℚ Ω 3 P X) (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[3])
      (cycles : GeometricCycleClasses ℚ Ω 3 X ι H),
      isP1 ℚ X ∧ Nonempty (RealizesB4 ℚ Ω 3 c ι H cycles) ∧
      Ideal.absNorm v.asIdeal = 2 ∧ ¬ v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) ∧
      IsGeomFrobAt ℚ Ω v Q σ ∧ (galoisCyclotomicChar ℚ Ω 3 σ : ℚ_[3]) = (2 : ℚ_[3])⁻¹ ∧
      Module.finrank ℚ_[3] (c.etaleCoh 2).carrier = 1 ∧
      let id2 : (c.etaleCoh 2).carrier →ₗ[ℚ_[3]] (c.etaleCoh 2).carrier := LinearMap.id
      c.psiPullback 2 (primeIdeal v) = (2 : ℚ_[3]) • id2 ∧
      c.psiPullback 2 (primeIdeal v) ≠ id2 ∧
      ((c.etaleCoh 2).action σ).toLinearMap = c.psiPullback 2 (primeIdeal v) ∧
      IsPureOfWeight 2 2 (c.psiPullback 2 (primeIdeal v)) := by
  let Ω := AlgebraicClosure ℚ
  obtain ⟨hno, ⟨X, hX⟩, H, P, hP⟩ := jointGeometricInputs_rat_witness ι
  obtain ⟨c, cycles, ⟨hc⟩⟩ := hP X
  obtain ⟨v, hv2, hv⟩ := rationalPrimeTwo
  obtain ⟨Q, σ, hσ⟩ := exists_geomFrobAt (Ω := Ω) v
  have hχ := galoisCyclotomicChar_geomFrob ℚ Ω 3 v hv Q σ hσ
  rw [hv2, Nat.cast_ofNat] at hχ
  have hr : Module.finrank ℚ_[3] (c.etaleCoh 2).carrier = 1 :=
    (c.sum_hodgeNumber_eq_betti_finrank 2).2.symm.trans
      ((hc.bettiIso 2).finrank_eq.trans (projectiveLine_betti_finrank hX ι 2))
  have hψ := etaleCoh_psiPullback_eq_geomFrob ℚ Ω 3 c hc 2 v hv Q σ hσ
  have hd := diagonalHodgeNumbers_of_noCMSubfield ℚ Ω 3 c hc hno
  have hsub := rational_narrowClassGroup_subsingleton
  have hk : narrowHilbertClassField ℚ Ω = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp
      ((rayClassField_finrank_eq_card ℚ Ω 1 Set.univ).trans
        (show Nat.card (NarrowClassGroup ℚ) = 1 from Nat.card_unique))
  have hs := (untwisted_action_scalar_on_narrowHilbert ℚ Ω 3 c hc hd).2 1 σ
    (by rw [hk, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top _)
  have h2 : c.psiPullback 2 (primeIdeal v) = (2 : ℚ_[3]) • LinearMap.id := by
    refine hψ.symm.trans (LinearMap.ext fun x ↦ ?_)
    exact (hs x).trans (congrArg (· • x) hχ)
  refine ⟨v, Q, σ, X, P, c, H, cycles, hX, ⟨hc⟩, hv2, hv, hσ, ?_, hr, h2, ?_, hψ, ?_⟩
  · rw [zpow_neg_one, Units.val_inv_eq_inv_val] at hχ
    exact inv_eq_iff_eq_inv.mp hχ
  · have : Nontrivial (c.etaleCoh 2).carrier :=
      Module.nontrivial_of_finrank_pos (hr.symm ▸ Nat.one_pos)
    obtain ⟨x, hx⟩ := exists_ne (0 : (c.etaleCoh 2).carrier)
    intro h
    have hh : (2 : ℚ_[3]) • x = x := LinearMap.congr_fun (h2.symm.trans h) x
    rw [two_smul, add_eq_left] at hh
    exact hx hh
  · exact hv2 ▸ etaleCoh_psiPullback_pure ℚ Ω 3 c hc 2 v hv

/-- Paper: Complete Theorem B.4.2.1, p. 612. The cyclotomic representation `ℚ_3(1)` over `ℚ`
is abelian, is ramified at the prime above `3`, and fails to factor through `Cl⁺(ℚ)`. -/
theorem cyclotomic_ramification_example :
    let Ω := AlgebraicClosure ℚ
    ∃ (ρ : LAdicGaloisRep ℚ Ω 3) (v : HeightOneSpectrum (𝓞 ℚ)),
      Module.finrank ℚ_[3] ρ.carrier = 1 ∧
      (∀ (σ : Gal(Ω/ℚ)) (x : ρ.carrier),
        ρ.action σ x = (galoisCyclotomicChar ℚ Ω 3 σ : ℚ_[3]) • x) ∧
      IsAbelianRep ρ ∧ v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) ∧
      ¬ IsUnramifiedAt ℚ Ω v ρ ∧ ¬ FactorsThroughNarrowClassGroup ℚ Ω ρ := by
  let Ω := AlgebraicClosure ℚ
  let ρ := (trivialPadicRep ℚ Ω 3).twist 1
  obtain ⟨v, hv⟩ := exists_prime_over_rational_prime ℚ 3 (by decide)
  have hact (σ : Gal(Ω/ℚ)) (x : ρ.carrier) :
      ρ.action σ x = (galoisCyclotomicChar ℚ Ω 3 σ : ℚ_[3]) • x := by
    have htriv : (trivialPadicRep ℚ Ω 3).action σ x = x := rfl
    have h := (trivialPadicRep ℚ Ω 3).twist_action_apply 1 σ x
    simp only [zpow_one, htriv] at h
    exact h
  have hab : IsAbelianRep ρ := by
    intro σ τ
    apply LinearEquiv.ext
    intro x
    simp only [mul_apply_eq_comp, hact, smul_smul, mul_comm (↑(galoisCyclotomicChar ℚ Ω 3 σ) : ℚ_[3])]
  have := rational_narrowClassGroup_subsingleton
  obtain ⟨σ, w, Q, hw, hσ⟩ := (chebotarev_geomFrob_dense ℚ Ω 3).nonempty
  have hχne : galoisCyclotomicChar ℚ Ω 3 σ ≠ 1 := by
    intro h
    have hq := (galoisCyclotomicChar_geomFrob ℚ Ω 3 w hw Q σ hσ).symm
    rw [h, one_zpow, Units.val_one] at hq
    exact w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by exact_mod_cast hq))
  have hnf : ¬ FactorsThroughNarrowClassGroup ℚ Ω ρ := by
    rintro ⟨φ, hφ⟩
    have h := hφ σ
    rw [Subsingleton.elim (narrowClassArtinHom ℚ Ω σ) 1, map_one] at h
    have hx := (hact σ (1 : ℚ_[3])).symm.trans (DFunLike.congr_fun h (1 : ℚ_[3]))
    have hx' : (galoisCyclotomicChar ℚ Ω 3 σ : ℚ_[3]) * 1 = 1 := hx
    exact hχne (Units.ext (by simpa only [mul_one, Units.val_one] using hx'))
  refine ⟨ρ, v, Module.finrank_self ℚ_[3], hact, hab, hv, ?_, hnf⟩
  intro hUnram
  apply hnf (globalCFT_unramified_abelian_factorsThrough_narrowClassGroup ℚ Ω ρ hab ?_)
  intro w
  by_cases hw : w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})
  · have heq : (algebraMap ℤ (𝓞 ℚ)) = Rat.ringOfIntegersEquiv.symm.toRingHom :=
      Subsingleton.elim _ _
    have hsurj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
      rw [heq]
      exact Rat.ringOfIntegersEquiv.symm.surjective
    have hsame : w = v := by
      apply HeightOneSpectrum.ext
      apply Ideal.comap_injective_of_surjective _ hsurj
      exact hw.over.symm.trans hv.over
    exact hsame ▸ hUnram
  · intro P hP hPw τ hτ
    have hχ := cyclotomic_eq_one_on_inertia_away ℚ Ω 3 w hw P τ hτ
    exact LinearEquiv.ext fun x ↦ by rw [hact, hχ, Units.val_one, one_smul, one_apply_eq_self]

section TorusPeriodicPoints

open LaurentPolynomial (C T)

-- The same rational norm calculation as in BoundedTowers, independent of the model.
private theorem torus_norm_congr {N a b : (Ideal (𝓞 ℚ))⁰}
    (h : DeligneRibetRel N Set.univ a b) :
    (Ideal.absNorm a.val : 𝓞 ℚ) - (Ideal.absNorm b.val : 𝓞 ℚ) ∈ N.val := by
  obtain ⟨D, J, a', b', -, -, rfl, rfl, rfl, z, hz, hzS, c, d, hd0, hdu, hc, hcd⟩ := h
  have hzpos : (0 : ℚ) < z := by
    have h := hzS ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ (Set.mem_univ _)
    rwa [eq_ratCast, Rat.cast_pos] at h
  have hn : (z : ℚ) * (Ideal.absNorm b'.val : ℚ) = (Ideal.absNorm a'.val : ℚ) := by
    have h1 : toPrincipalIdeal (𝓞 ℚ) ℚ z * FractionalIdeal.mk0 ℚ b' =
        FractionalIdeal.mk0 ℚ a' := by rw [hz, div_mul_cancel]
    have h2 := congrArg (fun x : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ ↦
      FractionalIdeal.absNorm (x : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) h1
    simp only [Units.val_mul, map_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      Algebra.norm_self, MonoidHom.id_apply, abs_of_pos hzpos] at h2
    exact h2
  have h3 : d * ((Ideal.absNorm a'.val : 𝓞 ℚ) - (Ideal.absNorm b'.val : 𝓞 ℚ)) =
      (c - d) * (Ideal.absNorm b'.val : 𝓞 ℚ) := by
    apply RingOfIntegers.coe_injective (K := ℚ)
    have hc' : algebraMap (𝓞 ℚ) ℚ c = (z : ℚ) * algebraMap (𝓞 ℚ) ℚ d := hc
    rw [map_mul, map_mul, map_sub, map_sub, map_natCast, map_natCast, hc', ← hn]
    ring
  have h4 : (Ideal.absNorm a'.val : 𝓞 ℚ) - (Ideal.absNorm b'.val : 𝓞 ℚ) ∈ J.val := by
    have h5 := Ideal.mul_mem_right (Ideal.absNorm b'.val : 𝓞 ℚ) _ hcd
    rw [← h3, ← Ideal.Quotient.eq_zero_iff_mem, map_mul] at h5
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hdu.mul_right_eq_zero.mp h5)
  have h6 := Ideal.mul_mem_mul (Ideal.absNorm_mem D.val) h4
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, Nat.cast_mul,
    Nat.cast_mul, ← mul_sub]
  exact h6

/-- A root of unity of order dividing `m` only sees exponents modulo `m`. -/
private theorem torus_pow_congr {M : Type*} [Group M] {u : M} {m : ℕ} (hu : u ^ m = 1) {i j : ℕ}
    (h : (i : 𝓞 ℚ) - (j : 𝓞 ℚ) ∈ Ideal.span {(m : 𝓞 ℚ)}) : u ^ i = u ^ j := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h1 := congrArg Rat.ringOfIntegersEquiv hc
  rw [map_mul, map_sub, map_natCast, map_natCast, map_natCast] at h1
  rw [← zpow_natCast, ← zpow_natCast, ← div_eq_one, div_eq_mul_inv, ← zpow_sub, ← h1,
    mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]

private theorem eval_power_lift {R K : Type} [CommRing R] [Field K] (f : R →+* K) (u : Kˣ)
    (n : ℕ) :
    (LaurentPolynomial.eval₂ f u).comp
      (LaurentPolynomial.eval₂ C ((LaurentPolynomial.isUnit_T 1).unit ^ n)) =
        LaurentPolynomial.eval₂ f (u ^ n) := by
  let ev := LaurentPolynomial.eval₂ f u
  let v := (LaurentPolynomial.isUnit_T (R := R) 1).unit
  have hv : Units.map ev.toMonoidHom v = u := by
    apply Units.ext
    exact (LaurentPolynomial.eval₂_T f u 1).trans (congrArg Units.val (zpow_one u))
  refine RingHom.ext fun x ↦ ?_
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k r =>
    have h : ev (((v ^ n) ^ k : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
        (((u ^ n) ^ k : Kˣ) : K) :=
      congrArg Units.val (by rw [map_zpow, map_pow, hv] :
        Units.map ev.toMonoidHom ((v ^ n) ^ k) = (u ^ n) ^ k)
    rw [RingHom.comp_apply, LaurentPolynomial.eval₂_C_mul_T, map_mul,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C_mul_T]
    exact congrArg (f r * ·) h

-- A value obtained by evaluating an affine coordinate belongs to the point field.
private theorem coordinate_mem_pointField {K B : Type} [Field K] [Algebra ℚ K] [CommRing B]
    {X : Scheme.{0}} [X.Over (specA ℚ)] (x : GeomPoint ℚ K X)
    (p : X ⟶ Spec (CommRingCat.of B)) (f : B →+* K)
    (hf : x.val ≫ p = Spec.map (CommRingCat.ofHom f)) (b : B) :
    f b ∈ geomPointField ℚ x := by
  let e := Scheme.SpecToEquivOfField K X x.val
  let g := X.fromSpecResidueField e.1 ≫ p
  have hg : Spec.map e.2 ≫ g = Spec.map (CommRingCat.ofHom f) := by
    have h : Spec.map e.2 ≫ X.fromSpecResidueField e.1 = x.val :=
      (Scheme.SpecToEquivOfField K X).symm_apply_apply x.val
    dsimp only [g]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) h).trans hf)
  have h1 : CommRingCat.ofHom f = (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
      (Spec.map (CommRingCat.ofHom f)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [Iso.eq_inv_comp]
    exact (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)).symm
  have h2 : (Spec.map (CommRingCat.ofHom f)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
      g.appTop ≫ (Scheme.ΓSpecIso _).hom ≫ e.2 := by
    rw [← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.comp_appTop, hg]
  rw [h2] at h1
  exact IntermediateField.subset_adjoin ℚ _ ⟨_, (congrArg (fun k ↦ k.hom b) h1).symm⟩

-- Evaluate the Laurent coordinate at a root of unity on the given model. This
-- retains the identification of the power lifts when constructing the periodic point.
private theorem torus_root_periodic {K : Type} [Field K] [Algebra ℚ K]
    (X : FullLambdaScheme ℚ) (hX : IsMultiplicativeGroupWithPowerLifts X)
    {u : Kˣ} {m : ℕ} (hm : m ≠ 0) (hu : u ^ m = 1) :
    (u : K) ∈ periodicField ℚ K X.lambda := by
  obtain ⟨e, he, hψ⟩ := hX
  let f := (algebraMap ℚ K).comp (algebraMap (𝓞 ℚ) ℚ)
  let ev := LaurentPolynomial.eval₂ f u
  let g := Spec.map (CommRingCat.ofHom ev)
  have hg : g ≫ Spec.map (CommRingCat.ofHom (C (R := 𝓞 ℚ))) = specOmegaToSpecA ℚ K := by
    refine (Spec.map_comp (CommRingCat.ofHom C) (CommRingCat.ofHom ev)).symm.trans (Eq.trans ?_
      (Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ))
        (CommRingCat.ofHom (algebraMap ℚ K))))
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦
      LaurentPolynomial.eval₂_C _ _ r))
  let x : GeomPoint ℚ K X.scheme :=
    ⟨g ≫ e.inv, (Category.assoc g e.inv _).trans ((congrArg (g ≫ ·)
      ((congrArg (e.inv ≫ ·) he.symm).trans (Iso.inv_hom_id_assoc e _))).trans hg)⟩
  have hx : x.val ≫ e.hom = g := (Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) e.inv_hom_id).trans (Category.comp_id g))
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(m : 𝓞 ℚ)}, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm⟩
  have : IsSeparated (X.scheme ↘ specA ℚ) := X.separated
  have hper : x ∈ periodicGeomPoints ℚ K X.lambda I Set.univ := by
    refine (mem_periodicGeomPoints_iff ℚ K X.lambda I Set.univ x).mpr fun a b hab ↦ ?_
    have hp : u ^ Ideal.absNorm a.val = u ^ Ideal.absNorm b.val :=
      torus_pow_congr hu (torus_norm_congr hab)
    have act (d : (Ideal (𝓞 ℚ))⁰) :
        (x.val ≫ (X.lambda.psi d).asHom.left) ≫ e.hom =
          Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ f (u ^ Ideal.absNorm d.val))) := by
      let P := LaurentPolynomial.eval₂ (C (R := 𝓞 ℚ))
        ((LaurentPolynomial.isUnit_T (R := 𝓞 ℚ) 1).unit ^ Ideal.absNorm d.val)
      refine (comp_endo_project x.val e.hom _ _ (hψ d)).trans
        ((congrArg (· ≫ Spec.map (CommRingCat.ofHom P)) hx).trans ?_)
      exact (Spec.map_comp (CommRingCat.ofHom P) (CommRingCat.ofHom ev)).symm.trans
        (congrArg Spec.map (CommRingCat.hom_ext (eval_power_lift f u _)))
    exact (cancel_mono e.hom).mp ((act a).trans ((congrArg
      (fun z ↦ Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ f z))) hp).trans (act b).symm))
  have hfield : geomPointField ℚ x ≤ periodicFieldAt ℚ K X.lambda I Set.univ :=
    le_iSup₂ (f := fun (y : GeomPoint ℚ K X.scheme)
      (_ : y ∈ periodicGeomPoints ℚ K X.lambda I Set.univ) ↦ geomPointField ℚ y) x hper
  have hval := coordinate_mem_pointField x e.hom ev hx (T 1)
  dsimp only [ev] at hval
  rw [LaurentPolynomial.eval₂_T, zpow_one] at hval
  exact (hfield.trans (le_iSup₂ (f := periodicFieldAt ℚ K X.lambda) I Set.univ)) hval

-- Apply Kronecker–Weber to each finite abelian subextension.
private theorem torus_realizes_questionQ4 (X : FullLambdaScheme ℚ)
    (hX : IsMultiplicativeGroupWithPowerLifts X) :
    maxAbelian ℚ (AlgebraicClosure ℚ) ≤ periodicField ℚ (AlgebraicClosure ℚ) X.lambda := by
  let Kbar := AlgebraicClosure ℚ
  refine iSup_le fun L ↦ ?_
  have : FiniteDimensional ℚ L.val := L.property.1
  have : IsAbelianGalois ℚ L.val := L.property.2
  have : NumberField L.val := {}
  obtain ⟨n, hn, ⟨f⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber L.val
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Kbar n
  let K := IntermediateField.adjoin ℚ ({ζ} : Set Kbar)
  have : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let g : L.val →ₐ[ℚ] Kbar := K.val.comp
    ((IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) K).toAlgHom.comp f)
  have hle : L.val ≤ K := by
    rw [← AlgHom.fieldRange_of_normal g]
    rintro _ ⟨x, rfl⟩
    exact SetLike.coe_mem _
  apply hle.trans
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hu : (hζ.isUnit hn).unit ^ n = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hζ.pow_eq_one, Units.val_one])
  exact torus_root_periodic X hX hn hu

end TorusPeriodicPoints

/-- Paper: Complete Example B.4.2.3, p. 612. The rational `𝔾_m` witness for `(Q4)`
from `gm_rational_questions_witness`, with the base scheme and its identity section,
supplies the joint hypotheses for the product implication. -/
theorem product_example :
    let Ω := AlgebraicClosure ℚ
    ∃ (X Y : FullLambdaScheme ℚ) (e : Y.scheme ≅ specA ℚ),
      IsMultiplicativeGroupWithPowerLifts X ∧
      maxAbelian ℚ Ω ≤ periodicField ℚ Ω X.lambda ∧
      e.hom = (Y.scheme ↘ specA ℚ) ∧
      (∀ a, (Y.lambda.psi a).asHom.left = 𝟙 Y.scheme) ∧ HasLambdaInvariantSection ℚ Y ∧
      periodicField ℚ Ω (fullLambdaProduct ℚ X Y).lambda = maxAbelian ℚ Ω := by
  obtain ⟨X, hX, -⟩ := gm_fullLambdaScheme_witness ℚ
  obtain ⟨Y, e, he, hψ⟩ := specA_fullLambdaScheme_witness ℚ
  have hs : HasLambdaInvariantSection ℚ Y :=
    ⟨e.inv, by rw [← he, Iso.inv_hom_id], fun a ↦
      (congrArg (e.inv ≫ ·) (hψ a)).trans (Category.comp_id e.inv)⟩
  have hQ := torus_realizes_questionQ4 X hX
  exact ⟨X, Y, e, hX, hQ, he, hψ, hs,
    (product_realizes_questionQ4_of_invariantSection ℚ (AlgebraicClosure ℚ) X Y hQ hs).2⟩

/-- Paper: Complete §§B.4.1–B.4.2, pp. 610–612. The scalar `2` passes the weight-two test
and fails the weight-zero test. The CM predicate distinguishes the third torsion field from
the real quadratic field. -/
theorem cohomologyPredicates_nontriviality_witness (ℓ : ℕ) [Fact ℓ.Prime] :
    haveI : NumberField realQuadraticTwo := realQuadraticTwo_numberField
    haveI : NumberField cmThreeTorsionField := cmThreeTorsionField_numberField
    IsPureOfWeight 2 0 (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) ∧
    IsPureOfWeight 2 2 ((2 : ℚ_[ℓ]) • (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ])) ∧
    ¬ IsPureOfWeight 2 0 ((2 : ℚ_[ℓ]) • (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ])) ∧
    ContainsCMSubfield cmThreeTorsionField ∧ ¬ ContainsCMSubfield realQuadraticTwo := by
  let := realQuadraticTwo_numberField
  let := cmThreeTorsionField_numberField
  have hchar (c : ℚ_[ℓ]) :
      LinearMap.charpoly (c • (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ])) =
        Polynomial.X - Polynomial.C c := by
    simpa only [zero_sub, neg_smul, neg_neg, Module.End.one_eq_id, LinearMap.charpoly_zero,
      Module.finrank_self, pow_one, Polynomial.X_comp, Polynomial.C_neg, ← sub_eq_add_neg]
      using LinearMap.charpoly_sub_smul (0 : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (-c)
  have hroot (j : ℚ_[ℓ] →+* ℂ) (c : ℚ_[ℓ]) (z : ℂ) :
      ((LinearMap.charpoly (c • (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]))).map j).IsRoot z ↔
        z = j c := by
    rw [hchar]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  refine ⟨?_, ?_, ?_, cmThreeTorsionField_containsCMSubfield, realQuadraticTwo_noCM⟩
  · intro j z hz
    rw [← one_smul ℚ_[ℓ] (LinearMap.id : ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ])] at hz
    rw [(hroot j 1 z).mp hz, map_one, norm_one]
    norm_num
  · intro j z hz
    rw [(hroot j 2 z).mp hz, map_ofNat, Complex.norm_two]
    norm_num
  · intro h
    obtain ⟨j⟩ := padicCoefficientEmbedsInComplex ℓ ℚ_[ℓ]
    have he := h j 2 ((hroot j 2 2).mpr (map_ofNat j 2).symm)
    rw [Complex.norm_two] at he
    norm_num at he

end Masullo.AppendixB
