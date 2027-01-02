module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Charts
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Ring.Hom
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import TauCeti.RingTheory.Huber.LocalizationTopology.Away
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.Trace.Projective

/-!
# Integral models of finite étale charts

Complete, Theorem II.3.8.4.1, p. 211. For the finite étale step in the basis
of the adic generic fibre, let R = A[1/p] and let E be finite étale over R.
We prove that the integral closure D of A in E is a plus ring and that the
resulting chart has generic fibre E.

The module topology on E is complete and Hausdorff. To show that D is
bounded, write the coordinates of a finite projective dual system as trace
pairings. Each coordinate maps D into a fixed multiple of A after clearing
one denominator. Openness and boundedness then give p-adic completeness of D.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory TauCeti Huber TensorProduct
open scoped Pointwise

universe u v

section Trace

variable {A R E : Type*} [CommRing A] [CommRing R] [CommRing E] [Algebra A R]
    [Algebra R E] [Algebra A E] [IsScalarTower A R E]
    [Module.Finite R E] [Algebra.Etale R E] [Module.Projective R E]

/-- Over a splitting algebra the trace is a sum of images of the element.
Integrality descends along the injective base change. -/
private theorem trace_integral_split {T : Type*} [CommRing T] [Algebra R T]
    [FaithfulSMul R T] {n : ℕ} (e : T ⊗[R] E ≃ₐ[T] (Fin n → T))
    {x : E} (hx : IsIntegral A x) : IsIntegral A (Algebra.projectiveTrace R E x) := by
  let _ : Algebra A T := Algebra.compHom T (algebraMap A R)
  have : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h := Algebra.projectiveTrace_tmul (R := R) T 1 x
  rw [one_mul, ← Algebra.projectiveTrace_eq_of_algEquiv e, Algebra.projectiveTrace_eq_trace,
    TauCeti.Algebra.trace_pi] at h
  rw [← isIntegral_algebraMap_iff (B := T), ← h]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  rw [Algebra.trace_self_apply]
  let f := ((Pi.evalAlgHom T (fun _ : Fin n ↦ T) i).comp e.toAlgHom).restrictScalars R
  exact hx.map ((f.comp Algebra.TensorProduct.includeRight).restrictScalars A)

/-- Adding a complementary étale factor makes the rank constant, so that
a single faithfully flat splitting algebra suffices. -/
private theorem trace_integral_prod (F : Type*) [CommRing F] [Algebra R F]
    [Module.Finite R F] [Algebra.Etale R F] {n : ℕ}
    (h : Module.rankAtStalk (R := R) (E × F) = n) {x : E} (hx : IsIntegral A x) :
    IsIntegral A (Algebra.projectiveTrace R E x) := by
  have : Module.FinitePresentation R F := .of_finite_of_finitePresentation R F
  have : Module.Projective R F := Module.Flat.projective_of_finitePresentation
  let _ : Algebra A F := Algebra.compHom F (algebraMap A R)
  have : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨T, _, _, _, _, _, ⟨e⟩⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi (R := R) (S := E × F) (ι := Fin n)
      (by simpa only [Nat.card_fin] using h)
  have ht := trace_integral_split e (IsIntegral.pair (x := (x, (0 : F))) hx isIntegral_zero)
  rwa [Algebra.projectiveTrace_prod_apply, map_zero, add_zero] at ht

/-- The trace preserves integrality over A even when the rank varies. -/
private theorem trace_integral {x : E} (hx : IsIntegral A x) :
    IsIntegral A (Algebra.projectiveTrace R E x) := by
  obtain ⟨n, e, he, _, h⟩ := TauCeti.Algebra.exists_etale_rankAtStalk_prod_pi_quotient_eq R E
  have (i : Fin n) : Algebra.Etale R (R ⧸ Ideal.span {1 - e i}) :=
    TauCeti.Algebra.Etale.quotient_span_singleton (he i).one_sub
  exact trace_integral_prod (Π i, R ⧸ Ideal.span {1 - e i}) h hx

/-- Every linear form on E is a trace against a fixed element. Clearing
the denominator of that element bounds the form on the entire integral closure. -/
private theorem dual_bound (p : ℕ) [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R]
    (f : E →ₗ[R] R) :
    ∃ u : Rˣ, ∀ x : E, IsIntegral A x → (u : R) * f x ∈ (algebraMap A R).range := by
  obtain ⟨z, hz⟩ := ((Algebra.etale_iff_projectiveTraceForm_bijective
    (R := R) (S := E)).mp inferInstance).2 f
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (p : A)) z (Algebra.IsIntegral.isIntegral (R := R) z)
  obtain ⟨u, hu⟩ := IsLocalization.map_units R m
  refine ⟨u, fun x hx ↦ ?_⟩
  have hmul : (u : R) * f x = Algebra.projectiveTrace R E ((m • z) * x) := by
    rw [Submonoid.smul_def, ← IsScalarTower.algebraMap_smul R, smul_mul_assoc, map_smul,
      smul_eq_mul, ← Algebra.projectiveTraceForm_apply, hz, hu]
  rw [hmul]
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (trace_integral (hm.mul hx))

end Trace

section Completeness

/-- Passing to the image of the coefficient ring does not change integrality,
even when the structure map has a kernel. -/
private theorem isIntegral_image_iff (A : Type u) (E : Type v) [CommRing A] [CommRing E]
    [Algebra A E] (x : E) : IsIntegral (algebraMap A E).range x ↔ IsIntegral A x := by
  let _ : Algebra A (algebraMap A E).range := (algebraMap A E).rangeRestrict.toAlgebra
  have : IsScalarTower A (algebraMap A E).range E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A (algebraMap A E).range :=
    Algebra.isIntegral_of_surjective (algebraMap A E).rangeRestrict_surjective
  exact ⟨fun h ↦ isIntegral_trans _ h, fun h ↦ h.tower_top⟩

/-- Apply the bound for each coordinate of a finite projective dual system.
The integral closure lies in a finite sum of bounded sets. -/
private theorem bounded_integralClosure (p : ℕ) (A R E : Type*) [CommRing A] [CommRing R]
    [CommRing E] [Algebra A R] [Algebra R E] [Algebra A E] [IsScalarTower A R E]
    [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R]
    [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology R E]
    [Module.Finite R E] [Algebra.Etale R E] [Module.Projective R E]
    (hb : Huber.IsBounded ((algebraMap A R).range : Set R)) :
    Huber.IsBounded ((integralClosure A E).toSubring : Set E) := by
  obtain ⟨n, b, f, hsum⟩ := TauCeti.exists_sum_dual_smul_eq (R := R) (M := E)
  choose u hu using fun i ↦ dual_bound (A := A) p (f i)
  let S (i : Fin n) : Set R := {((u i)⁻¹ : Rˣ).val} * ((algebraMap A R).range : Set R)
  have hS (i : Fin n) : Huber.IsBounded (S i) := (isBounded_singleton _).mul hb
  have hsumB : Huber.IsBounded (∑ i, (algebraMap R E '' S i) * {b i}) :=
    isBounded_finsetSum _ fun i _ ↦
      ((hS i).image_of_isTateRing (continuous_algebraMap R E).continuousAt).mul
        (isBounded_singleton _)
  refine hsumB.subset fun x hx ↦ ?_
  rw [← hsum x]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  refine Set.mul_mem_mul ⟨_, ?_, rfl⟩ rfl
  exact ⟨_, rfl, _, hu i x hx, Units.inv_mul_cancel_left _ _⟩

/-- The integral closure is open and bounded in the module topology on E.
Completeness and separatedness of E follow from finite projectivity. -/
private theorem complete_finiteEtale (p : ℕ) (A R E : Type*) [CommRing A] [CommRing R]
    [CommRing E] [Algebra A R] [Algebra R E] [Algebra A E] [IsScalarTower A R E]
    [IsLocalization.Away (p : A) R] [IsIntegrallyClosedIn A R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [Module.Finite R E] [Algebra.Etale R E]
    (ho : IsOpen ((algebraMap A R).range : Set R))
    (hb : Huber.IsBounded ((algebraMap A R).range : Set R)) (hp : IsPseudoUniformizer (p : R)) :
    IsAdicComplete (Ideal.span {(p : integralClosure A E)}) (integralClosure A E) := by
  have : Module.FinitePresentation R E := .of_finite_of_finitePresentation R E
  have : Module.Projective R E := Module.Flat.projective_of_finitePresentation
  let _ : TopologicalSpace E := moduleTopology R E
  have : IsModuleTopology R E := ⟨rfl⟩
  have : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp (IsNaturallyComplete.of_projective (A := R) (M := E))
  have hopen := isOpen_integralClosure_map_algebraMap (B := E) ho
  have he : (integralClosure (algebraMap A E).range E).toSubring =
      (integralClosure A E).toSubring := Subring.ext (isIntegral_image_iff A E)
  rw [RingHom.map_range, ← IsScalarTower.algebraMap_eq, he] at hopen
  refine (integralClosure A E).toSubring.isAdicComplete_span_singleton hopen
    (bounded_integralClosure p A R E hb) p ?_
  rw [Subring.coe_natCast, ← map_natCast (algebraMap R E)]
  exact hp.map (continuous_algebraMap R E)

/-- The localization topology on R realizes the hypotheses on the base. -/
private theorem complete_away (p : ℕ) (A R E : Type*) [CommRing A] [CommRing R] [CommRing E]
    [Algebra A R] [Algebra R E] [Algebra A E] [IsScalarTower A R E]
    [IsLocalization.Away (p : A) R] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [IsIntegrallyClosedIn A R] [Module.Finite R E] [Algebra.Etale R E] (hp : IsRegular (p : A)) :
    IsAdicComplete (Ideal.span {(p : integralClosure A E)}) (integralClosure A E) := by
  let _ : UniformSpace R := awayUniformSpace (p : A) R
  have : IsUniformAddGroup R := isUniformAddGroup_awayUniformSpace (π := (p : A)) (A := R)
  have : NonarchimedeanRing R := nonarchimedeanRing_awayTopology (π := (p : A))
  have hb := hasBasis_nhds_zero_awayTopology (π := (p : A)) (A := R)
  have hr := isRegular_iff_mem_nonZeroDivisors.mp hp
  have : IsTateRing R := isTateRing_of_hasBasis hb
  have : T2Space R := t2Space_of_hasBasis hb hr
  have : CompleteSpace R := completeSpace_of_hasBasis hb hr
  have hu := isPseudoUniformizer_algebraMap_of_hasBasis hb
  rw [map_natCast] at hu
  exact complete_finiteEtale p A R E (isOpen_range_algebraMap_of_hasBasis hb)
    (isBounded_range_algebraMap_of_hasBasis hb) hu

end Completeness

section Normalization

variable (p : ℕ) (A : Type u) (E : Type v) [CommRing A] [CommRing E]
    [Algebra A E] [Algebra (Localization.Away (p : A)) E]
    [IsScalarTower A (Localization.Away (p : A)) E] [Module.Finite (Localization.Away (p : A)) E]

/-- Inverting p in the integral closure of A in a finite A[1/p]-algebra
recovers the algebra, with its given inclusion of the integral closure. -/
theorem isLocalizationAway_integralClosure :
    IsLocalization.Away (p : integralClosure A E) E := by
  have h := TauCeti.IsIntegralClosure.isLocalization_of_isIntegral
    (M := Submonoid.powers (p : A)) (S := integralClosure A E) (L := E)
    (Localization.Away (p : A))
  rw [Algebra.algebraMapSubmonoid_powers, map_natCast] at h
  exact h

/-- Normalization in a finite étale algebra of the generic fibre preserves
the three conditions on plus rings. -/
theorem plusRing_integralClosure [Algebra.Etale (Localization.Away (p : A)) E]
    (hA : PlusRing p A) : PlusRing p (integralClosure A E) := by
  obtain ⟨hc, hp, hi⟩ := hA
  have := isLocalizationAway_integralClosure p A E
  let D := integralClosure A E
  refine ⟨complete_away p A (Localization.Away (p : A)) E hp,
    (IsLocalization.Away.injective_iff_isRegular (S := E) (p : D)).mp Subtype.val_injective, ?_⟩
  let e := IsLocalization.algEquiv (Submonoid.powers (p : D)) (Localization.Away (p : D)) E
  exact e.isIntegrallyClosedIn.mpr inferInstance

end Normalization

section GenericFibre

variable (p : ℕ) (A E : Type u) [CommRing A] [CommRing E]
    [Algebra A E] [Algebra (Localization.Away (p : A)) E]
    [IsScalarTower A (Localization.Away (p : A)) E] [Module.Finite (Localization.Away (p : A)) E]

/-- The generic fibre equivalence intertwines both the inclusion of the
integral closure and the structure map from A[1/p]. -/
theorem exists_integralClosure_equiv :
    ∃ e : Localization.Away (p : integralClosure A E) ≃+* E,
      e.toRingHom.comp (algebraMap (integralClosure A E) _) = algebraMap (integralClosure A E) E ∧
      e.toRingHom.comp (invertMap p (algebraMap A (integralClosure A E))) =
        algebraMap (Localization.Away (p : A)) E := by
  have := isLocalizationAway_integralClosure p A E
  let D := integralClosure A E
  let e := IsLocalization.algEquiv (Submonoid.powers (p : D)) (Localization.Away (p : D)) E
  refine ⟨e.toRingEquiv, RingHom.ext e.commutes, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : A))
  refine RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, invertMap_apply, RingHom.comp_apply]
  exact (e.commutes (algebraMap A D a)).trans
    ((IsScalarTower.algebraMap_apply A D E a).symm.trans
      (IsScalarTower.algebraMap_apply A (Localization.Away (p : A)) E a))

end GenericFibre

section Charts

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
    {A D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- A description of the generic fibre by an equivalence suffices to check
the finite étale chart condition on an integral arrow. -/
private theorem chart_of_equiv (b : A ⟶ D) (hD : PlusRing p D) (hb : b.hom.toRingHom.IsIntegral)
    {E : Type u} [CommRing E] [Algebra (Localization.Away (p : A)) E]
    [Module.Finite (Localization.Away (p : A)) E] [Algebra.Etale (Localization.Away (p : A)) E]
    (e : Localization.Away (p : D) ≃+* E)
    (he : e.toRingHom.comp (invertMap p b.hom.toRingHom) =
      algebraMap (Localization.Away (p : A)) E) : FiniteEtaleChart (P := P) b := by
  refine ⟨hD, hb, invertMap p b.hom.toRingHom, RingHom.ext (invertMap_apply p b.hom.toRingHom), ?_⟩
  have h : invertMap p b.hom.toRingHom =
      e.symm.toRingHom.comp (algebraMap (Localization.Away (p : A)) E) := by
    rw [← he]
    exact RingHom.ext fun z ↦ (e.symm_apply_apply _).symm
  rw [h]
  exact ⟨RingHom.finite_respectsIso.1 _ e.symm (RingHom.finite_algebraMap.mpr inferInstance),
    RingHom.Etale.respectsIso.1 _ e.symm (RingHom.etale_algebraMap.mpr inferInstance)⟩

/-- A finite étale A[1/p]-algebra gives a chart of the analytic basis over A.
The test ring is the integral closure, with the residue-base action through A.
The equivalence identifies the generic map of tests with the given structure map. -/
theorem exists_finiteEtaleChart (hA : PlusRing p A) (E : Type u) [CommRing E]
    [Algebra (Localization.Away (p : A)) E] [Module.Finite (Localization.Away (p : A)) E]
    [Algebra.Etale (Localization.Away (p : A)) E] :
    ∃ (D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (b : A ⟶ D)
      (e : Localization.Away (p : D) ≃+* E), FiniteEtaleChart (P := P) b ∧
      e.toRingHom.comp (invertMap p b.hom.toRingHom) = algebraMap (Localization.Away (p : A)) E := by
  let _ : Algebra A E := Algebra.compHom E (algebraMap A (Localization.Away (p : A)))
  have : IsScalarTower A (Localization.Away (p : A)) E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B := P.obj.carrier ⧸ P.obj.prism.ideal
  let T := integralClosure A E
  let _ : Algebra B T := Algebra.compHom T (algebraMap B A)
  have : IsScalarTower B A T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let b : A ⟶ CommAlgCat.of B T := CommAlgCat.ofHom (IsScalarTower.toAlgHom B A T)
  obtain ⟨e, -, he⟩ := exists_integralClosure_equiv p A E
  have hb : b.hom.toRingHom.IsIntegral := Algebra.IsIntegral.isIntegral (R := A) (A := T)
  exact ⟨_, b, e, chart_of_equiv b (plusRing_integralClosure p A E hA) hb e he, he⟩

end Charts

section Points

variable {W Ω : Type*} [CommRing W] [CommRing Ω] [Algebra W Ω] [IsIntegrallyClosedIn W Ω]

/-- Restrict an integral map to the integrally closed target. -/
private theorem restrict_integral {A D : Type*} [CommRing A] [CommRing D]
    (b : A →+* D) (hb : b.IsIntegral) (φ : D →+* Ω)
    (hφ : ∀ a, φ (b a) ∈ (algebraMap W Ω).range) :
    ∃! y : D →+* W, (algebraMap W Ω).comp y = φ := by
  let i := algebraMap W Ω
  have hi := IsIntegralClosure.algebraMap_injective W W Ω
  let x := (φ.comp b).codRestrictOfInjective i hi hφ
  have hx : φ.comp b = i.comp x := ((φ.comp b).codRestrictOfInjective_comp i hi hφ).symm
  have hm (d : D) : ∃ w, i w = φ d := by
    have hd := (hb d).map φ
    rw [hx] at hd
    exact IsIntegrallyClosedIn.isIntegral_iff.mp hd.of_comp
  exact ⟨φ.codRestrictOfInjective i hi hm, φ.codRestrictOfInjective_comp i hi hm,
    φ.eq_codRestrictOfInjective i hi hm⟩

/-- If a map E → Ω takes the image of A into W, it restricts uniquely
to a map from the integral closure of A in E to W. -/
theorem integralClosure_lift {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]
    (φ : E →+* Ω) (hφ : ∀ a : A, φ (algebraMap A E a) ∈ (algebraMap W Ω).range) :
    ∃! y : integralClosure A E →+* W,
      (algebraMap W Ω).comp y = φ.comp (algebraMap (integralClosure A E) E) :=
  restrict_integral (algebraMap A (integralClosure A E)) (Algebra.IsIntegral.isIntegral
    (R := A) (A := integralClosure A E)) _ hφ

/-- A generic point of the finite étale algebra over an integral point of A
restricts uniquely to an integral point of the chart extending the given one. -/
theorem finiteEtaleChart_lift {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
    {A D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} {b : A ⟶ D}
    (hb : FiniteEtaleChart (P := P) b) {E : Type u} [CommRing E]
    [Algebra (Localization.Away (p : A)) E] (e : Localization.Away (p : D) ≃+* E)
    (he : e.toRingHom.comp (invertMap p b.hom.toRingHom) =
      algebraMap (Localization.Away (p : A)) E) (x : A →+* W) (φ : E →+* Ω)
    (hφ : ∀ a : A, φ (algebraMap (Localization.Away (p : A)) E
      (algebraMap A (Localization.Away (p : A)) a)) = algebraMap W Ω (x a)) :
    ∃! y : D →+* W, y.comp b.hom.toRingHom = x ∧
      (algebraMap W Ω).comp y = (φ.comp e.toRingHom).comp (algebraMap D _) := by
  let ψ := (φ.comp e.toRingHom).comp (algebraMap D (Localization.Away (p : D)))
  have hψ (a : A) : ψ (b.hom.toRingHom a) = algebraMap W Ω (x a) := by
    rw [← hφ, ← he, RingHom.comp_apply e.toRingHom, invertMap_apply]
    rfl
  obtain ⟨y, hy, hu⟩ := restrict_integral b.hom.toRingHom hb.2.1 ψ
    (fun a ↦ ⟨x a, (hψ a).symm⟩)
  refine ⟨y, ⟨RingHom.ext fun a ↦ ?_, hy⟩, fun z hz ↦ hu z hz.2⟩
  exact IsIntegralClosure.algebraMap_injective W W Ω
    ((RingHom.congr_fun hy (b.hom.toRingHom a)).trans (hψ a))

end Points

end Masullo.Foundations.PrismaticSite.AdicConstants
