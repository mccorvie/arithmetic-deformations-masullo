module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge
public import Masullo.Foundations.PrismaticSite.QCrystallinePeriod

import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Scalars_Imports

/-!
# Cohomology of the localized étale source

Paper: Complete I.3.5.3.2, p. 103. Collapse the two exact extensions
and the changes of universe using the right adjoints on modules.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open StacksDraft.DerivedCategoryHomology ConstantsArrow

section Transport

variable {R T : Type} [CommRing R] [CommRing T]
  {U V : Type 1} [CommRing U] [CommRing V]

private def transport (f : R →+* T) (g : U →+* V) (u : R ≃+* U)
    (v : T ≃+* V) (h : ∀ a, v (f a) = g (u a)) :
    ModuleCat.extendScalars.{1,1,1} g ⋙ ModuleCat.restrictScalars.{1} v.toRingHom ≅
      ModuleCat.restrictScalars.{1} u.toRingHom ⋙ ModuleCat.extendScalars.{0,0,1} f := by
  let a : ModuleCat.{1} U ≌ ModuleCat.{1} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv u
  let b : ModuleCat.{1} V ≌ ModuleCat.{1} T :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv v
  let adj := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} g).comp b.toAdjunction
  have he : v.symm.toRingHom.comp g = f.comp u.symm.toRingHom := by
    ext x
    obtain ⟨r, rfl⟩ := u.surjective x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply, ← h]
  let e := (ModuleCat.restrictScalarsComp.{1} g v.symm.toRingHom).symm ≪≫
    ModuleCat.restrictScalarsComp'.{1} u.symm.toRingHom f _ he
  exact (adj.ofNatIsoRight e).leftAdjointUniq
    (a.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj.{1,0,0} f))

private theorem exactExtension (f : R →+* T) (hf : f.Flat) :
    Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{0,0,1} f) := by
  let := f.toAlgebra
  have : Module.Flat R T := hf
  let F := ModuleCat.extendScalars.{0,0,1} f
  have h : ∀ S : ShortComplex (ModuleCat.{1} R), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact T hS
  have hh : Limits.PreservesFiniteLimits F ∧ Limits.PreservesFiniteColimits F :=
    ((Functor.exact_tfae F).out 2 4).mp h
  exact hh.1

end Transport

local notation "W₁" => (ULift d.W : Type 1)
local notation "F₁" => ModuleCat.extendScalars (liftedScalars (cyclo d))
local notation "F₂" => ModuleCat.extendScalars (algebraMap d.W Tₚ)
local notation "E" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := d.W))))

/-- Remove the lift on the p-adic coefficients. -/
@[expose] def lower (p : Nat.Primes) [Fact p.val.Prime] :
    ModuleCat.{1} (ULift.{1} ℤ_[p.val]) ⥤ ModuleCat.{1} ℤ_[p.val] :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := ℤ_[p.val])).symm.toRingHom

private def combine :
    F₁ ⋙ E ⋙ F₂ ≅ lower p ⋙ ModuleCat.extendScalars (ProperBeta.padicScalars d) :=
  Functor.isoWhiskerRight
    (transport (ConstantsArrow.padicScalars (cyclo d)) (liftedScalars (cyclo d))
      ULift.ringEquiv.symm ULift.ringEquiv.symm (fun _ => rfl)) F₂ ≪≫
  Functor.isoWhiskerLeft (lower p)
    (ModuleCat.extendScalarsComp.{0,1} (ConstantsArrow.padicScalars (cyclo d))
      (algebraMap d.W Tₚ)).symm

open DerivedCategory in
private def invertHomology (i : ℤ) :
    invertMuLarge d ⋙ H₁(Tₚ,i) ≅ H₁(d.W,i) ⋙ F₂ := by
  let F := ModuleCat.extendScalars.{0,0,1} (algebraMap d.W Tₚ)
  have := (ModuleCat.extendRestrictScalarsAdj.{1,0,0} (algebraMap d.W Tₚ)).isLeftAdjoint
  have : Limits.PreservesFiniteLimits F :=
    exactExtension _ (by
      exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Tₚ (Submonoid.powers d.μ)))
  refine Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{1} d.W) (.up ℤ))
    (Q ⋙ invertMuLarge d ⋙ H₁(Tₚ,i)) (Q ⋙ H₁(d.W,i) ⋙ F₂) _ _ ?_
  exact Functor.isoWhiskerRight (invertMuLargeFactors d) (H₁(Tₚ,i)) ≪≫
    F.mapDerivedCategoryHomologyIsoAux i

/-- Paper: Complete I.3.5.3.2, p. 103. Flatness over the p-adic integers,
then localization at μ, on the unbounded derived category. -/
def localizedHomology (i : ℤ) :
    extendConstants (cyclo d) ⋙ largeLocalization d ⋙ H₁(Tₚ,i) ≅
      H₁(Rₚ,i) ⋙ lower p ⋙ ModuleCat.extendScalars (ProperBeta.padicScalars d) := by
  let U := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := d.W)).symm.toRingHom
  let e := Functor.isoWhiskerLeft U.mapDerivedCategory (invertHomology d i) ≪≫
    Functor.isoWhiskerRight (mapDerivedCategoryHomologyIso U i) F₂
  exact Functor.isoWhiskerLeft (extendConstants (cyclo d)) e ≪≫
    Functor.isoWhiskerRight (extendConstantsHomology (cyclo d) i) (E ⋙ F₂) ≪≫
    Functor.isoWhiskerLeft (H₁(Rₚ,i)) (combine d)

attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {Y Z : Scheme.{0}} {s : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {t : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])} (D : ModelCover (K := (cyclo d).C) s)
  (G : ModelCover (K := (cyclo d).C) t)

local instance padicAlgebra : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra

/-- Integral analytic cohomology in the original scalar universe. -/
@[expose] def analyticH (i : ℤ) : ModuleCat.{1} ℤ_[p.val] :=
  (lower p).obj ((H₁(Rₚ,i)).obj (etaleLimit (cyclo d) D))

/-- Paper: Complete I.3.5.3.2, p. 103. The actual localized BMS source
computes the scalar extension of integral analytic cohomology. -/
def sourceIso (i : ℤ) :
    ModuleCat.of Tₚ (Tₚ ⊗[ℤ_[p.val]] analyticH d D i) ≅
      (H₁(Tₚ,i)).obj (localizedSourceLarge d D) :=
  (localizedHomology d i).symm.app (etaleLimit (cyclo d) D)

section Negative

open CategoryTheory.Limits DerivedCategory.Plus Opposite
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

private theorem nonnegative {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {A : Type 1} [CommRing A] (F : C ⥤ ℕᵒᵖ ⥤ ModuleCat.{1} A) [F.Additive] (X : C) :
    (ι.obj ((RlimModules A).obj ((derivedSections F).obj X))).IsGE 0 := by
  let L : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _ := lim
  let : L.Additive := Functor.additive_of_preserves_binary_products _
  have h₀ : (Q.obj ((inDegreeZero C).obj X)).IsGE 0 := by
    have : ((inDegreeZero C).obj X).obj.IsStrictlyGE 0 :=
      inferInstanceAs (((CochainComplex.singleFunctor C 0).obj X).IsStrictlyGE 0)
    exact Functor.isGE_Q_obj _ _
  have : ((derivedSections F).obj X).IsGE 0 :=
    F.isGE_rightDerivedFunctorPlus_obj (Q.obj ((inDegreeZero C).obj X)) 0
  rw [isGE_ι_obj_iff]
  exact L.isGE_rightDerivedFunctorPlus_obj ((derivedSections F).obj X) 0

/-- The actual analytic limit has no cohomology in negative degrees. -/
theorem analyticH_negative (i : ℤ) (hi : i < 0) : IsZero (analyticH d D i) := by
  let := AnalyticSite.AnalyticEtale.finiteLimits (ProEtale.rigid_analytic D)
  let S := ProEtale.analyticData D.rigid (ProEtale.rigid_analytic D)
  have : (etaleLimit (cyclo d) D).IsGE 0 :=
    nonnegative (levelwise (global S Rₚ)) (constantTower S p.val)
  have : (lower p).PreservesZeroMorphisms := by unfold lower; infer_instance
  exact (lower p).map_isZero (DerivedCategory.isZero_of_isGE (etaleLimit (cyclo d) D) 0 i hi)

end Negative

variable [IsProper t] (f : Y ⟶ Z)

/-- Pullback induced by the morphism of derived limits. -/
@[expose] def analyticMap (hf : f ≫ t = s) (i : ℤ) :
    analyticH d G i ⟶ analyticH d D i :=
  (H₁(Rₚ,i) ⋙ lower p).map (ConstantsAssembly.etalePullback (cyclo d) D G f hf)

theorem sourceIso_natural (hf : f ≫ t = s) (i : ℤ) :
    ModuleCat.ofHom ((analyticMap d D G f hf i).hom.baseChange Tₚ) ≫ (sourceIso d D i).hom =
      (sourceIso d G i).hom ≫ (H₁(Tₚ,i)).map (sourcePullback d D G f hf) :=
  (localizedHomology d i).inv.naturality (ConstantsAssembly.etalePullback (cyclo d) D G f hf)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
