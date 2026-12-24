module

public import StacksFrontier.Homology.Tor.FlatDerivedExtensionScalars

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Formal
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Localization_Imports

/-!
# Cohomology of the period extension in the universe of the analytic site

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The completed comparison
over the small coefficient category and the analytic comparison are related
by the exact inclusion of small modules into large modules.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite.AOmega.InvertMu
open StacksDraft.DerivedCategoryHomology
open AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section

private def derivedLift {R S : Type} [CommRing R] [CommRing S]
    (F G : ModuleCat.{0} R ⥤ ModuleCat.{1} S) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{0} R) (.up ℤ))
    (Q ⋙ F.mapDerivedCategory) (Q ⋙ G.mapDerivedCategory) _ _
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) Q ≪≫
      G.mapDerivedCategoryFactors.symm)

private def tensorLift {R S : Type} [CommRing R] [CommRing S] (a : R →+* S) :
    ModuleCat.uliftFunctor.{1,0} R ⋙ ModuleCat.extendScalars.{0,0,1} a ≅
      ModuleCat.extendScalars.{0,0,0} a ⋙ ModuleCat.uliftFunctor.{1,0} S := by
  letI := a.toAlgebra
  refine NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (ULift.moduleEquiv (R := R) (M := M))).trans
      (ULift.moduleEquiv (R := S) (M := TensorProduct R S M)).symm)) ?_
  intro X Y f
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  rfl

end

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "T" => Localization.Away (PeriodData.μ d)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "U(" R ")" => (ModuleCat.uliftFunctor R : (ModuleCat R : Type 1) ⥤ (ModuleCat R : Type 2))

/-- Localization on large modules restricts to the given small localization. -/
def localizationLift :
    U(d.W).mapDerivedCategory ⋙ invertMuLarge d ≅ d.invertMu ⋙ U(T).mapDerivedCategory := by
  let a := algebraMap d.W T
  have hf : a.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers d.μ))
  let E := ModuleCat.extendScalars.{0,0,0} a
  let G := ModuleCat.extendScalars.{0,0,1} a
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : PreservesFiniteLimits G := extendScalars_preservesFiniteLimits_of_flat' a hf
  letI := (ModuleCat.extendRestrictScalarsAdj.{1,0,0} a).isLeftAdjoint
  let e : invertMuLarge d ≅ G.mapDerivedCategory :=
    Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{1} d.W) (.up ℤ))
      (Q ⋙ invertMuLarge d) (Q ⋙ G.mapDerivedCategory) _ _
      (invertMuLargeFactors d ≪≫ G.mapDerivedCategoryFactors.symm)
  exact Functor.isoWhiskerLeft _ e ≪≫ Functor.mapDerivedCategoryCompIso _ _ ≪≫
    derivedLift _ _ (tensorLift a) ≪≫ (Functor.mapDerivedCategoryCompIso E U(T)).symm ≪≫
    Functor.isoWhiskerRight (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso a hf).symm _

/-- The corresponding natural comparison on cohomology, in the direction of β. -/
def localizationH (i : ℤ) :
    d.invertMu ⋙ homologyFunctor (ModuleCat.{0} T) i ⋙ U(T) ≅
      U(d.W).mapDerivedCategory ⋙ invertMuLarge d ⋙ homologyFunctor (ModuleCat.{1} T) i :=
  Functor.isoWhiskerLeft d.invertMu (mapDerivedCategoryHomologyIso U(T) i).symm ≪≫
    Functor.isoWhiskerRight (localizationLift d).symm _

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N))
local instance laurent : Algebra L(N) T := d.toTp.toAlgebra

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Base change to the cohomology
of the lifted completed complex, after inverting μ. -/
def coefficientLeg (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (T ⊗[L(N)] QY g s i) ≃ₗ[T]
      Hmod i ((invertMuLarge d).obj (U(d.W).mapDerivedCategory.obj (completedDW d (siteD g s)))) :=
  let K := completedDW d (siteD g s)
  (completedLocalizedHOfIso d g s h i (Iso.refl K)).toLinearEquiv ≪≫ₗ
    (ULift.moduleEquiv (R := T) (M := Hmod i (d.invertMu.obj K))).symm ≪≫ₗ
    ((localizationH d i).app K).toLinearEquiv

variable {X Y : Over Base(N)}

/-- The localized functor on the large modules, followed by cohomology. -/
@[expose] def localized (i : ℤ) :=
  invertMuLarge d ⋙ homologyFunctor (ModuleCat.{1} T) i

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Naturality of the coefficient
leg, including the comparison of the two module universes. -/
theorem coefficientLeg_natural (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (i : ℤ) (f : X ⟶ Y)
    (x : T ⊗[L(N)] QY Y.hom t i) :
    coefficientLeg d X.hom s hX i ((fQStar s t i f).baseChange T x) =
      (localized d i).map (U(d.W).mapDerivedCategory.map (completedDWPullback d s t f))
        (coefficientLeg d Y.hom t hY i x) := by
  let k := completedDWPullback d s t f
  let a := completedLocalizedHOfIso d Y.hom t hY i (Iso.refl _)
  let b := (localizationH d i).hom.app (completedDW d (siteD X.hom s))
  have h := completedLocalizedHOfIso_naturality d s t hX hY i f
    (Iso.refl _) (Iso.refl _) k ((Category.comp_id k).trans (Category.id_comp k).symm)
  exact (congrArg (fun z => b (ULift.up z)) (ConcreteCategory.congr_hom h x)).trans
    (ConcreteCategory.congr_hom ((localizationH d i).hom.naturality k) (ULift.up (a.hom x)))

open scoped ChangeOfRings in
/-- The localization comparison uses the change of module universe on
tensors, carrying each lifted generator to the lift of the ordinary tensor. -/
theorem localizationH_eq (i : ℤ) :
    let a := algebraMap d.W T
    have hf : a.Flat := RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat T (Submonoid.powers d.μ))
    let E := ModuleCat.extendScalars.{0,0,0} a
    let G := ModuleCat.extendScalars.{0,0,1} a
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    letI : PreservesFiniteLimits G := extendScalars_preservesFiniteLimits_of_flat' a hf
    letI := (ModuleCat.extendRestrictScalarsAdj.{1,0,0} a).isLeftAdjoint
    let e : invertMuLarge d ≅ G.mapDerivedCategory :=
      Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{1} d.W) (.up ℤ))
        (Q ⋙ invertMuLarge d) (Q ⋙ G.mapDerivedCategory) _ _
        (invertMuLargeFactors d ≪≫ G.mapDerivedCategoryFactors.symm)
    ∃ σ : U(d.W) ⋙ G ≅ E ⋙ U(T),
      (∀ (M : ModuleCat.{0} d.W) (x : M),
        (σ.hom.app M).hom ((1 : T) ⊗ₜ[d.W, a] (ULift.up x : U(d.W).obj M)) =
          ULift.up ((1 : T) ⊗ₜ[d.W, a] x)) ∧
      let L := U(d.W) ⋙ G
      let R := E ⋙ U(T)
      let u : L.mapDerivedCategory ≅ R.mapDerivedCategory :=
        Localization.liftNatIso Q (HomologicalComplex.quasiIso (ModuleCat.{0} d.W) (.up ℤ))
          (Q ⋙ L.mapDerivedCategory) (Q ⋙ R.mapDerivedCategory) _ _
          (L.mapDerivedCategoryFactors ≪≫
            Functor.isoWhiskerRight (NatIso.mapHomologicalComplex σ (.up ℤ)) Q ≪≫
            R.mapDerivedCategoryFactors.symm)
      let w := Functor.isoWhiskerLeft U(d.W).mapDerivedCategory e ≪≫
        Functor.mapDerivedCategoryCompIso U(d.W) G ≪≫ u ≪≫
        (Functor.mapDerivedCategoryCompIso E U(T)).symm ≪≫
        Functor.isoWhiskerRight (RingTheory.TorIndependence.flatDerivedExtensionScalarsIso a hf).symm
          U(T).mapDerivedCategory
      localizationH d i =
        Functor.isoWhiskerLeft d.invertMu (mapDerivedCategoryHomologyIso U(T) i).symm ≪≫
          Functor.isoWhiskerRight w.symm _ := by
  exact ⟨tensorLift (algebraMap d.W T), fun _ _ => rfl, rfl⟩

end Masullo.Complete.BettiLattices.ProperBetaMaster
