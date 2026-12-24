module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Frames
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Cochains
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Restriction
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Simplices
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Taylor

/-! # Barratt–Eccles algebras of the crystalline bar

Complete I.1.6.3.1, I.1.6.4.3, I.2.1.2.1 and I.3.2.1.4. The underlying
cochain complex carries the full action over the uncompleted Habiro ring.
The comparison on cohomology uses the singleton summand. Its nullary
compatibility holds on classes, with a strict obstruction on cochains.
The geometric comparison is the substitution on the two nerves.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "RH" => CommRingCat.of Habiro
local notation "Ev" => ChainAlgebra.evaluation RH
local notation "ιD" => DerivedCategory.Plus.ι

open SiteMultiplication

/-- Forget a zigzag of strict weak equivalences to the ordinary derived category. -/
theorem BEZigzag.derived {R : CommRingCat.{0}} {A B : BEAlgebra R} (h : BEZigzag A B) :
    Nonempty (Q.obj A.X ≅ Q.obj B.X) := by
  induction h with
  | rel A B h =>
    obtain ⟨u,hu⟩ := h
    have : QuasiIso u.map := hu
    exact ⟨asIso (Q.map u.map)⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih ik => exact ⟨ih.some ≪≫ ik.some⟩

variable (Y : SmSch)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The global algebra represents
crystalline cohomology. Its zigzag to the site also gives a graded algebra
equivalence for the products of the two strict dg models. -/
theorem globalBE_cohomology :
    Nonempty (Q.obj (globalBEFunctor.obj (op Y)).X ≅ (ιD).obj (cohomology Y)) ∧
    Nonempty (GradedProduct.Equivalence (globalBEFunctor.obj (op Y)).graded
      (siteBEAlgebra Y).graded) :=
  ⟨⟨(globalBE_site Y).derived.some ≪≫ siteBEDerived Y⟩, (globalBE_site Y).graded⟩

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The chart comparison is strict
in every arity, and its underlying derived arrow is the raw bar map
preserving the specified geometric cup and unit. -/
theorem geometricBE_comparison (M : HyperModel ⊥ (chartRule Y)) :
    BEQuasiIso RH (geometricBEMap Y) ∧
    (siteBEDerived Y).inv ≫ Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom =
      (rawIso Y).hom ≫ rawBarChange.hom.app (op Y) ≫ (allAffineSectionsIso Y M).hom ∧
    Respects ((siteBEDerived Y).inv ≫ Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom)
      (μsite Y) (ηsite Y) (μcharts Y M) (ηcharts Y M) :=
  ⟨geometricBEMap_weak Y, geometricBEMap_raw Y M, geometricBEMap_respects Y M⟩

/-- The Taylor extension of the underlying global complex computes
the derived extension of the site, in power series coordinates. -/
theorem globalBETaylor_cohomology :
    Nonempty (Q.obj (globalBETaylor.obj (op Y)) ≅
      (scalarExtension taylorSeries).functor.obj ((ιD).obj (cohomology Y))) :=
  globalBE_change_site taylorSeries Y

/-- The coordinate change between the graded product of the genuine action
and the earlier singleton presentation. -/
def realizationBEComparison {R : CommRingCat.{0}} (A : ChainAlgebra R) :
    GradedProduct.Equivalence (realizationBEAlgebra A).graded (realizationGraded A) :=
  (singletonBEGraded A).symm.trans (realizationEquivalence A)

theorem realizationBEComparison_hom {R : CommRingCat.{0}} (A : ChainAlgebra R) (p : ℤ) :
    ((realizationBEComparison A).iso p).hom =
      homologyMap (RealizationBE.alignment ((InjectionBar.realization R).obj A)).hom p := by
  change ((singletonBEGraded A).iso p).inv ≫ ((realizationEquivalence A).iso p).hom = _
  rw [realizationEquivalence_iso, RealizationBE.singleton_factor]
  exact ((singletonBEGraded A).iso p).inv_hom_id_assoc _

/-- Paper: Complete I.1.6.4.3, p. 46. The affine functor has the specified
underlying cohomology functor, naturally in all algebra homomorphisms. -/
def affineBECohomology :
    affineBEFunctor ⋙ BEAlgebra.forget RH ⋙ Q ≅ habiroCohomology := by
  let e : habiroAlgebraFunctor ⋙ Ev ⋙ Q ≅ affineBEFunctor ⋙ BEAlgebra.forget RH ⋙ Q :=
    NatIso.ofComponents (fun A ↦ singletonDerived (habiroAlgebraFunctor.obj A))
      (fun f ↦ (singletonDerived_natural (habiroAlgebraFunctor.map f)).symm)
  exact e.symm ≪≫ habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit

/-- Already over the uncompleted base, the discrete base algebra exhibits
the obstruction to a strict vertex comparison through the singleton. -/
theorem habiro_singleton_obstruction :
    let B := CommAlgCat.of Habiro Habiro
    let A := (RelativeAlgebra.discrete Habiro).embed.obj B
    let N := (Functor.const SimplexCategory).obj B
    ∀ f : (totalization Habiro).obj N ⟶ A.level (FintypeCat.of (Fin 1)),
      ¬ PreservesVertices N (realizationBEAlgebra A) (f ≫ RealizationBE.singleton A) := by
  have : Nontrivial Habiro := by
    refine ⟨0,1,fun he ↦ ?_⟩
    have h := congrArg taylorSeries he
    rw [map_zero, map_one] at h
    exact zero_ne_one h
  intro B A N f
  have : Nontrivial B := inferInstanceAs (Nontrivial Habiro)
  exact RealizationBE.discrete_obstruction (RelativeAlgebra.discrete Habiro) B f

end Masullo.Complete.EInfinity
