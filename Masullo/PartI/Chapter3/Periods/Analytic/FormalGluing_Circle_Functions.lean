module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Charts
public import Mathlib.AlgebraicGeometry.Scheme
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.FiniteAlgebra

/-!
# Spectra of analytic functions on étale spaces over an affinoid

Paper: Complete Theorem I.3.5.3.2, p. 103. The global functions on the adic spectrum of a complete
sheafy pair are the ring of the pair, naturally in the pair. An étale space over an affinoid has
a map from the spectrum of its functions to the spectrum of the ring of the affinoid.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open AlgebraicGeometry (Spec)

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

private def presIso (A : Test) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) :
    globalFunctions.obj (op (ofPresentation A.pair P h (A.sheaf.isSheaf P h))) ≅
      CommRingCat.of A.R :=
  (forget₂ TopCommRingCat CommRingCat).mapIso (presentationLimitPreAdicSpaceTopIso P
    A.pair.plus A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h)

private theorem presNat (A B : Test) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) (Q : PairOfDefinition B.R)
    (k : Q.ringOfDefinition ≤ B.pair.plus) (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPresentation A.pair P h (A.sheaf.isSheaf P h)
      B.pair Q k (B.sheaf.isSheaf Q k) φ).op ≫ (presIso B Q k).hom =
        (presIso A P h).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  apply (cancel_epi (presIso A P h).inv).mp
  rw [Iso.inv_hom_id_assoc]
  have e := congrArg Pair.Hom.toRingHom
    (presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap
      P Q A.pair B.pair h k (B.sheaf.isSheaf Q k) φ)
  rw [presentationLimitHomPairHom_toRingHom,
    presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp] at e
  apply CommRingCat.hom_ext
  change _ = φ.toRingHom
  simp only [globalFunctions, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    Quiver.Hom.unop_op, comapOfPresentation_hom]
  exact e

/-- The global functions on the adic spectrum of a complete sheafy pair. -/
def testFunctions (A : Test) : globalFunctions.obj (op A.space) ≅ CommRingCat.of A.R :=
  globalFunctions.mapIso (ofPairIsoOfPresentation A.pair A.sheaf
    A.sheaf.exists_compatible_isSheaf.choose
    A.sheaf.exists_compatible_isSheaf.choose_spec.1).symm.op ≪≫
    presIso A A.sheaf.exists_compatible_isSheaf.choose
      A.sheaf.exists_compatible_isSheaf.choose_spec.1

/-- The identification of functions is natural for morphisms of adic spectra. -/
theorem testFunctions_naturality {A B : Test} (f : B.space ⟶ A.space) :
    globalFunctions.map f.op ≫ (testFunctions B).hom =
      (testFunctions A).hom ≫ CommRingCat.ofHom ρ(f) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Test.map φ = f :=
    ⟨Test.pull f, AdicSpace.comapOfPair_ofPairHomEquiv _ _ _⟩
  rw [Test.pull_map]
  let P := A.sheaf.exists_compatible_isSheaf.choose
  let Q := B.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  have k : Q.ringOfDefinition ≤ B.pair.plus := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  change _ ≫ globalFunctions.map (ofPairIsoOfPresentation B.pair B.sheaf Q k).inv.op ≫
      (presIso B Q k).hom =
    (globalFunctions.map (ofPairIsoOfPresentation A.pair A.sheaf P h).inv.op ≫
      (presIso A P h).hom) ≫ _
  rw [Category.assoc, ← presNat A B P h Q k]
  erw [← globalFunctions.map_comp_assoc, ← globalFunctions.map_comp_assoc,
    ← op_comp, ← op_comp, comapOfPresentation_ofPairIsoOfPresentation_inv]
  rfl

/-- The adic spectrum of a strongly noetherian Tate ring is locally noetherian and analytic. -/
theorem test_noetherian (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] :
    D.space.IsLocallyNoetherianAnalytic :=
  AdicSpace.IsLocallyNoetherianAnalytic.of_iso
    (AdicSpace.ofPairIsoOfPresentation D.pair D.sheaf
      D.sheaf.exists_compatible_isSheaf.choose
      D.sheaf.exists_compatible_isSheaf.choose_spec.1)
    (.spa _ _ D.pair.isRingOfIntegralElements.isPowerBounded_of_mem _)

variable (D : Test)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectrum of the analytic functions on an étale
space over an affinoid, over the spectrum of the ring of the affinoid. -/
@[expose] def functionSpace : AnalyticEtale D.space ⥤ Over (Spec (CommRingCat.of D.R)) where
  obj V := Over.mk (Spec.map ((testFunctions D).inv ≫ globalFunctions.map V.π.op))
  map {V W} f := Over.homMk (Spec.map (globalFunctions.map ((AnalyticEtale.toAdic _).map f).op)) (by
    refine (AlgebraicGeometry.Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    refine (Category.assoc _ _ _).trans (congrArg ((testFunctions D).inv ≫ ·) ?_)
    exact (globalFunctions.map_comp _ _).symm.trans
      (congrArg (fun k ↦ globalFunctions.map (Quiver.Hom.op k)) (AnalyticEtale.w f)))
  map_id V := by
    apply Over.OverMorphism.ext
    refine (congrArg Spec.map ?_).trans (AlgebraicGeometry.Spec.map_id _)
    exact (congrArg (fun k ↦ globalFunctions.map (Quiver.Hom.op k))
      ((AnalyticEtale.toAdic _).map_id V)).trans (globalFunctions.map_id _)
  map_comp f g := by
    apply Over.OverMorphism.ext
    refine (congrArg Spec.map ?_).trans (AlgebraicGeometry.Spec.map_comp _ _)
    exact (congrArg (fun k ↦ globalFunctions.map (Quiver.Hom.op k))
      ((AnalyticEtale.toAdic _).map_comp f g)).trans (globalFunctions.map_comp _ _)

end Masullo.Complete.BettiLattices.FormalGluing
