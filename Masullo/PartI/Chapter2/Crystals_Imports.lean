module

public import Masullo.PartI.Chapter2.CrystallineSite.Diagram
public import Masullo.PartI.Chapter2.CrystallineSite.Residue
public import Masullo.PartI.Chapter2.Crystals.StratificationComparison
public import Masullo.PartI.Chapter2.Crystals.ConnectionComparison
public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Cosimplicial
public import StacksFrontier.Algebra.Homology.DerivedCategory.InjectiveResolutionDerived
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonIso
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLefflerDerivedVanishing
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Masullo.Foundations.ChartSite.Cohomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Masullo.Foundations.ChartSite.FibreAcyclicity
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
public import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.InjectiveModuleSheafAcyclicityAtMorphismUniverse
public import StacksFrontier.CategoryTheory.Sites.Modules.ModuleSheavesAsConstantRingModules
public import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres.Acyclic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.RingTheory.Etale.Pi

/-! Proof-only imports for the crystals and connections of §I.2.2. -/

-- Keep the syntax imported by FibreAcyclicity private. Only the following
-- facts about the small étale site are needed in the comparison.
public section
noncomputable section
namespace Masullo.Complete.Crystals

open AlgebraicGeometry CategoryTheory Opposite Limits TensorProduct
  Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.EtaleChart
open scoped AlgebraicGeometry
universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

theorem siteAtIndexContinuous (i : I) : (atIndex D i).IsContinuous
    (Scheme.AffineEtale.topology _) (topology D) :=
  instAtIndexContinuous D i

def siteQC {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    Sheaf (Spec R).smallEtaleTopology Ab.{u} :=
  fibreQC M

theorem siteQC_rightAcyclic {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (U : (Spec R).Etale) (hU : IsAffine U.left) :
    (sheafToPresheaf (Spec R).smallEtaleTopology Ab.{u} ⋙
      (evaluation _ _).obj (op U)).rightAcyclic (siteQC M) :=
  fibreQC_rightAcyclic M U hU

variable {R B : CommRingCat.{u}} (M : ModuleCat.{u} R)

def siteQCSection (U : (Spec R).Etale) (r : Γ(U.left, ⊤)) (m : M) :
    (siteQC M).obj.obj (op U) :=
  fibreQCSection M U r m

theorem siteQCSection_map {U V : (Spec R).Etale} (g : V ⟶ U)
    (r : Γ(U.left, ⊤)) (m : M) :
    (siteQC M).obj.map g.op (siteQCSection M U r m) =
      siteQCSection M V (g.left.appTop r) m :=
  fibreQCSection_map M g r m

theorem siteQC_tensor (f : R ⟶ B) (p : Spec B ⟶ Spec R) [Etale p]
    (hp : Spec.map f = p) :
    letI := f.hom.toAlgebra
    ∃ e : AddCommGrpCat.of (B ⊗[R] M) ≅ (siteQC M).obj.obj (op (Scheme.Etale.mk p)),
      ∀ b m, e.hom (b ⊗ₜ[R] m) =
        siteQCSection M (Scheme.Etale.mk p) ((Scheme.ΓSpecIso B).inv b) m :=
  fibreQC_tensor M f p hp

end Masullo.Complete.Crystals
