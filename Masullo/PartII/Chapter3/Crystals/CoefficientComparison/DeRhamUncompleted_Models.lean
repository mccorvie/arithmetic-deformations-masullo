module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Alternating
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Descent
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Affine
import Mathlib.CategoryTheory.Sites.LeftExact
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Complexes on the affine étale presentations

Reorder the simplex and presentation indices to compute the derived simplex
limit by alternating cofaces. On the étale side compute the derived restriction
of a family of complexes of cartesian modules term by term.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Descent
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2
open AlgebraicTopology
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard ChartComparison.smallPairs
  additive addF
universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "Pairs" => Chart f × SimplexCategory
local notation "A₀" => A ⧸ G.I

/-- Form the alternating Čech–Alexander complex in the simplex direction. -/
@[expose] public def alexander : (Pairs ⥤ ModuleCat.{u} A₀) ⥤ CochainComplex (Chart f ⥤ ModuleCat.{u} A₀) ℕ :=
  Functor.curry ⋙ (Functor.flipping).functor ⋙ alternatingCofaceMapComplex _

private def rearrange : (Pairs ⥤ ModuleCat.{u} A₀) ≌ (SimplexCategory ⥤ Chart f ⥤ ModuleCat.{u} A₀) :=
  Functor.currying.symm.trans Functor.flipping

private def simpleLimit :
    Precision.fibreLimit (Chart f) SimplexCategory A₀ ≅ (rearrange f).functor ⋙ lim := by
  let a := (constLimAdj (J := SimplexCategory) (C := Chart f ⥤ ModuleCat.{u} A₀)).comp (rearrange f).symm.toAdjunction
  refine Adjunction.rightAdjointUniq (Precision.fibreAdjunction (Chart f) SimplexCategory A₀)
    (a.ofNatIsoLeft (NatIso.ofComponents (fun H =>
      NatIso.ofComponents (fun i => Iso.refl (H.obj i.1)) ?_) ?_))
  · intro i j g
    exact (Category.comp_id (𝟙 _ ≫ H.map g.1)).trans ((Category.id_comp _).trans
      (Category.id_comp _).symm)
  · intro H H' v
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The derived simplex limit of a diagram of modules is computed by the
alternating coface maps, naturally in the entire diagram. -/
public theorem simplexModel :
    Nonempty (DerivedCategory.Plus.singleFunctor (Pairs ⥤ ModuleCat.{u} A₀) 0 ⋙ simplex f ≅
      alexander f ⋙ Extension.localize (Chart f ⥤ ModuleCat.{u} A₀)) := by
  let U := (rearrange f).functor
  let L := lim (J := SimplexCategory) (C := Chart f ⥤ ModuleCat.{u} A₀)
  have : EnoughInjectives (SimplexCategory ⥤ Chart f ⥤ ModuleCat.{u} A₀) :=
    EnoughInjectives.of_equivalence (rearrange f).inverse
  have : U.Additive := ⟨by intros; rfl⟩
  have : L.Additive := constLimAdj.right_adjoint_additive
  have : U.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (rearrange f).symm.toAdjunction
  obtain ⟨a⟩ := Alternating.comparison (V := Chart f ⥤ ModuleCat.{u} A₀)
  let i : simplex f ≅ U.rightDerivedFunctorPlus ⋙ L.rightDerivedFunctorPlus :=
    Functor.rightDerivedFunctorPlusNatIso (simpleLimit f) ≪≫
      Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic U L
        (fun E hE => by
          have : Injective (U.obj E) := U.injective_obj_of_injective hE
          exact L.rightAcyclic_of_injective _)
  exact ⟨Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor _ 0) i ≪≫
    Functor.isoWhiskerRight
      (Precision.single (𝟭 (Pairs ⥤ ModuleCat.{u} A₀)) U (fun _ => U.rightAcyclic_of_exact _))
      L.rightDerivedFunctorPlus ≪≫ Functor.isoWhiskerLeft U a⟩

local notation "J" => Scheme.AffineEtale.topology X
section
/-- The whole diagram of affine sections is acyclic on cartesian modules. -/
public theorem cartesian
    (M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
    (hM : FiniteCartesian (affineEtaleRings X) M)
    (φ : Foundations.ChartSite.ScalarAction A₀ (affineEtaleRings X ⋙ forget₂ _ RingCat))
    (F : Sheaf J (ModuleCat.{u} A₀)) (e : φ.presheaf.obj M ≅ F.obj) :
    (sections f).rightAcyclic F := by
  have : PreservesFiniteLimits (sections f) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A₀) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Chart.toAffineEtale f)))
  exact ChartComparison.acyclic_of_evaluations (sections f) F (fun i =>
    Affine.acyclic i.U M φ F hM e)

/-- Natural comparison on a family of complexes of acyclic sheaves. -/
public theorem sectionModel {B : Type*} [Category* B]
    (L : B ⥤ CochainComplex (Sheaf J (ModuleCat.{u} A₀)) ℕ)
    (h : ∀ b n, (sections f).rightAcyclic ((L.obj b).X n)) :
    Nonempty (L ⋙ Extension.localize _ ⋙ derivedSections f ≅
      L ⋙ (sections f).mapHomologicalComplex (.up ℕ) ⋙ Extension.localize _) := by
  let u := Functor.whiskerLeft L (Extension.unit (sections f))
  have hu (b : B) : IsIso (u.app b) := Extension.unit_iso (sections f) (L.obj b) (h b)
  have : IsIso u := NatIso.isIso_of_isIso_app u
  exact ⟨(asIso u).symm⟩
end


end Masullo.ADIV.UncompletedCoefficientComparison.Descent
