module

public import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology_Imports

/-!
# Cohomological pullback for the universes of both étale sites

Paper: Complete Theorem I.3.5.3.2, p. 103. Both categories have objects in
Type 1 and arrows in Type 0. Abelian sheafification and left exactness of
left Kan extension are needed with coefficient groups in Type 1. Ext is
computed in Type 2 throughout, as for the algebraic étale pullback.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Cohomology as a functor of the constant abelian coefficient. -/
@[expose] def siteH (n : ℕ) : AddCommGrpCat.{1} ⥤ AddCommGrpCat.{2} :=
  constantSheaf J Ab₁ ⋙ Sheaf.functorH.{2, 1} J n

section Inverse

variable (F : C ⥤ D)

private theorem lanExact [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ Ab₁) ⥤ _) := by
  refine Stacks.Topology.lan_preservesFiniteLimits_of_flat _ fun U ↦ ?_
  have : IsFiltered (CostructuredArrow F.op U) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (unop U))
  have : PreservesFilteredColimitsOfSize.{0,1} (forget Ab₁) :=
    preservesFilteredColimitsOfSize_of_univLE.{1,1,0,1} _
  infer_instance

variable [F.IsContinuous J K] [PreservesFiniteLimits F] [HasFiniteLimits C]

theorem inverseLimits : PreservesFiniteLimits (F.sheafPullback Ab₁ J K) := by
  have : RepresentablyFlat F := flat_of_preservesFiniteLimits _
  have := lanExact F
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

theorem inverseColimits : PreservesFiniteColimits (F.sheafPullback Ab₁ J K) :=
  have := (F.sheafAdjunctionContinuous Ab₁ J K).isLeftAdjoint
  inferInstance

attribute [local instance] inverseLimits inverseColimits

theorem inverseAdditive : (F.sheafPullback Ab₁ J K).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F.sheafPullback Ab₁ J K)
  Functor.additive_of_preservesBinaryBiproducts _

/-- Identification of sections by restriction along the unique map between terminal objects. -/
@[expose] def sectionsIso {T : C} {U : D} (t : IsTerminal T) (u : IsTerminal U) :
    F.sheafPushforwardContinuous Ab₁ J K ⋙ (sheafSections J Ab₁).obj (op T) ≅
      (sheafSections K Ab₁).obj (op U) :=
  (sheafSections K Ab₁).mapIso (u.uniqueUpToIso (t.isTerminalObj F _)).op

/-- The canonical constant sheaf identification for inverse image. -/
@[expose] def constantIso {T : C} {U : D} (t : IsTerminal T) (u : IsTerminal U) :
    constantSheaf J Ab₁ ⋙ F.sheafPullback Ab₁ J K ≅ constantSheaf K Ab₁ :=
  Adjunction.leftAdjointCompIso (constantSheafAdj _ _ t) (F.sheafAdjunctionContinuous Ab₁ J K)
    (constantSheafAdj _ _ u) (sectionsIso J K F t u)

end Inverse

attribute [local instance] inverseLimits inverseColimits inverseAdditive

section Pullback

variable (G : C ⥤ D) [G.IsContinuous J K] [PreservesFiniteLimits G] [HasFiniteLimits C]
  {T : C} {U : D} (t : IsTerminal T) (u : IsTerminal U)

/-- Canonical pullback of cohomology, natural in the abelian group. -/
def siteMap (i : ℕ) : siteH J i ⟶ siteH K i where
  app A := AddCommGrpCat.ofHom {
    toFun := fun x => (Ext.mk₀.{2} ((constantIso J K G t u).inv.app
      (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        ((Ext.mapExactFunctor.{2, 2} (G.sheafPullback Ab₁ J K) x).comp
          (Ext.mk₀.{2} ((constantIso J K G t u).hom.app A)) (add_zero i)) (zero_add i)
    map_zero' := by simp only [Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
    map_add' := by
      intros
      simp only [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add] }
  naturality := by
    intro A B r
    apply AddCommGrpCat.ext
    intro x
    let e := constantIso J K G t u
    let d := Ext.mk₀.{2} (e.inv.app (AddCommGrpCat.of (ULift.{1} ℤ)))
    let F := G.sheafPullback Ab₁ J K
    let a := (constantSheaf J AddCommGrpCat.{1}).map r
    let b := (constantSheaf K AddCommGrpCat.{1}).map r
    let y : Sheaf.H.{2} ((constantSheaf J _).obj A) i := x
    change d.comp (((Ext.mapExactFunctor.{2, 2} F (y.comp (Ext.mk₀.{2} a) (add_zero i)))).comp
      (Ext.mk₀.{2} (e.hom.app B)) (add_zero i)) (zero_add i) =
        (d.comp (((Ext.mapExactFunctor.{2, 2} F y)).comp (Ext.mk₀.{2} (e.hom.app A))
          (add_zero i)) (zero_add i)).comp (Ext.mk₀.{2} b) (add_zero i)
    have h : F.map a ≫ e.hom.app B = e.hom.app A ≫ b := e.hom.naturality r
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, h, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]

/-- Formula on Ext classes, with the constant sheaf identified at both endpoints. -/
theorem siteMap_apply (i : ℕ)
    (A : AddCommGrpCat.{1}) (x : Sheaf.H.{2} ((constantSheaf J _).obj A) i) :
    ((siteMap J K G t u i).app A x : Sheaf.H.{2} ((constantSheaf K _).obj A) i) =
      (Ext.mk₀.{2} ((constantIso J K G t u).inv.app
        (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        ((Ext.mapExactFunctor.{2, 2} (G.sheafPullback Ab₁ J K) x).comp
          (Ext.mk₀.{2} ((constantIso J K G t u).hom.app A)) (add_zero i)) (zero_add i) := by
  rfl

end Pullback

end Masullo.Complete.BettiLattices.ProperBeta
