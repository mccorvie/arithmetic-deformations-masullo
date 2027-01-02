module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexLegs
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsStrict
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Discrete

/-!
# The legs of the strict resolution

Paper: Complete I.2.1.2.1, pp. 55–56. The cone associated to a strict resolution has
as its legs the actual maps of the ordinary cone, after reindexing.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


open Limits HomotopyCategory Holim CAlgEndpoint
attribute [local instance] uliftCategory

variable {A I : Type 1} [Category.{0} A] [Category.{0} I]
  {J : Type} [Category.{0} J] {D : SSet.{1}}
  (G : J ⥤ A) (B : Cone G)

private theorem strict_edge (z : (nerve (ULift.{1} J)) _⦋0⦌) :
    ((joinLeg z).map (RowLimit.strict G B)).edge =
      ComposableArrows.mk₁ (B.π.app (nerveEquiv z).down) := by
  let X : ComposableArrows A 1 := RowLimit.arrows G B z
  have h : (⟨X.obj 0, X.obj 1, X.hom⟩ : Quiver.Total A) =
      ⟨B.pt, G.obj (nerveEquiv z).down, B.π.app (nerveEquiv z).down⟩ :=
    by
      have r := RowLimit.arrows_map G B z 0
      rw [ComposableArrows.totalArrow_def] at r
      exact r
  have a := congrArg (fun t : Quiver.Total A => ComposableArrows.mk₁ t.hom) h
  refine Eq.trans ?_ a
  exact (ComposableArrows.mk₁_hom X).symm

private theorem move_edge {K L : SSet.{1}} (f : K ⟶ L) (z : K _⦋0⦌) :
    ((joinLeg z).map (join.map (𝟙 Δ[0]) f)).edge = (joinLeg (f.app _ z)).edge := by
  change (join.map (𝟙 Δ[0]) f).app _
    (SSet.yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm z))) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, ← join.map_comp, Category.id_comp,
    SSet.yonedaEquiv_symm_comp]
  rfl

variable (e : I ≌ ULift.{1} J) (q : nerve A ⟶ D)
local notation "P" => (e.functor ⋙ ULift.downFunctor ⋙ G)

/-- Reindex the strict cone before reading off its projections. -/
@[expose] def lifted : join Δ[0] (nerve I) ⟶ D :=
  join.map (𝟙 Δ[0]) (nerveMap e.functor) ≫ RowLimit.strict G B ≫ q

theorem lifted_base : join.inr _ _ ≫ lifted G B e q = nerveMap P ≫ q := by
  rw [lifted, join.inr_map_assoc, ← Category.assoc (join.inr _ _), RowLimit.strict_right]
  rfl

theorem lifted_tip : tip (lifted G B e q) = q.app (op ⦋0⦌) (nerveEquiv.symm B.pt) := by
  rw [tip, joinApex, ← SSet.yonedaEquiv_comp, lifted, join.inl_map_assoc, Category.id_comp,
    ← Category.assoc, RowLimit.strict_left, SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv_const]

/-- The class of a projection to a term of the original diagram. -/
@[expose] def leg {F : I ⥤ A} (c : join Δ[0] (nerve I) ⟶ D)
    (h : join.inr _ _ ≫ c = nerveMap F ≫ q) (i : I) :
    HomotopyCategory.mk (tip c) ⟶ (diagram q).obj (F.obj i) :=
  homMk (proj c h (nerveEquiv.symm i)) ≫ eqToHom (diagram_obj_nerveMap F q i)

theorem lifted_leg (i : I) :
    eqToHom (congrArg HomotopyCategory.mk (lifted_tip G B e q).symm) ≫
      leg q (lifted G B e q) (lifted_base G B e q) i =
      (diagram q).map (B.π.app (e.functor.obj i).down) := by
  refine homMk_cast (lifted_tip G B e q) (congrArg (q.app (op ⦋0⦌))
    (nerveMap_app_nerveEquiv_symm P i)) (proj _ (lifted_base G B e q) (nerveEquiv.symm i))
    ((nerve.edgeMk (B.π.app (e.functor.obj i).down)).map q) ?_
  unfold proj
  refine (Edge.ofEq_edge _ _ _).trans ?_
  change q.app (op ⦋1⦌) ((RowLimit.strict G B).app (op ⦋1⦌)
    (((joinLeg (nerveEquiv.symm i)).map (join.map (𝟙 Δ[0]) (nerveMap e.functor))).edge)) = _
  have hz := move_edge (nerveMap e.functor) (nerveEquiv.symm i)
  rw [nerveMap_app_nerveEquiv_symm] at hz
  refine (congrArg (fun z => q.app (op ⦋1⦌) ((RowLimit.strict G B).app (op ⦋1⦌) z)) hz).trans ?_
  exact congrArg (q.app (op ⦋1⦌)) (strict_edge G B (nerveEquiv.symm (e.functor.obj i)))

end Masullo.Complete.EInfinity.SectionLimit.Reindex
