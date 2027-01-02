module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeIncidence

/-!
# Computing the comma categories of the outer projection

Paper: Complete I.3.5.3.2, p. 104. The selected parent of a tuple gives
a terminal object among arrows from the chosen fibre. When the outer
index admits no arrow to the given object, this comma category is empty.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite Masullo.Complete.EInfinity CechLimit.Labelled
open scoped CategoryTheory.Prod
open AtlasOpens hiding pull

variable {I : Type} [PartialOrder I] (s : I ⥤ Atlas) (i : I)
local notation "P" => TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))
local notation "F" => (Functor.Elements P)ᵒᵖ

section

variable (z : (Functor.Elements (labels s))ᵒᵖ) (u : i ⟶ (outer s).obj z)

/-- The tuple of selected parents, without changing the ordinal. -/
@[expose] def parent : F :=
  node P z.unop.obj.unop.2 ((s.map u).pick ∘ z.unop.val)

/-- The canonical lift of the given outer arrow. -/
@[expose] def parentMap : (fibre s i).obj (parent s i z u) ⟶ z :=
  CechLimit.Labelled.edge (labels s) (i := (i, z.unop.obj.unop.2)) (j := z.unop.obj.unop)
    (x := (parent s i z u).unop.val) (y := z.unop.val) (u ×ₘ 𝟙 _) rfl

/-- An arrow from a fixed fibre factors uniquely via the parent. -/
theorem parent_factor (x : F) (g : (fibre s i).obj x ⟶ z) :
    ∃! v : x ⟶ parent s i z u, (fibre s i).map v ≫ parentMap s i z u = g := by
  have h : (s.map g.unop.hom.unop.1).pick ∘ z.unop.val ∘ g.unop.hom.unop.2.toOrderHom =
      x.unop.val := g.unop.map_val
  have e : g.unop.hom.unop.1 = u := Subsingleton.elim _ _
  rw [e] at h
  refine ⟨CechLimit.Labelled.edge P (i := x.unop.obj.unop) (j := z.unop.obj.unop.2)
    (x := x.unop.val) (y := (parent s i z u).unop.val) g.unop.hom.unop.2 h, ?_, ?_⟩
  · apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Subsingleton.elim _ _) (Category.comp_id _)
  · intro v hv
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    apply Quiver.Hom.unop_inj
    exact (Category.comp_id _).symm.trans (congrArg (fun a => a.unop.hom.unop.2) hv)

theorem parent_terminal :
    Nonempty (IsTerminal (CostructuredArrow.mk (S := fibre s i) (Y := parent s i z u)
      (parentMap s i z u))) := by
  constructor
  refine IsTerminal.ofUniqueHom (fun w => CostructuredArrow.homMk
    (parent_factor s i z u w.left w.hom).choose (parent_factor s i z u w.left w.hom).choose_spec.1)
    (fun w g => CostructuredArrow.hom_ext _ _ ?_)
  exact (parent_factor s i z u w.left w.hom).choose_spec.2 g.left (CostructuredArrow.w g)

end

/-- Inclusion of the fibre in the category computing pointwise right Kan extension. -/
@[expose] def inComma : F ⥤ StructuredArrow i (outer s) where
  obj x := StructuredArrow.mk (Y := (fibre s i).obj x) (𝟙 i)
  map g := StructuredArrow.homMk ((fibre s i).map g) (Subsingleton.elim _ _)
  map_id _ := StructuredArrow.hom_ext _ _ ((fibre s i).map_id _)
  map_comp _ _ := StructuredArrow.hom_ext _ _ ((fibre s i).map_comp _ _)

theorem inComma_initial : (inComma s i).Initial where
  out z := by
    let t : CostructuredArrow (inComma s i) z :=
      CostructuredArrow.mk (Y := parent s i z.right z.hom)
        (StructuredArrow.homMk (parentMap s i z.right z.hom) (Subsingleton.elim _ _))
    let lift (w : CostructuredArrow (inComma s i) z) : w ⟶ t :=
      CostructuredArrow.homMk (parent_factor s i z.right z.hom w.left w.hom.right).choose
        (StructuredArrow.hom_ext _ _
          (parent_factor s i z.right z.hom w.left w.hom.right).choose_spec.1)
    apply isConnected_of_isTerminal (x := t)
    refine IsTerminal.ofUniqueHom lift ?_
    intro w g
    apply CostructuredArrow.hom_ext
    exact (parent_factor s i z.right z.hom w.left w.hom.right).choose_spec.2 g.left
      (congrArg (fun a => a.right) (CostructuredArrow.w g))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
