module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeCovers
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlasOpens

/-!
# Change of the outer diagram and the ordered tuples together

Paper: Complete I.3.5.3.2, pp. 103–104. A refinement changes the
intersection index and selects the parent of every entry of a tuple.
The induced ring maps commute with the principal localization maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Opposite Masullo.Complete.EInfinity CechLimit.Labelled
open scoped CategoryTheory.Prod

variable {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "Idx" s:max => (Functor.Elements (labels s))ᵒᵖ

/-- Retain just the outer index of the incidence category. -/
@[expose] def outer (s : I ⥤ Atlas) : Idx s ⥤ I where
  obj x := x.unop.obj.unop.1
  map f := f.unop.hom.unop.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Principal localization at the label in the specified outer chart. -/
@[expose] def tupleBase (s : I ⥤ Atlas) :
    outer s ⋙ s ⋙ Atlas.underlying ⟶ incidence s ⋙ Factor.rings :=
  Functor.whiskerLeft (incidence s) Factor.baseMap

variable {s : I ⥤ Atlas} {t : J ⥤ Atlas} (k : J ⥤ I) (a : k ⋙ s ⟶ t)

section

/-- Commutativity of selections for all arrows of the incidence category. -/
theorem picks {x y : Idx t} (f : x ⟶ y) :
    let i := x.unop.obj.unop
    let j := y.unop.obj.unop
    pull (s.map (k.map f.unop.hom.unop.1) ×ₘ f.unop.hom.unop.2)
      (pull (a.app j.1 ×ₘ 𝟙 j.2) y.unop.val) =
    pull (a.app i.1 ×ₘ 𝟙 i.2) x.unop.val := by
  have h : pull (t.map f.unop.hom.unop.1 ×ₘ f.unop.hom.unop.2) y.unop.val = x.unop.val :=
    f.unop.map_val
  dsimp only
  rw [← h]
  funext b
  exact congrArg (fun g => g.pick (y.unop.val (f.unop.hom.unop.2.toOrderHom b)))
    (a.naturality f.unop.hom.unop.1)

end

/-- Select a parent in the old diagram, with the same ordinal. -/
@[expose] def reselect : Idx t ⥤ Idx s where
  obj x := node (labels s) (k.obj x.unop.obj.unop.1, x.unop.obj.unop.2)
    (pull (a.app x.unop.obj.unop.1 ×ₘ 𝟙 x.unop.obj.unop.2) x.unop.val)
  map {x y} f := CechLimit.Labelled.edge (labels s) (i := (k.obj x.unop.obj.unop.1, x.unop.obj.unop.2))
    (j := (k.obj y.unop.obj.unop.1, y.unop.obj.unop.2))
    (x := pull (a.app x.unop.obj.unop.1 ×ₘ 𝟙 x.unop.obj.unop.2) x.unop.val)
    (y := pull (a.app y.unop.obj.unop.1 ×ₘ 𝟙 y.unop.obj.unop.2) y.unop.val)
    (k.map f.unop.hom.unop.1 ×ₘ f.unop.hom.unop.2) (picks k a f)
  map_id _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (Prod.ext (k.map_id _) rfl)))
  map_comp _ _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (Prod.ext (k.map_comp _ _) rfl)))

theorem reselect_outer : reselect k a ⋙ outer s = outer t ⋙ k := rfl

/-- The actual marked factor arrow, for each tuple of the new diagram. -/
@[expose] def moveFactors : reselect k a ⋙ incidence s ⟶ incidence t where
  app x := ⟨a.app x.unop.obj.unop.1 ×ₘ 𝟙 x.unop.obj.unop.2, rfl⟩
  naturality _ _ f := Factor.Change.ext (Prod.ext (a.naturality f.unop.hom.unop.1)
    ((Category.comp_id f.unop.hom.unop.2).trans (Category.id_comp _).symm))

theorem move_augment :
    Functor.whiskerLeft (reselect k a) (tupleBase s) ≫
      Functor.whiskerRight (moveFactors k a) Factor.rings =
    Functor.whiskerLeft (outer t) (Functor.whiskerRight a Atlas.underlying) ≫ tupleBase t :=
  NatTrans.ext (funext fun x => (Factor.selected ((moveFactors k a).app x)).square)

/-- The tuple map restricts to the given atlas refinement on each fibre. -/
theorem reselect_fibre (j : J) :
    AtlasOpens.fibre t j ⋙ reselect k a =
      AtlasOpens.pull (a.app j) ⋙ AtlasOpens.fibre s (k.obj j) := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y u
  apply heq_of_eq
  exact Quiver.Hom.unop_inj (Functor.Elements.hom_ext
    (Quiver.Hom.unop_inj (Prod.ext (k.map_id _) rfl)))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
