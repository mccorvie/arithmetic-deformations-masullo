module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Faces

/-!
# The natural augmentation in the fibre direction
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

open SimplexCategory AlgebraicTopology
local notation "Index" => MixedChart g f × SimplexCategory
local notation "fibre(" M "," b ")" => Functor.obj (baseFrame
  (fibreStructure f (MixedChart.base M))) (MixedChart.fibre M, b)

variable {b c : SimplexCategory}

/-- Fibre variable substitution over a change of mixed charts. -/
@[expose] def rename (s : M ⟶ L) (η : b ⟶ c) :
    M.fibre.Variables b.len → L.fibre.Variables c.len :=
  fun j ↦ (η.toOrderHom j.1, ⟨s.pull j.2.val, s.labels _ j.2.property⟩)

theorem subst_fibre (s : M ⟶ L) (η : b ⟶ c) (x : MvPolynomial (M.fibre.Variables b.len) A) :
    L.fibre.evaluation c.len (MvPolynomial.rename (rename s η) x) =
      s.pull (M.fibre.evaluation b.len x) := by
  rw [← M.evaluation_inFibre 0, ← L.evaluation_inFibre 0]
  have e := MixedChart.evaluation_substitute s (𝟙 ⦋0⦌) η
    (MvPolynomial.rename (M.inFibre 0 b.len) x)
  erw [MvPolynomial.rename_rename] at e
  rw [MvPolynomial.rename_rename]
  exact e

/-- The absolute presentation on the fibre and all its changes. -/
@[expose] def fibreMap (s : M ⟶ L) (η : b ⟶ c) : fibre(M,b) ⟶ fibre(L,c) :=
  ⟨rename s η, fun x hx ↦ show L.fibre.evaluation c.len
    (MvPolynomial.rename (rename s η) x) = 0 from (subst_fibre s η x).trans
    ((congrArg s.pull (show M.fibre.evaluation b.len x = 0 from hx)).trans (map_zero _))⟩

variable (g f) in
/-- The presentation of W alone after enlargement, functorial in b and both charts. -/
@[expose] def absolute : Index ⥤ Frame G where
  obj i := fibre(enlarged i.1,i.2)
  map t := fibreMap (enlargeMap t.1) t.2
  map_id _ := Frame.hom_ext rfl
  map_comp _ _ := Frame.hom_ext rfl

/-- Simultaneous chart and fibre-simplex change at every base degree. -/
@[expose] def rowMap (s : M ⟶ L) (η : b ⟶ c) : row M b ⟶ row L c where
  app a := MixedChart.frameHom (enlargeMap s) (𝟙 a) η
  naturality _ _ _ := Frame.hom_ext (by funext x; cases x <;> rfl)

variable (g f) in
/-- Cosimplicial frames in the base variable with all remaining parameters. -/
@[expose] def rows : Index ⥤ SimplexCategory ⥤ Frame G where
  obj i := row i.1 i.2
  map t := rowMap t.1 t.2
  map_id i := NatTrans.ext (funext fun _ ↦ Frame.hom_ext (by funext x; cases x <;> rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ Frame.hom_ext (by funext x; cases x <;> rfl))

theorem insert_natural (s : M ⟶ L) (η : b ⟶ c) (a : SimplexCategory) :
    fibreMap (enlargeMap s) η ≫ insert L c a.len =
      insert M b a.len ≫ (rowMap s η).app a :=
  Frame.hom_ext rfl

end Masullo.PartII.Chapter3.EtaleMixed.Sections
