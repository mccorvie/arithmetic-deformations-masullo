module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Vertical
import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Cancellation

/-!
# Calculating with vertical arrows

Verticality is stable under composition, and under inversion whenever
the edge is an equivalence. The formulae retain the individual arrows
of the resulting zigzag in the homotopy category.
-/

public section
noncomputable section

universe u
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet HomotopyCategory MonoidalClosed
open scoped Simplicial
open OperatorDescent

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

namespace OverIdentity

variable {K X B : SSet.{u}} {q : X ⟶ B} {f g h : K ⟶ X}

section Strict

variable {D A : SSet.{u}} [Quasicategory D] [A.IsStrictSegal]
  {x y z : D _⦋0⦌} (p : D ⟶ A)

private theorem pair_id {u v w : A _⦋0⦌} (e : Edge u v) (d : Edge v w)
    (he : e.edge = (Edge.id u).edge) (hd : d.edge = (Edge.id v).edge) :
    Arrow.mk (homMk e ≫ homMk d) = Arrow.mk (homMk (Edge.id u)) := by
  obtain rfl : v = u := by rw [← e.tgt_eq, he, (Edge.id u).tgt_eq]
  obtain rfl : w = v := by rw [← d.tgt_eq, hd, (Edge.id v).tgt_eq]
  have ha : e = Edge.id w := Edge.ext he
  have hb : d = Edge.id w := Edge.ext hd
  rw [ha, hb, homMk_id, Category.id_comp]

private theorem inverse_id {u v : A _⦋0⦌} (e : Edge u v) [IsIso (homMk e)]
    (he : e.edge = (Edge.id u).edge) :
    Arrow.mk (inv (homMk e)) = Arrow.mk (homMk (Edge.id v)) := by
  obtain rfl : v = u := by rw [← e.tgt_eq, he, (Edge.id u).tgt_eq]
  have ha : e = Edge.id v := Edge.ext he
  subst e
  simp only [homMk_id, IsIso.inv_id]

private theorem pair_over (e : Edge x y) (d : Edge y z) (c : Edge x z)
    (hc : homMk c = homMk e ≫ homMk d)
    (he : p.app _ e.edge = (Edge.id (p.app _ x)).edge)
    (hd : p.app _ d.edge = (Edge.id (p.app _ y)).edge) :
    p.app _ c.edge = (Edge.id (p.app _ x)).edge := by
  change (c.map p).edge = _
  apply arrowMk_homMk_eq_arrowMk_homMk_iff.mp
  rw [← mapHomotopyCategory_map_homMk, hc, CategoryTheory.Functor.map_comp,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact pair_id (e.map p) (d.map p) he hd

private theorem inverse_over (e : Edge x y) [IsIso (homMk e)] (c : Edge y x)
    (hc : homMk c = inv (homMk e))
    (he : p.app _ e.edge = (Edge.id (p.app _ x)).edge) :
    p.app _ c.edge = (Edge.id (p.app _ y)).edge := by
  change (c.map p).edge = _
  apply arrowMk_homMk_eq_arrowMk_homMk_iff.mp
  rw [← mapHomotopyCategory_map_homMk, hc, CategoryTheory.Functor.map_inv]
  have heq := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr inferInstance
  have := (heq.map p).isIso_homotopyCategoryHomMk
  exact inverse_id (e.map p) he

end Strict

variable [Quasicategory X] [((ihom K).obj B).IsStrictSegal]

/-- Compose the specified vertical arrows. -/
def comp (e : OverIdentity q f g) (d : OverIdentity q g h) : OverIdentity q f h :=
  ⟨(homMk_surjective (homMk e.val ≫ homMk d.val)).choose,
    pair_over _ _ _ _ (homMk_surjective _).choose_spec e.over d.over⟩

theorem comp_map (e : OverIdentity q f g) (d : OverIdentity q g h) :
    homMk (e.comp d).val = homMk e.val ≫ homMk d.val :=
  (homMk_surjective _).choose_spec

/-- Reverse the arrow of a vertical equivalence. -/
def reverse (e : OverIdentity q f g) [IsIso (homMk e.val)] : OverIdentity q g f :=
  ⟨(homMk_surjective (inv (homMk e.val))).choose,
    inverse_over _ _ _ (homMk_surjective _).choose_spec e.over⟩

theorem reverse_map (e : OverIdentity q f g) [IsIso (homMk e.val)] :
    homMk e.reverse.val = inv (homMk e.val) := (homMk_surjective _).choose_spec

end OverIdentity

end Masullo.Complete.EInfinity.AlgebraScalar
