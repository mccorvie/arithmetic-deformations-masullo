module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Detect

/-!
# Moving the equality test

Paper: Complete I.3.5.5.1, pp. 107–108. Precomposition with a natural equivalence on the
source of two arrows detects equality after a change of diagram.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

variable {u v : X ⟶ Y}

private theorem iso_casts {C : Type*} [Category* C] {a b c d e f : C}
    {i : a = b} {j : b = c} {k : d = e} {l : e = f} {m : c ⟶ d} (hm₀ : IsIso m) :
    IsIso (eqToHom i ≫ (eqToHom j ≫ m ≫ eqToHom k) ≫ eqToHom l) := by infer_instance

/-- Equality at one end of a square moves to the other when the intervening
map on the source is invertible. -/
theorem move_equality [Y.Quasicategory]
    (e : Edge ((ihomObj₀Equiv X Y).symm u) ((ihomObj₀Equiv X Y).symm v))
    {x y : X _⦋0⦌} (he : (e.map (evalAt x Y)).IsEquivalence)
    (a b : hm x ⟶ hm y) (h : (mapHomotopyCategory u).map a = (mapHomotopyCategory u).map b) :
    (mapHomotopyCategory v).map a = (mapHomotopyCategory v).map b := by
  let t : mapHomotopyCategory u ⟶ mapHomotopyCategory v :=
    eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm u).symm ≫ (ihomHoFunctor X Y).map (homMk e) ≫
      eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm v)
  have ht : IsIso (t.app (hm x)) := by
    unfold t
    rw [NatTrans.comp_app, NatTrans.comp_app, ihomHoFunctor_map_homMk_app,
      eqToHom_app, eqToHom_app]
    have hq : ∀ {z w : Y _⦋0⦌} (d : Edge z w), d.edge = (e.map (evalAt x Y)).edge →
        IsIso (homMk d) := fun d h =>
      (Edge.isEquivalence_iff_of_edge_eq h).mpr he |>.isIso_homotopyCategoryHomMk
    refine iso_casts (hq _ ?_)
    simp only [Edge.map_edge, Edge.mk_edge, evalAt_eq, NatTrans.comp_app_apply]
    exact congrArg (((ihom.ev X).app Y).app _) (Prod.ext (const_app_one x e.edge).symm rfl)
  apply (cancel_epi (t.app (hm x))).mp
  rw [← t.naturality, ← t.naturality, h]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
