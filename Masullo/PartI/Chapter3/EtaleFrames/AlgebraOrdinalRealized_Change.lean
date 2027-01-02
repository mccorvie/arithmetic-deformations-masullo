module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Read

/-!
# Reading a map of complexes diagram by diagram

Paper: Complete I.3.5.5.1, pp. 107–108. Reindexing of an ordinary diagram and localization of its natural transformations commute with the marked comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


local notation "H" w:max => hm (ℒ w)

open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)

private theorem conjugate_square {B : Type*} [Category* B] {s t w z : B}
    (f : s ⟶ t) (g : w ⟶ z) (h : Arrow.mk f = Arrow.mk g)
    (i : s = w) (j : t = z) : f ≫ eqToHom j = eqToHom i ≫ g := by
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [e, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem move_congr [X.Quasicategory] (u : X ⟶ Y)
    {s t : X _⦋0⦌} {x y : Y _⦋0⦌}
    (e : u.app _ s = x) (v : u.app _ t = y) {a b : hm s ⟶ hm t}
    (h : (mapHomotopyCategory u).map a = (mapHomotopyCategory u).map b) :
    moveArrow u e v a = moveArrow u e v b :=
  (move_eq u e v a _ h).trans (move_eq u e v b _ rfl).symm

variable [X.Quasicategory]

theorem read_congr {p q : nerve C ⟶ X} {a b : H p ⟶ H q}
    (h : ∀ Z : C, (mapHomotopyCategory (evalAt (nerveEquiv.symm Z) X)).map a =
      (mapHomotopyCategory (evalAt (nerveEquiv.symm Z) X)).map b) :
    readMap a = readMap b := by
  apply NatTrans.ext
  funext Z
  change readPoint a Z = readPoint b Z
  exact move_congr _ (evalAt_app_ihomObj₀Equiv_symm _ p)
    (evalAt_app_ihomObj₀Equiv_symm _ q) (h Z)

@[expose] def readChange (F : C ⥤ D) (p : nerve D ⟶ X) :
    diagram (nerveMap F ≫ p) ≅ F ⋙ diagram p := eqToIso (diagram_pre F p)

theorem read_mapTransformation (p : nerve D ⟶ X) {F G : C ⥤ D} (a : F ⟶ G) :
    readMap (M p a) ≫ (readChange G p).hom =
      (readChange F p).hom ≫ Functor.whiskerRight a (diagram p) := by
  apply NatTrans.ext
  funext Z
  rw [NatTrans.comp_app, NatTrans.comp_app, readChange, readChange, eqToIso.hom,
    eqToIso.hom, eqToHom_app, eqToHom_app, Functor.whiskerRight_app]
  apply conjugate_square
  change Arrow.mk (readPoint (M p a) Z) = _
  rw [read_edge]
  exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (component (mapTransformation p a) (nerveEquiv.symm Z)).toTruncated
    ((nerve.edgeMk (a.app Z)).map p).toTruncated
    ((component_edge (mapTransformation p a) (nerveEquiv.symm Z)).trans (mapTransformation_at p a Z))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
