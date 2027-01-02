module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Ordinary

/-!
# Comparing arrows with transported endpoints
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

section Arrows

variable {C D : Type*} [Category* C] [Category* D] {x y z a b c : C}
  {u : x ⟶ y} {v : y ⟶ z} {f : a ⟶ b} {g : b ⟶ c}

theorem comp_mk (h : Arrow.mk u = Arrow.mk f) (k : Arrow.mk v = Arrow.mk g) :
    Arrow.mk (u ≫ v) = Arrow.mk (f ≫ g) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  obtain ⟨_, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp k
  rw [Arrow.mk_injective _ _ h, Arrow.mk_injective _ _ k]

theorem map_mk (F : C ⥤ D) (h : Arrow.mk u = Arrow.mk f) :
    Arrow.mk (F.map u) = Arrow.mk (F.map f) := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [Arrow.mk_injective _ _ h]

theorem cancel_mk [Mono v] (h : Arrow.mk (u ≫ v) = Arrow.mk (f ≫ g))
    (k : Arrow.mk v = Arrow.mk g) : Arrow.mk u = Arrow.mk f := by
  obtain ⟨rfl, rfl, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp k
  obtain ⟨rfl, _, _⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [← Arrow.mk_injective _ _ k] at h
  exact congrArg Arrow.mk ((cancel_mono v).mp (Arrow.mk_injective _ _ h))

end Arrows

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

variable {K X Y : SSet.{1}} {x y : X _⦋0⦌} {a b : Y _⦋0⦌}

theorem move_mk [X.Quasicategory] (p : X ⟶ Y) (h : p.app _ x = a) (k : p.app _ y = b)
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    Arrow.mk (moveArrow p h k u) = Arrow.mk ((mapHomotopyCategory p).map u) := by
  obtain ⟨e,rfl⟩ := homMk_surjective u
  rw [moveArrow_edge p h k e ((e.map p).ofEq h k) rfl, mapHomotopyCategory_map_homMk]
  exact arrow_of_edge _ _ rfl

theorem pre_mk [Y.Quasicategory] (p : K ⟶ X) {f g : X ⟶ Y} (u : H(f) ⟶ H(g)) :
    Arrow.mk (preArrow p u) = Arrow.mk ((mapHomotopyCategory ((pre p).app Y)).map u) :=
  move_mk _ _ _ _

theorem post_mk [X.Quasicategory] (p : X ⟶ Y) {f g : K ⟶ X} (u : H(f) ⟶ H(g)) :
    Arrow.mk (postArrow p u) = Arrow.mk ((mapHomotopyCategory ((ihom K).map p)).map u) :=
  move_mk _ _ _ _

theorem pre_congr [Y.Quasicategory] (p : K ⟶ X) {f g f' g' : X ⟶ Y} {u : H(f) ⟶ H(g)} {v : H(f') ⟶ H(g')}
    (h : Arrow.mk u = Arrow.mk v) : Arrow.mk (preArrow p u) = Arrow.mk (preArrow p v) := by
  rw [pre_mk, pre_mk]
  exact map_mk _ h

theorem post_congr [X.Quasicategory] (p : X ⟶ Y) {f g f' g' : K ⟶ X} {u : H(f) ⟶ H(g)} {v : H(f') ⟶ H(g')}
    (h : Arrow.mk u = Arrow.mk v) : Arrow.mk (postArrow p u) = Arrow.mk (postArrow p v) := by
  rw [post_mk, post_mk]
  exact map_mk _ h

theorem pre_iso (p : K ⟶ X) {f g : X ⟶ Y} (u : H(f) ⟶ H(g)) [IsIso u] :
    IsIso (preArrow p u) :=
  ⟨preArrow p (inv u), by rw [← preArrow_comp, IsIso.hom_inv_id, preArrow_id],
    by rw [← preArrow_comp, IsIso.inv_hom_id, preArrow_id]⟩

theorem post_iso (p : X ⟶ Y) {f g : K ⟶ X} (u : H(f) ⟶ H(g)) [IsIso u] :
    IsIso (postArrow p u) :=
  ⟨postArrow p (inv u), by rw [← postArrow_comp, IsIso.hom_inv_id, postArrow_id],
    by rw [← postArrow_comp, IsIso.inv_hom_id, postArrow_id]⟩

theorem post_inj (p : X ⟶ Y) (d : Y _⦋0⦌) [X.Quasicategory] [Y.IsStrictSegal]
    [((ihom K).obj Y).IsStrictSegal] [(fiber p d : SSet).Quasicategory]
    {f g : K ⟶ (fiber p d : SSet)} {u v : H(f) ⟶ H(g)}
    (h : Arrow.mk (postArrow (fiber p d).ι u) = Arrow.mk (postArrow (fiber p d).ι v)) :
    u = v := by
  rw [post_mk, post_mk] at h
  exact fibre_faithful K p d u v (Arrow.mk_injective _ _ h)

end Masullo.Complete.EInfinity.CoherentNormalization
