module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Automorphism

/-!
# Prescribing an isomorphism after restriction

Paper: Complete I.3.5.5.1, pp. 107–108. Use a section of restriction on a level of a limiting diagram.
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

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

section Ordinary
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (r : A ⥤ B) (s : B ⥤ C) (v : C ⥤ A)

theorem prescribe_iso (hs : s ⋙ v ⋙ r ≅ 𝟭 B) {x y : A} {d : B}
    (l : x ⟶ v.obj (s.obj d)) (hl : IsIso (r.map l))
    (h : ∀ e : s.obj d ≅ s.obj d, ∃ a : x ≅ x, a.hom ≫ l = l ≫ v.map e.hom)
    (α : x ≅ y) (β : r.obj x ≅ r.obj y) :
    ∃ γ : x ≅ y, r.map γ.hom = β.hom := by
  let i : r.obj x ≅ d := asIso (r.map l) ≪≫ hs.app d
  let u : d ≅ d := i.symm ≪≫ β ≪≫ (r.mapIso α).symm ≪≫ i
  obtain ⟨a, ha⟩ := h (s.mapIso u)
  have t : r.map a.hom ≫ i.hom = i.hom ≫ u.hom := by
    rw [show i.hom = r.map l ≫ hs.hom.app d from rfl, Category.assoc (r.map l)]
    change r.map a.hom ≫ r.map l ≫ hs.hom.app d = r.map l ≫ hs.hom.app d ≫ u.hom
    rw [← Category.assoc, ← r.map_comp, ha, r.map_comp, Category.assoc]
    exact congrArg (r.map l ≫ ·) (hs.hom.naturality u.hom)
  have t' : r.map a.hom = β.hom ≫ r.map α.inv := by
    apply (cancel_mono i.hom).mp
    rw [t]
    simp only [u, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
      Iso.hom_inv_id_assoc, Category.assoc]
  refine ⟨a ≪≫ α, ?_⟩
  rw [Iso.trans_hom, r.map_comp, t', Category.assoc, ← r.map_comp, α.inv_hom_id,
    r.map_id, Category.comp_id]
end Ordinary

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
