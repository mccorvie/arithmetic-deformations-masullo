module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Constants

/-!
# Lifting automorphisms to the limit

Paper: Complete I.3.5.5.1, pp. 107–108. Change the marking of the limit by an automorphism of its full diagram.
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

variable [Y.Quasicategory] {c : join Δ[0] K ⟶ Y}

/-- An automorphism of a coherent diagram induces one at its limit that respects the legs. -/
theorem lift_automorphism (hc : IsLimitCone c)
    (α : hm (ℒ (jbase K ≫ c)) ≅ hm (ℒ (jbase K ≫ c))) :
    ∃ a : hm (c.app _ (joinApex K)) ≅ hm (c.app _ (joinApex K)),
      ∀ k : K _⦋0⦌, a.hom ≫ homMk ((joinLeg k).map c) =
        homMk ((joinLeg k).map c) ≫ componentsOf α.hom k := by
  have h : Comparison _ _ (componentsOf α.hom) := comparison_iff.mpr ⟨_, inferInstance, rfl⟩
  obtain ⟨d, hd, u, hl, hu, ht⟩ := h.exists_isLimitCone hc
  obtain ⟨b, hb, he⟩ := exists_leg_comparison hl hc hd
  have hi := hu.isIso (joinApex K)
  refine ⟨asIso (u (joinApex K)) ≪≫ asIso b, fun k => ?_⟩
  rw [Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc, ht, ← Category.assoc (homMk _),
    hu.natural (joinLeg k), Category.assoc, he k]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
