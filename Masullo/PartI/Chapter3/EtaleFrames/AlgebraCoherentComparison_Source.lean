module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Detection

/-!
# The cone of sources need not be limiting

Paper: Complete I.3.5.5.1, pp. 107–108. For operations out of tensor powers we need only
a map from the constant source cone that is invertible on the vertex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "E" A:max B:max => Edge (Equiv.symm (ihomObj₀Equiv _ _) A)
  (Equiv.symm (ihomObj₀Equiv _ _) B)

variable [Y.Quasicategory] {c d : join Δ[0] K ⟶ Y}

theorem detect_limit_morphisms (hc : IsLimitCone c) (hd : IsLimitCone d)
    (a b : HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm c) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm d))
    (h : (mapHomotopyCategory ((pre (join.inr Δ[0] K)).app Y)).map a =
      (mapHomotopyCategory ((pre (join.inr Δ[0] K)).app Y)).map b) :
    (mapHomotopyCategory (evalAt (joinApex K) Y)).map a =
      (mapHomotopyCategory (evalAt (joinApex K) Y)).map b := by
  obtain ⟨a,rfl⟩ := homMk_surjective a
  obtain ⟨b,rfl⟩ := homMk_surjective b
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h ⊢
  exact detect_limit_maps hc hd a b h

theorem detect_to_limit {U : join Δ[0] K ⟶ Y} (hc : IsLimitCone c) (hd : IsLimitCone d)
    (e : E c U) (he : (e.map (evalAt (joinApex K) Y)).IsEquivalence)
    (a b : HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm U) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm d))
    (h : (mapHomotopyCategory ((pre (join.inr Δ[0] K)).app Y)).map a =
      (mapHomotopyCategory ((pre (join.inr Δ[0] K)).app Y)).map b) :
    (mapHomotopyCategory (evalAt (joinApex K) Y)).map a =
      (mapHomotopyCategory (evalAt (joinApex K) Y)).map b := by
  have hh := detect_limit_morphisms hc hd (homMk e ≫ a) (homMk e ≫ b)
    (by rw [Functor.map_comp, Functor.map_comp, h])
  rw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk] at hh
  have := he.isIso_homotopyCategoryHomMk
  apply (cancel_epi (homMk (e.map (evalAt (joinApex K) Y)))).mp
  exact hh

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
