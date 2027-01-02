module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Levels

/-!
# Choosing a comparison on constants

Paper: Complete I.3.5.5.1, pp. 107–108. A limit over levels admits every marking on constant inputs.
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

open CAlgEndpoint AlgebraTotalization RelativeTower
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "G₀" => AlgebraTotalization.levels (R := CommRingCat.of R) (inputs R)
local notation "p₀" => nerveMap (C₀)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

variable [Y.Quasicategory]

/-- A comparison from the underlying limit functor to any specified model can be chosen
to agree with a prescribed coherent comparison on constant algebras. -/
theorem mark_on_constants {p : nerve (Alg) ⟶ Y} {q u : nerve (S) ⟶ Y}
    {c : join Δ[0] (nerve (J)) ⟶ (ihom (nerve (S))).obj Y}
    (hc : join.inr _ _ ≫ c = families (G₀) p)
    (hl : ∀ s, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y))
    (hu : ℒ u = c.app _ (joinApex _)) (h : Alike u q)
    (β : (preH (p₀)).obj (hm (ℒ u)) ≅ (preH (p₀)).obj (hm (ℒ q))) :
    ∃ γ : hm (ℒ u) ≅ hm (ℒ q), (preH (p₀)).map γ.hom = β.hom := by
  obtain ⟨α⟩ := h
  have hd : ℒ (jbase (nerve (J)) ≫ c) =
      (substitution (pairing (G₀)) Y).app _ (ℒ p) := by
    rw [hc, substitution_vertex]
    rfl
  revert α β
  rw [hu]
  intro β α
  exact prescribe_limit (isLimitCone_of_evalAt hl) (k₀) _ _ levels_section
    _ hd (restricted_leg hc hl) α β

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
