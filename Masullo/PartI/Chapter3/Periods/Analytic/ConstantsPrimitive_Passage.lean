module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TowerMap
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TailSequence
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwoStages

/-!
# From the two finite levels to the actual tower comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The projected map uses the same change of site and restriction of
scalars as the original map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow TiltedCech DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (q : ℕ) (i : ℤ)
    {C : Type 2} {D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
    (P : D ⥤ C) [P.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]
    (e : levelwise P ⋙ levelwise G ⟶ levelwise H ⋙ levelwise (ModuleCat.restrictScalars.{1} f))
    {X : ℕᵒᵖ ⥤ C} {Y : ℕᵒᵖ ⥤ D}

local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0
local notation "M" => (I(C) ⋙ extendedSectionsH G f q i)
local notation "N" => (I(D) ⋙ reducedSections H q i)


variable [(levelwise G).PreservesInjectiveObjects] [(levelwise H).PreservesInjectiveObjects]

local notation "σ" => successor
local notation "first(" a ")" => constantMap P (tailMap P a)
local notation "second(" a ")" => constantMap P (tailMap P (tailMap P a))

/-- For the reduced comparison on towers one only needs the kernel
test at the first level and the cokernel test at the second level. -/
theorem towerMap_of_finite (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    (a : X ⟶ (levelwise P).obj Y)
    (hX : exactPair q X) (hY : exactFirst q Y) (x : S)
    (h₁ : ∀ m, towerMap f q i P G H e hf h first(a) m = 0 → x • m = 0)
    (h₂ : ∀ n, ∃ m, towerMap f q i P G H e hf h second(a) m = x • n) :
    killsDefect x (towerMap f q i P G H e hf h a) := by
  have hm := extendedSectionsH_homological G f q i hf
  have hn := reducedSections_homological H q i
  have trX := extendedSectionsH_transition G f q i X
  have trY := reducedSections_transition H q i Y
  have trY' := reducedSections_transition H q i (σ ⋙ Y)
  have hX' : exactFirst q X := by
    obtain ⟨u,hu,_,s,r,_⟩ := hX
    exact ⟨u,hu,s,r⟩
  have hu := injective_start q X (extendedSectionsH G f q i) hX'
    (extendedSectionsH_killed G f q i) trX
  have hv := injective_start q Y (reducedSections H q i) hY (reducedSections_killed H q i) trY
  have hr := image_start q X (extendedSectionsH G f q i) hX (extendedSectionsH_killed G f q i)
  have hs := (ModuleCat.epi_iff_surjective ((N).map (transition (σ ⋙ Y)))).mp inferInstance
  have hstart := towerMap_square f q i P G H e hf h _ _ _ _ (start_square P (tailMap P a))
  have hdown := towerMap_square f q i P G H e hf h _ _ _ _ (down_square P (tailMap P a))
  have hred : (N).map (start (σ ⋙ σ ⋙ Y)) ≫ (N).map (down (σ ⋙ Y)) =
      (N).map (transition (σ ⋙ Y)) ≫ (N).map (start (σ ⋙ Y)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, start_down]
  have hk := killsDefect.of_two_stages (x := x)
    (towerMap f q i P G H e hf h (tailMap P a))
    (towerMap f q i P G H e hf h first(a)) (towerMap f q i P G H e hf h second(a))
    _ _ _ _ _ _ hu hv hs hstart hdown hred hr h₁ h₂
  exact hk.of_square (asIso ((M).map (transition X))) (asIso ((N).map (transition Y)))
    (towerMap_square f q i P G H e hf h _ _ _ _ (transition_square P a)).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
