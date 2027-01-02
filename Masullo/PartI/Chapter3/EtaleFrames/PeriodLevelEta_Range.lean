module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Scaling

/-!
# Recovering a divided pair

Paper: Complete I.3.5.3.1, pp. 102–103. Regularity ensures the second component exists uniquely and is closed.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

open Masullo.ADI.Scholze BEDecalage

variable (K : CochainComplex (ModuleCat.{0} R) ℤ)

theorem scaled_range (h : Admissible μ K) (i : ℤ) (x : divided μ K i) :
    ∃ y : (etaObj μ K).X i, ((scaled μ K h).f i).hom y = x.val := by
  by_cases hi : i < 0
  · have := h.nonnegative i hi
    exact ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨y,hy⟩ := (powers_iff μ i _ x.val).mp x.property.1
  obtain ⟨z,hz⟩ := (powers_iff μ (i+1) _ _).mp x.property.2
  have hdy : (K.d i (i+1)).hom y = μ • z := by
    apply (h.regular (i+1)).pow i.toNat
    change μ^i.toNat • _ = μ^i.toNat • _
    rw [← map_smul, hy, ← mul_smul, ← pow_succ,
      show i.toNat + 1 = (i+1).toNat by omega, hz]
  have hdz : (K.d (i+1) (i+1+1)).hom z = 0 := by
    apply h.regular _
    change μ • _ = μ • (0 : K.X _)
    rw [← map_smul, ← hdy, smul_zero]
    exact ConcreteCategory.congr_hom (K.d_comp_d _ _ _) y
  exact ⟨⟨(y,z),hdy,hdz⟩,hy⟩

end Masullo.Complete.EInfinity.Levels
