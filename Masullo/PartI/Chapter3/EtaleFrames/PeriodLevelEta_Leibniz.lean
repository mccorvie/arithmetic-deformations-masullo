module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Differential

/-!
# Multiplicativity of the divided terms

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the actual graded Leibniz rule. Neither input degree needs to be positive.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

theorem divided_mul (I J : FintypeCat.{0}) (p q : ℤ)
    (x : divided μ (A.level I) p) (y : divided μ (A.level J) q) :
    A.mul I J p q x.val y.val ∈ divided μ (A.level joinI(I,J)) (p+q) := by
  apply (divided_iff _ _ _).mpr
  refine ⟨powers_mul μ x.property.1 y.property.1,?_⟩
  change (A.level joinI(I,J)).d (p+q) (p+q+1) (A.mul I J p q x.val y.val) ∈ _
  rw [A.laws.leibniz]
  refine Submodule.add_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
  · apply powers_cast
    exact powers_mul μ x.property.2 y.property.1
  · apply powers_cast
    exact powers_mul μ x.property.1 y.property.2

end Masullo.Complete.EInfinity.Levels
