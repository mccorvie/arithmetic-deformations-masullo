module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Leibniz
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Square

/-!
# Algebra operations on the divided subcomplexes

Paper: Complete I.3.5.3.1, pp. 102–103. The external product restricts with the same unit, renamings and signs.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

theorem family_closed (A : ChainAlgebra R) : (family μ A).Closed where
  unit := divided_zero μ (K := A.level i0) (le_refl 0) A.laws.unit_closed
  mul I J p q x y := divided_mul μ I J p q x y

theorem family_maps (f : A ⟶ B) : (family μ A).Maps (family μ B) f :=
  fun I i x => divided_map μ (f.app I) i x.property

end Masullo.Complete.EInfinity.Levels
