module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Products

/-!
# Transport of the external algebra laws

Paper: Complete I.3.5.3.1, pp. 102–103. Each equation follows upon inclusion in the corresponding level, including the degree changes and signs.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

namespace Family

variable (M : Family A)

theorem laws (hp : M.Positive) (h : M.Closed) : (M.operations hp h).Laws where
  unit_closed := Subtype.ext A.laws.unit_closed
  natural u v p q x y := Subtype.ext (A.laws.natural u v p q x.val y.val)
  left_unit I p x :=
    M.heq (I := I) (zero_add p) (A.laws.left_unit I p x.val)
  right_unit I p x :=
    M.heq (I := I) (add_zero p) (A.laws.right_unit I p x.val)
  assoc I J K p q r x y z :=
    M.heq (I := joinI(I,joinI(J,K))) (add_assoc p q r)
      (A.laws.assoc I J K p q r x.val y.val z.val)
  comm I J p q x y :=
    M.heq (I := joinI(J,I)) (add_comm p q) (A.laws.comm I J p q x.val y.val)
  leibniz I J p q x y := by
    apply M.injective joinI(I,J) (p+q+1)
    erw [map_add ((M.incl joinI(I,J)).f (p+q+1)).hom,
      map_zsmul ((M.incl joinI(I,J)).f (p+q+1)).hom, incl_cast, incl_cast]
    exact A.laws.leibniz I J p q x.val y.val

end Family

end Masullo.Complete.EInfinity.Levels
