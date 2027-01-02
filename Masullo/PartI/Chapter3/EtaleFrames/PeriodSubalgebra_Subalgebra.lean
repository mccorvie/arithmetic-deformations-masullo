module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSubalgebra_Laws

/-!
# Positive subalgebras of chain algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Closure in each degree gives a genuine morphism preserving all structure maps.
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

/-- The positive subalgebra. -/
@[expose] def algebra (hp : M.Positive) (h : M.Closed) : ChainAlgebra R :=
  ⟨M.operations hp h,M.laws hp h⟩

/-- The strict algebra inclusion. -/
@[expose] def inclusion (hp : M.Positive) (h : M.Closed) : M.algebra hp h ⟶ A where
  app I := M.incl I
  natural _ := rfl
  unit := rfl
  mul _ _ _ _ _ _ := rfl

theorem cancel_inclusion (hp : M.Positive) (h : M.Closed) {C : ChainAlgebra R}
    {f g : C ⟶ M.algebra hp h}
    (he : f ≫ M.inclusion hp h = g ≫ M.inclusion hp h) : f = g := by
  apply ChainAlgebra.Hom.ext
  funext I
  apply M.cancel I
  exact congrArg (fun t : C ⟶ A => t.app I) he

end Family

end Masullo.Complete.EInfinity.Levels
