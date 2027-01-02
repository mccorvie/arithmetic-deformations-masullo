module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Membership

/-!
# The strict span for the integral comparison

Paper: Complete I.3.5.3.1, pp. 102–103. Record both maps and the square before passage to a homotopy category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

variable (f : A ⟶ B)

/-- Source with its positive commutative algebra structure. -/
@[expose] def integral (hp : (source μ f).Positive) : ChainAlgebra R :=
  (source μ f).algebra hp ((family μ B).comap_closed f (family_closed μ B))

/-- Map from the integral source to the original algebra. -/
@[expose] def forget (hp : (source μ f).Positive) : integral μ f hp ⟶ A :=
  (source μ f).inclusion hp ((family μ B).comap_closed f (family_closed μ B))

/-- Lift to the strict divided target. -/
@[expose] def lift (hp : (source μ f).Positive) (h : Ready μ B) :
    integral μ f hp ⟶ eta μ h :=
  (source μ f).map (family μ B) f ((family μ B).comap_maps f) hp (family_positive μ h)
    ((family μ B).comap_closed f (family_closed μ B)) (family_closed μ B)

theorem square (hp : (source μ f).Positive) (h : Ready μ B) :
    lift μ f hp h ≫ etaInclusion μ h = forget μ f hp ≫ f := rfl

theorem lift_value (hp : (source μ f).Positive) (h : Ready μ B)
    (I : FintypeCat.{0}) (n : ℤ) (x : (source μ f).term I n) :
    (((lift μ f hp h).app I).f n x).val = (f.app I).f n x.val := rfl

end Masullo.Complete.EInfinity.Levels
