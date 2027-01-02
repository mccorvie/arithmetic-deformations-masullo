module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Arrows

/-!
# The integral span respects every commutative square

Paper: Complete I.3.5.3.1, pp. 102–103. Both legs are strictly natural before localization.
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

variable {C D : ChainAlgebra R} (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)

/-- Map induced by a commuting square on the integral algebras. -/
@[expose] def integralMap (e : f ≫ b = a ≫ g) (hp : (source μ f).Positive)
    (hq : (source μ g).Positive) : integral μ f hp ⟶ integral μ g hq :=
  (source μ f).map (source μ g) a
    ((family μ B).comap_natural (family μ D) f g a b e (family_maps μ b)) hp hq
    ((family μ B).comap_closed f (family_closed μ B))
    ((family μ D).comap_closed g (family_closed μ D))

theorem forget_natural (e : f ≫ b = a ≫ g) (hp : (source μ f).Positive)
    (hq : (source μ g).Positive) :
    integralMap μ f g a b e hp hq ≫ forget μ g hq = forget μ f hp ≫ a := rfl

theorem lift_natural (e : f ≫ b = a ≫ g) (hp : (source μ f).Positive)
    (hq : (source μ g).Positive) (h : Ready μ B) (k : Ready μ D) :
    lift μ f hp h ≫ etaMap μ h k b = integralMap μ f g a b e hp hq ≫ lift μ g hq k :=
  (family μ B).comap_square (family μ D) f g a b e (family_maps μ b)
    (family_positive μ h) (family_positive μ k) (family_closed μ B) (family_closed μ D)
    hp hq

end Masullo.Complete.EInfinity.Levels
