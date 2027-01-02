module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Positive

/-!
# Décalage in the positive algebra model

Paper: Complete I.3.5.3.1, pp. 102–103. Restriction gives a strict algebra and comparisons natural in all maps of regular nonnegative objects.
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

/-- The divided positive fibrant commutative injection algebra. -/
@[expose] def eta (h : Ready μ A) : ChainAlgebra R :=
  (family μ A).algebra (family_positive μ h) (family_closed μ A)

/-- The natural inclusion of the divided subalgebra. -/
@[expose] def etaInclusion (h : Ready μ A) : eta μ h ⟶ A :=
  (family μ A).inclusion (family_positive μ h) (family_closed μ A)

/-- Functoriality for maps of the original algebras. -/
@[expose] def etaMap (h : Ready μ A) (k : Ready μ B) (f : A ⟶ B) :
    eta μ h ⟶ eta μ k :=
  (family μ A).map (family μ B) f (family_maps μ f)
    (family_positive μ h) (family_positive μ k) (family_closed μ A) (family_closed μ B)

theorem etaMap_inclusion (h : Ready μ A) (k : Ready μ B) (f : A ⟶ B) :
    etaMap μ h k f ≫ etaInclusion μ k = etaInclusion μ h ≫ f := rfl

theorem etaMap_id (h : Ready μ A) : etaMap μ h h (𝟙 A) = 𝟙 _ := rfl

theorem etaMap_comp {C : ChainAlgebra R} (h : Ready μ A) (k : Ready μ B) (l : Ready μ C)
    (f : A ⟶ B) (g : B ⟶ C) : etaMap μ h l (f ≫ g) =
      etaMap μ h k f ≫ etaMap μ k l g := rfl

theorem pair_natural (h : Ready μ A) (k : Ready μ B) (f : A ⟶ B)
    (I : FintypeCat.{0}) :
    (etaComplex μ).map (f.app I) ≫ pairMap μ k I =
      pairMap μ h I ≫ (etaMap μ h k f).app I := by
  apply (family μ B).cancel I
  exact scaled_natural μ (h I) (k I) (f.app I)

end Masullo.Complete.EInfinity.Levels
