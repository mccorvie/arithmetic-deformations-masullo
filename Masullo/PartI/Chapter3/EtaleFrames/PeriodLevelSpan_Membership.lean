module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Algebra
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Adjustment

/-!
# Integral inverse images at each level

Paper: Complete I.3.5.3.1, pp. 102–103. The actual criterion for the inverse image checks a cochain and its differential.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory HomologicalComplex Masullo.ADII.Higher

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}

local notation "i0" => FintypeCat.of (Fin 0)
local notation "joinI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (μ : R)

variable (f : A ⟶ B) (I : FintypeCat.{0})

/-- The inverse image of the divided terms. -/
@[expose] def source : Family A := (family μ B).comap f

/-- Divisibility of the image in a single degree. -/
@[expose] def Divides (i : ℤ) (x : (A.level I).X i) : Prop :=
  ((f.app I).f i).hom x ∈ powers μ i ((B.level I).X i)

theorem source_mem (i : ℤ) (x : (A.level I).X i) :
    x ∈ (source μ f).term I i ↔ Divides μ f I i x ∧
      Divides μ f I (i+1) (((A.level I).d i (i+1)).hom x) := by
  change ((f.app I).f i).hom x ∈ divided μ (B.level I) i ↔ _
  have he : ((B.level I).d i (i+1)).hom (((f.app I).f i).hom x) =
      ((f.app I).f (i+1)).hom (((A.level I).d i (i+1)).hom x) :=
    ConcreteCategory.congr_hom ((f.app I).comm i (i+1)) x
  rw [divided_iff,he]
  rfl

theorem source_adjust
    (h : ∀ (n : ℤ), 0 < n+1 → ∀ x : (A.level I).X (n+1),
      Divides μ f I (n+1+1) (((A.level I).d (n+1) (n+1+1)).hom x) →
        ∃ y : (A.level I).X n, Divides μ f I (n+1) (x - ((A.level I).d n (n+1)).hom y)) :
    (source μ f).Adjust I := by
  intro n x hx
  have hd := ((source_mem μ f I (n+1+1) _).mp hx).1
  by_cases hn : 0 < n+1
  · obtain ⟨y,hy⟩ := h n hn x hd
    refine ⟨y,(source_mem μ f I (n+1) _).mpr ⟨hy,?_⟩⟩
    have he : ((A.level I).d (n+1) (n+1+1)).hom (((A.level I).d n (n+1)).hom y) = 0 :=
      ConcreteCategory.congr_hom ((A.level I).d_comp_d _ _ _) y
    rw [map_sub,he,sub_zero]
    exact hd
  · refine ⟨0,?_⟩
    rw [map_zero,sub_zero,source_mem]
    refine ⟨(powers_iff _ _ _ _).mpr ⟨((f.app I).f (n+1)).hom x,?_⟩,hd⟩
    rw [show (n+1).toNat = 0 by omega,pow_zero,one_smul]

end Masullo.Complete.EInfinity.Levels
