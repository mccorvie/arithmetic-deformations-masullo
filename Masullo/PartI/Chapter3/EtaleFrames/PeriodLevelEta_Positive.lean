module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Range
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelEta_Closed

/-!
# Positive fibrancy of the divided diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Identify every subcomplex with its divided pairs by a natural isomorphism.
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

/-- Regularity and degree bounds at all levels. -/
@[expose] def Ready (A : ChainAlgebra R) : Prop :=
  ∀ I : FintypeCat.{0}, Admissible μ (A.level I)

/-- The comparison to the divided submodules of a level. -/
@[expose] def pairMap (h : Ready μ A) (I : FintypeCat.{0}) :
    etaObj μ (A.level I) ⟶ (family μ A).level I where
  f i := ModuleCat.ofHom (((scaled μ (A.level I) (h I)).f i).hom.codRestrict _
    (scaled_mem μ (A.level I) (h I) i))
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((scaled μ _ (h I)).comm i j) x

theorem pair_iso (h : Ready μ A) (I : FintypeCat.{0}) : IsIso (pairMap μ h I) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro i
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y e
    exact scaled_injective μ _ (h I) i (congrArg Subtype.val e)
  · intro x
    obtain ⟨y,hy⟩ := scaled_range μ _ (h I) i x
    exact ⟨y,Subtype.ext hy⟩

theorem scaled_natural {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (h : Admissible μ K) (k : Admissible μ L) (g : K ⟶ L) :
    (etaComplex μ).map g ≫ scaled μ L k = scaled μ K h ≫ g := by
  ext i x
  exact (map_smul (g.f i).hom (μ^i.toNat) (first μ K i x)).symm

theorem pair_rename (h : Ready μ A) {I J : FintypeCat.{0}} (u : I ↪ J) :
    (etaComplex μ).map (A.rename u) ≫ pairMap μ h J =
      pairMap μ h I ≫ (family μ A).rename u := by
  apply (family μ A).cancel J
  exact scaled_natural μ (h I) (h J) (A.rename u)

theorem family_positive (h : Ready μ A) : (family μ A).Positive := by
  intro I J u hI
  have h1 := pair_iso μ h I
  have h2 := pair_iso μ h J
  have h3 : QuasiIso ((etaComplex μ).map (A.rename u)) :=
    eta_quasiIso μ (A.rename u) (A.positive u hI)
  have he : QuasiIso (pairMap μ h I ≫ (family μ A).rename u) := by
    rw [← pair_rename]
    exact (quasiIso_iff_comp_right _ (pairMap μ h J)).mpr h3
  exact quasiIso_of_comp_left (pairMap μ h I) _

end Masullo.Complete.EInfinity.Levels
