module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_Vanishing
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Cochains

/-!
# Vanishing on the realization

Paper: Complete I.3.5.3.1, pp. 102–103. Exactness passes across the two quasi-isomorphisms from the singleton weight to normalized cochains and to realization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Scholze Masullo.ADII.Higher

variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (r : R) (f : A ⟶ B)

local notation "U" => RelativeAlgebra.modules R

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "Tot" => InjectionBar.realization (CommRingCat.of R)

theorem realized_exact (D : SimplexCategory ⥤ CommAlgCat.{0} R) (m : ℤ)
    (hm : 0 ≤ m) (h : Subsingleton (normalized D m.toNat)) :
    ((Tot).obj ((F).obj D)).ExactAt m := by
  have hz : IsZero ((normComplex D).X m.toNat) :=
    ModuleCat.isZero_iff_subsingleton.mpr h
  have e : ComplexShape.embeddingUpNat.f m.toNat = m :=
    (ComplexShape.embeddingUpNat_f _).trans (Int.toNat_of_nonneg hm)
  have x : ((totalization R).obj D).ExactAt m :=
    ExactAt.of_isZero (hz.of_iso ((normComplex D).extendXIso _ e))
  have := toNormalizedBar_quasiIso R D
  have := RealizationBE.singleton_quasiIso ((F).obj D)
  exact (exactAt_iff_of_quasiIsoAt (RealizationBE.singleton ((F).obj D)) m).mp
    ((exactAt_iff_of_quasiIsoAt ((toNormalizedBar R).app D) m).mpr x)

theorem residue_exact (m : ℤ) (hm : 0 ≤ m) (h : NormalDivisible r f m.toNat) :
    ((Tot).obj ((F).obj (residueDiagram r f))).ExactAt m :=
  realized_exact _ m hm (residue_vanish r f m.toNat h)
end Masullo.Complete.EInfinity.BEDecalage.Residue
