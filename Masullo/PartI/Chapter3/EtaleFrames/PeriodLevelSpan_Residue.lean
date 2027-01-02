module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodResidue_Correction
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Test

/-!
# Exactness of the residue at nonempty levels

Paper: Complete I.3.5.3.1, pp. 102–103. Use the comparison with the singleton in both directions, for the diagram of residue algebras.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze
open BEDecalage.Residue

variable {R : Type} [CommRing R]
variable {A B : SimplexCategory ⥤ CommAlgCat.{0} R}
variable (μ : R) (f : A ⟶ B)

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "pt" => FintypeCat.of (Fin 1)

theorem residue_level (I : FintypeCat.{0}) (hI : Nonempty I)
    (m : ℤ) (hm : 0 ≤ m) (h : NormalDivisible μ f m.toNat) :
    (((F).obj (residueDiagram μ f)).level I).ExactAt m := by
  let D := (F).obj (residueDiagram μ f)
  let u : (pt) ↪ I := ⟨fun _ => Classical.choice hI,fun _ _ _ => Subsingleton.elim _ _⟩
  have h1 := D.positive u (show Nonempty (pt) from ⟨0⟩)
  have h2 := RealizationBE.singleton_quasiIso D
  exact (exactAt_iff_of_quasiIsoAt (D.rename u) m).mp
    ((exactAt_iff_of_quasiIsoAt (RealizationBE.singleton D) m).mpr
      (residue_exact μ f m hm h))

end Masullo.Complete.EInfinity.Levels
