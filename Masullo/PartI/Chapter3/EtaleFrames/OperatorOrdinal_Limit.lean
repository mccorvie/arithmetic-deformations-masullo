module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDiscrete
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Discrete
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-!
# The weighted algebra on ordinal sums

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The realized positive algebra is naturally equivalent on underlying complexes to alternating cochains, and sends the ordinal-sum cone to a limit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Scholze
open SSet CAlgEndpoint SectionLimit AlgebraTotalization Holim Holim.OrdinalResolution
open scoped Simplicial

open Masullo.ADIV.PrimeComparison RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.ChartSite TauCeti Opposite
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "W" => RelativeAlgebra.functor R
local notation "E" => ChainAlgebra.evaluation (RS)


variable (R)

/-- Apply the relative algebra to every simplex. -/
@[expose] def weighted : nerve (S) ⟶ nerve (ChainAlgebra (RS)) where
  app _ := ↾fun x => x ⋙ W
  naturality _ _ _ := rfl

/-- Realize the weighted total in commutative algebra objects. -/
@[expose] def realize : nerve (S) ⟶ (TotalLoc.derivedAlgebras (RS)).obj :=
  weighted R ≫ OperatorRealization.algebras (RS)

theorem on_modules :
    Alike (nerveMap (W ⋙ E) ≫ toSingleton (RS))
      (realize R ≫ TotalLoc.underlying (RS)) := by
  have := TotalLoc.quasicategory_singleton (RS)
  have h := (alike_iff_exists.mpr (OperatorSingleton.singleton (RS))).pre (weighted R)
  rw [← Category.assoc] at h
  exact h

theorem as_alternating :
    Alike (nerveMap (AC) ≫ toSingleton (RS))
      (realize R ≫ TotalLoc.underlying (RS)) := by
  have := TotalLoc.quasicategory_singleton (RS)
  refine Alike.trans (Alike.symm ?_) (on_modules R)
  refine alike_of_transformation (RelativeAlgebra.toAlternating R) (toSingleton (RS)) fun c => ?_
  refine (isEquivalence_map_iff _).mp ((toSingleton_localizes (RS) (TotalLoc.endpoint (RS)).2).isEquivalence_map _
    ⟨_, _, _, ?_, rfl⟩)
  exact (HomologicalComplex.mem_quasiIso_iff _).mpr (RelativeAlgebra.quasiIso_toAlternating_app R c)

end Masullo.Complete.EInfinity.OperatorOrdinal
