module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Realization
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Shift

/-!
# The whole weighted limit in derived algebras

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The positive chain algebra of relative cochains realizes the coherent totalization, simultaneously for all cosimplicial algebras over a fixed base.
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


local notation "T" => RelativeTower.universal R
local notation "C₀" => (Functor.const Δ : Alg ⥤ S)
local notation "D₀" => (TotalLoc.derivedAlgebras RS)
local notation "D" => (ULift.downFunctor : (ULift Δ : Type 1) ⥤ Δ)
local notation "u" => (TotalLoc.underlying RS)
local notation "r" => realize R

variable (R)

/-- Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103.
Natural equivalence between the realized commutative positive algebra of weighted
cochains and the algebra-valued limit of the prescribed discrete functor. -/
theorem compare_total :
    Alike (r) (T).functor := by
  have := (D₀).property
  have hl := (levels_alike R).trans
    ((constants R).families (AlgebraTotalization.levels (R := RS) (inputs R)))
  have h := transport_apex (inclusions R) (r) (T).over (T).isLimit (cones_limit R) hl
  rw [show nerveMap (inputs R) = 𝟙 _ from rfl, Category.id_comp] at h
  exact h

end Masullo.Complete.EInfinity.OperatorOrdinal
