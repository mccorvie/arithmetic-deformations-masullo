module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Cone

/-!
# The coherent limit of the ordinal resolution

Paper: Complete I.3.5.5.1, pp. 107–108. The original algebra is a coherent limit of
the same resolution that computes the cup product on the alternating complex.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M

open Masullo.ADIV.PrimeComparison Masullo.ADII.Higher RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.RelativeTotal

local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "U₀" => RelativeTotal.algebraModules R
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor M
local notation "AC" => (affineCochains R ⋙ ι)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R)

open SSet SSet.HomotopyCategory Opposite CAlgEndpoint SectionLimit AlgebraTotalization
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

local notation "T" => blocks Z
local notation "c₀" => source Z
local notation "u" => RelativeTower.universal R
local notation "strictCone" => RowLimit.strict T c₀

theorem stage_acyclic (d : ℤ) :
    RoAcyclic (((T) ⋙ AC) ⋙ HomologicalComplex.eval _ _ d) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hd : ∃ n, e.f n = d
  · obtain ⟨n, h⟩ := hd
    refine roAcyclic_of_iso
      (Functor.isoWhiskerLeft (T ⋙ affineCochains R) (e.extendFunctorCompEvalIso M h))
      (column_acyclic (Z ⋙ U₀) ⦋n⦌)
  · apply roAcyclic_of_isZero
    rw [Functor.isZero_iff]
    exact fun m => ((affineCochains R).obj ((T).obj m)).isZero_extend_X e d
      (fun i hi => hd ⟨i, hi⟩)

theorem complex_limit : IsLimitCone ((strictCone) ≫ nerveMap (AC) ≫ replaced R) := by
  exact RowLimit.realized_limit T c₀ AC (extendedLimit Z) (stage_acyclic Z) 0
    (fun d hd m => ((affineCochains R).obj ((T).obj m)).isZero_extend_X
      ComplexShape.embeddingUpNat d (fun i hi => by rw [ComplexShape.embeddingUpNat_f] at hi; omega))

theorem algebra_limit : IsLimitCone ((strictCone) ≫ (u).functor) :=
  (u).limit_of_complex (normalizedFamily R) AC alternatingProjection
    (alternatingProjection_quasiIso (R := R)) (strictCone) (complex_limit Z)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
