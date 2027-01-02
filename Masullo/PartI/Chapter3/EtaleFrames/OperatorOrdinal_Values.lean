module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Limit

/-!
# The coherent ordinal-sum limit

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The realized weighted total preserves the ordinal-sum resolution including every leg. The structure maps from constant diagrams are equivalences.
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

variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R)

local notation "c₀" => RowLimit.strict (blocks Z) (source Z)

theorem underlying_limit : IsLimitCone (c₀ ≫ r ≫ u) := by
  have := TotalLoc.quasicategory_singleton (RS)
  obtain ⟨g, hg, e, he⟩ := (replaced_isLocalization (R := R)).exists_isCategoricalEquivalence
    (toSingleton_localizes (RS) (TotalLoc.endpoint (RS)).2)
  have hη : Alike (replaced R ≫ g) (toSingleton (RS)) := alike_iff_exists.mpr ⟨e, he⟩
  have hz := (hη.pre (nerveMap (AC))).trans (as_alternating R)
  apply (hz.pre (c₀)).related.isLimitCone_iff.mp
  rw [← Category.assoc, ← Category.assoc]
  exact (isLimitCone_comp_iff_of_isCategoricalEquivalence hg _).2 (complex_limit Z)

theorem weighted_limit : IsLimitCone (c₀ ≫ r) := by
  apply TotalLoc.isLimitCone_of_underlying
  rw [Category.assoc]
  exact underlying_limit Z

variable {Z} in
theorem inverts_alternating {Y : SimplexCategory ⥤ CommAlgCat.{0} R} (f : Z ⟶ Y)
    (hf : QuasiIso ((affineCochains R).map f)) :
    ((nerve.edgeMk f).map (r)).IsEquivalence := by
  have hZ := RelativeAlgebra.quasiIso_toAlternating_app R Z
  have hY := RelativeAlgebra.quasiIso_toAlternating_app R Y
  have h : QuasiIso ((AC).map f) :=
    (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hf
  have hv : QuasiIso ((E).map ((W).map f)) := by
    apply (quasiIso_iff_comp_right _ ((RelativeAlgebra.toAlternating R).app Y)).mp
    erw [(RelativeAlgebra.toAlternating R).naturality f]
    exact quasiIso_comp _ _ (hφ := hZ) (hφ' := h)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (OperatorSingleton.inverts (RS) _ hv)
  exact congrArg (fun z => (OperatorRealization.algebras (RS)).app (op ⦋1⦌) z)
    (ComposableArrows.mk₁_hom (ComposableArrows.mk₁ f ⋙ W)).symm

theorem front_equiv (j : Δ) :
    ((nerve.edgeMk ((OrdinalResolution.levels Z).app j)).map (r)).IsEquivalence :=
  inverts_alternating _ (level_quasi Z j)

end Masullo.Complete.EInfinity.OperatorOrdinal
