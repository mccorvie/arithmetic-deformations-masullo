module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Normalized

/-!
# The normalized comparison and the injection bar

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Track the marked source of the period map through the injection bar. The two paths agree in the unbounded derived category.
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

open DerivedCategory

local notation "A₀" => (OperatorSingleton.realize RS)
local notation "U₀" => (AlgebraRoof.forget RS)
local notation "ε₀" => OperatorSingleton.forgetIso (RS)
local notation "a₀" => RelativeAlgebra.toAlternating R
local notation "pt" => FintypeCat.of (Fin 1)


open BEPeriods NormalizedLimit BEDecalage.Residue
local notation "ι" => ComplexShape.embeddingUpNat
local notation "N₀" => (normalizedNerve R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)

variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R)

theorem cochainMark_path :
    (cochainMark R).hom.app Z ≫ (ε₀).hom.app ((W).obj Z) =
      Q.map (extendMap (inclusion (levelModules Z)) ι) ≫
        Q.map ((alternating_path R).choose.app Z) := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr
    (RelativeAlgebra.quasiIso_toAlternating_app R Z)
  apply (cancel_mono (Q.map ((a₀).app Z))).mp
  erw [Category.assoc, cochainMark_hom, Category.assoc,
    ((alternating_path R).choose_spec Z).2 _ Q
      (fun _ _ _ h => (isIso_Q_map_iff_quasiIso _ _).mpr h), Category.comp_id]

theorem cochainMark_bar :
    (cochainMark R).hom.app Z ≫ (ε₀).hom.app ((W).obj Z) ≫
        Q.map (RealizationBE.singleton ((W).obj Z)) = Q.map (fromNormalized Z) := by
  erw [← Category.assoc, cochainMark_path, Category.assoc, ← Q.map_comp,
    ← Q.map_comp, fromNormalized, alternatingToBar_factor, NatTrans.comp_app]
  rfl

end Masullo.Complete.EInfinity.OperatorOrdinal
