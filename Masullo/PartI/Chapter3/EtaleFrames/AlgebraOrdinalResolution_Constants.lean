module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Limit

/-!
# The coherent comparison with the original levels

Paper: Complete I.3.5.5.1, pp. 107–108. The augmentation on the first block is
an equivalence in the algebra category. This holds simultaneously in both variables.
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

variable {Z}
theorem arrow_of_alternating {Y : Nerve} (f : Z ⟶ Y)
    (h : QuasiIso ((affineCochains R).map f)) :
    ((nerve.edgeMk f).map (u).functor).IsEquivalence := by
  apply ((u).equivalence_iff (normalizedFamily R) f).mpr
  have hu := alternatingProjection_quasiIso Z
  have hv := alternatingProjection_quasiIso Y
  have hf : QuasiIso ((AC).map f) :=
    (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr h
  apply (quasiIso_iff_comp_left (alternatingProjection.app Z) _).mp
  erw [← alternatingProjection.naturality f]
  exact quasiIso_comp _ _

variable (Z)
theorem level_algebra_equiv (m : Δ) :
    ((nerve.edgeMk ((levels Z).app m)).map (u).functor).IsEquivalence :=
  arrow_of_alternating _ (level_quasi Z m)

theorem coherent_levels :
    (mapTransformation (u).functor (Functor.whiskerLeft ULift.downFunctor (levels Z))).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  exact mapTransformation_equivalence _ _ (fun m => level_algebra_equiv Z m.down)

/-- The ordinal resolution as a functor of the original cosimplicial algebra. -/
@[expose] def family (R : Type) [CommRing R] :
    (SimplexCategory ⥤ CommAlgCat.{0} R) ⥤ Δ ⥤ SimplexCategory ⥤ CommAlgCat.{0} R where
  obj X := blocks X
  map {X Y} f := maps X f
  map_id X := by apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; rfl
  map_comp f g := by apply NatTrans.ext; funext m; apply NatTrans.ext; funext n; rfl

variable (R) in
/-- Compare the levels of the whole input family with its ordinal resolution. -/
@[expose] def levelComparison :
    (Functor.whiskeringRight Δ Alg (Nerve)).obj (Functor.const Δ) ⟶ family R where
  app X := levels X
  naturality _ _ f := levels_map _ f

variable (R) in
theorem simultaneous_levels :
    (mapTransformation (u).functor
      ((Functor.uncurry).map (levelComparison R))).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  exact mapTransformation_equivalence _ _ (fun m => level_algebra_equiv m.1 m.2)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
