module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_PowerInvariance

/-!
# The two h-power diagrams of relative algebras

Paper: Complete I.3.5.5.1, p. 107. The expansions identify the power diagrams over the common
base, compatibly in both the affine variable and the precision.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

local notation "B" => Masullo.System.limit (baseSystem d)
local notation "U₀" => restrictAlgebras (baseTaylor F)
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (U₀)
local notation "H₀" => algebraMap S Habiro h
local notation "H₁" => habiroBase d H₀
local notation "Z(" E ")" => (Functor.obj (overBase F) E)
local notation "Y(" E ")" => (Functor.obj (expandedNerve F) E)
local notation "J(" E ")" => (Functor.obj (completedNerve F) E)

local notation "T" => restrictedNerve F
local notation "P" => powerPrecision H₁
local notation "C" => RelativeTower.complete P
local notation "u" => RelativeTower.structureUnit F
local notation "e" => strictExpansion F
local notation "V" => algebraModules B
local notation "Vt" => RelativeTower.family P
local notation "w" => Functor.whiskerLeft (T) (RelativeTower.completionUnit P)

theorem restrictedComplete (E : Sm) (a : SimplexCategory) :
    IsIso (((w).app E).app a) := by
  letI : Module Habiro (((T).obj E).obj a) :=
    inferInstanceAs (Module Habiro (Y(E).obj a))
  apply simplex_iso ((T).obj E) a H₁ H₀ (target_scalar F E a H₀)
  exact completeAlgebra_complete ((RelativeNerve.nerve F E).obj a)

theorem unitPowers_iso : IsIso (Functor.whiskerRight u Vt) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  exact mapStages_iso H₁ ((u).app E) (firstReduction F E)

theorem expansionPowers_iso : IsIso (Functor.whiskerRight e Vt) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  exact mapStages_iso H₁ ((e).app E) (strictReduction F E)

/-- The two algebra towers, via their common source on the polynomial block. -/
def powerComparison : completedNerve F ⋙ Vt ≅ T ⋙ Vt :=
  (@asIso _ _ _ _ _ (unitPowers_iso F)).symm ≪≫ @asIso _ _ _ _ _ (expansionPowers_iso F)

theorem powerComparison_mark :
    Functor.whiskerRight u Vt ≫ (powerComparison F).hom = Functor.whiskerRight e Vt := by
  have := unitPowers_iso F
  rw [powerComparison, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end Masullo.Complete.EInfinity.RelativeTaylor
