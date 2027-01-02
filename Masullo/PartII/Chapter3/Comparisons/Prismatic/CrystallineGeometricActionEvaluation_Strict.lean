module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Charts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Augmentation

/-!
# The strict augmentation square on the positive PD charts

Complete II.3.8.2.1, pp. 208–209. Evaluate the restricted big resolution on
all charts and precisions together. The inverse of the identification of
functions with PD quotients fixes the direction of the augmentation.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Marked Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "P" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "σ" => basePhi p N
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "D" => Coherent.PrecisionData.positiveTower (pdPrecision p N f)
local notation "F" => towerLift (Index) S
local notation "V" => twist (Index) (σ)
local notation "Z" => @site S _ p (crystallineBaseAlgebra p N) γ _ special
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))

local notation "L" => chartLiftFamily p N f
local notation "e" => ChartEvaluation.functionsIso (chartEvaluation p N f)
local notation "aff" => ChartEvaluation.affine (chartEvaluation p N f)
local notation "φ" => pdPositivePhi p N f
local notation "Pb" => LiftFamily.pullback (L)
local notation "aug" I:arg => familyAugmentation (e) I

/-- Paper: Complete II.3.8.2.1, p. 208. The inverse chart unit followed by
the evaluated augmentation resolves the lifted single of positive PD quotients. -/
theorem chartAugmentation_quasiIso (I₀ : InjectiveResolution (M)) :
    letI := crystallineBaseAlgebra p N
    QuasiIso (aug I₀) := by
  let := crystallineBaseAlgebra p N
  exact familyAugmentation_quasiIso (e) (aff) I₀

/-- Paper: Complete II.3.8.2.1, p. 208. The PD action intertwines the
resolution comparison strictly on the joint diagram of complexes. -/
theorem chartAugmentation_square (I₀ : InjectiveResolution (M)) :
    letI := crystallineBaseAlgebra p N
    ∀ (τ : (mc (Pb)).obj I₀.cochainComplex ⟶ I₀.cochainComplex),
    (Pb).map I₀.inclusionZero ≫ τ.f 0 = I₀.inclusionZero →
    aug I₀ ≫ Geometric.towerMap (L) I₀.cochainComplex I₀.cochainComplex τ =
      ((mc (F)).map ((single).map (φ)) ≫ (singleTwistIso (σ) (D)).inv) ≫
        (mc (V)).map (aug I₀) := by
  let := crystallineBaseAlgebra p N
  exact familyAugmentation_square (L) (e) (φ) I₀ (chartLiftFamily_compatible p N f).2

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
