module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Strict

/-!
# Evaluating the geometric action on the positive PD tower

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
local notation "T" => ChartEvaluation.thickenings (chartEvaluation p N f)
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
local notation "Δ" => doubleConstant (Index) S
local notation:max "bc" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (bigCone (T)) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)

/-- Paper: Complete II.3.8.2.1, p. 208. The big section cone carries the
geometric section action to the lifted PD action in the derived category. -/
theorem chartBigCone_square (I₀ : InjectiveResolution (M)) :
    letI := crystallineBaseAlgebra p N
    ∀ (τ : (mc (Pb)).obj I₀.cochainComplex ⟶ I₀.cochainComplex),
    (Pb).map I₀.inclusionZero ≫ τ.f 0 = I₀.inclusionZero →
    familyBigCone (e) (aff) I₀ ≫ Q.map ((mc (F)).map ((single).map (φ))) =
      Q.map ((mc (Δ)).map (sectionAction (L) I₀ I₀ τ)) ≫
        Q.map ((mc (V)).map (bc I₀)) ≫
          (familyTwistedAugmentationIso («σ» := σ) (e) (aff) I₀).inv ≫
            Q.map (singleTwistIso (σ) (D)).hom := by
  let := crystallineBaseAlgebra p N
  exact familyBigCone_square (L) (e) (φ) (aff) I₀ (chartLiftFamily_compatible p N f).2

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
