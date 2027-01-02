module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Charts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricActionEvaluation_Family

/-!
# Restriction of the big section cone to the small site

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
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "T" => ChartEvaluation.thickenings (chartEvaluation p N f)
local notation "D" => Coherent.PrecisionData.positiveTower (pdPrecision p N f)
local notation "F" => towerLift (Index) S
local notation "Sit" => chartSituation p N f
local notation "Z" => @site S _ p (crystallineBaseAlgebra p N) γ _ special
local notation "Res" => moduleRestrictι (Z)
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))

local notation "L" => chartLiftFamily p N f
local notation "e" => ChartEvaluation.functionsIso (chartEvaluation p N f)
local notation "aff" => ChartEvaluation.affine (chartEvaluation p N f)
local notation "E" => Evaluation.evaluate (T)
local notation "Δ" => doubleConstant (Index) S
local notation "sc" => scalars p γ special
local notation:max "sm" I:arg =>
  NatTrans.app (NatTrans.mapHomologicalComplex (smallCone (T)) (ComplexShape.up ℤ))
    (InjectiveResolution.cochainComplex I)

/-- Paper: Complete II.3.8.2.1, p. 208. The same cone is restriction
followed by the small cone, any extension of the chart unit, and the
inverse of the lifted resolution unit. -/
theorem chartBigCone_restriction (I₀ : InjectiveResolution (M))
    (R : InjectiveResolution ((Res).obj (M)))
    (t : (mc (Res)).obj I₀.cochainComplex ⟶ R.cochainComplex)
    (ht : (Res).map I₀.inclusionZero ≫ t.f 0 = R.inclusionZero)
    (I : InjectiveResolution (D)) :
    letI := crystallineBaseAlgebra p N
    ∀ (y : (mc (E)).obj R.cochainComplex ⟶ liftedComplex I),
    Extends (U := F) («E» := E) R.toCochainComplexResolution
      (unitMap («T» := T) (e).inv) I y →
    familyBigCone (e) (aff) I₀ =
      Q.map ((mc (Δ)).map ((mc (ModuleCat.restrictScalars (sc))).map
        (restrictionMap (Sit) I₀ R t))) ≫
        Q.map (sm R) ≫ Q.map y ≫ (liftedUnit I).inv := by
  let := crystallineBaseAlgebra p N
  exact familyBigCone_restriction (L) (e) (aff) I₀ R t ht I

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
