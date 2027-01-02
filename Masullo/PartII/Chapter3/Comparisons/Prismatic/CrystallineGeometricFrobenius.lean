module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineConeIdentification
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCharts_Lifts
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricFrobenius_Cone
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricFrobenius_Twist
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeScalar
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Geometric Frobenius for the canonical crystalline comparison

Complete II.3.8.2.1, pp. 208–209. Transpose the inverse of crystalline
evaluation and compare on one big resolution. The section comparison
is invertible, so equivariance descends from the cone of the resolution
to the given geometric action on crystalline sections.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline DerivedCategory
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Geometric Coherent CechClosureAbelian Evaluation
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

universe u

attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard

local notation:max "mc" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

section Intertwine

variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]
  {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} R} (q : R →+* R)

local notation "Δ" => doubleConstant C R
local notation "F" => towerLift C R
local notation "target" => Functor.obj (mc (F)) (Functor.obj (single) T)

private theorem intertwine {X Y : DerivedCategory (ModuleCat.{u+1} R)}
    (b : X ⟶ Y) [IsIso b]
    (w : X ⟶ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj X)
    (z : Y ⟶ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.obj Y)
    (t : (Δ).mapDerivedCategory.obj Y ⟶ Q.obj target)
    (a : (Δ).mapDerivedCategory.obj X ⟶ Q.obj target)
    (v : Q.obj target ⟶ Q.obj ((mc (F)).obj ((single).obj ((twist.{u,u} C q).obj T))))
    (hb : b ≫ z = w ≫ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map b)
    (ha : (Δ).mapDerivedCategory.map b ≫ t = a)
    (hv : a ≫ v = (Δ).mapDerivedCategory.map w ≫ scalarMap q (T := T) a) :
    (Δ).mapDerivedCategory.map z ≫ scalarMap q (T := T) t = t ≫ v := by
  apply (cancel_epi ((Δ).mapDerivedCategory.map b)).mp
  rw [← Category.assoc _ t, ha, hv, ← ha, scalarMap_pre,
    ← (Δ).mapDerivedCategory.map_comp_assoc, ← (Δ).mapDerivedCategory.map_comp_assoc, hb]

end Intertwine

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "σ" => basePhi p N
local notation "U" => ModuleCat.restrictScalars (σ)
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)
local notation "D" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "E" => MarkedFamily.completedModules p N f
local notation:max "comparison" I:arg => pdCrystallineIso I (standardFibreResolution p N f)

section Evaluation

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "P" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Z" => @site S _ p (crystallineBaseAlgebra p N) γ _ special
local notation "M" => Functor.obj (bigModuleULift (Z))
  (SheafOfModules.unit (crystallineStructureSheaf (Z)))
local notation "L" => chartLiftFamily p N f
local notation "F" => towerLift (Index) S
local notation "Δ" => doubleConstant (Index) S

private theorem chart_transpose_action (I : InjectiveResolution (D)) :
    (Δ).mapDerivedCategory.map (chartCrystallineAction p N f) ≫
        scalarMap (σ) (transpose I (comparison I).inv) =
      transpose I (comparison I).inv ≫
        Q.map ((mc (F)).map ((single).map (pdPositivePhi p N f))) := by
  let := crystallineBaseAlgebra p N
  let I₀ : InjectiveResolution (M) := InjectiveResolution.of _
  let R : InjectiveResolution ((moduleRestrictι (Z)).obj (M)) := InjectiveResolution.of _
  obtain ⟨t, ht, ht₀⟩ := exists_chartRestriction p N f I₀ R
  let τ := actionComparison (L) I₀
  have := sectionComparison_isIso (L) I₀ R t ht
  exact intertwine (T := D) (σ) (sectionComparison (L) I₀ R t) _
    (chartCrystallineAction p N f) (transpose I (comparison I).inv) _ _
    ((sectionComparison_square (L) I₀ R t ht τ.val τ.property.1).trans
      (Category.assoc _ _ _).symm)
    (sectionComparison_transpose p N f I₀ R t ht₀ I)
    (chartBigCone_scalar p N f I₀ τ.val τ.property.2)

end Evaluation

/-- Paper: Complete II.3.8.2.1, p. 208. Inverse crystalline evaluation
intertwines the geometric action and Frobenius on the coherent PD limit
for every choice of resolutions of the diagrams and their restrictions. -/
theorem chartCrystallineAction_pdLimitFrobenius
    (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (D)) (H : InjectiveResolution (D ⋙ W)) :
    chartCrystallineAction p N f ≫
        (ModuleCat.restrictScalars.{u+1} (σ)).mapDerivedCategory.map (comparison I).inv =
      (comparison I).inv ≫ pdLimitFrobenius p N f K J I H := by
  apply (pdLimitFrobenius_iff p N f K J I H (comparison I).inv _).mpr
  rw [Category.assoc, transpose_pre, transpose_pdRestriction_scalar]
  exact chart_transpose_action p N f I

section Transport

private theorem transport_action {C : Type*} [Category* C] (V : C ⥤ C)
    {x y : C} (i : x ≅ y) (a : y ⟶ V.obj y) (b : x ⟶ V.obj x)
    (h : a ≫ V.map i.inv = i.inv ≫ b) :
    a = i.inv ≫ b ≫ V.map i.hom := by
  rw [← Category.assoc, ← h, Category.assoc, ← V.map_comp, i.inv_hom_id, V.map_id, Category.comp_id]

end Transport

variable {p N f} (M : MarkedFamily p N f)

/-- Paper: Complete II.3.8.2.1, pp. 208–209. The canonical crystalline
comparison carries the Frobenius of the marked fibre to the geometric
crystalline Frobenius, semilinearly over the given base Frobenius. -/
theorem canonicalCrystallineIso_chartCrystallineAction (K : InjectiveResolution M.fibreModules) :
    (canonicalCrystallineIso K).hom ≫ chartCrystallineAction p N f =
      largeProjection (σ) M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} (σ)).mapDerivedCategory.map
          (canonicalCrystallineIso K).hom := by
  let L : InjectiveResolution (E) := InjectiveResolution.of _
  let J : InjectiveResolution (E ⋙ U) := InjectiveResolution.of _
  let H : InjectiveResolution (D ⋙ W) := InjectiveResolution.of _
  let I := standardChartResolution p N f
  rw [transport_action (ModuleCat.restrictScalars.{u+1} (σ)).mapDerivedCategory
    (comparison I) _ _ (chartCrystallineAction_pdLimitFrobenius p N f L J I H)]
  exact canonicalCrystallineIso_pdLimitFrobenius M K L J H

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
