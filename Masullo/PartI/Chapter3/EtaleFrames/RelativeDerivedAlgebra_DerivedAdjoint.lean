module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_ExtendAdjoint

/-!
# The actual derived adjunction for reduction

Paper: Complete I.3.5.5.1, p. 107. After the canonical derived-to-termwise comparison, the
adjunction on the derived categories recovers the normalized strict map.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor


open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

variable {A R : Type} [CommRing A] [CommRing R] (f : A →+* R)
local notation "adj" => ModuleCat.extendRestrictScalarsAdj f
local notation "U" => ModuleCat.restrictScalars f
local notation "L" => ModuleCat.extendScalars f
local notation "UN" => CategoryTheory.Functor.mapHomologicalComplex U (ComplexShape.up ℕ)
local notation "UZ" => CategoryTheory.Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "LN" => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)
local notation "LZ" => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "e" => ComplexShape.embeddingUpNat
local notation "DR" => CategoryTheory.Functor.mapDerivedCategory U
local notation "T" => totalDerivedExtensionScalars f

variable (K : CochainComplex (ModuleCat.{0} A) ℕ) (Y : CochainComplex (ModuleCat.{0} R) ℕ)

/-- Mark the adjunct by the derived unit, followed by restriction of
the canonical comparison and the strict termwise map. -/
theorem derived_adjoint
    (a : K ⟶ (UN).obj Y) (b : (LN).obj K ⟶ Y)
    (h : ∀ n, a.f n = (adj).unit.app (K.X n) ≫ (U).map (b.f n)) :
    (T).adjunction.unit.app (Q.obj (K.extend e)) ≫
      (DR).map (((T).comparison.app (K.extend e) ≫
        Q.map (mapHomologicalComplexExtendIso L K e).inv) ≫ Q.map (extendMap b e)) =
    Q.map (extendMap a e ≫ (mapHomologicalComplexExtendIso U Y e).hom) ≫
      (U).mapDerivedCategoryFactors.inv.app (Y.extend e) := by
  let A₁ := (LZ).obj (K.extend e)
  let u := ((adj).mapHomologicalComplex (.up ℤ)).unit.app (K.extend e)
  let p := (mapHomologicalComplexExtendIso L K e).inv ≫ extendMap b e
  have hu : (T).adjunction.unit.app (Q.obj (K.extend e)) ≫
      (DR).map ((T).comparison.app (K.extend e)) =
      Q.map u ≫ (U).mapDerivedCategoryFactors.inv.app A₁ :=
    @derivedExtensionScalarsAdjunction_unit_app.{0,0,0} _ _ _ _ _ _ _ (T).functor
      (T).comparison (T).isLeftDerived (K.extend e)
  have hn : Q.map ((UZ).map p) ≫ (U).mapDerivedCategoryFactors.inv.app (Y.extend e) =
      (U).mapDerivedCategoryFactors.inv.app A₁ ≫ (DR).map (Q.map p) :=
    (U).mapDerivedCategoryFactors.inv.naturality p
  erw [Category.assoc, ← Q.map_comp, (DR).map_comp, ← Category.assoc, hu, Category.assoc,
    ← hn, ← Category.assoc, ← Q.map_comp]
  exact congrArg (fun z => Q.map z ≫ (U).mapDerivedCategoryFactors.inv.app (Y.extend e))
    (extend_adjoint f K Y a b h).symm

end Masullo.Complete.EInfinity.RelativeTaylor
