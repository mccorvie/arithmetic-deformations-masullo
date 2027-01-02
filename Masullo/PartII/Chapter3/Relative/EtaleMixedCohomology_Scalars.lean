module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Coherence
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology

/-!
# Cohomology of a semilinear arrow and its action on representatives
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

variable (σ : R →+* S) (i : ℤ)
  {K L : DerivedCategory (ModuleCat.{u} R)} {V W : DerivedCategory (ModuleCat.{u} S)}

/-- Semilinear map on cohomology of a map to the restriction of scalars. -/
@[expose] def change (p : K ⟶ res(σ).obj V) :
    H(R,i).obj K ⟶ U(σ).obj (H(S,i).obj V) :=
  H(R,i).map p ≫ (U(σ).mapDerivedCategoryHomologyIso i).hom.app V

theorem change_square (p : K ⟶ res(σ).obj V) (q : L ⟶ res(σ).obj W)
    (a : K ⟶ L) (b : V ⟶ W) (h : a ≫ q = p ≫ res(σ).map b) :
    H(R,i).map a ≫ change σ i q = change σ i p ≫ U(σ).map (H(S,i).map b) := by
  unfold change
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  exact (congrArg (H(R,i).map p ≫ ·)
    ((U(σ).mapDerivedCategoryHomologyIso i).hom.naturality b)).trans (Category.assoc _ _ _).symm

section Cycles

open HomologicalComplex

variable (P : CochainComplex (ModuleCat.{u} R) ℤ)

/-- Projection of a cycle onto its derived cohomology class. -/
@[expose] def project : P.cycles i ⟶ H(R,i).obj (Q.obj P) :=
  P.homologyπ i ≫ (homologyFunctorFactors _ i).inv.app P

instance instEpiProject : Epi (project i P) := by unfold project; infer_instance

variable {P} {B : CochainComplex (ModuleCat.{u} S) ℤ}

/-- The actual map on cycles, with coefficients restricted. -/
@[expose] def cycles (p : P ⟶ rc(σ).obj B) :
    P.cycles i ⟶ U(σ).obj (B.cycles i) :=
  cyclesMap p i ≫ ((B.sc i).mapCyclesIso U(σ)).hom

theorem cycles_i (p : P ⟶ rc(σ).obj B) :
    cycles σ i p ≫ U(σ).map (B.iCycles i) = P.iCycles i ≫ p.f i := by
  unfold cycles
  rw [Category.assoc]
  exact (congrArg (cyclesMap p i ≫ ·) (ShortComplex.mapCyclesIso_hom_iCycles (B.sc i) U(σ))).trans
    (cyclesMap_i p i)

/-- On representatives, cohomology of the localized arrow is the map of cycles. -/
theorem project_change (p : P ⟶ rc(σ).obj B) :
    project i P ≫ change σ i (scalarQ σ p) = cycles σ i p ≫ U(σ).map (project i B) := by
  have h : H(R,i).map (Q.map p) ≫ (homologyFunctorFactors _ i).hom.app _ =
      (homologyFunctorFactors _ i).hom.app P ≫ homologyMap p i :=
    (homologyFunctorFactors _ i).hom.naturality p
  have k : (rc(σ).obj B).homologyπ i ≫
      (U(σ).mapHomologicalComplexHomologyIso (.up ℤ) i).hom.app B =
      ((B.sc i).mapCyclesIso U(σ)).hom ≫ U(σ).map (B.homologyπ i) :=
    Stacks.DerivedIndexing.homologyπ_mapExactHomologyIso_hom U(σ) B i
  unfold project change cycles scalarQ
  rw [U(σ).mapDerivedCategoryHomologyIso_hom_app_Q, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (H(R,i).map ((fac(σ)).inv.app B)), ← Functor.map_comp,
    Iso.inv_hom_id_app, (H(R,i)).map_id, Category.id_comp]
  simp only [Category.assoc, Functor.map_comp, reassoc_of% h, Iso.inv_hom_id_app_assoc,
    homologyπ_naturality_assoc, reassoc_of% k]

end Cycles

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
