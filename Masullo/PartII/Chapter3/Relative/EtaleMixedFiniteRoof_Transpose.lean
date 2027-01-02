module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Limit

/-!
# Base change for derived sections on a finite poset
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cx(" F ")" => Functor.mapCochainComplexPlus F

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open DiagramRoof (sections induced compare)

variable (σ : R →+* S)

local notation "extM" => ModuleCat.extendScalars σ
local notation "resM" => ModuleCat.restrictScalars σ
local notation "adj" => ModuleCat.extendRestrictScalarsAdj σ
local notation "extC" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "resC" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)

attribute [local instance 2000] extend_additive

local notation "U" => restrictDiagram σ J
local notation "E" => extendDiagram J σ

open Masullo.PartII.Chapter2

local notation "limR" => (lim : (J ⥤ ModuleCat R) ⥤ ModuleCat R)
local notation "limS" => (lim : (J ⥤ ModuleCat S) ⥤ ModuleCat S)
local notation "rs" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars σ)

variable [Finite J]

/-- On the product resolution the transpose is computed on termwise limits.
All acyclicity required here is automatic for coinduced diagrams. -/
theorem product_transpose (P : CochainComplex.Plus (J ⥤ ModuleCat.{u} R))
    (hp : ∀ m, ProductTerm (P.obj.X m)) (d : ℤ) (hd : P.obj.IsStrictlyLE d) :
    IsIso (scalarTranspose σ (linear σ (unitPlus σ P)).hom) := by
  let L := cx(E).obj P
  let q := onLimits σ (unitPlus σ P)
  have hk := image_kFlat (limR) P d hd (fun n ↦ (hp n).flat_limit)
  have hq : IsIso (scalarTranspose σ (scalarQ σ q.hom)) := by
    refine scalarQ_isIso σ q.hom hk fun n ↦ ?_
    have he := (hp n).preserved (extM)
    exact (Iff.of_eq (congrArg (fun z ↦ IsIso z) (mate_limit σ (P.obj.X n)))).mpr
      (inferInstanceAs (IsIso (preservesLimitIso (extM) (P.obj.X n)).hom))
  have hi : IsIso ((limR).rightDerivedFunctorPlusUnit.app P) :=
    acyclicUnit (limR) P (fun n ↦ (hp n).acyclic)
  have hj : IsIso ((limS).rightDerivedFunctorPlusUnit.app L) :=
    acyclicUnit (limS) L (fun n ↦ (hp n).map_acyclic (extM))
  let i := asIso ((limR).rightDerivedFunctorPlusUnit.app P)
  let j := asIso ((limS).rightDerivedFunctorPlusUnit.app L)
  let φ := Plus.Q.map q ≫ (plusFactors (resM)).inv.app (cx(limS).obj L)
  have h : i.hom ≫ linear σ (unitPlus σ P) = φ ≫ (rs).map j.hom :=
    (linear_unit σ (unitPlus σ P)).trans (Category.assoc _ _ _).symm
  exact (FullComparison.transpose_iff σ i j φ _ h).mp hq

/-- On a bounded pointwise flat diagram the scalar unit induces an
isomorphism after derived transposition. -/
theorem unit_transpose (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)
    (h : BoundedFlat K) :
    IsIso (scalarTranspose σ (linear σ (unitPlus σ (positive K))).hom) := by
  obtain ⟨P, i, hi, hp, d, hd⟩ := exists_resolution K h
  have he := extend_resolution_quasi σ K h i hi hp d hd
  exact (FullComparison.transpose_iff σ (compare i hi) (compare (cx(E).map i) he)
    (linear σ (unitPlus σ (positive K))) (linear σ (unitPlus σ P))
    (linear_square σ _ _ i (cx(E).map i) (unitPlus_natural σ i))).mpr
      (product_transpose σ P hp d hd)

/-- Finite derived sections preserve the base change property for an
arbitrary coefficient map with bounded pointwise flat source. -/
theorem linear_transpose (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)
    (h : BoundedFlat K) {L : CochainComplex.Plus (J ⥤ ModuleCat.{u} S)}
    (t : positive K ⟶ cx(U).obj L)
    (ht : ∀ n j, IsIso (mate σ ((t.hom.f n).app j))) :
    IsIso (scalarTranspose σ (linear σ t).hom) := by
  have he := strict_isIso σ t ht
  have hi := (ObjectProperty.isIso_hom_iff (strict σ t)).mpr he
  let j := compare (strict σ t) (inferInstanceAs (QuasiIso (strict σ t).hom))
  refine (FullComparison.transpose_iff σ (Iso.refl _) j
    (linear σ (unitPlus σ (positive K))) (linear σ t) ?_).mp (unit_transpose σ K h)
  have e := linear_square σ (unitPlus σ (positive K)) t (𝟙 _) (strict σ t)
    ((Category.id_comp _).trans (strict_square σ t).symm)
  have eid : induced (𝟙 (positive K)) = 𝟙 _ := by
    unfold induced
    rw [Plus.Q.map_id, (derivedLimit R J).map_id]
    rfl
  rw [eid] at e
  exact e

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
