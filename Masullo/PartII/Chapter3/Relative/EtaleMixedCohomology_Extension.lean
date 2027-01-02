module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Zero

/-!
# Scalar extension of a split perfect complex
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

attribute [local instance 2000] FiniteRoof.extend_additive

/-- Base change preserves the splitting by finite projectives. -/
theorem Split.baseChange {σ : R →+* S}
    {K : DerivedCategory (ModuleCat.{u} R)} {V : DerivedCategory (ModuleCat.{u} S)}
    (h : Split K) (a : K ⟶ res(σ).obj V) (ha : PerfectTower.IsBaseChange σ a) :
    Split V := by
  obtain ⟨Z, m, hm, hf, hp, hd, ⟨e⟩⟩ := h
  let B := ec(σ).obj Z
  have he := (isBaseChange_iff _).mp (ha.precomp e.hom (Functor.map_isIso _ _))
  have hu := (isBaseChange_iff _).mp (unit_base σ Z m)
  refine ⟨B, m, (CochainComplex.isStrictlyLE_iff B m).mpr (fun i hi ↦
    E(σ).map_isZero (Z.isZero_of_isStrictlyLE m i hi)), fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_,
    ⟨(asIso (scalarTranspose σ (scalarQ σ (unit σ Z)))).symm ≪≫
      asIso (scalarTranspose σ (e.hom ≫ a))⟩⟩
  · let := σ.toAlgebra
    exact inferInstanceAs (Module.Finite S (TensorProduct R S (Z.X i)))
  · exact adj(σ).map_projective _ (hp i)
  · change E(σ).map (Z.d i j) = 0
    rw [hd, Functor.map_zero]

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
