module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Base

/-!
# Ordinary base change on a zero-differential complex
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

open FiniteRoof (mate mate_natural unit_mate)
attribute [local instance 2000] FiniteRoof.extend_additive

variable (σ : R →+* S) (i : ℤ)
  {K L : DerivedCategory (ModuleCat.{u} R)} {V W : DerivedCategory (ModuleCat.{u} S)}

open HomologicalComplex

/-- The cohomology module of a zero-differential complex is its term. -/
@[expose] def term (Z : CochainComplex (ModuleCat.{u} R) ℤ) (h : ∀ j k, Z.d j k = 0) :
    H(R,i).obj (Q.obj Z) ≅ Z.X i :=
  (homologyFunctorFactors _ i).app Z ≪≫ (Z.isoHomologyπ _ i rfl (h _ _)).symm ≪≫
    Z.iCyclesIso i _ rfl (h _ _)

theorem project_term (Z : CochainComplex (ModuleCat.{u} R) ℤ) (h : ∀ j k, Z.d j k = 0) :
    project i Z ≫ (term i Z h).hom = Z.iCycles i := by
  simp only [project, term, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc, isoHomologyπ_hom_inv_id_assoc, iCyclesIso_hom]

theorem zero_change (Z : CochainComplex (ModuleCat.{u} R) ℤ) (h : ∀ j k, Z.d j k = 0) :
    IsIso (comparison σ i (scalarQ σ (unit σ Z))) := by
  let B := ec(σ).obj Z
  have hb : ∀ j k, B.d j k = 0 := by
    intro j k
    change E(σ).map (Z.d j k) = 0
    rw [h, Functor.map_zero]
  have e : (term i Z h).hom ≫ adj(σ).unit.app (Z.X i) =
      change σ i (scalarQ σ (unit σ Z)) ≫ U(σ).map (term i B hb).hom := by
    refine (cancel_epi (project i Z)).mp ?_
    rw [← Category.assoc, project_term, ← Category.assoc (project i Z), project_change,
      Category.assoc, ← Functor.map_comp, project_term]
    exact (cycles_i σ i (unit σ Z)).symm
  have c := mate_natural σ _ _ _ _ e
  erw [mate_unit, Category.comp_id] at c
  refine (isIso_comp_right_iff _ (term i B hb).hom).mp ?_
  exact (Iff.of_eq (congrArg (fun z ↦ IsIso z) c)).mp (Functor.map_isIso _ _)

/-- The ordinary cohomology tests detect derived base change from a
bounded above projective complex with zero differential. -/
theorem zero_test (Z : CochainComplex (ModuleCat.{u} R) ℤ) (h : ∀ j k, Z.d j k = 0)
    (m : ℤ) [Z.IsStrictlyLE m] [∀ j, Projective (Z.X j)] (a : Q.obj Z ⟶ res(σ).obj V) :
    PerfectTower.IsBaseChange σ a ↔ ∀ j, IsIso (comparison σ j a) :=
  comparison_test σ _ (unit_base σ Z m) (fun j ↦ zero_change σ j Z h) a

/-- A choice of splitting by finite projective modules. -/
@[expose] def Split (K : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ (Z : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ), Z.IsStrictlyLE m ∧
    (∀ i, Module.Finite R (Z.X i)) ∧ (∀ i, Projective (Z.X i)) ∧ (∀ j k, Z.d j k = 0) ∧
    Nonempty (Q.obj Z ≅ K)

/-- The induced map on cohomology is the canonical base change for every
coefficient map out of a split source. -/
theorem Split.cartesian (h : Split K) (p : K ⟶ res(σ).obj V)
    (hp : PerfectTower.IsBaseChange σ p) : IsIso (comparison σ i p) := by
  obtain ⟨Z, m, hm, _, hj, hd, ⟨e⟩⟩ := h
  have hv := (zero_test σ Z hd m _).mp (hp.precomp e.hom (Functor.map_isIso _ _)) i
  rw [comparison_pre] at hv
  exact (isIso_comp_left_iff _ _).mp hv

theorem Split.projective (h : Split K) :
    Module.Finite R (H(R,i).obj K) ∧ Module.Projective R (H(R,i).obj K) := by
  obtain ⟨Z, m, _, hf, hj, hd, ⟨e⟩⟩ := h
  let w := (H(R,i)).mapIso e.symm ≪≫ term i Z hd
  exact ⟨Module.Finite.equiv w.toLinearEquiv.symm, Module.Projective.of_equiv w.toLinearEquiv.symm⟩

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
