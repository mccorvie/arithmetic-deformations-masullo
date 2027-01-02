module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Scalars
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Scalars

/-!
# Testing derived base change on the canonical cohomology maps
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

/-- The ordinary transpose on a cohomology module. -/
@[expose] def comparison (a : K ⟶ res(σ).obj V) :
    E(σ).obj (H(R,i).obj K) ⟶ H(S,i).obj V :=
  mate σ (change σ i a)

theorem comparison_square (a : K ⟶ res(σ).obj V) (b : L ⟶ res(σ).obj W)
    (p : K ⟶ L) (t : V ⟶ W) (h : p ≫ b = a ≫ res(σ).map t) :
    E(σ).map (H(R,i).map p) ≫ comparison σ i b = comparison σ i a ≫ H(S,i).map t :=
  mate_natural σ _ _ _ _ (change_square σ i a b p t h)

theorem comparison_post (a : K ⟶ res(σ).obj V) (t : V ⟶ W) :
    comparison σ i (a ≫ res(σ).map t) = comparison σ i a ≫ H(S,i).map t := by
  have h := comparison_square σ i a (a ≫ res(σ).map t) (𝟙 K) t (Category.id_comp _)
  rwa [(H(R,i)).map_id, (E(σ)).map_id, Category.id_comp] at h

theorem comparison_pre (a : K ⟶ res(σ).obj V) (p : L ⟶ K) :
    comparison σ i (p ≫ a) = E(σ).map (H(R,i).map p) ≫ comparison σ i a := by
  have h := comparison_square σ i (p ≫ a) a p (𝟙 V) (by rw [(res(σ)).map_id, Category.comp_id])
  rw [(H(S,i)).map_id, Category.comp_id] at h
  exact h.symm

/-- If one derived base change of the source commutes with cohomology,
the ordinary tests detect any other base change over the same ring map. -/
theorem comparison_test (a : K ⟶ res(σ).obj V) (ha : PerfectTower.IsBaseChange σ a)
    (h : ∀ j, IsIso (comparison σ j a)) (b : K ⟶ res(σ).obj W) :
    PerfectTower.IsBaseChange σ b ↔ ∀ j, IsIso (comparison σ j b) := by
  obtain ⟨t, rfl⟩ := (ha W).surjective b
  rw [isBaseChange_iff, scalarTranspose_postcomp,
    @isIso_comp_left_iff _ _ _ _ _ _ _ ((isBaseChange_iff _).mp ha), DerivedCategory.isIso_iff]
  exact forall_congr' fun j ↦ by rw [comparison_post, isIso_comp_left_iff]

/-- The strict coefficient unit of an actual cochain complex. -/
@[expose] def unit (P : CochainComplex (ModuleCat.{u} R) ℤ) : P ⟶ rc(σ).obj (ec(σ).obj P) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u,u,u} σ).mapHomologicalComplex (.up ℤ)).unit.app P

theorem mate_unit (M : ModuleCat.{u} R) : mate σ (adj(σ).unit.app M) = 𝟙 _ := by
  refine (Equiv.symm_apply_eq (adj(σ).homEquiv _ _)).mpr ?_
  rw [adj(σ).homEquiv_unit, U(σ).map_id]
  exact (Category.comp_id _).symm

theorem unit_base (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    [P.IsStrictlyLE m] [∀ j, Projective (P.X j)] :
    PerfectTower.IsBaseChange σ (scalarQ σ (unit σ P)) := by
  have : ∀ j, Module.Flat R (P.X j) := fun j ↦
    Module.Flat.of_projective
  refine (isBaseChange_iff _).mpr (FiniteRoof.scalarQ_isIso σ (unit σ P)
    (CochainComplex.KFlat.kFlat_of_flat P m) fun j ↦ ?_)
  exact (Iff.of_eq (congrArg (fun t ↦ IsIso t) (mate_unit σ (P.X j)))).mpr inferInstance

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
