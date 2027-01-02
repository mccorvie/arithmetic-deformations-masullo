module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Lift
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Lifting

/-!
# Uniformly bounded projective lifts of the reduced cohomology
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

open FiniteRoof (mate unit_mate)
variable (I : Ideal R)
local notation "q" => Ideal.Quotient.mk I

open StacksDraft.Perfect (IsPerfect)

variable [IsAdicComplete I R]

private theorem lift_or_zero (N : ModuleCat.{u} (R ⧸ I))
    (h : Module.Finite (R ⧸ I) N ∧ Module.Projective (R ⧸ I) N) :
    ∃ M : ModuleCat.{u} R, Module.Finite R M ∧ Projective M ∧ Nonempty (E(q).obj M ≅ N) ∧
      (IsZero N → IsZero M) := by
  by_cases e : IsZero N
  · let M := ModuleCat.of R (Fin 0 → R)
    have hm : IsZero M := ModuleCat.isZero_iff_subsingleton.mpr (by
      exact inferInstanceAs (Subsingleton (Fin 0 → R)))
    have hE := FiniteRoof.extend_additive q
    exact ⟨M, inferInstanceAs (Module.Finite R (Fin 0 → R)),
      ModuleCat.projective_of_categoryTheory_projective M,
      ⟨((E(q)).map_isZero hm).iso e⟩, fun _ ↦ hm⟩
  obtain ⟨hf, hp⟩ := h
  obtain ⟨M, hM, hpM, he⟩ := lift_projective I N
  exact ⟨M, hM, hpM, he, fun he ↦ (e he).elim⟩

/-- Lift the individual cohomology modules and retain both bounds of a
perfect representative of the special fibre. -/
theorem summands (V : DerivedCategory (ModuleCat.{u} (R ⧸ I))) (hV : IsPerfect V)
    (h : ∀ i, Module.Finite (R ⧸ I) (H(R ⧸ I,i).obj V) ∧
      Module.Projective (R ⧸ I) (H(R ⧸ I,i).obj V)) :
    ∃ (Z : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
      Z.IsStrictlyGE a ∧ Z.IsStrictlyLE b ∧ (∀ i, Module.Finite R (Z.X i)) ∧
      (∀ i, Projective (Z.X i)) ∧ (∀ i j, Z.d i j = 0) ∧
      ∀ i, Nonempty (E(q).obj (Z.X i) ≅ H(R ⧸ I,i).obj V) := by
  obtain ⟨P, a, b, ha, hb, _, _, ⟨e⟩⟩ := hV
  choose M hf hp he hz using fun i ↦ lift_or_zero I (H(R ⧸ I,i).obj V) (h i)
  let Z : CochainComplex (ModuleCat.{u} R) ℤ := { X := M, d := fun _ _ ↦ 0 }
  have z (i : ℤ) (hi : IsZero (P.X i)) : IsZero (Z.X i) :=
    hz i ((ShortComplex.isZero_homology_of_isZero_X₂ (P.sc i) hi).of_iso
      ((H(R ⧸ I,i)).mapIso e ≪≫ (homologyFunctorFactors _ i).app P))
  exact ⟨Z, a, b, (Z.isStrictlyGE_iff a).mpr fun i hi ↦ z i (P.isZero_of_isStrictlyGE a i hi),
    (Z.isStrictlyLE_iff b).mpr fun i hi ↦ z i (P.isZero_of_isStrictlyLE b i hi),
    hf, hp, fun _ _ ↦ rfl, he⟩

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
