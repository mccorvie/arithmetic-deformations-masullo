module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientForms_Maps
public import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The action of the test ring on relative forms in a fixed degree

Fix the base ring D and let B be the coordinate ring of the test. Only
the terms of the de Rham complex need to be B-linear. The map in one term
is characterized on products of a function with a wedge of differentials.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory KaehlerDifferential

universe u

variable (D B : Type u) [CommRing D] [CommRing B]
  {A C T : Type u} [CommRing A] [CommRing C] [CommRing T]
  [Algebra D A] [Algebra D C] [Algebra D T] [Algebra B A] [Algebra B C] [Algebra B T]

variable (A) in
/-- Relative forms regarded as a module over the coordinate ring of the test. -/
@[expose] def term (k : ℕ) : ModuleCat.{u} B :=
  ModuleCat.of B (⋀[A]^k (KaehlerDifferential D A))

/-- A word in functions and differentials with the indicated coefficient action. -/
@[expose] def word {k : ℕ} (m : A) (w : Fin k → A) : term D B A k :=
  m • exteriorPower.ιMulti A k (fun i ↦ KaehlerDifferential.D D A (w i))

/-- Test linear maps on words. -/
theorem term_ext {k : ℕ} {N : ModuleCat.{u} B} {f g : term D B A k ⟶ N}
    (h : ∀ m : A, ∀ w : Fin k → A, f (word D B m w) = g (word D B m w)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext_on
    (Crystalline.span_range_smul_ιMulti_eq_top (R := B) (KaehlerDifferential.D D A)
      (span_range_derivation D A) k)
    (by rintro _ ⟨b, rfl⟩; exact h (b 0) (fun i ↦ b i.succ)))

/-- Restriction along an algebra map over both the base and the test. -/
@[expose] def termMap (f : A →+* C) (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C) (k : ℕ) :
    term D B A k ⟶ term D B C k :=
  letI := f.toAlgebra
  letI : IsScalarTower D A C := IsScalarTower.of_algebraMap_eq' h.symm
  letI : IsScalarTower B A C := IsScalarTower.of_algebraMap_eq' e.symm
  ModuleCat.ofHom ((IsLocalization.exteriorPowerMap C
    (KaehlerDifferential.map D D A C) k).restrictScalars B)

/-- The map is simultaneous substitution in every slot. -/
theorem termMap_word (f : A →+* C) (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C) {k : ℕ} (m : A) (w : Fin k → A) :
    termMap D B f h e k (word D B m w) = word D B (f m) (fun i ↦ f (w i)) := by
  let := f.toAlgebra
  have : IsScalarTower D A C := IsScalarTower.of_algebraMap_eq' h.symm
  have : IsScalarTower B A C := IsScalarTower.of_algebraMap_eq' e.symm
  change IsLocalization.exteriorPowerMap C (KaehlerDifferential.map D D A C) k
    (m • exteriorPower.ιMulti A k (fun i ↦ KaehlerDifferential.D D A (w i))) = _
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti, ← IsScalarTower.algebraMap_smul C]
  simp only [KaehlerDifferential.map_D]
  rfl

/-- Identity restriction in a fixed form degree. -/
theorem termMap_id (f : A →+* A) (h : f.comp (algebraMap D A) = algebraMap D A)
    (e : f.comp (algebraMap B A) = algebraMap B A) (hf : f = RingHom.id A) (k : ℕ) :
    termMap D B f h e k = 𝟙 _ := by
  apply term_ext
  intro m w
  rw [termMap_word, hf]
  rfl

/-- Composition holds for the indicated maps of rings. -/
theorem termMap_comp (f : A →+* C) (g : C →+* T) (l : A →+* T)
    (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C)
    (h₁ : g.comp (algebraMap D C) = algebraMap D T)
    (e₁ : g.comp (algebraMap B C) = algebraMap B T)
    (h₂ : l.comp (algebraMap D A) = algebraMap D T)
    (e₂ : l.comp (algebraMap B A) = algebraMap B T) (hl : l = g.comp f) (k : ℕ) :
    termMap D B l h₂ e₂ k = termMap D B f h e k ≫ termMap D B g h₁ e₁ k := by
  apply term_ext
  intro m w
  rw [ModuleCat.comp_apply, termMap_word, termMap_word, termMap_word, hl]
  rfl

section

variable [Algebra A C] [IsScalarTower D A C] [IsScalarTower B A C]

private theorem termMap_eq (k : ℕ) :
    termMap D B (algebraMap A C) (IsScalarTower.algebraMap_eq D A C).symm
      (IsScalarTower.algebraMap_eq B A C).symm k =
      ModuleCat.ofHom ((IsLocalization.exteriorPowerMap C
        (KaehlerDifferential.map D D A C) k).restrictScalars B) := by
  apply term_ext
  intro m w
  rw [termMap_word]
  symm
  change IsLocalization.exteriorPowerMap C (KaehlerDifferential.map D D A C) k
    (m • exteriorPower.ιMulti A k (fun i ↦ KaehlerDifferential.D D A (w i))) = _
  rw [map_smul, IsLocalization.exteriorPowerMap_ιMulti, ← IsScalarTower.algebraMap_smul C]
  simp only [KaehlerDifferential.map_D]
  rfl

/-- Localization in the test ring localizes the module of relative forms. -/
theorem termMap_localization (A C : Type u) [CommRing A] [CommRing C]
    [Algebra D A] [Algebra D C] [Algebra B A] [Algebra B C]
    [Algebra A C] [IsScalarTower D A C] [IsScalarTower B A C]
    (S : Submonoid B) [IsLocalization (Algebra.algebraMapSubmonoid A S) C] (k : ℕ) :
    IsLocalizedModule S (termMap D B (algebraMap A C) (IsScalarTower.algebraMap_eq D A C).symm
      (IsScalarTower.algebraMap_eq B A C).symm k).hom := by
  rw [termMap_eq]
  exact IsLocalizedModule.restrictScalars S
    (IsLocalization.exteriorPowerMap C (KaehlerDifferential.map D D A C) k)

end

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
