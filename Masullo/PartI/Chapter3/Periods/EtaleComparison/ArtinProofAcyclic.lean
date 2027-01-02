module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofExt
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Testing acyclicity by an exact restriction

Evaluation on the restricted object agrees with evaluation on the
original chart. Naturality is needed only for sections, since higher
degrees reduce to degree one.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{2} C] [HasExt.{2} D] [EnoughInjectives C]
  (R : C ⥤ D) [R.PreservesZeroMorphisms] [PreservesFiniteLimits R]
  [R.PreservesInjectiveObjects] [R.PreservesEpimorphisms] (X : C) (Y : D)

/-- Test vanishing after restriction, given an identification of
sections commuting with morphisms of the coefficients. -/
theorem vanishing_by_restriction
    (e : ∀ A, Ext.{2} X A 0 ≃ Ext.{2} Y (R.obj A) 0)
    (h : ∀ {A B} (f : A ⟶ B) (a : Ext.{2} X A 0),
      e B (a.comp (Ext.mk₀ f) (add_zero 0)) = (e A a).comp (Ext.mk₀ (R.map f)) (add_zero 0))
    (A : C) (n : ℕ) (v : Subsingleton (Ext.{2} Y (R.obj A) (n+1))) :
    Subsingleton (Ext.{2} X A (n+1)) := by
  induction n generalizing A
  all_goals
    let I : InjectivePresentation A := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have ht : (S.map R).ShortExact := {
      exact := hs.exact.map_of_mono_of_preservesKernel R hs.mono_f inferInstance
      mono_f := R.map_mono S.f
      epi_g := R.map_epi S.g }
    have hI : Injective S.X₂ := I.injective
    have hJ : Injective (S.map R).X₂ := R.injective_obj S.X₂
    apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ hs a (Ext.eq_zero_of_injective _) rfl
  case zero =>
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ ht (e S.X₃ x) rfl (v.elim _ _)
    obtain ⟨z, rfl⟩ := (e S.X₂).surjective y
    have hz := (e S.X₃).injective ((h S.g z).trans hy)
    rw [← hx, ← hz, Ext.comp_assoc_of_second_deg_zero, hs.comp_extClass, Ext.comp_zero]
  case succ n ih =>
    have hv : Subsingleton (Ext.{2} Y (R.obj S.X₃) (n+1)) := by
      apply subsingleton_of_forall_eq 0
      intro z
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ ht z rfl (v.elim _ _)
      rw [Ext.eq_zero_of_injective y, Ext.zero_comp] at hy
      exact hy.symm
    rw [← hx, (ih S.X₃ hv).elim x 0, Ext.zero_comp]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
