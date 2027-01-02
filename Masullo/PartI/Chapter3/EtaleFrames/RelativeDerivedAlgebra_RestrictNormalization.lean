module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_SpecialAlgebra

/-!
# Normalization after restricting a cosimplicial algebra

Paper: Complete I.3.5.5.1, p. 107. Restriction of scalars leaves all the joint kernels given
by the codegeneracy operators unchanged.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor


open CategoryTheory HomologicalComplex CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

variable {A R : Type} [CommRing A] [CommRing R] (f : A →+* R)

open Masullo.ADII.Scholze RelativeTotal
open scoped Simplicial
local notation "U" => ModuleCat.restrictScalars f
local notation "UN" => CategoryTheory.Functor.mapHomologicalComplex U (ComplexShape.up ℕ)
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras f)
local notation "N" T:max => RelativeAlgebra.cochains T
local notation "M" T:max => RelativeAlgebra.modules T

variable (X : SimplexCategory ⥤ CommAlgCat.{0} R)
local notation "X₀" => Functor.obj (M A) (X ⋙ restrictAlgebras f)
local notation "X₁" => Functor.obj (M R) X

private theorem restrict_mem (n : ℕ) (x : X.obj ⦋n⦌) :
    (show (X₀).obj ⦋n⦌ from x) ∈ term X₀ n ↔ (show (X₁).obj ⦋n⦌ from x) ∈ term X₁ n := by
  cases n with
  | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
  | succ n => rw [mem_term, mem_term]; rfl

private def restrictKernel (n : ℕ) :
    ((RelativeTotal.normalized X₀).X n) ≃ₗ[A]
      (U).obj ((RelativeTotal.normalized X₁).X n) where
  toFun x := ⟨x.val, (restrict_mem f X n _).mp x.property⟩
  invFun x := ⟨x.val, (restrict_mem f X n _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    apply Subtype.ext
    change r • (show (X ⋙ restrictAlgebras f).obj ⦋n⦌ from x.val) =
      f r • (show X.obj ⦋n⦌ from x.val)
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl

private def restrictNormalizationAt :
    RelativeTotal.normalized X₀ ≅ (UN).obj (RelativeTotal.normalized X₁) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (restrictKernel f X n).toModuleIso) (by
    intro n m hnm
    obtain rfl : n + 1 = m := hnm
    rw [Functor.mapHomologicalComplex_obj_d, RelativeTotal.normalized_d, RelativeTotal.normalized_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (RelativeTotal.step_val X₁ n (restrictKernel f X n x)).trans
      (RelativeTotal.step_val X₀ n x).symm)

/-- Restriction of a strict algebra commutes with normalization, term by term. -/
def restrictNormalization : W ⋙ N A ≅ N R ⋙ UN :=
  NatIso.ofComponents (restrictNormalizationAt f) (by
    intro X Y g
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (normalization_map_val ((M A).map ((W).map g)) n x).trans
      (normalization_map_val ((M R).map g) n (restrictKernel f X n x)).symm)

theorem restrictNormalization_val (n : ℕ) (x : term X₀ n) :
    (((restrictNormalization f).hom.app X).f n x).val = x.val := by rfl

end Masullo.Complete.EInfinity.RelativeTaylor
