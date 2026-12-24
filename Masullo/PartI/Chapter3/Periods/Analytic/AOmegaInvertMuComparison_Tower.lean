module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Eta
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Sites.Sheaf
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Tower_Imports

/-!
# The sequential colimit computing localization

The index category is lifted to the coefficient universe so the colimit
can be used directly with the filtered-colimit comparison for cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

section

variable {R : Type 1} [CommRing R] (c : R)
  (S : Type 1) [CommRing S] [Algebra R S] [IsLocalization.Away c S]

private lemma fractions (M : ModuleCat.{1} R) (z : S ⊗[R] M) :
    ∃ (n : ℕ) (x : M), z = (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R] x := by
  obtain ⟨n, x, h⟩ := IsLocalizedModule.Away.surj (TensorProduct.mk R S M 1) c z
  refine ⟨n, x, ?_⟩
  rw [← algebraMap_smul S, map_pow] at h
  have hv : algebraMap R S c = ↑(parameter c S) := rfl
  rw [hv, ← Units.val_pow_eq_pow_val] at h
  apply (Units.isUnit (parameter c S ^ n)).smul_left_cancel.mp
  rw [h, TensorProduct.smul_tmul', smul_eq_mul, inv_pow, Units.mul_inv]
  rfl

private lemma cancel (M : ModuleCat.{1} R) (n : ℕ) (x y : M)
    (h : (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R] x =
      (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R] y) :
    ∃ k : ℕ, c ^ k • x = c ^ k • y := by
  apply IsLocalizedModule.Away.exists_of_eq c (f := TensorProduct.mk R S M 1)
  have e := congrArg ((↑(parameter c S ^ n) : S) • ·) h
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, inv_pow, Units.mul_inv] at e
  exact e

local notation "E" => ModuleCat.extendScalars (algebraMap R S)

private lemma surjExtension (M : ModuleCat.{1} R) (z : (E).obj M) :
    ∃ (n : ℕ) (x : M), z = (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R,algebraMap R S] x := by
  let f := algebraMap R S
  have h : @IsLocalization.Away R _ c S _ f.toAlgebra := by
    unfold f
    rw [toAlgebra_algebraMap]
    infer_instance
  let := f.toAlgebra
  exact fractions c S M z

private lemma cancelExtension (M : ModuleCat.{1} R) (n : ℕ) (x y : M)
    (h : (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R,algebraMap R S] x =
      (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R,algebraMap R S] y) :
    ∃ k : ℕ, c ^ k • x = c ^ k • y := by
  let f := algebraMap R S
  have h' : @IsLocalization.Away R _ c S _ f.toAlgebra := by
    unfold f
    rw [toAlgebra_algebraMap]
    infer_instance
  let := f.toAlgebra
  exact cancel c S M n x y h

private lemma compat (M : ModuleCat.{1} R) (n m : ℕ) (h : n ≤ m) (x : M) :
    (↑((parameter c S)⁻¹ ^ m) : S) ⊗ₜ[R,algebraMap R S] (c ^ (m - n) • x) =
      (↑((parameter c S)⁻¹ ^ n) : S) ⊗ₜ[R,algebraMap R S] x := by
  let := Module.compHom S (algebraMap R S)
  rw [← TensorProduct.smul_tmul]
  change (algebraMap R S (c ^ (m - n)) * ↑((parameter c S)⁻¹ ^ m)) ⊗ₜ[R,algebraMap R S] x = _
  rw [map_pow, show algebraMap R S c = ↑(parameter c S) from rfl,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 2
  conv_lhs => rhs; arg 2; rw [← Nat.sub_add_cancel h]
  rw [pow_add, inv_pow, ← mul_assoc, mul_inv_cancel, one_mul]

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (F : Sheaf J (ModuleCat.{1} R))

/-- The diagram with transition maps given by powers of c. -/
@[expose] def powers : ULift.{1} ℕ ⥤ Sheaf J AddCommGrpCat.{1} where
  obj _ := (sheafCompose J (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})).obj F
  map {i j} _ :=
    ⟨{ app := fun U => AddCommGrpCat.ofHom
         ((c ^ (j.down - i.down) • LinearMap.id : F.obj.obj U →ₗ[R] F.obj.obj U).toAddMonoidHom)
       naturality := by
         intro U V g
         refine AddCommGrpCat.ext fun (x : F.obj.obj U) => ?_
         exact (map_smul (F.obj.map g).hom _ x).symm }⟩
  map_id i := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    refine AddCommGrpCat.ext fun (x : F.obj.obj U) => ?_
    exact congrArg (· • (x : F.obj.obj U)) (by rw [Nat.sub_self, pow_zero] :
      c ^ (i.down - i.down) = (1 : R)) |>.trans (one_smul R _)
  map_comp {i j k} f g := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    refine AddCommGrpCat.ext fun (x : F.obj.obj U) => ?_
    have hij : i.down ≤ j.down := (show i ≤ j from leOfHom f)
    have hjk : j.down ≤ k.down := (show j ≤ k from leOfHom g)
    change c ^ (k.down - i.down) • (x : F.obj.obj U) =
      c ^ (k.down - j.down) • c ^ (j.down - i.down) • (x : F.obj.obj U)
    rw [← mul_smul, ← pow_add, show k.down - j.down + (j.down - i.down) = k.down - i.down by omega]

local notation "Uab" => forget₂ (ModuleCat S) AddCommGrpCat

/-- Fractions with denominator c to the n-th power, compatible with restrictions. -/
@[expose] def fractionCocone :
    Cocone (powers c F ⋙ sheafToPresheaf J AddCommGrpCat.{1}) where
  pt := F.obj ⋙ E ⋙ Uab
  ι :=
    { app := fun i =>
        { app := fun U => AddCommGrpCat.ofHom
            (letI := Module.compHom S (algebraMap R S)
             (TensorProduct.mk R S (F.obj.obj U) (↑((parameter c S)⁻¹ ^ i.down) : S)).toAddMonoidHom)
          naturality := by intros; ext; rfl }
      naturality := by
        intro i j f
        apply NatTrans.ext
        funext U
        refine AddCommGrpCat.ext fun (x : F.obj.obj U) => ?_
        exact compat c S (F.obj.obj U) i.down j.down ((show i ≤ j from leOfHom f)) x }

/-- Localizing a presheaf sectionwise computes the filtered colimit of the
underlying diagram of abelian presheaves. -/
def fractionColimit : IsColimit (fractionCocone c S F) := by
  apply evaluationJointlyReflectsColimits
  intro U
  let D := (powers c F ⋙ sheafToPresheaf J AddCommGrpCat.{1}) ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{1}).obj U
  let : ReflectsColimit D (forget AddCommGrpCat.{1}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget AddCommGrpCat.{1})
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    obtain ⟨n, x, h⟩ := surjExtension c S (F.obj.obj U) z
    exact ⟨⟨n⟩, x, h⟩
  · intro i (x : F.obj.obj U) (y : F.obj.obj U) h
    obtain ⟨k, hk⟩ := cancelExtension c S (F.obj.obj U) i.down x y h
    refine ⟨⟨i.down + k⟩,
      homOfLE (show i ≤ (⟨i.down + k⟩ : ULift.{1} ℕ) from Nat.le_add_right _ _), ?_⟩
    change c ^ (i.down + k - i.down) • (x : F.obj.obj U) =
      c ^ (i.down + k - i.down) • (y : F.obj.obj U)
    rw [Nat.add_sub_cancel_left, hk]

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
