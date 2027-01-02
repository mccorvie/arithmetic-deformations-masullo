module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Normalization
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Derived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Detecting the normalization choice on the constant integer algebra

Paper: Complete I.1.6.4.3, p. 46. The existing normalization contract
admits distinct point maps for one and the same cone of families. The
constant integer algebra detects this on its degree-zero summand.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory AlgebraicTopology HomologicalComplex SSet TauCeti
open Masullo.ADIV.SmallModel Masullo.Complete.EInfinity
open CAlgEndpoint AlgebraScalar AlgebraTotalization
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

private theorem signs_of_retract {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (i : X ⟶ Y) (p : Y ⟶ X) (e : i ≫ p = 𝟙 _) (h : -𝟙 X ≠ 𝟙 _) :
    -𝟙 Y ≠ 𝟙 _ := by
  intro hy
  have a := congrArg (fun f => i ≫ f ≫ p) hy
  rw [Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, e] at a
  exact h a

local notation "M" => (ModuleCat ℤ : Type 1)
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "C" => CategoryTheory.Functor.obj (CategoryTheory.Functor.const SimplexCategory) (CommAlgCat.of ℤ ℤ)

private theorem single_sign :
    -𝟙 ((DerivedCategory.singleFunctor (M) 0).obj (Z)) ≠ 𝟙 _ := by
  let F := DerivedCategory.singleFunctor (M) 0
  intro h
  have e : -𝟙 (Z) = 𝟙 _ := F.map_injective (by rw [F.map_neg, F.map_id]; exact h)
  have v : (-1 : ℤ) = 1 := ConcreteCategory.congr_hom e (1 : ℤ)
  exact (by decide : (-1 : ℤ) ≠ 1) v

private theorem sign_complex (K : CochainComplex (M) ℕ) (h : K.d 0 1 = 0)
    (a : (Z) ≅ K.X 0) :
    -𝟙 (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) ≠ 𝟙 _ := by
  let i := (CochainComplex.fromSingle₀Equiv K (Z)).symm ⟨a.hom, by rw [h, Limits.comp_zero]⟩
  let p := (CochainComplex.toSingle₀Equiv K (Z)).symm a.inv
  have e : i ≫ p = 𝟙 _ := by
    apply from_single_hom_ext
    rw [comp_f, id_f]
    exact a.hom_inv_id
  let F := ComplexShape.embeddingUpNat.extendFunctor (M) ⋙ DerivedCategory.Q
  refine signs_of_retract (F.map i) (F.map p) (by rw [← F.map_comp, e, F.map_id]) ?_
  let j := DerivedCategory.Q.mapIso (extendSingleIso ComplexShape.embeddingUpNat (Z) 0 0 rfl)
  exact signs_of_retract j.inv j.hom j.inv_hom_id single_sign

private theorem signs_constant :
    -𝟙 ((totalization ℤ ⋙ DerivedCategory.Q).obj (C)) ≠ 𝟙 _ := by
  let j := (normalizedIso ℤ).app (C)
  refine signs_of_retract j.inv j.hom j.inv_hom_id ?_
  let X : CosimplicialObject (M) := (C) ⋙ forget₂ (CommAlgCat ℤ) (AlgCat ℤ) ⋙
    forget₂ _ (ModuleCat ℤ)
  refine sign_complex ((alternatingCofaceMapComplex _).obj X) ?_ (Iso.refl _)
  refine (CochainComplex.of_d (fun n => X.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD X) 0).trans ?_
  rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg]
  exact sub_eq_zero.mpr rfl

/-- For the project's normalization over all cosimplicial integer algebras,
another coherent point equivalence for its very same cone is distinguished
by the constant algebra. This does not specify the sign of the chosen point. -/
theorem integer_points :
    let N := totalNormalization ℤ
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm (apexFunctor N.cone))
        ((ihomObj₀Equiv _ _).symm (nerveMap (𝟭 _ ⋙ totalization ℤ) ≫ toSingleton ℤ)),
      e.IsEquivalence ∧ readPointMap N e = -readPointMap N N.point ∧
        (readPointMap N e).app (C) ≠ (readPointMap N N.point).app (C) :=
  distinct_normalizations (totalNormalization ℤ) (C) signs_constant

end Masullo.ADIV.PrimeComparison.CrystallineExtended
