module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Filtration_Imports

/-!
# Annihilation on the total complex of a first-quadrant bicomplex

Paper: BMS §9. Use the filtration by the first degree, deleting the
initial column at each step. An action killing cohomology of each column
moves each total cohomology class at least one step along the filtration.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open StacksDraft.TotalComplexQuasiIso

variable {A : Type*} [Category* A] [Abelian A]

section

private theorem step {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    (f : S ⟶ S) (n : ℤ) (k : ℕ)
    (h₁ : (End.of (homologyMap f.τ₁ n) ^ k).asHom = 0)
    (h₃ : homologyMap f.τ₃ n = 0) :
    (End.of (homologyMap f.τ₂ n) ^ (k+1)).asHom = 0 := by
  rw [pow_succ, End.mul_asHom]
  refine (hS.homology_exact₂ n).comp_eq_zero (a := homologyMap f.τ₂ n)
    (b := (End.of (homologyMap f.τ₂ n) ^ k).asHom) ?_ ?_
  · change homologyMap f.τ₂ n ≫ homologyMap S.g n = 0
    rw [← homologyMap_comp, f.comm₂₃, homologyMap_comp, h₃, comp_zero]
  · have h : ∀ j : ℕ, homologyMap S.f n ≫ (End.of (homologyMap f.τ₂ n) ^ j).asHom =
        (End.of (homologyMap f.τ₁ n) ^ j).asHom ≫ homologyMap S.f n := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, ← Category.assoc,
          ← homologyMap_comp, ← f.comm₁₂, homologyMap_comp, Category.assoc, ih, Category.assoc]
    exact (h k).trans (by rw [h₁, zero_comp])

private theorem single_zero {W : CochainComplex A ℤ} (f : W ⟶ W) (a n : ℤ)
    [(singleColumn W a).HasTotal (ComplexShape.up ℤ)]
    (hf : ∀ i, homologyMap f i = 0) :
    homologyMap (HomologicalComplex₂.total.map
      ((single (CochainComplex A ℤ) (.up ℤ) a).map f) (.up ℤ)) n = 0 := by
  have hz : homologyMap (f⟦-a⟧') n = 0 := by
    let e := (homologyFunctor A (.up ℤ) 0).shiftIso (-a) n (-a+n) rfl
    rw [← cancel_mono (e.hom.app W), zero_comp]
    exact (e.hom.naturality f).trans (by
      change _ ≫ homologyMap f (-a+n) = _
      rw [hf, comp_zero])
  have := isIso_totalSingleColumnUnit W a
  rw [← cancel_epi (homologyMap (totalSingleColumnUnit W a) n), comp_zero,
    ← homologyMap_comp, ← totalSingleColumnUnit_naturality, homologyMap_comp, hz, zero_comp]

local notation "B" => HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)

private theorem trunc_zero {Z : B} (f : Z ⟶ Z) (a : ℤ) (hZ : IsZero (Z.X (a-1)))
    (hf : ∀ p q, homologyMap (f.f p) q = 0) (p q : ℤ) :
    homologyMap ((bottomTruncMap f a hZ hZ).f p) q = 0 := by
  by_cases h : p = a
  · subst p
    exact ((homologyFunctor A (.up ℤ) q).map_isZero
      (isZero_kernel_bottomProj_X_self Z a hZ)).eq_of_src _ _
  have := isIso_kernel_ι_bottomProj_f Z a hZ p h
  have e : (bottomTruncMap f a hZ hZ).f p ≫ (kernel.ι (bottomProj Z a hZ)).f p =
      (kernel.ι (bottomProj Z a hZ)).f p ≫ f.f p := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, bottomTruncMap_ι]
  rw [← cancel_mono (homologyMap ((kernel.ι (bottomProj Z a hZ)).f p) q), zero_comp,
    ← homologyMap_comp, e, homologyMap_comp, hf, comp_zero]

private theorem filtered_zero (k : ℕ) :
    ∀ {Z : B} (f : Z ⟶ Z) (a n : ℤ), (∀ p q, q < 0 → IsZero ((Z.X p).X q)) →
      (∀ p, p < a → IsZero (Z.X p)) → ∀ [Z.HasTotal (ComplexShape.up ℤ)],
      (∀ p q, homologyMap (f.f p) q = 0) → (n-a+1).toNat ≤ k →
        (End.of (homologyMap (HomologicalComplex₂.total.map f (.up ℤ)) n) ^ k).asHom = 0 := by
  induction k with
  | zero =>
    intro Z f a n hq hp _ _ hk
    exact (isZero_homology_of_isZero_X n (isZero_total_X Z a hq hp n (by omega))).eq_of_src _ _
  | succ k ih =>
    intro Z f a n hq hp _ hf hk
    have hZ : IsZero (Z.X (a-1)) := hp _ (by omega)
    have := hasTotal_kernel_bottomProj Z a hZ hq hp
    have := hasTotal_singleColumn (Z.X a) a
    exact step (totalBottomSES_shortExact Z a hZ) (totalBottomSESMap f a hZ hZ) n k
      (ih (bottomTruncMap f a hZ hZ) (a+1) n (isZero_bottomTrunc_X_X a hZ hq)
        (isZero_bottomTrunc_X a hZ hp) (trunc_zero f a hZ hf) (by omega))
      (single_zero (f.f a) a n (hf a))

/-- A scalar killing all column cohomology acts nilpotently on total
cohomology. The exponent in total degree n is at most n + 1. -/
theorem total_annihilation {Z : B} (f : Z ⟶ Z)
    (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < 0 → IsZero (Z.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] (hf : ∀ p q, homologyMap (f.f p) q = 0)
    (n : ℤ) (k : ℕ) (hk : n < k) :
    (End.of (homologyMap (HomologicalComplex₂.total.map f (.up ℤ)) n) ^ k).asHom = 0 :=
  filtered_zero k f 0 n hq hp hf (by omega)

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
