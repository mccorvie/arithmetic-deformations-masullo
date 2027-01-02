module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLift_Factor

/-!
# Divided maps on nonnegative complexes

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. Extend by zero to integer degrees. The
regularity and division conditions can both be checked in the original modules.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}

variable {X K : CochainComplex (ModuleCat.{0} R) ℕ}
open HomologicalComplex
local notation "e" => ComplexShape.embeddingUpNat

theorem negative (Y : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℤ) (hi : i < 0) :
    Subsingleton ((Y.extend e).X i) :=
  ModuleCat.isZero_iff_subsingleton.mp (Y.isZero_extend_X e i
    (fun n => by simp only [ComplexShape.embeddingUpNat_f]; omega))

theorem extend_regular (h : ∀ i, IsSMulRegular (K.X i) c) (j : ℤ) :
    IsSMulRegular ((K.extend e).X j) c := by
  by_cases hj : j < 0
  · have := negative K j hj
    exact fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, (i : ℤ) = j := ⟨j.toNat,Int.toNat_of_nonneg (le_of_not_gt hj)⟩
  let u := K.extendXIso e (i := i) rfl
  intro x y he
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  apply h i
  change c • u.hom.hom x = c • u.hom.hom y
  rw [← map_smul, ← map_smul]
  exact congrArg u.hom.hom he

theorem extend_factors {f : X ⟶ K} (h : ∀ i, Factors (c^i) (f.f i)) (j : ℤ) :
    Factors (c ^ j.toNat) ((extendMap f e).f j) := by
  by_cases hj : j < 0
  · have := negative K j hj
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, (i : ℤ) = j := ⟨j.toNat,Int.toNat_of_nonneg (le_of_not_gt hj)⟩
  rw [extendMap_f f e (i := i) (i' := (i : ℤ)) rfl, Int.toNat_natCast]
  intro x
  obtain ⟨y,hy⟩ := h i ((X.extendXIso e (i := i) rfl).hom.hom x)
  refine ⟨(K.extendXIso e (i := i) rfl).inv.hom y, ?_⟩
  change (K.extendXIso e (i := i) rfl).inv.hom
    ((f.f i).hom ((X.extendXIso e (i := i) rfl).hom.hom x)) = _
  rw [hy, map_smul]

theorem of_nonnegative (f : X ⟶ K) (hr : ∀ i, IsSMulRegular (K.X i) c)
    (hd : ∀ i, Factors (c^i) (f.f i)) : Data c (extendMap f e) :=
  ⟨negative X, extend_regular hr, extend_factors hd⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
