module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Joint
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import StacksFrontier.RingTheory.Flat.Prod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.Pair

/-!
# Regularity before and after period completion

For a flat module, reduce both regularity tests to a flat algebra by using
its square-zero extension. Completion preserves the splitting onto the
module, so regularity follows by retraction even for a non-noetherian base.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource

open CategoryTheory RingTheory.Sequence
open Masullo.ADII.Scholze Masullo.ADII.Scholze.PrimeAction
open Masullo.ADII.Scholze.ToricNerve
open scoped Pointwise

variable {A : Type} [CommRing A] (t a : A)

private theorem retract_pair {M N : ModuleCat.{0} A} (i : M ⟶ N) (r : N ⟶ M)
    (w : i ≫ r = 𝟙 M) (h : PairRegular t a N) : PairRegular t a M := by
  have e (m : M) : r.hom (i.hom m) = m := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom w) m
  constructor
  · intro x y he
    change t • x = t • y at he
    have d : t • i.hom x = t • i.hom y := by rw [← map_smul, ← map_smul, he]
    exact Function.LeftInverse.injective e (h.regular d)
  · intro x y he
    obtain ⟨z, hz⟩ := h.cancel (i.hom x) (i.hom y) (by rw [← map_smul, ← map_smul, he])
    exact ⟨r.hom z, (e x).symm.trans ((congrArg r.hom hz).trans (map_smul r.hom t z))⟩

private theorem from_algebra (B : Type) [CommRing B] [Algebra A B]
    (ht : Function.Injective (algebraMap A B t * ·))
    (hc : ∀ x y : B, algebraMap A B a * x = algebraMap A B t * y → algebraMap A B t ∣ x) :
    PairRegular t a (ModuleCat.of A B) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    exact ht (by simpa only [Algebra.smul_def] using! (show t • (x : B) = t • (y : B) from h))
  · intro x y h
    obtain ⟨z,hz⟩ := hc x y (by
      simpa only [Algebra.smul_def] using! (show a • (x : B) = t • (y : B) from h))
    exact ⟨z, hz.trans (Algebra.smul_def _ _).symm⟩

private theorem algebra_pair (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B]
    (reg : IsWeaklyRegular A [t,a]) :
    PairRegular t a (ModuleCat.of A B) ∧
    PairRegular t a ((complete (Ideal.span {t,a})).obj (ModuleCat.of A B)) := by
  let i := algebraMap A B
  have hb : IsWeaklyRegular B [i t, i a] := reg.of_flat («S» := B)
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff] at hb
  have hc (x y : B) (h : i a * x = i t * y) : i t ∣ x := by
    obtain ⟨z,_,hz⟩ := hb.2 x y h.symm
    exact ⟨z, hz.symm⟩
  let J := Ideal.span {i a, i t}
  have he : (Ideal.span {t,a}).map i = J := by rw [Ideal.map_span, Set.image_pair, Ideal.span_pair_comm]
  refine ⟨from_algebra t a B hb.1 hc,
    regular_iso t a (extended _ B J he).toModuleIso ?_⟩
  have h := completed_regular (i a) (i t) hb.1 hc J rfl
  apply from_algebra
  · rw [IsScalarTower.algebraMap_apply A B (AdicCompletion J B)]
    exact h.1
  · rw [IsScalarTower.algebraMap_apply A B (AdicCompletion J B),
      IsScalarTower.algebraMap_apply A B (AdicCompletion J B) t]
    exact h.2

/-- Regular pairs on a flat coefficient module survive termwise completion. -/
theorem complete_flat_pair (M : ModuleCat.{0} A) [Module.Flat A M]
    (reg : IsWeaklyRegular A [t,a]) :
    PairRegular t a M ∧ PairRegular t a ((complete (Ideal.span {t,a})).obj M) := by
  let : Module Aᵐᵒᵖ M := Module.compHom M ((RingHom.id A).fromOpposite mul_comm)
  let : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  let B := TrivSqZeroExt A M
  have : Module.Flat A B := Module.Flat.prod (T := A) (X := A) (Y := M)
  let i : M ⟶ ModuleCat.of A B := ModuleCat.ofHom (TrivSqZeroExt.inrHom A M)
  let r : ModuleCat.of A B ⟶ M := ModuleCat.ofHom (TrivSqZeroExt.sndHom A M)
  have e : i ≫ r = 𝟙 M := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  obtain ⟨h,k⟩ := algebra_pair t a B reg
  let F := complete (Ideal.span {t,a})
  exact ⟨retract_pair t a i r e h, retract_pair t a (F.map i) (F.map r)
    (by rw [← F.map_comp, e, F.map_id]) k⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource
