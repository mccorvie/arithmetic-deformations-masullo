module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
import Masullo.Foundations.PrismaticSite.SchemeTargets
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Smoothness of the base change of a completed smooth scheme

Complete, Theorem II.3.8.2.1, p. 208; BS §1.2, p. 11 and §4, p. 36.

The base change to a crystalline prism of the completion of an arbitrary smooth scheme is a smooth
formal target. Around each point we use the base change of an affine open subset, where
`crystallineAffine` applies.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.OpenDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.ADIV.PrimeComparison.Prismatic (level_square sameFibre)

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p}

/-- Smoothness of a formal target may be tested on open formal subschemes. -/
theorem smoothPadic_of_local (X : PadicFormalTarget Q) (hX : ∀ n, Smooth (X.proj n))
    (h : ∀ x : X.level 0, ∃ (Y : PadicFormalTarget Q) (i : Y ⟶ X), SmoothPadic Q Y ∧
      (∀ n, IsOpenImmersion (i.app n)) ∧ x ∈ Set.range (i.app 0)) : SmoothPadic Q X := by
  refine ⟨hX, fun x => ?_⟩
  obtain ⟨Y, i, hY, hi, y, rfl⟩ := h x
  obtain ⟨T, hT, j, h1, h2, h3, w, hw⟩ := hY.2 y
  refine ⟨T, hT, j ≫ i, h1, h2, fun n => ?_, w, ?_⟩
  · have := hi n
    have := h3 n
    exact inferInstanceAs (IsOpenImmersion (j.app n ≫ i.app n))
  · exact (Scheme.Hom.comp_apply (j.app 0) (i.app 0) w).trans (congrArg (i.app 0) hw)

/-- The base change of a completion is the completion of the base change over the residue rings. -/
private theorem exists_model (a : P ⟶ Q)
    (A : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))) :
    ∃ i : PadicFormalTarget.ofScheme Q
        (pullback.snd A.hom (Spec.map (CommRingCat.ofHom (residueMap a)))) ⟶
          (targetFunctor a).obj A, ∀ n, IsIso (i.app n) := by
  let τ := Spec.map (CommRingCat.ofHom (residueMap a))
  let T := PadicFormalTarget.ofScheme Q (pullback.snd A.hom τ)
  let x (n : ℕ) : T.level n ⟶ A.left :=
    pullback.fst (pullback.snd A.hom τ) (baseMap Q n) ≫ pullback.fst A.hom τ
  have hx (n : ℕ) : IsPullback (x n) (T.proj n) A.hom (baseMap Q n ≫ τ) :=
    (IsPullback.of_hasPullback (pullback.snd A.hom τ) (baseMap Q n)).paste_horiz
      (IsPullback.of_hasPullback A.hom τ)
  have hy (n : ℕ) : IsPullback (toOriginal a A n) (((targetFunctor a).obj A).proj n) A.hom
      (baseMap Q n ≫ τ) := by
    rw [← level_square a n]
    exact toOriginal_cartesian a A n
  have sx (n : ℕ) : T.step n ≫ x (n + 1) = x n := pullback.lift_fst_assoc _ _ _ _
  refine ⟨sameFibre A.hom x (toOriginal a A) hx hy sx (toOriginal_step a A), fun n => ?_⟩
  exact inferInstanceAs (IsIso (IsPullback.isoIsPullback _ _ (hx n) (hy n)).hom)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The base change to a crystalline prism of the
completion of an arbitrary smooth scheme over the residue base is a smooth formal target. No
separation or finiteness hypothesis is made on the scheme. -/
theorem targetFunctor_smooth (a : P ⟶ Q) (hQ : Q.obj.prism.IsCrystalline) {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) [Smooth g] :
    SmoothPadic Q ((targetFunctor a).obj (Over.mk g)) := by
  apply smoothPadic_of_local
  · intro n
    have : Smooth (Over.mk g).hom := inferInstanceAs (Smooth g)
    exact MorphismProperty.of_isPullback (toOriginal_cartesian a (Over.mk g) n) this
  · intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hz, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (toOriginal a (Over.mk g) 0 x)) isOpen_univ
    have : IsAffine (U : Scheme) := hU
    obtain ⟨i, hi⟩ := exists_model a ((openOver g).obj U)
    have : IsOpenImmersion (openInclusion g U).left :=
      inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U))
    have hs : Smooth ((openOver g).obj U).hom := inferInstanceAs (Smooth (Scheme.Opens.ι U ≫ g))
    have ha : IsAffine ((openOver g).obj U).left := hU
    refine ⟨_, i ≫ (targetFunctor a).map (openInclusion g U),
      (crystallineAffine Q hQ _).2, fun n => ?_, ?_⟩
    · have := map_openImmersion a (openInclusion g U) n
      exact inferInstanceAs (IsOpenImmersion (i.app n ≫
        ((targetFunctor a).map (openInclusion g U)).app n))
    · obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback
        (map_cartesian a (openInclusion g U) 0) x (⟨_, hz⟩ : U) rfl
      obtain ⟨w, hw⟩ := (i.app 0).surjective y
      exact ⟨w, (Scheme.Hom.comp_apply (i.app 0) _ w).trans ((congrArg _ hw).trans hy)⟩

end Masullo.Foundations.PrismaticSite.OpenDescent

end
end
