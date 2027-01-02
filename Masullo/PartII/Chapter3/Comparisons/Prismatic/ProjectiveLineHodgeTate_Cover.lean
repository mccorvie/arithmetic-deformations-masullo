module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Induced
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_MayerVietoris
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Site
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Comparison

/-!
# Two affine opens and their formal étale charts

Complete, Theorem II.3.8.3.1, pp. 209–210.

Let `X` be a scheme over `k` covered by two open subschemes `U₀` and `U₁` with intersection `V`.
The `p`-completions of their base changes to `C` cover the formal scheme of `X ⊗_k C` and meet in
the completion of `V ⊗_k C`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.Foundations.PrismaticSite.OpenDescent

universe u

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

variable {k : Type u} [CommRing k] [Algebra k (P.obj.carrier ⧸ P.obj.prism.ideal)]
  {U U₀ U₁ V X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- The map from an induced chart to the whole formal scheme. -/
@[expose] def inducedWhole (a : U ⟶ X) [Etale a] :
    inducedChart P f a ⟶ FormalEt.whole (completionOver P f) where
  left := completionHom P a rfl
  w := Category.comp_id _

/-- An affine étale chart induces an affine formal étale chart. -/
theorem inducedChart_mem_affineCharts (a : U ⟶ X) [Etale a] [IsAffine U] :
    inducedChart P f a ∈ affineCharts (completionOver P f) := by
  intro n
  have : IsAffineHom ((completionOver P (a ≫ f)).proj n) :=
    MorphismProperty.of_isPullback (completionProj_cartesian P (a ≫ f) n) inferInstance
  have : IsAffine (baseLevel P n) := inferInstanceAs (IsAffine (Spec _))
  have h : IsAffine ((completionOver P (a ≫ f)).level n) :=
    isAffine_of_isAffineHom ((completionOver P (a ≫ f)).proj n)
  exact h

private theorem completionHom_mono (a : U ⟶ X) [Etale a] [Mono a] (n : ℕ) :
    Mono ((completionHom P (g := f) a rfl).app n) :=
  (MorphismProperty.monomorphisms Scheme).of_isPullback
    (completionHom_cartesian P a rfl n).flip ‹Mono a›

theorem inducedWhole_mono (a : U ⟶ X) [Etale a] [Mono a] : Mono (inducedWhole P f a) := by
  refine ⟨fun g h w => FormalEt.Hom.ext (PadicFormalTarget.Hom.ext (funext fun n => ?_))⟩
  have := completionHom_mono P f a n
  exact (cancel_mono ((completionHom P (g := f) a rfl).app n)).mp
    (congrArg (fun q => q.left.app n) w)

/-- Two open subschemes covering `X` give a cover of the completion of `X ⊗_k C` by two formal
étale charts, whose fibre product is induced by the intersection. -/
theorem twoCharts_of_isPullback (a₀ : U₀ ⟶ X) (a₁ : U₁ ⟶ X) (c : V ⟶ X) [Etale a₀] [Etale a₁]
    [Etale c] [Mono a₀] [Mono a₁] (r₀ : V ⟶ U₀) (r₁ : V ⟶ U₁) (w₀ : r₀ ≫ a₀ = c)
    (w₁ : r₁ ≫ a₁ = c) (h : IsPullback r₀ r₁ a₀ a₁)
    (hc : ∀ x, (∃ y, a₀ y = x) ∨ ∃ y, a₁ y = x) :
    TwoCharts (JEt (completionOver P f)) (inducedWhole P f a₀) (inducedWhole P f a₁)
      (inducedChartMap P f a₀ c r₀ w₀) (inducedChartMap P f a₁ c r₁ w₁) where
  mono₀ := inducedWhole_mono P f a₀
  mono₁ := inducedWhole_mono P f a₁
  square := by
    refine isPullback_of_levels _ _ ?_ fun n => ?_
    · exact (FormalEt.wholeTerminal (completionOver P f)).hom_ext _ _
    · have e : (inducedChartMap P f a₀ c r₀ w₀).left.app n ≫
            (completionHom P (g := f) a₀ rfl).app n =
          (inducedChartMap P f a₁ c r₁ w₁).left.app n ≫ (completionHom P (g := f) a₁ rfl).app n :=
        congrArg (fun q => q.left.app n) ((FormalEt.wholeTerminal (completionOver P f)).hom_ext
          (inducedChartMap P f a₀ c r₀ w₀ ≫ inducedWhole P f a₀)
          (inducedChartMap P f a₁ c r₁ w₁ ≫ inducedWhole P f a₁))
      refine IsPullback.of_bot ?_ e (completionHom_cartesian P (g := f) a₁ rfl n)
      have e₀ := completionHom_proj P (g := f) a₀ rfl n
      have w₁' : r₁ ≫ a₁ ≫ f = c ≫ f := by rw [← Category.assoc, w₁]
      have w₀' : r₀ ≫ a₀ ≫ f = c ≫ f := by rw [← Category.assoc, w₀]
      have e₁ := completionHom_proj P (g := a₁ ≫ f) r₁ w₁' n
      have hs := (completionHom_cartesian P (g := a₀ ≫ f) r₀ w₀' n).paste_vert h
      rw [← e₀, ← e₁] at hs
      exact hs
  cover R h₀ h₁ := by
    intro x
    have key {U : Scheme.{u}} (a : U ⟶ X) [Etale a] (y : U)
        (hy : a y = completionProj P f 0 x) :
        ∃ z, (inducedWhole P f a).left.app 0 z = x := by
      have hp := completionHom_cartesian P (g := f) a rfl 0
      obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      refine ⟨hp.isoPullback.inv z, ?_⟩
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans
        ((congrArg (fun q => q z) hp.isoPullback_inv_fst).trans hz)
    rcases hc (completionProj P f 0 x) with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨_, _, h₀, key a₀ y hy⟩
    · exact ⟨_, _, h₁, key a₁ y hy⟩

end Masullo.ADIV.PrimeComparison.LineCohomology
