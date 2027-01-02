module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluingFeasibility_Mayer
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge

/-!
# The analytic comparison from two charts and their overlap

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. For a scheme over `ℂ_p` covered by two
open subsets, the algebraic–analytic comparison on the site of `algToAnEtale` follows from
the comparisons over the two subsets and over their intersection.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open ProperBeta IntegralEtale Stacks.EtaleCohomology
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Opens
variable {X : Scheme.{0}}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An open subset as an object of the small étale
site. -/
@[expose] public def chart (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion of one open subset in another, on
the étale site. -/
@[expose] public def chartMap {U V : X.Opens} (h : U ≤ V) : chart U ⟶ chart V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h) trivial

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inclusion of an open subset, on the étale
site. -/
@[expose] public def chartTop (U : X.Opens) : chart U ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk U.ι (Category.comp_id _) trivial

private theorem hom_ext {T : X.Etale} {U : X.Opens} (f g : T ⟶ chart U) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono U.ι).mp
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

private instance chartMapMono {U V : X.Opens} (h : U ≤ V) : Mono (chartMap h) :=
  ⟨fun _ _ _ ↦ hom_ext _ _⟩
private instance chartTopMono (U : X.Opens) : Mono (chartTop U) := ⟨fun _ _ _ ↦ hom_ext _ _⟩

private theorem square (U V : X.Opens) : IsPullback (chartMap (inf_le_left : U ⊓ V ≤ U))
    (chartMap (inf_le_right : U ⊓ V ≤ V)) (chartTop U) (chartTop V) := by
  have top {T : X.Etale} (f g : T ⟶ Scheme.Etale.mk (𝟙 X)) : f = g := by
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id _).symm.trans ((MorphismProperty.Over.w f).trans
      ((MorphismProperty.Over.w g).symm.trans (Category.comp_id _)))
  have ex (s : PullbackCone (chartTop U) (chartTop V)) : Nonempty (s.pt ⟶ chart (U ⊓ V)) := by
    have hf : s.fst.left ≫ U.ι = s.pt.hom := MorphismProperty.Over.w s.fst
    have hg : s.snd.left ≫ V.ι = s.pt.hom := MorphismProperty.Over.w s.snd
    let l := (isPullback_opens_inf U V).lift s.fst.left s.snd.left (hf.trans hg.symm)
    have hl : l ≫ X.homOfLE inf_le_left = s.fst.left := (isPullback_opens_inf U V).lift_fst _ _ _
    refine ⟨MorphismProperty.Over.homMk l ?_ trivial⟩
    change l ≫ (U ⊓ V).ι = _
    rw [← X.homOfLE_ι (inf_le_left : U ⊓ V ≤ U), reassoc_of% hl]
    exact hf
  exact ⟨⟨top _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (ex s).some) (fun _ ↦ hom_ext _ _)
    (fun _ ↦ hom_ext _ _) fun _ _ _ _ ↦ hom_ext _ _⟩⟩

private theorem covers (U V : X.Opens) (h : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows (chartTop U) (chartTop V) ∈
      X.smallEtaleTopology (Scheme.Etale.mk (𝟙 X)) := by
  rw [mem_smallEtaleTopology_iff]
  intro x
  have hx : x ∈ U ⊔ V := h ▸ trivial
  rcases hx with hx | hx
  · exact ⟨chart U, chartTop U, Sieve.ofArrows_mk _ _ WalkingPair.left, ⟨x, hx⟩, rfl⟩
  · exact ⟨chart V, chartTop V, Sieve.ofArrows_mk _ _ WalkingPair.right, ⟨x, hx⟩, rfl⟩

end Opens

section Comparison
variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of ℂ_[p])}
  (D : SchemeCover s) (t : IsTerminal (Scheme.Etale.mk (𝟙 X)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison over an open subset `U`, from the
étale cohomology of `U` to the analytic étale cohomology of its analytification. Both are
computed in the sites of the ambient space, and the coefficients are constant. -/
@[expose] public def chartComparison (U : X.Opens) (n : ℕ) (A : AddCommGrpCat.{1}) :
    objectH X.smallEtaleTopology (chart U) n ((constantSheaf X.smallEtaleTopology _).obj A) →
      objectH (AnalyticEtale.topology D.space) ((anEtale D).obj (chart U)) n
        ((constantSheaf (AnalyticEtale.topology D.space) _).obj A) :=
  localMap X.smallEtaleTopology (AnalyticEtale.topology D.space) (anEtale D) t
    (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) (chart U) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Suppose the comparison is bijective in all degrees
over `U`, `V` and `U ⊓ V`, where `U` and `V` cover `X`. Then it is an isomorphism over `X`. The
map in the conclusion is the `siteMap` which defines `algToAn`. -/
public theorem comparison_of_charts (U V : X.Opens) (h : U ⊔ V = ⊤) (A : AddCommGrpCat.{1})
    (hU : ∀ n, Function.Bijective (chartComparison D t U n A))
    (hV : ∀ n, Function.Bijective (chartComparison D t V n A))
    (hW : ∀ n, Function.Bijective (chartComparison D t (U ⊓ V) n A)) (n : ℕ) :
    IsIso ((siteMap X.smallEtaleTopology (AnalyticEtale.topology D.space) (anEtale D) t
      (AnalyticEtale.baseIsTerminal (locallyNoetherian D)) n).app A) :=
  (global_iff_local _ _ _ t _ A).mpr (localMap_of_cover _ _ _ t _ (square U V) (covers U V h)
    (fun _ f g _ ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦
      Or.inl (congrArg _ (hom_ext f g))⟩) A hU hV hW) n

end Comparison

end Masullo.Complete.BettiLattices.FormalGluing
