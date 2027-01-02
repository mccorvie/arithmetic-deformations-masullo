module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction

/-!
# Restricting an elementary fibration

Pull back the compactifying projective family and its finite étale
boundary together. Restriction to an open subscheme of the base
preserves the reduced structure of the boundary.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits AlgebraicGeometry

section
variable {Z D S T : Scheme.{0}} (i : Z ⟶ D) (p : D ⟶ S) (a : T ⟶ S)
local notation "r" => pullback.fst p a
local notation "q" => pullback.snd p a

private theorem boundary (h : IsFinite (i ≫ p)) (e : Etale (i ≫ p))
    (s : Surjective (i ≫ p)) :
    IsFinite (pullback.snd i r ≫ q) ∧ Etale (pullback.snd i r ≫ q) ∧
      Surjective (pullback.snd i r ≫ q) := by
  have sq := (IsPullback.of_hasPullback i r).paste_vert (IsPullback.of_hasPullback p a)
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq h,
    MorphismProperty.of_isPullback (P := @Etale) sq e,
    MorphismProperty.of_isPullback (P := @Surjective) sq s⟩

end

private theorem change_base {U S T : Scheme.{0}} {f : U ⟶ S} (h : IsElementaryFibration f)
    (a : T ⟶ S)
    (red : ∀ {Z W : Scheme.{0}} (b : W ⟶ Z) (c : W ⟶ T) (d : Z ⟶ S),
      IsReduced Z → IsPullback b c d a → Etale c → IsReduced W) :
    ∃ (W : Scheme.{0}) (j : W ⟶ U) (g : W ⟶ T),
      IsElementaryFibration g ∧ IsPullback j g f a := by
  obtain ⟨D, Z, b, p, i, hb, rfl, hp, hpr, hg, hi, hz, hr, hf, he, hs⟩ :=
    h.exists_compactification
  let r := pullback.fst p a
  let q := pullback.snd p a
  refine ⟨pullback b r, pullback.fst b r, pullback.snd b r ≫ q, ?_,
    (IsPullback.of_hasPullback b r).paste_vert (IsPullback.of_hasPullback p a)⟩
  have hd := boundary i p a hf he hs
  refine ⟨pullback p a, pullback i r, pullback.snd b r, q, pullback.snd i r,
    inferInstance, rfl, inferInstance, hpr.baseChange a, inferInstance, inferInstance,
    red (pullback.fst i r) _ _ hz
      ((IsPullback.of_hasPullback i r).paste_vert (IsPullback.of_hasPullback p a)) hd.2.1,
    ?_, hd⟩
  rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd]
  change Set.range i = (Set.range b)ᶜ at hr
  rw [hr, Set.preimage_compl]

/-- Shrinking the base yields an elementary fibration on an open of
the original total space with the expected cartesian square. -/
theorem restrict_fibration {U S T : Scheme.{0}} {f : U ⟶ S} (h : IsElementaryFibration f)
    (a : T ⟶ S) [IsOpenImmersion a] :
    ∃ (W : Scheme.{0}) (j : W ⟶ U) (g : W ⟶ T),
      IsOpenImmersion j ∧ IsElementaryFibration g ∧ IsPullback j g f a := by
  obtain ⟨W, j, g, hg, sq⟩ := change_base h a (by
    intro Z Y b c d hz hbc _
    have : IsOpenImmersion b := MorphismProperty.of_isPullback
      (P := @IsOpenImmersion) hbc.flip inferInstance
    exact isReduced_of_isOpenImmersion b)
  exact ⟨W, j, g, MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip
    inferInstance, hg, sq⟩

/-- The fibre over any field-valued point is again an elementary
fibration. Its boundary is reduced by étaleness over the field. -/
theorem fibre_fibration {U S : Scheme.{0}} {f : U ⟶ S} (h : IsElementaryFibration f)
    {k : Type} [Field k] (a : Spec (.of k) ⟶ S) :
    ∃ (W : Scheme.{0}) (j : W ⟶ U) (g : W ⟶ Spec (.of k)),
      IsElementaryFibration g ∧ IsPullback j g f a := by
  apply change_base h a
  intro Z Y b c d _ _ he
  exact Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field k c

/-- Smoothness over the field ensures the new finite étale boundary is
reduced after any étale base change. -/
theorem etale_fibration {U S T : Scheme.{0}} {f : U ⟶ S} (h : IsElementaryFibration f)
    {k : Type} [Field k] (t : S ⟶ Spec (.of k)) [Smooth t] (a : T ⟶ S) [Etale a] :
    ∃ (W : Scheme.{0}) (j : W ⟶ U) (g : W ⟶ T),
      Etale j ∧ IsElementaryFibration g ∧ IsPullback j g f a := by
  obtain ⟨W, j, g, hg, sq⟩ := change_base h a (by
    intro Z Y b c d _ _ he
    exact Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field k (c ≫ a ≫ t))
  exact ⟨W, j, g, MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance, hg, sq⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
