module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains_Total

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Changing the base of an affine Čech
nerve, with the actual restriction maps on étale cochains. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

open Support

section Change
variable {X Y : Scheme.{u}} {D E : SimplexCategory ⥤ Scheme.{u}ᵒᵖ}
  {a : (Functor.const SimplexCategory).obj (op X) ⟶ D}

/-- A Čech diagram for a single covering morphism. A finite affine family is represented
by its disjoint union, so each level includes all tuples with repetitions. -/
structure Cover (a : (Functor.const SimplexCategory).obj (op X) ⟶ D) : Prop where
  nerve : IsCech D a
  covers : Sieve.generate (Presieve.singleton (a.app ⦋0⦌).unop) ∈ Scheme.etaleTopology X

private theorem aug_comp {i j : SimplexCategory} (k : i ⟶ j) :
    (D.map k).unop ≫ (a.app i).unop = (a.app j).unop := by
  have h : a.app j = a.app i ≫ D.map k :=
    (Category.id_comp _).symm.trans (a.naturality k)
  rw [h, unop_comp]

private theorem map_comp (t : D ⟶ E) {i j : SimplexCategory} (k : i ⟶ j) :
    (E.map k).unop ≫ (t.app i).unop = (t.app j).unop ≫ (D.map k).unop :=
  congrArg Quiver.Hom.unop (t.naturality k).symm

private theorem pull_cover {U V : Scheme.{u}} {r : V ⟶ U} {b : V ⟶ Y} {d : U ⟶ X} {v : Y ⟶ X}
    (h : IsPullback r b d v)
    (hc : Sieve.generate (Presieve.singleton d) ∈ Scheme.etaleTopology X) :
    Sieve.generate (Presieve.singleton b) ∈ Scheme.etaleTopology Y := by
  refine Scheme.etaleTopology.superset_covering ?_ (Scheme.etaleTopology.pullback_stable v hc)
  intro T g hg
  obtain ⟨W, l, k, hk, w⟩ := hg
  cases hk
  exact ⟨_, h.lift l g w, _, Presieve.singleton.mk, h.lift_snd _ _ _⟩

/-- Pulling back the whole nerve preserves both the Čech property and covering. -/
theorem Cover.change (ha : Cover a) (t : D ⟶ E) (v : Y ⟶ X) [Mono v]
    (b : (Functor.const SimplexCategory).obj (op Y) ⟶ E)
    (h : ∀ n, IsPullback (t.app n).unop (b.app n).unop (a.app n).unop v) :
    Cover b := by
  have mono (n) : Mono (t.app n).unop := (h n).mono_fst_of_mono
  refine ⟨⟨?_, ?_⟩, pull_cover (h _) ha.covers⟩
  · intro n U g x hx
    obtain ⟨l, hl⟩ := ha.nerve.lift n U (g ≫ v) (fun i ↦ x i ≫ (t.app ⦋0⦌).unop)
      (fun i ↦ by rw [Category.assoc, (h _).w, ← Category.assoc, hx])
    have hw : l ≫ (a.app n).unop = g ≫ v := by
      rw [← aug_comp (a := a) (SimplexCategory.const ⦋0⦌ n 0), ← Category.assoc, hl,
        Category.assoc, (h _).w, ← Category.assoc, hx]
    refine ⟨(h n).lift l g hw, fun i ↦ ?_⟩
    apply (cancel_mono (t.app ⦋0⦌).unop).mp
    rw [Category.assoc, map_comp, ← Category.assoc, IsPullback.lift_fst, hl]
  · intro n U l k he
    apply (cancel_mono (t.app n).unop).mp
    refine ha.nerve.ext n U _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, ← map_comp, ← Category.assoc, he, Category.assoc]

private def augment (a : (Functor.const SimplexCategory).obj (op X) ⟶ D)
    (t : D ⟶ E) (v : Y ⟶ X) [Mono v] (l : ∀ n, (E.obj n).unop ⟶ Y)
    (hl : ∀ n, IsPullback (t.app n).unop (l n) (a.app n).unop v) :
    (Functor.const SimplexCategory).obj (op Y) ⟶ E where
  app n := (l n).op
  naturality i j k := by
    refine (Category.id_comp _).trans ?_
    apply Quiver.Hom.unop_inj
    change l j = (E.map k).unop ≫ l i
    apply (cancel_mono v).mp
    rw [Category.assoc, ← (hl i).w, ← (hl j).w, ← Category.assoc, map_comp,
      Category.assoc, aug_comp]

end Change

/-- The contravariant affine scheme diagram of a cosimplicial ring. -/
@[expose] def spectra (D : SimplexCategory ⥤ CommRingCat.{u}) :
    SimplexCategory ⥤ Scheme.{u}ᵒᵖ :=
  D ⋙ opOp _ ⋙ Scheme.Spec.op

section Fibre
variable {R : CommRingCat.{u}} {X Y : Scheme.{u}}
  {D : SimplexCategory ⥤ CommRingCat.{u}}
  (a : (Functor.const SimplexCategory).obj (op X) ⟶ spectra D)
  {B : CommRingCat.{u} ⥤ CommRingCat.{u}} (i : 𝟭 _ ⟶ B)
  {v : Y ⟶ X} {f : X ⟶ Spec R} {g : Y ⟶ Spec (B.obj R)}

private theorem cartesian (h : IsPullback v g f (Spec.map (i.app R)))
    (hi : ∀ {S : CommRingCat.{u}} (r : R ⟶ S), IsPushout (i.app R) r (B.map r) (i.app S))
    (n : SimplexCategory) :
    ∃ l : Spec (B.obj (D.obj n)) ⟶ Y,
      IsPullback (Spec.map (i.app (D.obj n))) l (a.app n).unop v := by
  let r := Spec.preimage ((a.app n).unop ≫ f)
  have s : IsPullback (Spec.map (i.app (D.obj n))) (Spec.map (B.map r))
      ((a.app n).unop ≫ f) (Spec.map (i.app R)) := by
    have q : IsPullback (Spec.map (i.app (D.obj n))) (Spec.map (B.map r))
        (Spec.map r) (Spec.map (i.app R)) := (hi r).op.map Scheme.Spec
    rwa [show Spec.map r = _ from Spec.map_preimage _] at q
  exact ⟨_, IsPullback.of_bot' s h⟩

/-- Base change by a quotient or a localization, computed on every ring. -/
def fibreAug (h : IsPullback v g f (Spec.map (i.app R))) (he : Epi (i.app R))
    (hi : ∀ {S : CommRingCat.{u}} (r : R ⟶ S), IsPushout (i.app R) r (B.map r) (i.app S)) :
    (Functor.const SimplexCategory).obj (op Y) ⟶ spectra (D ⋙ B) := by
  have : Mono v := h.mono_fst_of_mono (inferInstanceAs (Mono (Scheme.Spec.map (i.app R).op)))
  exact augment a (Functor.whiskerRight (Functor.whiskerLeft D i) (opOp _ ⋙ Scheme.Spec.op))
    v (fun n ↦ (cartesian a i h hi n).choose) (fun n ↦ (cartesian a i h hi n).choose_spec)

/-- The base change of each individual simplex is cartesian, including its structural map. -/
theorem fibre_cartesian (h : IsPullback v g f (Spec.map (i.app R))) (he : Epi (i.app R))
    (hi : ∀ {S : CommRingCat.{u}} (r : R ⟶ S), IsPushout (i.app R) r (B.map r) (i.app S))
    (n : SimplexCategory) :
    IsPullback (Spec.map (i.app (D.obj n))) ((fibreAug a i h he hi).app n).unop
      (a.app n).unop v :=
  (cartesian a i h hi n).choose_spec

/-- The Cartesian diagram after changing base is again a covering Čech nerve. -/
theorem fibre_cover (ha : Cover a) (h : IsPullback v g f (Spec.map (i.app R))) (he : Epi (i.app R))
    (hi : ∀ {S : CommRingCat.{u}} (r : R ⟶ S), IsPushout (i.app R) r (B.map r) (i.app S)) :
    Cover (fibreAug a i h he hi) := by
  have : Mono v := h.mono_fst_of_mono (inferInstanceAs (Mono (Scheme.Spec.map (i.app R).op)))
  exact ha.change (Functor.whiskerRight (Functor.whiskerLeft D i) (opOp _ ⋙ Scheme.Spec.op))
    v _ (fun n ↦ (cartesian a i h hi n).choose_spec)

/-- The two Čech augmentations commute with restriction to the fibre. -/
theorem fibre_square (m : ℕ) (h : IsPullback v g f (Spec.map (i.app R))) (he : Epi (i.app R))
    (hi : ∀ {S : CommRingCat.{u}} (r : R ⟶ S), IsPushout (i.app R) r (B.map r) (i.app S)) :
    totalAugmentation (cechAug a (sections m)) ≫
      totalRestriction (Functor.whiskerLeft D i) (etale m) =
    (sections m).map v.op ≫ totalAugmentation (cechAug (fibreAug a i h he hi) (sections m)) := by
  apply totalAugmentation_naturality
  refine NatTrans.ext (funext fun n ↦ ?_)
  have w : a.app n ≫ (Spec.map (i.app (D.obj n))).op =
      v.op ≫ (fibreAug a i h he hi).app n :=
    congrArg Quiver.Hom.op (cartesian a i h hi n).choose_spec.w
  exact ((sections m).map_comp _ _).symm.trans
    ((congrArg (sections m).map w).trans ((sections m).map_comp _ _))

end Fibre
end Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
