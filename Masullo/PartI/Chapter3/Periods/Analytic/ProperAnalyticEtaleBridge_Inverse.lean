module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Shrink
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Descent

/-!
# Inverting the perturbation on the original chart

Recover the original root on an open of the perturbed cover. Testing
on affinoids then suffices to identify the chart as an open subspace.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open CategoryTheory CategoryTheory.Limits TauCeti Huber Polynomial PreAdicSpace

variable {B D : Test}

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

/-- Given a root x above the source of f, spread it and the inverse of
its denominator to an open containing the image of f. -/
theorem root_along {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (f : B.space ⟶ D.space) (F G : D.R[X]) (z r : D.R) (x : B.R)
    (hx : (F.map ρ(f)).eval x = 0) (hg : IsUnit ((G.map ρ(f)).eval x))
    (hs : SimpleDisc B p (F.map ρ(f)) x (ρ(f) r)) (hn : Near B p (ρ(f) r) x (ρ(f) z)) :
    ∃ (L : Test) (j : L.space ⟶ D.space) (g : B.space ⟶ L.space) (y : L.R),
      IsOpenImmersion j.hom ∧ g ≫ j = f ∧
        (F.map ρ(j)).eval y = 0 ∧ IsUnit ((G.map ρ(j)).eval y) ∧
        Near L p (ρ(j) r) y (ρ(j) z) ∧ ρ(g) y = x := by
  obtain ⟨A, i, k, hi, rfl, ha⟩ := simpleDisc_along hp f F z r
    (hs.translate (pseudo_pull hp f) hn)
  obtain ⟨w, ⟨hw, hnear⟩, _⟩ := ha.solve (pseudo_pull hp i)
  have hs' := ha.map k
  dsimp only at hs'
  rw [Polynomial.map_map, ← Pair.Hom.toRingHom_comp, ← Test.pull_comp,
    ← pull_comp_apply, ← pull_comp_apply] at hs'
  have hw' : ρ(k) w = x := by
    apply (hs'.solve (pseudo_pull hp (k ≫ i))).unique _ ⟨hx, hn.symm⟩
    constructor
    · rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map, eval_map_apply, hw, map_zero]
    · rw [pull_comp_apply, pull_comp_apply]
      exact hnear.map k
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map, ← hw', eval_map_apply] at hg
  obtain ⟨L, l, g, hl, rfl, hg'⟩ := unit_along (pseudo_pull hp i) k _ hg
  refine ⟨L, l ≫ i, g, ρ(l) w, inferInstance, (Category.assoc _ _ _).symm, ?_, ?_, ?_, ?_⟩
  · rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map, eval_map_apply, hw, map_zero]
  · rw [Test.pull_comp, Pair.Hom.toRingHom_comp, ← Polynomial.map_map, eval_map_apply]
    exact hg'
  · rw [pull_comp_apply, pull_comp_apply]
    exact hnear.symm.map l
  · exact (pull_comp_apply g l w).symm.trans hw'

/-- A test morphism is open when it factors an open immersion and is
the unique such lift after precomposition by any affinoid test. -/
theorem open_of_unique_lift {Y : AdicSpace.{0}} (i : B.space ⟶ Y) [IsOpenImmersion i.hom]
    (g : B.space ⟶ D.space) (l : D.space ⟶ Y) (e : g ≫ l = i)
    (h : ∀ (T : Test) (a : T.space ⟶ B.space) (b : T.space ⟶ D.space),
      a ≫ i = b ≫ l → a ≫ g = b) : IsOpenImmersion g.hom := by
  let P := pullback i.hom l.hom
  let a : P ⟶ B.space.obj := pullback.fst _ _
  let b : P ⟶ D.space.obj := pullback.snd _ _
  have he : g.hom ≫ l.hom = i.hom := congrArg (fun m => m.hom) e
  let k : B.space.obj ⟶ P := pullback.lift (𝟙 _) g.hom (by rw [Category.id_comp, he])
  have hb : a ≫ g.hom = b := by
    have had := isAdic_of_isOpenImmersion D.space.property b
    apply hom_ext_of_forall_exists_isOpenImmersion had.isSheafy
    intro x
    obtain ⟨T, u, hu, hx, _⟩ := Local.near had isOpen_univ (Set.mem_univ x)
    refine ⟨_, u, hu, hx, ?_⟩
    rw [← Category.assoc]
    have hh := h T (ObjectProperty.homMk (u ≫ a)) (ObjectProperty.homMk (u ≫ b))
      (by
        ext1
        change (u ≫ a) ≫ i.hom = (u ≫ b) ≫ l.hom
        rw [Category.assoc, Category.assoc, show a ≫ i.hom = b ≫ l.hom from pullback.condition])
    exact congrArg (fun m => m.hom) hh
  have : IsIso k := by
    refine ⟨a, pullback.lift_fst _ _ _, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, show k ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, show k ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        Category.id_comp, hb]
  have ek : k ≫ b = g.hom := pullback.lift_snd _ _ _
  rw [← ek]
  infer_instance

end Masullo.Complete.BettiLattices.ProperBeta
