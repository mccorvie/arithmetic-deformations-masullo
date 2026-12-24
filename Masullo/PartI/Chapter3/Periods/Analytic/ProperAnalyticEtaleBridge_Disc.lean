module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Root

/-!
# The perturbed equation is an open chart

A parameter on the original open and the nearby root on a finite étale
cover determine one another on test affinoids. This gives precisely the
open immersion into a finite étale cover required in the local description.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open Masullo.Foundations.PrismaticSite.Analytification
open CategoryTheory TauCeti Huber Polynomial PreAdicSpace

variable {B D : Test} {Y : AdicSpace.{0}}

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

/-- A solution of F with G invertible determines a map to the original
analytic space. Equality with a map to the chosen chart can be tested by
the base map and the value of its coordinate. -/
@[expose] def ChartEquation (i : B.space ⟶ Y) (a : B.space ⟶ D.space)
    (F G : D.R[X]) (x : B.R) : Prop :=
  ∀ (L : Test) (u : L.space ⟶ D.space) (y : L.R),
    (F.map ρ(u)).eval y = 0 → IsUnit ((G.map ρ(u)).eval y) →
      ∃ l : L.space ⟶ Y, ∀ (T : Test) (c : T.space ⟶ B.space) (b : T.space ⟶ L.space),
        c ≫ i = b ≫ l ↔ c ≫ a = b ≫ u ∧ ρ(c) x = ρ(b) y

theorem map_pull_comp {A : Test} (F : A.R[X]) (a : B.space ⟶ D.space)
    (b : D.space ⟶ A.space) :
    (F.map ρ(b)).map ρ(a) = F.map ρ(a ≫ b) := by
  rw [Test.pull_comp, Pair.Hom.toRingHom_comp, Polynomial.map_map]

private theorem root_unique {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    {F : D.R[X]} (W : RootChart D F) (a : B.space ⟶ D.space) (x : B.R) (r : D.R)
    (hs : SimpleDisc B p (F.map ρ(a)) x (ρ(a) r))
    {T : Test} (c : T.space ⟶ B.space) (b d : T.space ⟶ W.W.space)
    (hb : b ≫ W.π = c ≫ a) (hd : d ≫ W.π = c ≫ a)
    (hn : Near T p (ρ(c ≫ a) r) (ρ(c) x) (ρ(b) W.z))
    (hm : Near T p (ρ(c ≫ a) r) (ρ(c) x) (ρ(d) W.z)) : b = d := by
  have hr (m : T.space ⟶ W.W.space) (h : m ≫ W.π = c ≫ a) :
      (F.map ρ(c ≫ a)).eval (ρ(m) W.z) = 0 := by
    rw [← h, ← map_pull_comp, eval_map_apply, W.root, map_zero]
  have h := hs.map c
  dsimp only at h
  rw [map_pull_comp, ← pull_comp_apply] at h
  have eq := (h.solve (pseudo_pull hp (c ≫ a))).unique ⟨hr b hb, hn⟩ ⟨hr d hd, hm⟩
  exact (W.lift _ _ (hr d hd)).unique ⟨hb, eq⟩ ⟨hd, rfl⟩

/-- Exhibit the open chart by taking the unique nearby solution of H.
The radius is pulled back from D, so both inverse constructions use the
same congruence condition. -/
theorem open_chart {p : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (i : B.space ⟶ Y) [IsOpenImmersion i.hom] (a : B.space ⟶ D.space)
    (F G H : D.R[X]) (W : RootChart D H) (x : B.R) (r : D.R)
    (hc : ChartEquation i a F G x)
    (hx : (F.map ρ(a)).eval x = 0) (hg : IsUnit ((G.map ρ(a)).eval x))
    (hs : SimpleDisc B p (F.map ρ(a)) x (ρ(a) r))
    (ht : SimpleDisc B p (H.map ρ(a)) x (ρ(a) r)) :
    ∃ j : B.space ⟶ W.W.space, IsOpenImmersion j.hom ∧ j ≫ W.π = a := by
  obtain ⟨z, ⟨hz, hn⟩, _⟩ := ht.solve (pseudo_pull hp a)
  obtain ⟨j, ⟨hj, hjz⟩, _⟩ := W.lift a z hz
  refine ⟨j, ?_, hj⟩
  have hjr : ρ(j) (ρ(W.π) r) = ρ(a) r := by rw [← pull_comp_apply, hj]
  obtain ⟨L, u, g, y, hu, e, hy, hg', hnear, he⟩ :=
    root_along (pseudo_pull hp W.π) j (F.map ρ(W.π)) (G.map ρ(W.π)) W.z (ρ(W.π) r) x
      (by rw [map_pull_comp, hj]; exact hx) (by rw [map_pull_comp, hj]; exact hg)
      (by rw [map_pull_comp, hj, hjr]; exact hs) (by rw [hjr, hjz]; exact hn)
  rw [map_pull_comp] at hy hg'
  obtain ⟨l, hl⟩ := hc L (u ≫ W.π) y hy hg'
  have eg : g ≫ l = i := by
    have eq := (hl B (𝟙 B.space) g).mpr (by
      rw [Category.id_comp, ← Category.assoc, e, hj, Test.pull_id, RingHom.id_apply, he]
      exact ⟨rfl, rfl⟩)
    exact eq.symm.trans (Category.id_comp _)
  have ho : IsOpenImmersion g.hom := by
    refine open_of_unique_lift i g l eg fun T c b h => ?_
    obtain ⟨ha, hxy⟩ := (hl T c b).mp h
    apply (cancel_mono u).mp
    rw [Category.assoc, e]
    refine root_unique hp W a x r ht c _ _ (by rw [Category.assoc, hj])
      (by rw [Category.assoc, ha]) ?_ ?_
    · rw [pull_comp_apply, pull_comp_apply, hjz]
      exact hn.map c
    · rw [ha, pull_comp_apply, pull_comp_apply, pull_comp_apply, hxy]
      exact hnear.map b
  rw [← e]
  exact IsOpenImmersion.comp g.hom u.hom

end Masullo.Complete.BettiLattices.ProperBeta
