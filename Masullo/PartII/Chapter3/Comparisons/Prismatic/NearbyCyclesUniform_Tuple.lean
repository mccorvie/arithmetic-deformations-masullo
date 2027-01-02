module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_Precision

/-!
# Continuity of polynomial expressions in finitely many coefficients
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

variable (p : ℕ) (V : Type*) [CommRing V] {U : Type*} [CommRing U] [Algebra V U]

variable {ι : Type*}

/-- Continuity at a tuple, in terms of the plus lattice. -/
@[expose] def Controlled (x : ι → U) (F : (ι → U) → U) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ y : ι → U,
    (∀ i, Within p V m (y i - x i)) → Within p V n (F y - F x)

namespace Controlled
variable {p V} {x : ι → U} {F G : (ι → U) → U}

theorem proj (i : ι) : Controlled p V x (fun t => t i) :=
  fun n => ⟨n, fun _ h => h i⟩

theorem const (a : U) : Controlled p V x (fun _ => a) := by
  intro n
  exact ⟨0, fun _ _ => by rw [sub_self]; exact Within.zero _ _ _⟩

theorem add (h : Controlled p V x F) (k : Controlled p V x G) :
    Controlled p V x (fun t => F t + G t) := by
  intro n
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := k n
  refine ⟨max a b, fun y hy => ?_⟩
  rw [add_sub_add_comm]
  exact (ha y fun i => (hy i).lower (le_max_left _ _)).add
    (hb y fun i => (hy i).lower (le_max_right _ _))

theorem sub (h : Controlled p V x F) (k : Controlled p V x G) :
    Controlled p V x (fun t => F t - G t) := by
  intro n
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := k n
  refine ⟨max a b, fun y hy => ?_⟩
  rw [sub_sub_sub_comm]
  exact (ha y fun i => (hy i).lower (le_max_left _ _)).sub
    (hb y fun i => (hy i).lower (le_max_right _ _))

theorem mul [IsLocalization.Away (p : V) U] (h : Controlled p V x F)
    (k : Controlled p V x G) : Controlled p V x (fun t => F t * G t) := by
  intro n
  obtain ⟨m, hm⟩ := Within.scale p V (G x) n
  obtain ⟨l, hl⟩ := Within.scale p V (F x) n
  obtain ⟨a, ha⟩ := h (max n m)
  obtain ⟨b, hb⟩ := k (max n l)
  refine ⟨max a b, fun y hy => ?_⟩
  have u := ha y fun i => (hy i).lower (le_max_left _ _)
  have v := hb y fun i => (hy i).lower (le_max_right _ _)
  have t := (u.lower (le_max_left _ _)).mul (v.lower (le_max_left _ _))
  have w := (hm _ (u.lower (le_max_right _ _))).add (hl _ (v.lower (le_max_right _ _)))
  rw [show F y * G y - F x * G x = (F y - F x) * (G y - G x) +
    ((F y - F x) * G x + (G y - G x) * F x) by ring]
  exact t.add w

theorem sum {κ : Type*} [Fintype κ] {H : κ → (ι → U) → U}
    (h : ∀ i, Controlled p V x (H i)) :
    Controlled p V x (fun t => ∑ i, H i t) := by
  classical
  suffices ∀ s : Finset κ, Controlled p V x (fun t => ∑ i ∈ s, H i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Controlled

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
