module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Sieve

/-!
# The open support of a stage sieve

Paper: Complete I.3.5.3.1, pp. 102–103. On the ordinary space take the union of the images of all the members of the sieve. The pullback inclusion uses point lifting, independently of a particular selection of the ordinary family.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale ProEtaleAcyclicity

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {U : (objects S).FullSubcategory} {X Y : C}
local notation "H" => proPoints S
local notation "Pts" => ProEtale.points S

/-- Points of the ordinary target reached by the sieve. -/
@[expose] def ordinarySupport (T : Sieve Y) : Set (S.space.obj Y) :=
  {x | ∃ (Z : C) (d : Z ⟶ Y), T d ∧ x ∈ Set.range (S.space.map d)}

theorem ordinarySupport_open {A : Set C} (M : Charts S A) (T : Sieve Y) :
    IsOpen (ordinarySupport S T) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨Z, d, hd, hx⟩
  exact ⟨Set.range (S.space.map d), fun _ hy => ⟨Z, d, hd, hy⟩, (M.opens d).isOpen_range, hx⟩

theorem support_change (G : Geometry S) {R : Sieve U} {a : U ⟶ (ν S).obj X}
    {b : U ⟶ (ν S).obj Y} {g : X ⟶ Y} (hg : a ≫ (ν S).map g = b) :
    (S.space.map g) ⁻¹' ordinarySupport S (stageSieve S R b) ⊆
      ordinarySupport S (stageSieve S R a) := by
  rintro x ⟨Z, d, hd, z, hz⟩
  obtain ⟨v, _, hv⟩ := (G.lifts (IsPullback.of_hasPullback d g) z x hz).2
  refine ⟨_, pullback.snd d g, stageSieve_change S (R := R) hg (pullback.snd d g) ?_, v, hv⟩
  change stageSieve S R b (pullback.snd d g ≫ g)
  rw [← pullback.condition]
  exact (stageSieve S R b).downward_closed hd _

theorem project_support (G : Geometry S) {R : Sieve U} {a : U ⟶ (ν S).obj X}
    {b : U ⟶ (ν S).obj Y} {g : X ⟶ Y} (hg : a ≫ (ν S).map g = b) :
    project S b ⁻¹' ordinarySupport S (stageSieve S R b) ⊆
      project S a ⁻¹' ordinarySupport S (stageSieve S R a) := by
  intro x h
  apply support_change S G hg
  change (Pts).map g (project S a x) ∈ ordinarySupport S (stageSieve S R b)
  rwa [← project_map, hg]

variable {I : Type} [SmallCategory I] [IsCofiltered I]

theorem exists_support_leg (G : Geometry S) (B : Stages U.obj I)
    {R : Sieve U} (hR : RelativeFamily S R) (x : (H).obj U) :
    ∃ i, project S (leg S B i) x ∈ ordinarySupport S (stageSieve S R (leg S B i)) := by
  obtain ⟨T, Z, d, b, hd, hx⟩ := relative_hits S hR x
  obtain ⟨i, c, w⟩ := factor S B b
  exact ⟨i, project_support S G w (R := R)
    (show x ∈ project S b ⁻¹' ordinarySupport S (stageSieve S R b) from ⟨_, d, hd, hx⟩)⟩


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
