module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Pull

/-!
# Finite stage criterion for the relative part of pro-étale descent

Paper: Complete I.3.5.3.1, pp. 102–103. A single chosen cofiltered presentation suffices for each chart. One may refine a pullback in several steps, which lets the rational and finite étale cases be applied separately.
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

variable {B : Set (objects S).FullSubcategory}
  {P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)}

/-- Tests over one chosen presentation. All families are finite, and all the
maps used in a test live over a single ordinary stage. -/
@[expose] def StageTest (A : Set C) (P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)) :
    Prop :=
  ∀ U ∈ B, ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (F : Stages U.obj I),
    (∀ {i j} (r : i ⟶ j), S.transition (F.F.map r)) ∧ (∀ i, F.F.obj i ∈ A) ∧
    ∀ (i : I) {ι : Type} [Finite ι] {Z : ι → C} (d : ∀ j, Z j ⟶ F.F.obj i),
      (∀ j, SmallMap A (d j)) →
      (∀ x : (Pts).obj (F.F.obj i), ∃ j, x ∈ Set.range ((Pts).map (d j))) →
      Reached P U (stagePull S (leg S F i) d)

theorem relative_of_stage {A : Set C} (G : Geometry S) (M : Charts S A)
    (test : StageTest S A P) (U : (objects S).FullSubcategory) (hu : U ∈ B)
    (R : Sieve U) (hr : RelativeFamily S R) : Reached P U R := by
  obtain ⟨I, _, _, F, hF, hf, h⟩ := test U hu
  obtain ⟨i, ι, _, Z, d, hd, hm, hx⟩ := finite_stage S G M F hF hf hr
  exact (h i d hm hx).mono ((stagePull_le S).mpr hd)

theorem stage_iff {A : Set C} (G : Geometry S) (M : Charts S A)
    (hc : B ⊆ charts S A) :
    StageTest S A P ↔ ∀ U ∈ B, ∀ R : Sieve U, RelativeFamily S R → Reached P U R := by
  refine ⟨relative_of_stage S G M, ?_⟩
  intro h U hu
  obtain ⟨I, _, _, F, hF, hf⟩ := hc hu
  exact ⟨I, inferInstance, inferInstance, F, hF, hf,
    fun i _ _ _ d _ hx => h U hu _ (relative_stagePull S G _ d hx)⟩


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
