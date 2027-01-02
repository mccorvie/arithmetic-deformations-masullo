module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Compact

/-!
# Finite covers by ordinary chart maps

Paper: Complete I.3.5.3.1, pp. 102–103. After descent to a stage, refine each arrow on the ordinary affinoid target. The chart hypothesis gives arrows whose pullbacks to charts remain charts, and ordinary compactness makes the refining family finite.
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

variable {A : Set C}

/-- A finite covering family of chart maps, including the empty family on the empty space. -/
theorem ordinary_finite (M : Charts S A) (hY : Y ∈ A) {T : Sieve Y}
    (ht : ∀ y : (Pts).obj Y, y ∈ ordinarySupport S T) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → C) (d : ∀ i, Z i ⟶ Y),
      (∀ i, T (d i)) ∧ (∀ i, SmallMap A (d i)) ∧
        ∀ x : (Pts).obj Y, ∃ i, x ∈ Set.range ((Pts).map (d i)) := by
  have h (x : (Pts).obj Y) :
      ∃ (V : C) (r : V ⟶ Y), T r ∧ SmallMap A r ∧ x ∈ Set.range ((Pts).map r) := by
    obtain ⟨Z, d, hd, z, rfl⟩ := ht x
    obtain ⟨V, m, hm, v, hv⟩ := M.refine d hY z
    refine ⟨V, m ≫ d, T.downward_closed hd m, hm, v, ?_⟩
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hv]
    rfl
  choose V d hd hm hx using h
  have := M.spectral Y hY
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i => Set.range (S.space.map (d i))) (fun i => (M.opens (d i)).isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨↥s, inferInstance, fun i => V i.val, fun i => d i.val,
    fun i => hd _, fun i => hm _, ?_⟩
  intro x
  obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hx'⟩

variable {I : Type} [SmallCategory I] [IsCofiltered I]

/-- A single ordinary stage of the specified presentation suffices. -/
theorem finite_stage (G : Geometry S) (M : Charts S A)
    (B : Stages U.obj I) (hB : ∀ {i j} (r : i ⟶ j), S.transition (B.F.map r))
    (hb : ∀ i, B.F.obj i ∈ A) {R : Sieve U} (hR : RelativeFamily S R) :
    ∃ (i : I) (ι : Type) (_ : Finite ι) (Z : ι → C) (d : ∀ j, Z j ⟶ B.F.obj i),
      (∀ j, stageSieve S R (leg S B i) (d j)) ∧ (∀ j, SmallMap A (d j)) ∧
        ∀ x : (Pts).obj (B.F.obj i), ∃ j, x ∈ Set.range ((Pts).map (d j)) := by
  obtain ⟨i, hi⟩ := stage_covers S G M B hB hb hR
  exact ⟨i, ordinary_finite S M (hb i) hi⟩


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
