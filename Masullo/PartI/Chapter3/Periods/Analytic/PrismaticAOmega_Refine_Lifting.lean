module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Points
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Point lifting along continuous transfinite compositions

Paper: Complete I.3.5.3.1, pp. 102–103. A point on the first stage extends across every step and hence over the whole diagram. The inclusion of ind-objects preserves filtered colimits, including those at every limit ordinal.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

private theorem liftTerminal {D : Type*} [Category* D] [HasTerminal D]
    {X Y : D} (f : X ⟶ Y) (Z : D) :
    HasLiftingProperty f (terminal.from Z) ↔ ∀ x : X ⟶ Z, ∃ y : Y ⟶ Z, f ≫ y = x := by
  constructor
  · intro h x
    have sq : CommSq x f (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h
    constructor
    intro x y sq
    obtain ⟨l, hl⟩ := h x
    exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

private theorem extendsAtLimit {D : Type*} [Category* D] [HasTerminal D]
    {J : Type} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    {X Y : D} {f : X ⟶ Y} (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (Z : D) (hs : ∀ j, ¬ IsMax j →
      HasLiftingProperty (t.F.map (homOfLE (Order.le_succ j))) (terminal.from Z)) :
    HasLiftingProperty f (terminal.from Z) := by
  have hh : HasLiftingProperty (t.incl.app ⊥) (terminal.from Z) :=
    HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
      (hc := t.isColimit) hs
  rw [liftTerminal] at hh ⊢
  intro x
  obtain ⟨y, hy⟩ := hh (t.isoBot.hom ≫ x)
  exact ⟨y, by rw [← t.fac, Category.assoc, hy, Iso.inv_hom_id_assoc]⟩

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

local notation "Ξ" => unopUnop C ⋙ points S
local notation "pts" => Pro.space S.space ⋙ forget TopCat
local notation "D₀" X:max => Pro.diagram S.space X ⋙ forget TopCat
local notation "L₀" X:max => Pro.stages X


theorem liftPoint_iff {X Y : Ind Cᵒᵖ} (f : X ⟶ Y) :
    HasLiftingProperty ((Ind.inclusion _).map f) (terminal.from Ξ) ↔
      Function.Surjective ((pts).map f.op) := by
  rw [liftTerminal]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (pointRepresentation S (op X) x)
    obtain ⟨z, rfl⟩ := (pointRepresentation S (op Y)).surjective y
    refine ⟨z, (pointRepresentation S (op X)).injective ?_⟩
    exact (pointRepresentation_map S f.op z).trans hy
  · intro h x
    obtain ⟨y, rfl⟩ := (pointRepresentation S (op X)).surjective x
    obtain ⟨z, rfl⟩ := h y
    exact ⟨pointRepresentation S (op Y) z, (pointRepresentation_map S f.op z).symm⟩

theorem liftPoints_transfinite {J : Type} [LinearOrder J] [SuccOrder J]
    [OrderBot J] [WellFoundedLT J] {X Y : Ind Cᵒᵖ} {f : X ⟶ Y}
    (t : CategoryTheory.TransfiniteCompositionOfShape J f)
    (h : ∀ j, ¬ IsMax j →
      Function.Surjective ((pts).map (t.F.map (homOfLE (Order.le_succ j))).op)) :
    Function.Surjective ((pts).map f.op) := by
  have : PreservesWellOrderContinuousOfShape J (Ind.inclusion Cᵒᵖ) := by
    constructor
    intro j hj
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
    infer_instance
  apply (liftPoint_iff S f).mp
  exact extendsAtLimit (t.map (Ind.inclusion _)) Ξ
    (fun j hj => (liftPoint_iff S _).mpr (h j hj))


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
