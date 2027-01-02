module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGerms
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Chart refinements and the topology tested at one point
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

/-- Equalities at the point can be realized on a chart neighbourhood. -/
@[expose] def Equalizes (W V : B) : Prop :=
  ∀ (U : C) (x : W ⟶ i.obj U) (f g : i.obj U ⟶ V), x ≫ f = x ≫ g →
    ∃ (Y : C) (a : Y ⟶ U) (y : W ⟶ i.obj Y),
      y ≫ i.map a = x ∧ i.map a ≫ f = i.map a ≫ g

/-- The category of charts at a point is cofiltered. -/
@[expose] def Refines (W : B) : Prop :=
  (∃ U, Nonempty (W ⟶ i.obj U)) ∧
  (∀ (U V : C) (x : W ⟶ i.obj U) (y : W ⟶ i.obj V),
    ∃ (Y : C) (a : Y ⟶ U) (b : Y ⟶ V) (z : W ⟶ i.obj Y),
      z ≫ i.map a = x ∧ z ≫ i.map b = y) ∧
  ∀ V, Equalizes i W (i.obj V)

/-- Covering sieves admit lifts with values in the given point. -/
@[expose] def Lifts (W : B) : Prop :=
  ∀ (U : C) (S : Sieve U), S ∈ K U → ∀ x : W ⟶ i.obj U,
    ∃ (Y : C) (f : Y ⟶ U), S f ∧ ∃ y, y ≫ i.map f = x

/-- Every map from the point factors through a chart. -/
@[expose] def Factors (W V : B) : Prop :=
  ∀ v : W ⟶ V, ∃ (U : C) (f : i.obj U ⟶ V) (x : W ⟶ i.obj U), x ≫ f = v

variable {i K} {W V : B} [i.Faithful]

/-- The topology seen at a point with cofiltered refinements. -/
@[expose] def Refines.topology (h : Refines i W) : GrothendieckTopology C where
  sieves U := {S | ∀ x : W ⟶ i.obj U,
    ∃ (Y : C) (f : Y ⟶ U), S f ∧ ∃ y, y ≫ i.map f = x}
  top_mem' U x := ⟨U, 𝟙 U, trivial, x, by rw [i.map_id, comp_id]⟩
  pullback_stable' {U V S} f hS x := by
    obtain ⟨Y, g, hg, y, hy⟩ := hS (x ≫ i.map f)
    obtain ⟨Z, a, b, z, ha, hb⟩ := h.2.1 V Y x y
    have e : z ≫ i.map (a ≫ f) = z ≫ i.map (b ≫ g) := by
      rw [i.map_comp, i.map_comp, ← assoc, ← assoc, ha, hb, hy]
    obtain ⟨T, t, u, ht, he⟩ := h.2.2 U Z z _ _ e
    have H : t ≫ a ≫ f = t ≫ b ≫ g := i.map_injective (by
      rw [i.map_comp, i.map_comp t, he])
    refine ⟨T, t ≫ a, ?_, u, by rw [i.map_comp, ← assoc, ht, ha]⟩
    change S ((t ≫ a) ≫ f)
    rw [assoc, H, ← assoc]
    exact S.downward_closed hg _
  transitive' {U S} hS R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := hS x
    obtain ⟨Z, g, hg, z, hz⟩ := hR hf y
    exact ⟨Z, g ≫ f, hg, z, by rw [i.map_comp, ← assoc, hz, hy]⟩

theorem Refines.lifts (h : Refines i W) (J : Precoverage C)
    (H : ∀ (U : C) (S : Presieve U), S ∈ J.coverings U → ∀ x : W ⟶ i.obj U,
      ∃ (Y : C) (f : Y ⟶ U), S f ∧ ∃ y, y ≫ i.map f = x) :
    Lifts i J.toGrothendieck W := by
  have he : J.toGrothendieck ≤ h.topology := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro U S hS x
    obtain ⟨Y, f, hf, y, hy⟩ := H U S hS x
    exact ⟨Y, f, Sieve.le_generate _ _ _ hf, y, hy⟩
  exact fun U S hS => he U hS

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
