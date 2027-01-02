module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Transpose

/-!
# The finite-level criterion in terms of ordinary forms

Complete II.3.5.2.2, pp. 189–190. In each test the sections are
independent choices. Only the lower lift of an order change is fixed
by the higher lift.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

/-- Perfectness can be checked using any single lift. -/
theorem row_perfect_iff (a : SimplexCategory) (s : ChartSection C a.len n) :
    IsPerfect (rowComplex f C a n).obj ↔ IsPerfect (forms f a s).obj :=
  ⟨isPerfect_of_iso (rowIso f a s).symm, isPerfect_of_iso (rowIso f a s)⟩

/-- The criterion for the transition is valid at any pair of orders. -/
theorem transition_iff (a : SimplexCategory) (s : ChartSection C a.len n) (h : r ≤ n) :
    IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (rowTransition f C a h).hom) ↔
      IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (down f a s h).hom) :=
  transpose_iff _ (rowFormsIso f a s) (rowFormsIso f a (reduceSection a h s))
    (rowTransition f C a h) (down f a s h) (rowFormsIso_down f a s h)

/-- Both sections are arbitrary at order one. -/
theorem baseChange_iff (t : C ⟶ D) (θ : a ⟶ b)
    (s : ChartSection C a.len 1) (v : ChartSection D b.len 1) :
    IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom) ↔
      IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom
        (change f t θ s v (AmbientChange.one_square θ t s v)).hom) :=
  transpose_iff _ (rowFormsIso f a s) (rowFormsIso f b v)
    (rowBaseChange f t θ 1) (change f t θ s v (AmbientChange.one_square θ t s v))
    (rowFormsIso_change f t θ s v (AmbientChange.one_square θ t s v))

/-- Paper: Complete II.3.5.2.2, pp. 189–190. All finite-level tests reduce to
ordinary forms. No compatibility among choices of sections is required. -/
theorem finiteLevels_iff :
    FiniteLevels (g := g) f ↔
      (∀ (C : Chart g) (a : SimplexCategory) (n : ℕ+) (s : ChartSection C a.len n),
        IsPerfect (forms f a s).obj) ∧
      (∀ (C : Chart g) (a : SimplexCategory) (m : ℕ)
        (s : ChartSection C a.len ⟨m + 2, Nat.succ_pos _⟩),
        IsIso (scalarTranspose (levelMap C a (PerfectTower.succ_le (Nat.le_succ m))).hom.toRingHom
          (down f a s (PerfectTower.succ_le (Nat.le_succ m))).hom)) ∧
      (∀ {C D : Chart g} {a b : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ b)
        (s : ChartSection C a.len 1) (v : ChartSection D b.len 1),
        IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom
          (change f t θ s v (AmbientChange.one_square θ t s v)).hom)) := by
  constructor
  · intro h
    exact ⟨fun C a n s ↦ (row_perfect_iff f a s).mp (h.isPerfect C a n),
      fun C a m s ↦ (transition_iff f a s _).mp (h.transition C a m),
      fun t θ s v ↦ (baseChange_iff f t θ s v).mp (h.baseChange t θ)⟩
  · rintro ⟨hp, ht, hb⟩
    constructor
    · intro C a n
      obtain ⟨s⟩ := nonempty_chartSection C a.len n
      exact (row_perfect_iff f a s).mpr (hp C a n s)
    · intro C a m
      obtain ⟨s⟩ := nonempty_chartSection C a.len ⟨m + 2, Nat.succ_pos _⟩
      exact (transition_iff f a s _).mpr (ht C a m s)
    · intro C D a b t θ
      obtain ⟨s⟩ := nonempty_chartSection C a.len 1
      obtain ⟨v⟩ := nonempty_chartSection D b.len 1
      exact (baseChange_iff f t θ s v).mpr (hb t θ s v)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
