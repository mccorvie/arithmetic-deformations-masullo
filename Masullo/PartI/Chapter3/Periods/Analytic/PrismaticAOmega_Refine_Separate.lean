module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Towers

/-!
# Separating étale and finite-tower refinements

Paper: Complete I.3.5.3.1, pp. 102–103. Turn any cover in the actual topology into a sieve containing a pointwise covering family of relatively étale arrows. Each such arrow belongs to the original sieve after a finite étale tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

variable [HasFiniteLimits C]

/-- The sieve obtained by allowing one finite étale tower above the domain. -/
@[expose] def afterTower (G : FibreProducts S) {X : Sites} (R : Sieve X) : Sieve X where
  arrows {V} f := ∃ (U : Sites) (t : U ⟶ V), R.pullback f t ∧ FiniteEtaleTower S t.hom
  downward_closed {V W} f hf g := by
    rw [Sieve.pullback_comp]
    exact finite_refines_pullback S G g hf

/-- Pointwise refinement by relatively étale morphisms. -/
@[expose] def RelativeFamily {X : Sites} (R : Sieve X) : Prop :=
  ∀ x : (proPoints S).obj X, ∃ (Y : Sites) (f : Y ⟶ X),
    R f ∧ Relative S.etale f.hom ∧ x ∈ Set.range ((proPoints S).map f)

theorem afterTower_relative (G : FibreProducts S) {X : Sites}
    {R : Sieve X} (h : R ∈ ProEtaleSite S X) : RelativeFamily S (afterTower S G R) := by
  intro x
  obtain ⟨V, f, hf, he, y, hy⟩ := (refinement S G R).mp h x
  obtain ⟨Z, t, e, ht, h₀, eq⟩ := (isProEtale_iff S _).mp he
  let W : Sites := ⟨Z, G.closure.mem S _ (of_relative S h₀) X.property⟩
  let a : V ⟶ W := ObjectProperty.homMk t
  let b : W ⟶ X := ObjectProperty.homMk e
  have hab : a ≫ b = f := (objects S).hom_ext eq
  refine ⟨W, b, ⟨V, a, ?_, ht⟩, h₀, (proPoints S).map a y, ?_⟩
  · change R (a ≫ b)
    rwa [hab]
  · rw [← Functor.map_comp_apply, hab]
    exact hy


variable {B : Set (objects S).FullSubcategory}
  {P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)}

/-- The two types of covers can be treated separately, even for successive
refinements through nontrivial Čech calculations. -/
theorem reached_of_separate (G : FibreProducts S)
    (relative : ∀ U ∈ B, ∀ R : Sieve U, RelativeFamily S R → Reached P U R)
    (finite : ∀ U ∈ B, ∀ R : Sieve U,
      (∃ (V : Sites) (t : V ⟶ U), R t ∧ FiniteEtaleTower S t.hom) → Reached P U R)
    (U : Sites) (hu : U ∈ B) (R : Sieve U) (h : R ∈ ProEtaleSite S U) : Reached P U R := by
  refine (relative U hu _ (afterTower_relative S G h)).bind hu ?_
  exact fun {V} hV f hf => finite V hV (R.pullback f) hf


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
