module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Germs detecting descent from analytic charts
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

/-- A pro-object on models restricts to a point on analytic charts.
At the specified model every germ has a chart representative, and two
maps from a chart agreeing at the germ coincide on a refinement. -/
@[expose] def Good (V : B) (Φ : Point.{w} (⊥ : GrothendieckTopology B)) : Prop :=
  IsCofiltered (i ⋙ Φ.fiber).Elements ∧
  (∀ (U : C) (S : Sieve U), S ∈ K U → ∀ x : Φ.fiber.obj (i.obj U),
    ∃ (Y : C) (f : Y ⟶ U), S f ∧ ∃ y, Φ.fiber.map (i.map f) y = x) ∧
  (∀ v : Φ.fiber.obj V, ∃ (U : C) (f : i.obj U ⟶ V) (x : Φ.fiber.obj (i.obj U)),
    Φ.fiber.map f x = v) ∧
  ∀ (U : C) (f g : i.obj U ⟶ V) (x : Φ.fiber.obj (i.obj U)),
    Φ.fiber.map f x = Φ.fiber.map g x →
    ∃ (Y : C) (a : Y ⟶ U) (y : Φ.fiber.obj (i.obj Y)),
      Φ.fiber.map (i.map a) y = x ∧ i.map a ≫ f = i.map a ≫ g

/-- A sieve which lifts all good germs covers for the model topology.
The germs need not themselves be points of this topology. -/
@[expose] def Detects (J : GrothendieckTopology B) (V : B) : Prop :=
  ∀ (T : B) (S : Sieve T), (∀ (Φ : Point.{w} (⊥ : GrothendieckTopology B)),
    Good i K V Φ → ∀ t : Φ.fiber.obj T, ∃ (U : B) (f : U ⟶ T), S f ∧
      ∃ u, Φ.fiber.map f u = t) → S ∈ J T

variable {i K} {V : B} {Φ : Point.{w} (⊥ : GrothendieckTopology B)}

/-- The point on the chart site obtained by restricting the germ. -/
@[expose] def Good.point (h : Good i K V Φ) : Point.{w} K where
  fiber := i ⋙ Φ.fiber
  isCofiltered := h.1
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := h.2.1 X R hR x
    exact ⟨Y, f, hf, y, hy⟩

/-- Taking germs after left Kan extension computes the analytic stalk. -/
@[expose] def Good.lanIso (h : Good i K V Φ) :
    i.op.lan ⋙ Φ.presheafFiber (A := AddCommGrpCat.{w}) ≅
      h.point.presheafFiber := by
  let a := (i.op.lanAdjunction AddCommGrpCat.{w}).comp Φ.skyscraperPresheafAdjunction
  exact a.leftAdjointUniq h.point.skyscraperPresheafAdjunction

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
