module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGerms

/-!
# Evaluation of a pro-object at the vertex of a cone
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

open Point.ofIsCofiltered

variable {N : Type*} [Category* N] [InitiallySmall.{w} N] [IsCofiltered N]
    {d : N ⥤ B}

/-- The point of the presheaf category associated to a cofiltered diagram. -/
@[expose] def rawPoint (d : N ⥤ B) : Point.{w} (⊥ : GrothendieckTopology B) :=
  Point.ofIsCofiltered d fun {X} R hR {U} f => by
    rw [bot_covering.mp hR]
    exact ⟨X, 𝟙 X, trivial, U, 𝟙 U, f, by rw [comp_id, d.map_id, id_comp]⟩

theorem cone_agree (c : Cone d) {U V : N} {X : B} (f : d.obj U ⟶ X) (g : d.obj V ⟶ X)
    (h : fiberMk.{w} (p := d) f = fiberMk.{w} (p := d) g) :
    c.π.app U ≫ f = c.π.app V ≫ g := by
  obtain ⟨Z, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs U V
  have e := (fiberMk_map_comp.{w} d a f).trans (h.trans (fiberMk_map_comp d b g).symm)
  obtain ⟨Y, t, ht⟩ := exists_of_fiberMk_eq_fiberMk e
  have H := congrArg (c.π.app Y ≫ ·) ht
  simpa only [← assoc, c.w] using H

theorem cone_eval_exists (c : Cone d) {X : B} (x : (rawPoint d).fiber.obj X) :
    ∃ e : c.pt ⟶ X, ∀ (U : N) (f : d.obj U ⟶ X), fiberMk.{w} (p := d) f = x →
      e = c.π.app U ≫ f := by
  obtain ⟨U, f, hf⟩ := fiberMk_jointly_surjective (p := d) x
  exact ⟨_, fun _ g hg => cone_agree c f g (hf.trans hg.symm)⟩

/-- Specialization to the vertex of a cone. -/
@[expose] def coneEval (c : Cone d) : (rawPoint d).fiber ⟶ coyoneda.obj (op c.pt) where
  app X := TypeCat.ofHom fun x => (cone_eval_exists c x).choose
  naturality X Y f := by
    ext x
    obtain ⟨U, g, rfl⟩ := fiberMk_jointly_surjective.{w} (p := d) (X := X) x
    exact ((cone_eval_exists c _).choose_spec U (g ≫ f) (fiber_map_fiberMk d g f).symm).trans
      ((assoc _ _ _).symm.trans (congrArg (· ≫ f)
        ((cone_eval_exists c _).choose_spec U g rfl).symm))

theorem coneEval_mk (c : Cone d) {U : N} {X : B} (f : d.obj U ⟶ X) :
    (coneEval c).app X (fiberMk.{w} (p := d) f) = c.π.app U ≫ f :=
  (cone_eval_exists c _).choose_spec U f rfl

theorem coneEval_injective (c : Cone d) (X : B)
    (h : ∀ (U : N) (f g : d.obj U ⟶ X), c.π.app U ≫ f = c.π.app U ≫ g →
      ∃ (V : N) (a : V ⟶ U), d.map a ≫ f = d.map a ≫ g) :
    Function.Injective ((coneEval c).app X) := by
  intro x y he
  obtain ⟨U, f, rfl⟩ := fiberMk_jointly_surjective.{w} (p := d) x
  obtain ⟨V, g, rfl⟩ := fiberMk_jointly_surjective.{w} (p := d) y
  obtain ⟨Z, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs U V
  rw [← fiberMk_map_comp d a f, ← fiberMk_map_comp d b g] at he ⊢
  rw [coneEval_mk, coneEval_mk] at he
  obtain ⟨Y, t, e⟩ := h Z _ _ he
  rw [← fiberMk_map_comp d t, e, fiberMk_map_comp]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
