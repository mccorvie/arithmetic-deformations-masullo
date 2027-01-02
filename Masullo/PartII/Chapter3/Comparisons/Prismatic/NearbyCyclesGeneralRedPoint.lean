module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRealize
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRedMap
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSimpleRoot
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralStandardPoint

/-!
# Spreading a chosen special-fibre map to an analytic chart
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] {X Y Z : PadicFormalTarget P}

variable {A B C L R S T E F G : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation:max "res" D:arg => D ⧸ levelIdeal D 0
local notation:max "red" D:arg => Ideal.Quotient.mk (levelIdeal D 0)

/-- The three algebra maps in a basis presentation over a fixed affine. -/
@[expose] def Chain (f : A ⟶ B) : Prop :=
  ∃ (R D : CommAlgCat.{u} k) (a : A ⟶ R) (b : R ⟶ D) (c : D ⟶ B),
    RationalChart (P := P) a ∧ FiniteEtaleChart (P := P) b ∧ RationalChart (P := P) c ∧
    a ≫ b ≫ c = f

theorem Chain.basis {f : A ⟶ B} (hf : Chain f)
    (hA : IsAdicComplete (Ideal.span {(p : A)}) A)
    (j : Sp A ⟶ X) (hj : ∀ n, AlgebraicGeometry.IsOpenImmersion (j.app n)) :
    Basis (sp f ≫ j) := by
  obtain ⟨R, D, a, b, c, ha, hb, hc, rfl⟩ := hf
  exact ⟨A, R, D, j, hA, hj, a, b, c, ha, hb, hc, rfl⟩

open Polynomial

theorem eval_red (F : A[X]) (x : A ⟶ B) (t : B) :
    (F.map (red A)).eval₂ (redMap x) (red B t) = red B (F.eval₂ x.hom.toRingHom t) := by
  rw [eval₂_map, redMap_comp_red, hom_eval₂]

theorem red_equation (x : A ⟶ W) {F G : (res A)[X]} (hm : F.Monic) {z : res W}
    (hf : F.eval₂ (redMap x) z = 0) (hd : IsUnit (F.derivative.eval₂ (redMap x) z))
    (hg : IsUnit (G.eval₂ (redMap x) z)) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (v : B ⟶ W) (y : res B),
      Chain f ∧ f ≫ v = x ∧ redMap v y = z ∧ F.eval₂ (redMap f) y = 0 ∧
      IsUnit (G.eval₂ (redMap f) y) := by
  obtain ⟨H, L, t, hH, hL, hmH, ht, he, hu⟩ := lift_simple (cell_plus p W)
    (red A) Ideal.Quotient.mk_surjective (red W) Ideal.Quotient.mk_surjective
    (red_local W).2 (red_zero (A := W)) x.hom.toRingHom (redMap x) (redMap_comp_red x) hm hf hd hg
  obtain ⟨R, D, B, a, b, c, v, s, ha, hb, hc, hv, hs, h1, h2⟩ :=
    realize_equation x t hmH he hu
  refine ⟨B, a ≫ b ≫ c, v, red B s, ⟨R, D, a, b, c, ha, hb, hc, rfl⟩, hv, ?_, ?_, ?_⟩
  · rw [redMap_apply, hs, ht]
  · rw [← hH, eval_red, red_zero]
    exact h1
  · rw [← hL, eval_red]
    exact h2.map _

/-- A map from an étale algebra to the special fibre of a cell spreads to
the special fibre of an actual basis neighbourhood of the cell. -/
theorem red_point (x : A ⟶ W) {T : Type u} [CommRing T] (i : res A →+* T)
    (hi : i.Etale) (t : T →+* res W) (ht : t.comp i = redMap x) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (v : B ⟶ W) (b : T →+* res B),
      Chain f ∧ f ≫ v = x ∧ b.comp i = redMap f ∧ (redMap v).comp b = t := by
  have := (red_local W).1
  obtain ⟨F, G, z, hm, hf, hd, hg, h⟩ := standard_point i hi _ t ht
  obtain ⟨B, f, v, y, hB, hv, hy, h1, h2⟩ := red_equation x hm hf hd hg
  obtain ⟨b, hb, he⟩ := h (redMap f) (redMap v) y (by rw [← redMap_comp, hv]) hy h1 h2
  exact ⟨B, f, v, b, hB, hv, hb, he⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
