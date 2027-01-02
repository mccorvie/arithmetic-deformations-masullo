module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralFiniteEqualizer
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChartCriterion

/-!
# Equality on an analytic refinement of a chart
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
    [TauCeti.IsCell p W] [TauCeti.IsCell p D] {X Y Z : PadicFormalTarget P}
variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- Agreement on the point implies agreement on one rational bound. -/
@[expose] def BoundEq (j : Y ⟶ X) : Prop :=
  ∀ (A W : CommAlgCat.{u} k) [TauCeti.IsCell p W], PlusRing p A →
    ∀ (x y : Sp A ⟶ Y), x ≫ j = y ≫ j → ∀ a : A ⟶ W, sp a ≫ x = sp a ≫ y →
      ∃ (t : A) (n : ℕ), a.hom t ∣ (p : W) ^ n ∧
        ∀ {B : CommAlgCat.{u} k} (b : A ⟶ B), PlusRing p B →
          b.hom t ∣ (p : B) ^ n → sp b ≫ x = sp b ≫ y

/-- Monicity tested on affinoid plus rings. -/
@[expose] def PlusMono (j : Y ⟶ X) : Prop :=
  ∀ (A : CommAlgCat.{u} k), PlusRing p A →
    ∀ (x y : Sp A ⟶ Y), x ≫ j = y ≫ j → x = y

theorem PlusMono.comp {j : Y ⟶ X} {f : Z ⟶ Y} (hj : PlusMono j) (hf : PlusMono f) :
    PlusMono (f ≫ j) :=
  fun A hA x y h => hf A hA x y (hj _ hA _ _ (by rw [assoc, assoc, h]))

theorem BoundEq.post {j : Y ⟶ X} {f : Z ⟶ Y} (hf : BoundEq f) (hj : PlusMono j) :
    BoundEq (f ≫ j) :=
  fun A W c hA x y h => hf A W hA x y (hj _ hA _ _ (by rw [assoc, assoc, h]))

theorem BoundEq.pre {j : Y ⟶ X} {f : Z ⟶ Y} (hj : BoundEq j) (hf : PlusMono f) :
    BoundEq (f ≫ j) := by
  intro A W c hA x y h a e
  obtain ⟨t, n, ht, he⟩ := hj A W hA (x ≫ f) (y ≫ f) (by rw [assoc, assoc, h])
    a (by rw [← assoc, ← assoc, e])
  exact ⟨t, n, ht, fun {B} b hB hb => hf _ hB _ _ (by rw [assoc, assoc, he b hB hb])⟩

theorem rational_mono {c : A ⟶ B} (hc : RationalChart (P := P) c) :
    PlusMono (sp c) := by
  intro R hR x y e
  obtain ⟨u, rfl⟩ := models_map_surjective hR.1 x
  obtain ⟨v, rfl⟩ := models_map_surjective hR.1 y
  rw [← sp_comp, ← sp_comp] at e
  rw [rational_ext hc hR (models_map_injective hR.1.toIsHausdorff e)]

theorem finite_boundEq {c : A ⟶ B} (hc : FiniteEtaleChart (P := P) c) :
    BoundEq (sp c) := by
  intro R W cW hR x y e a h
  obtain ⟨u, rfl⟩ := models_map_surjective hR.1 x
  obtain ⟨v, rfl⟩ := models_map_surjective hR.1 y
  rw [← sp_comp, ← sp_comp] at e h
  obtain ⟨t, n, ht, he⟩ := finite_eq_bound hc u v (models_map_injective hR.1.toIsHausdorff e)
    a (models_map_injective (cell_plus p W).1.toIsHausdorff h)
  exact ⟨t, n, ht, fun {S} b hS hb => by rw [← sp_comp, ← sp_comp, he b hS hb]⟩

theorem etale_boundEq {j : Y ⟶ X} (hj : ∀ n, AlgebraicGeometry.Etale (j.app n)) :
    BoundEq j := by
  intro R W cW _ x y e a h
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨t, ht, he⟩ := etale_near (TauCeti.IsCell.not_isUnit_p (p := p)) hj x y e a h
  exact ⟨t, 0, ht.dvd, fun {S} b _ hb => he b (isUnit_of_dvd_one (by rwa [pow_zero] at hb))⟩

theorem chart_boundEq (U : AdicEt (eta X)) : BoundEq ((adicModel X).obj U).hom := by
  obtain ⟨S, V, B, j, _, hj, a, b, c, ha, hb, hc, he⟩ := (ULift.down U.unop).property
  change BoundEq (ULift.down U.unop).obj.val
  rw [← he, sp_comp, sp_comp, assoc, assoc]
  have h : PlusMono j := fun _ _ _ _ e => open_ext hj e
  exact (BoundEq.post (finite_boundEq hb) (PlusMono.comp h (rational_mono ha))).pre
    (rational_mono hc)

theorem BoundEq.equalizes (w : Sp W ⟶ X) {V : AsSmall.{u+1} (Over X)}
    (h : BoundEq (ULift.down V).hom) : Equalizes (inclusion X) (model w) V := by
  intro U x f g he
  obtain ⟨a, ha⟩ := models_map_surjective (P := P) (S := (ULift.down U.unop).obj.obj)
    (cell_plus p W).1 x.down.left
  have h0 : sp a ≫ f.down.left = sp a ≫ g.down.left := by
    rw [ha]
    exact congrArg (fun l => l.down.left) he
  obtain ⟨t, n, ht, hd⟩ := h _ W (chart_plusRing X U) f.down.left g.down.left
    ((Over.w f.down).trans (Over.w g.down).symm) a h0
  obtain ⟨B, b, hb, hB⟩ := hasBounds U t n
  obtain ⟨z, hz, _⟩ := hb.2.2 W (cell_plus p W) a ht
  let Y : AdicEt (eta X) := op (ULift.up ⟨_, hB⟩)
  let l : Y ⟶ U := Quiver.Hom.op (ULift.up (ObjectProperty.homMk (Functor.Elements.homMk b rfl)))
  have e : sp z ≫ sp b = x.down.left := (sp_comp b z).symm.trans
    ((congrArg (fun d => sp d) hz).trans ha)
  have hy : sp z ≫ ((adicModel X).obj Y).hom = w := by
    change sp z ≫ sp b ≫ (ULift.down U.unop).obj.val = w
    let u : Sp (ULift.down U.unop).obj.obj ⟶ X := (ULift.down U.unop).obj.val
    exact (assoc (sp z) (sp b) u).symm.trans
      ((congrArg (· ≫ u) e).trans (Over.w x.down))
  exact ⟨Y, l, ULift.up (Over.homMk (sp z) hy), ULift.ext (Over.OverMorphism.ext e),
    ULift.ext (Over.OverMorphism.ext (hd b hb.1 hb.2.1))⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
