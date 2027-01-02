module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart

/-!
# Descent of chart points under local embeddings of complete cells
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

/-- Descent of points along a local embedding of complete cells. -/
@[expose] def Descends (j : Y ⟶ X) : Prop :=
  ∀ (W D : CommAlgCat.{u} k) [TauCeti.IsCell p W] [TauCeti.IsCell p D]
    (a : W ⟶ D), Function.Injective a.hom → IsLocalHom a.hom →
    ∀ (x : Sp W ⟶ X) (y : Sp D ⟶ Y), y ≫ j = sp a ≫ x →
      ∃ z : Sp W ⟶ Y, z ≫ j = x ∧ sp a ≫ z = y

theorem Descends.comp {f : Y ⟶ X} {g : Z ⟶ Y} (hf : Descends f) (hg : Descends g) :
    Descends (g ≫ f) := by
  intro W D c d a hi hl x y h
  obtain ⟨t, ht, e⟩ := hf W D a hi hl x (y ≫ g) ((assoc _ _ _).trans h)
  obtain ⟨z, hz, e1⟩ := hg W D a hi hl t y e.symm
  exact ⟨z, by rw [← assoc, hz, ht], e1⟩

theorem open_descends {j : Y ⟶ X} (hj : ∀ n, AlgebraicGeometry.IsOpenImmersion (j.app n)) :
    Descends j := by
  intro W D c d a _ hl x y h
  have : IsDomain D := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing D := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨g, hg, h1⟩ := open_near (TauCeti.IsCell.not_isUnit_p (p := p)) hj x a y h
  obtain ⟨z, he⟩ := h1 (𝟙 W) (isUnit_of_map_unit a.hom _ hg)
  have hz : z ≫ j = x := he.trans (((models P).map_id (op W) ▸
    (id_comp x)) : sp (𝟙 W) ≫ x = x)
  exact ⟨z, hz, open_ext hj (by rw [assoc, hz, h])⟩

variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem descends_algebra {f : A ⟶ B}
    (H : ∀ (W D : CommAlgCat.{u} k) [TauCeti.IsCell p W] [TauCeti.IsCell p D]
      (a : W ⟶ D), Function.Injective a.hom → IsLocalHom a.hom →
      ∀ (x : A ⟶ W) (y : B ⟶ D), f ≫ y = x ≫ a → ∃ z : B ⟶ W, f ≫ z = x ∧ z ≫ a = y) :
    Descends (sp f) := by
  intro W D c d a hi hl x y h
  obtain ⟨x, rfl⟩ := models_map_surjective (cell_plus p W).1 x
  obtain ⟨y, rfl⟩ := models_map_surjective (cell_plus p D).1 y
  rw [← sp_comp, ← sp_comp] at h
  obtain ⟨t, ht, he⟩ := H W D a hi hl x y (models_map_injective
    (cell_plus p D).1.toIsHausdorff h)
  exact ⟨sp t, by rw [← sp_comp, ht], by rw [← sp_comp, he]⟩

theorem finite_descends {f : A ⟶ B} (hf : FiniteEtaleChart (P := P) f) : Descends (sp f) := by
  apply descends_algebra
  intro W D c d a hi _ x y h
  have : IsDomain D := TauCeti.IsCell.toIsDomain (p := p)
  have : TauCeti.IsAbsolutelyIntegrallyClosed W :=
    TauCeti.IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  obtain ⟨v, hv, h1⟩ := integral_into_domain _ hf.2.1 x.hom.toRingHom y.hom.toRingHom
    a.hom.toRingHom hi (congrArg (fun t => t.hom.toRingHom) h)
  obtain ⟨z, hz, e⟩ := factor_hom f x v hv
  exact ⟨z, e, CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun (show
    a.hom.toRingHom.comp z.hom.toRingHom = y.hom.toRingHom by rw [hz, h1])))⟩

theorem reflect_dvd (a : W ⟶ D) (hi : Function.Injective a.hom) (hl : IsLocalHom a.hom)
    {x y : W} (h : a.hom x ∣ a.hom y) : x ∣ y := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  have : IsDomain D := TauCeti.IsCell.toIsDomain (p := p)
  by_cases hy : y = 0
  · exact hy ▸ dvd_zero _
  obtain hd | ⟨z, hz⟩ := ValuationRing.dvd_total x y
  · exact hd
  rw [hz, map_mul] at h
  obtain ⟨t, ht⟩ := h
  have hn : a.hom y ≠ 0 := fun e => hy (hi (e.trans (map_zero a.hom).symm))
  have hu : IsUnit (a.hom z) := isUnit_of_dvd_one
    ⟨t, mul_left_cancel₀ hn (by rw [mul_one, ← mul_assoc, ← ht])⟩
  obtain ⟨u, hu1⟩ := (show z ∣ 1 from (isUnit_of_map_unit a.hom _ hu).dvd)
  exact ⟨u, by rw [hz, mul_assoc, ← hu1, mul_one]⟩

theorem rational_descends {f : A ⟶ B} (hf : RationalChart (P := P) f) :
    Descends (sp f) := by
  apply descends_algebra
  intro W D c d a hi hl x y h
  obtain ⟨_, b, g, _, _, hd, hu⟩ := hf.2
  have hdiv (i) : x.hom g ∣ x.hom (b i) := by
    apply reflect_dvd a hi hl
    change (x ≫ a).hom g ∣ (x ≫ a).hom (b i)
    rw [← h]
    exact map_dvd y.hom (hd i)
  obtain ⟨z, hz, _⟩ := hu W (cell_plus p W) x hdiv
  exact ⟨z, hz, rational_ext hf (cell_plus p D) (by rw [← assoc, hz, h])⟩

theorem chart_descends (U : AdicEt (eta X)) : Descends ((adicModel X).obj U).hom := by
  obtain ⟨S, V, B, j, _, hj, a, b, c, ha, hb, hc, he⟩ := (ULift.down U.unop).property
  change Descends (ULift.down U.unop).obj.val
  rw [← he, sp_comp, sp_comp, assoc, assoc]
  exact Descends.comp (Descends.comp (Descends.comp (open_descends hj)
    (rational_descends ha)) (finite_descends hb)) (rational_descends hc)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
