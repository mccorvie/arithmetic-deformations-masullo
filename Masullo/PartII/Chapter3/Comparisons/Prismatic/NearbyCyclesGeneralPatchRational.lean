module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPatchRings

/-!
# Rational inequalities on a neighbourhood of a germ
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
variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem rational_ext {f : A ⟶ B} (h : RationalChart (P := P) f) (hc : PlusRing p C)
    {x y : B ⟶ C} (he : f ≫ x = f ≫ y) : x = y := by
  obtain ⟨_, _, _, _, _, _, hd, hu⟩ := h
  exact (hu C hc (f ≫ y) (fun i => map_dvd y.hom (hd i))).unique he rfl

theorem rational_denominator {f : A ⟶ B} {n l : ℕ} {g : A} {a : Fin n → A}
    (hk : (p : A) ^ l ∈ Ideal.span (insert g (Set.range a)))
    (hd : ∀ i, f.hom g ∣ f.hom (a i)) : f.hom g ∣ (p : B) ^ l := by
  have h : Ideal.span (insert g (Set.range a)) ≤ (Ideal.span {f.hom g}).comap f.hom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    · exact Ideal.mem_span_singleton.mpr (hd i)
  simpa only [Ideal.mem_comap, Ideal.mem_span_singleton, map_pow, map_natCast] using h hk

theorem rational_spreads {f : A ⟶ B} (h : RationalChart (P := P) f) : Spreads (sp f) := by
  apply spreads_algebra
  intro ι T c U W hW a ha x y e
  obtain ⟨n, b, g, l, hl, hd, hu⟩ := h.2
  have hne : a.hom (x.hom g) ≠ 0 := by
    have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
    have hdv : a.hom (x.hom g) ∣ (p : W) ^ l := by
      have e1 : a.hom (x.hom g) = y.hom (f.hom g) := congrArg (fun t => t.hom g) e.symm
      rw [e1]
      simpa only [map_pow, map_natCast] using map_dvd y.hom (rational_denominator hl hd)
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero l (TauCeti.IsCell.p_ne_zero (p := p))) hdv
  have ev (j : Fin n) : ∀ᶠ i in U,
      ((x.hom g : ∀ i, T i) i) ∣ ((x.hom (b j) : ∀ i, T i) i) := by
    apply ha.dvd (x := x.hom g) (y := x.hom (b j)) hne
    change (x ≫ a).hom g ∣ (x ≫ a).hom (b j)
    rw [← e]
    exact map_dvd y.hom (hd j)
  let s := {i | ∀ j, (x.hom g : ∀ i, T i) i ∣ (x.hom (b j) : ∀ i, T i) i}
  have hs : s ∈ U := eventually_all.mpr ev
  have hdiv (j : Fin n) : (x ≫ proj T s).hom g ∣ (x ≫ proj T s).hom (b j) := by
    choose z hz using fun i : s => i.property j
    exact ⟨z, funext hz⟩
  obtain ⟨t, ht, _⟩ := hu _ (part_plus T s) _ hdiv
  refine ⟨s, hs, t, ht, fun r hr => rational_ext h (cell_plus p W) ?_⟩
  rw [← assoc, ht, assoc, hr, e]

theorem rational_separates {f : A ⟶ B} (h : RationalChart (P := P) f) : Separates (sp f) := by
  apply separates_algebra
  intro ι T c U W hW a ha x y e _
  exact ⟨Set.univ, univ_mem, by rw [rational_ext h (family_plus T) e]⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
