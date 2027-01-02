module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralScaled
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCellCharts

/-!
# Realization of a distinguished root and the inverted denominator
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

open Polynomial

/-- A rational neighbourhood on which the specified quotient is integral. -/
theorem divide_point (hD : PlusRing p D) (z : D ⟶ W) (u : W) {h r : D} {m : ℕ}
    (hd : h ∣ (p : D) ^ m) (hn : z.hom h ≠ 0) (hr : z.hom r = z.hom h * u) :
    ∃ (E : CommAlgCat.{u} k) (g : D ⟶ E) (v : E ⟶ W) (t : E),
      RationalChart (P := P) g ∧ g ≫ v = z ∧ v.hom t = u := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  obtain ⟨E, g, v, hg, hv, t, ht⟩ := refine_div (rationalChart_id P D hD)
    z (t := r) hd ⟨u, hr⟩
  rw [id_comp] at hg
  have hz (a : D) : v.hom (g.hom a) = z.hom a := congrArg (fun f => f.hom a) hv
  have he := congrArg v.hom ht
  rw [map_mul, hz, hz, hr] at he
  exact ⟨E, g, v, t, hg, hv, mul_left_cancel₀ hn he.symm⟩

theorem realize_element (x : A ⟶ W) (u : W) {F : A[X]}
    (hm : F.Monic) (he : F.eval₂ x.hom.toRingHom u = 0) :
    ∃ (R D E : CommAlgCat.{u} k) (a : A ⟶ R) (b : R ⟶ D) (c : D ⟶ E) (z : E ⟶ W) (t : E),
      RationalChart (P := P) a ∧ FiniteEtaleChart (P := P) b ∧ RationalChart (P := P) c ∧
      (a ≫ b ≫ c) ≫ z = x ∧ z.hom t = u := by
  obtain ⟨B, v, y, hv, hy⟩ := initial_rational x
  have hy1 : y.hom.toRingHom.comp v.hom.toRingHom = x.hom.toRingHom :=
    congrArg (fun f => f.hom.toRingHom) hy
  obtain ⟨R, D, i, b, w, h, r, m, hi, hb, hw, h1, h2, h3⟩ :=
    scaled_root hv y u (hm.map v.hom.toRingHom) (by rw [eval₂_map, hy1, he])
  obtain ⟨E, c, z, t, hc, hz, ht⟩ := divide_point hb.1 w u h1 h2 h3
  refine ⟨R, D, E, v ≫ i, b, c, z, t, hi, hb, hc, ?_, ht⟩
  rw [assoc, assoc, assoc, hz, hw, hy]

theorem impose_mod {c : D ⟶ E} (hc : RationalChart (P := P) c) (z : E ⟶ W) (v w : E)
    (hv : (p : W) ∣ z.hom v) (hw : IsUnit (z.hom w)) :
    ∃ (L : CommAlgCat.{u} k) (q : E ⟶ L) (s : L ⟶ W), RationalChart (P := P) (c ≫ q) ∧
      q ≫ s = z ∧ (p : L) ∣ q.hom v ∧ IsUnit (q.hom w) := by
  obtain ⟨R, a, y, ha, hy, h1⟩ := refine_div hc z (g := (p : E)) (t := v) (n := 1)
    (by rw [pow_one]) (by rwa [map_natCast])
  have h2 : y.hom (a.hom w) = z.hom w := congrArg (fun f => f.hom w) hy
  obtain ⟨L, b, s, hb, hs, h3⟩ := refine_bound ha y (g := a.hom w) (n := 0)
    (by rw [h2]; exact hw.dvd)
  refine ⟨L, a ≫ b, s, by rwa [← assoc], by rw [assoc, hs, hy], ?_,
    isUnit_of_dvd_one (by rw [pow_zero] at h3; exact h3)⟩
  change (p : L) ∣ b.hom (a.hom v)
  simpa only [map_natCast] using map_dvd b.hom h1

theorem realize_equation (x : A ⟶ W) (u : W) {F G : A[X]}
    (hm : F.Monic) (he : F.eval₂ x.hom.toRingHom u = 0) (hu : IsUnit (G.eval₂ x.hom.toRingHom u)) :
    ∃ (R D E : CommAlgCat.{u} k) (a : A ⟶ R) (b : R ⟶ D) (c : D ⟶ E) (z : E ⟶ W) (t : E),
      RationalChart (P := P) a ∧ FiniteEtaleChart (P := P) b ∧ RationalChart (P := P) c ∧
      (a ≫ b ≫ c) ≫ z = x ∧ z.hom t = u ∧
      (p : E) ∣ F.eval₂ (a ≫ b ≫ c).hom.toRingHom t ∧
      IsUnit (G.eval₂ (a ≫ b ≫ c).hom.toRingHom t) := by
  obtain ⟨R, D, E, a, b, c, z, t, ha, hb, hc, hz, ht⟩ := realize_element x u hm he
  let j := (a ≫ b ≫ c).hom.toRingHom
  have h0 : z.hom.toRingHom.comp j = x.hom.toRingHom := congrArg (fun f => f.hom.toRingHom) hz
  have eq (H : A[X]) : z.hom (H.eval₂ j t) = H.eval₂ x.hom.toRingHom u :=
    (hom_eval₂ H j z.hom.toRingHom t).trans (by rw [h0]; exact congrArg (fun v => H.eval₂ x.hom.toRingHom v) ht)
  obtain ⟨L, q, s, hq, hs, h1, h2⟩ := impose_mod hc z (F.eval₂ j t) (G.eval₂ j t)
    (by rw [eq, he]; exact dvd_zero _) (by rw [eq]; exact hu)
  have hv : (a ≫ b ≫ c ≫ q).hom.toRingHom = q.hom.toRingHom.comp j :=
    congrArg (fun l => l.hom.toRingHom) (by rw [assoc, assoc] : a ≫ b ≫ c ≫ q = (a ≫ b ≫ c) ≫ q)
  refine ⟨R, D, L, a, b, c ≫ q, s, q.hom t, ha, hb, hq, ?_, ?_, ?_, ?_⟩
  · rw [assoc, assoc, assoc, hs, ← assoc b, ← assoc, hz]
  · exact (congrArg (fun l => l.hom t) hs).trans ht
  · rw [hv]
    exact Eq.mp (congrArg (fun v => (p : L) ∣ v) (hom_eval₂ F j q.hom.toRingHom t)) h1
  · rw [hv]
    exact Eq.mp (congrArg IsUnit (hom_eval₂ G j q.hom.toRingHom t)) h2

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
