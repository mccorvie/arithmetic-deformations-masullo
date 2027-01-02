module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeFinite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeRational
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Compatibility

/-!
# Simultaneous refinement of finite étale and rational stages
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

variable {A B C L R S T E F G : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem pair_rational {f : A ⟶ B} {g : C ⟶ L}
    (hf : RationalChart (P := P) f) (hg : RationalChart (P := P) g)
    (hR : PlusRing p R) (i : A ⟶ R) (j : C ⟶ R) (z : R ⟶ W)
    (x : B ⟶ W) (y : L ⟶ W) (hx : f ≫ x = i ≫ z) (hy : g ≫ y = j ≫ z) :
    ∃ (E : CommAlgCat.{u} k) (u : R ⟶ E) (v : B ⟶ E) (l : L ⟶ E) (w : E ⟶ W),
      RationalChart (P := P) u ∧ f ≫ v = i ≫ u ∧ g ≫ l = j ≫ u ∧
      u ≫ w = z ∧ v ≫ w = x ∧ l ≫ w = y := by
  obtain ⟨D, a, b, t, ha, hb, ht, he⟩ := rational_change (rationalChart_id P R hR)
    hf i z x hx
  rw [id_comp] at ha
  have h1 : g ≫ y = (j ≫ a) ≫ t := by rw [assoc, ht, hy]
  obtain ⟨E, u, v, s, hu, hv, hs, hv1⟩ := rational_change ha hg (j ≫ a) t y h1
  exact ⟨E, a ≫ u, b ≫ u, v, s, hu, by rw [← assoc, hb, assoc],
    hv.trans (assoc _ _ _), by rw [assoc, hs, ht], by rw [assoc, hs, he], hv1⟩

theorem pair_finite {f : A ⟶ B} {g : C ⟶ L}
    (hf : FiniteEtaleChart (P := P) f) (hg : FiniteEtaleChart (P := P) g)
    (hR : PlusRing p R) (i : A ⟶ R) (j : C ⟶ R) (z : R ⟶ W)
    (x : B ⟶ W) (y : L ⟶ W) (hx : f ≫ x = i ≫ z) (hy : g ≫ y = j ≫ z) :
    ∃ (E : CommAlgCat.{u} k) (u : R ⟶ E) (v : B ⟶ E) (l : L ⟶ E) (w : E ⟶ W),
      FiniteEtaleChart (P := P) u ∧ f ≫ v = i ≫ u ∧ g ≫ l = j ≫ u ∧
      u ≫ w = z ∧ v ≫ w = x ∧ l ≫ w = y := by
  obtain ⟨D, a, b, t, ha, hb, ht, he⟩ := finite_change hf hR i z x hx
  have h1 : g ≫ y = (j ≫ a) ≫ t := by rw [assoc, ht, hy]
  obtain ⟨E, u, v, s, hu, hv, hs, hv1⟩ := finite_change hg ha.1 (j ≫ a) t y h1
  exact ⟨E, a ≫ u, b ≫ u, v, s, finite_comp ha hu, by rw [← assoc, hb, assoc],
    hv.trans (assoc _ _ _), by rw [assoc, hs, ht], by rw [assoc, hs, he], hv1⟩

theorem pair_tail {f : A ⟶ B} {g : C ⟶ L} {b : B ⟶ S} {c : L ⟶ T}
    (hf : FiniteEtaleChart (P := P) f) (hg : FiniteEtaleChart (P := P) g)
    (hb : RationalChart (P := P) b) (hc : RationalChart (P := P) c)
    (hR : PlusRing p R) (i : A ⟶ R) (j : C ⟶ R) (z : R ⟶ W)
    (x : S ⟶ W) (y : T ⟶ W) (hx : f ≫ b ≫ x = i ≫ z) (hy : g ≫ c ≫ y = j ≫ z) :
    ∃ (D E : CommAlgCat.{u} k) (a : R ⟶ D) (u : D ⟶ E) (v : S ⟶ E) (l : T ⟶ E) (w : E ⟶ W),
      FiniteEtaleChart (P := P) a ∧ RationalChart (P := P) u ∧
      f ≫ b ≫ v = i ≫ a ≫ u ∧ g ≫ c ≫ l = j ≫ a ≫ u ∧ v ≫ w = x ∧ l ≫ w = y := by
  obtain ⟨D, a, d, e, t, ha, hd, he, _, h1, h2⟩ :=
    pair_finite hf hg hR i j z (b ≫ x) (c ≫ y) hx hy
  obtain ⟨E, u, v, l, w, hu, hv, hl, _, h3, h4⟩ :=
    pair_rational hb hc ha.1 d e t x y h1.symm h2.symm
  exact ⟨D, E, a, u, v, l, w, ha, hu, by rw [hv, ← assoc, hd, assoc],
    by rw [hl, ← assoc, he, assoc], h3, h4⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
