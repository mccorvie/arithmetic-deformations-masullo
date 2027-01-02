module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicRefine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsRational

/-!
# Common pointed refinements of rational charts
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

variable {L : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem refine_bound {c : A ⟶ B} (hc : RationalChart (P := P) c)
    (x : B ⟶ W) {g : B} {n : ℕ} (hg : x.hom g ∣ (p : W) ^ n) :
    ∃ (D : CommAlgCat.{u} k) (b : B ⟶ D) (z : D ⟶ W),
      RationalChart (P := P) (c ≫ b) ∧ b ≫ z = x ∧ b.hom g ∣ (p : D) ^ n := by
  obtain ⟨D, b, hb⟩ := exists_bound (P := P) g n
  obtain ⟨z, hz, _⟩ := hb.2.2 W (cell_plus p W) x hg
  exact ⟨D, b, z, rational_comp_arbitrary_bound hc hb, hz, hb.2.1⟩

theorem refine_div {c : A ⟶ B} (hc : RationalChart (P := P) c)
    (x : B ⟶ W) {g t : B} {n : ℕ} (hg : g ∣ (p : B) ^ n) (ht : x.hom g ∣ x.hom t) :
    ∃ (D : CommAlgCat.{u} k) (b : B ⟶ D) (z : D ⟶ W),
      RationalChart (P := P) (c ≫ b) ∧ b ≫ z = x ∧ b.hom g ∣ b.hom t := by
  obtain ⟨D, b, y, hb, hd, hy⟩ := rational_inequality hc (cell_plus p W) x.hom.toRingHom
    (b := t) hg ht
  obtain ⟨z, _, hz⟩ := factor_hom b x y hy
  exact ⟨D, b, z, hb, hz, hd⟩

theorem refine_all {c : A ⟶ B} (hc : RationalChart (P := P) c) (x : B ⟶ W)
    {g : B} {n m : ℕ} (hg : g ∣ (p : B) ^ n) (t : Fin m → B)
    (ht : ∀ i, x.hom g ∣ x.hom (t i)) (s : Finset (Fin m)) :
    ∃ (D : CommAlgCat.{u} k) (b : B ⟶ D) (z : D ⟶ W),
      RationalChart (P := P) (c ≫ b) ∧ b ≫ z = x ∧ ∀ i ∈ s, b.hom g ∣ b.hom (t i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨B, 𝟙 B, x, by rwa [comp_id], id_comp _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨D, b, z, hb, hz, hd⟩ := ih
    have hg1 : b.hom g ∣ (p : D) ^ n := by
      simpa only [map_pow, map_natCast] using map_dvd b.hom hg
    have ht1 : z.hom (b.hom g) ∣ z.hom (b.hom (t i)) := by
      change (b ≫ z).hom g ∣ (b ≫ z).hom (t i)
      rw [hz]
      exact ht i
    obtain ⟨E, v, w, hv, hw, he⟩ := refine_div hb z hg1 ht1
    refine ⟨E, b ≫ v, w, by rwa [← assoc], by rw [assoc, hw, hz], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact he
    · exact map_dvd v.hom (hd _ hj)

theorem rational_change {c : A ⟶ B} {f : C ⟶ L}
    (hc : RationalChart (P := P) c) (hf : RationalChart (P := P) f)
    (i : C ⟶ B) (x : B ⟶ W) (y : L ⟶ W) (h : f ≫ y = i ≫ x) :
    ∃ (E : CommAlgCat.{u} k) (b : B ⟶ E) (j : L ⟶ E) (z : E ⟶ W),
      RationalChart (P := P) (c ≫ b) ∧ f ≫ j = i ≫ b ∧ b ≫ z = x ∧ j ≫ z = y := by
  obtain ⟨m, t, g, n, hn, hd, hu⟩ := hf.2
  have hg : x.hom (i.hom g) ∣ (p : W) ^ n := by
    change (i ≫ x).hom g ∣ _
    rw [← h]
    change y.hom (f.hom g) ∣ _
    simpa only [map_pow, map_natCast] using map_dvd y.hom (rational_denominator hn hd)
  obtain ⟨D, b, z, hb, hz, hg1⟩ := refine_bound hc x hg
  have ht (l) : z.hom (b.hom (i.hom g)) ∣ z.hom (b.hom (i.hom (t l))) := by
    change (i ≫ b ≫ z).hom g ∣ (i ≫ b ≫ z).hom (t l)
    rw [hz, ← h]
    exact map_dvd y.hom (hd l)
  obtain ⟨E, v, w, hv, hw, he⟩ := refine_all hb z hg1
    (fun l => b.hom (i.hom (t l))) ht Finset.univ
  obtain ⟨j, hj, _⟩ := hu E hv.1 (i ≫ b ≫ v) (fun l => he l (Finset.mem_univ l))
  refine ⟨E, b ≫ v, j, w, by rwa [← assoc], hj, by rw [assoc, hw, hz],
    rational_ext hf (cell_plus p W) ?_⟩
  rw [← assoc, hj, assoc, assoc, hw, hz, h]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
