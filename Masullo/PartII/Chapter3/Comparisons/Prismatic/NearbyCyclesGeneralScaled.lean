module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeRational
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicEtalePolynomial
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicProduct
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Compatibility
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Realizing an integral algebraic point in the analytic basis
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

open Polynomial

private theorem monic_algebraic {R L Ω : Type u} [CommRing R] [CommRing L] [Field Ω]
    [Algebra L Ω] (x : R →+* L) (u : L) {H : R[X]} (hm : H.Monic) (h : H.eval₂ x u = 0) :
    IsAlgebraic (Subfield.closure (Set.range ((algebraMap L Ω).comp x))) (algebraMap L Ω u) := by
  let f := (algebraMap L Ω).comp x
  let K := Subfield.closure (Set.range f)
  let g : R →+* K := f.codRestrict K (fun r => Subfield.subset_closure ⟨r, rfl⟩)
  refine ⟨H.map g, (hm.map g).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map]
  exact (hom_eval₂ H x (algebraMap L Ω) u).symm.trans (by rw [h, map_zero])

theorem cell_charZero (p : ℕ) [Fact p.Prime] (W : Type u) [CommRing W] [TauCeti.IsCell p W] :
    CharZero W := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  rcases CharP.exists' W with h | ⟨q, hq, _⟩
  · exact h
  · have hn := TauCeti.IsCell.not_isUnit_p (p := p) (V := W)
    exact (hn ((CharP.isUnit_natCast_iff hq.out).mpr (fun h =>
      TauCeti.IsCell.p_ne_zero (p := p) ((CharP.cast_eq_zero_iff W q p).mpr h)))).elim

/-- Adjoin a scaled root in a finite étale chart after rational restriction. -/
theorem scaled_root {a : A ⟶ B} (ha : RationalChart (P := P) a)
    (x : B ⟶ W) (u : W) {F : B[X]} (hm : F.Monic) (he : F.eval₂ x.hom.toRingHom u = 0) :
    ∃ (R D : CommAlgCat.{u} k) (i : B ⟶ R) (f : R ⟶ D) (z : D ⟶ W)
      (h r : D) (m : ℕ), RationalChart (P := P) (a ≫ i) ∧ FiniteEtaleChart (P := P) f ∧
      i ≫ f ≫ z = x ∧ h ∣ (p : D) ^ m ∧ z.hom h ≠ 0 ∧ z.hom r = z.hom h * u := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  have : CharZero W := cell_charZero p W
  have : IsAdicComplete (Ideal.span {(p : W)}) W := (cell_plus p W).1
  obtain ⟨d, H, s, M, L, hd, hH, hr, _, hs, hbez⟩ :=
    exists_monic_scaled_root_bezout (Ω := FractionRing W) x.hom.toRingHom u
      (monic_algebraic _ u hm he)
  have hds : x.hom (d * s) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd hs
  obtain ⟨m, hdiv⟩ := TauCeti.PreValuationRing.exists_dvd_pow_of_isHausdorff
    (ϖ := (p : W)) hds
  obtain ⟨R, i, hi⟩ := exists_bound (P := P) (d * s) m
  obtain ⟨y, hy, _⟩ := hi.2.2 W (cell_plus p W) x hdiv
  have h := hi.2.1
  rw [map_mul] at h
  have hu : IsUnit (algebraMap R (Localization.Away (p : R)) (i.hom s)) :=
    (IsLocalization.Away.algebraMap_isUnit_iff _).mpr ⟨m, (dvd_mul_left _ _).trans h⟩
  have hy1 : y.hom.toRingHom.comp i.hom.toRingHom = x.hom.toRingHom :=
    congrArg (fun l => l.hom.toRingHom) hy
  obtain ⟨D, f, _, t, r, hf, _, _, ht, htr⟩ := finiteEtale_product
    (finiteEtaleChart_id P B ha.1) i hi.1 y.hom.toRingHom x.hom.toRingHom hy1.symm
    (TauCeti.IsCell.p_ne_zero (p := p)) hH hbez hu (x.hom d * u) (by rw [hy1]; exact hr)
  obtain ⟨z, hz, hz1⟩ := factor_hom f y t ht
  have eq : i ≫ f ≫ z = x := by rw [hz1, hy]
  have hfd := map_dvd f.hom (show i.hom d ∣ (p : R) ^ m from (dvd_mul_right _ _).trans h)
  rw [map_pow, map_natCast] at hfd
  have hzd : z.hom (f.hom (i.hom d)) = x.hom d := congrArg (fun l => l.hom d) eq
  exact ⟨R, D, i, f, z, f.hom (i.hom d), r, m, rational_comp_arbitrary_bound ha hi,
    hf, eq, hfd, hzd ▸ hd, by rw [hzd]; exact (RingHom.congr_fun hz r).trans htr⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
