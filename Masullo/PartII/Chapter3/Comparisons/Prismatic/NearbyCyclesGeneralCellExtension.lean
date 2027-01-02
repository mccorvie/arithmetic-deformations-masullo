module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCellMaps
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Extension of separated valuation points to complete cells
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

open TauCeti

private theorem separated_injective {L M : Type u} [CommRing L] [CommRing M] [IsDomain L]
    [ValuationRing L] [IsDomain M] [IsHausdorff (Ideal.span {(p : L)}) L]
    (f : L →+* M) (hp : f p ≠ 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro t ht
  by_contra hne
  obtain ⟨n, y, hy⟩ := PreValuationRing.exists_dvd_pow_of_isHausdorff (ϖ := (p : L)) hne
  exact pow_ne_zero n hp (by rw [← map_pow, hy, map_mul, ht, zero_mul])

/-- A lift of a chart point in a separated extension gives one in a complete cell. -/
theorem extend_point {L : Type u} [CommRing L] [IsDomain L] [ValuationRing L]
    [IsHausdorff (Ideal.span {(p : L)}) L] (f : A ⟶ B) (x : A ⟶ W)
    (e : W →+* L) (y : B →+* L) (hi : Function.Injective e) (hl : IsLocalHom e)
    (he : y.comp f.hom.toRingHom = e.comp x.hom.toRingHom) :
    ∃ (D : CommAlgCat.{u} k) (_ : IsCell p D) (a : W ⟶ D) (z : B ⟶ D),
      Function.Injective a.hom ∧ IsLocalHom a.hom ∧ f ≫ z = x ≫ a := by
  have hn : (p : L) ≠ 0 := by
    rw [← map_natCast e, ← map_zero e]
    exact hi.ne (IsCell.p_ne_zero (p := p))
  have hu : ¬IsUnit (p : L) := fun h => IsCell.not_isUnit_p (p := p)
    (isUnit_of_map_unit e (p : W) (by rwa [map_natCast]))
  obtain ⟨R, c, d, v, hR, t, hc, ht, htL⟩ :=
    exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn) hu
  have hj := separated_injective (p := p) t ht
  rw [map_natCast] at hc ht
  have cell : IsCell p R := { p_ne_zero := ht }
  let := ((t.comp e).comp (algebraMap k W)).toAlgebra
  let a : W ⟶ CommAlgCat.of k R := CommAlgCat.ofHom { t.comp e with commutes' := fun _ => rfl }
  have eq : (t.comp y).comp f.hom.toRingHom = (x ≫ a).hom.toRingHom :=
    (RingHom.comp_assoc _ _ _).trans (congrArg (t.comp ·) he)
  obtain ⟨z, _, hz⟩ := factor_hom f (x ≫ a) (t.comp y) eq
  exact ⟨_, cell, a, z, hj.comp hi, ⟨fun r h => hl.map_nonunit _ (htL.map_nonunit _ h)⟩, hz⟩

theorem cell_cancel (a : W ⟶ D) (hi : Function.Injective a.hom)
    {x y : Sp W ⟶ Sp A} (h : sp a ≫ x = sp a ≫ y) : x = y := by
  obtain ⟨u, rfl⟩ := models_map_surjective (cell_plus p W).1 x
  obtain ⟨v, rfl⟩ := models_map_surjective (cell_plus p W).1 y
  rw [← sp_comp, ← sp_comp] at h
  have hv := models_map_injective (cell_plus p D).1.toIsHausdorff h
  have e : u = v := CommAlgCat.hom_ext (AlgHom.ext fun t =>
    hi (congrArg (fun l => l.hom t) hv))
  rw [e]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
