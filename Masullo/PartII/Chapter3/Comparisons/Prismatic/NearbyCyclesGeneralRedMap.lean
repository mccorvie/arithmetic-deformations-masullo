module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Special fibres and their maps on complete cell points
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

open AlgebraicGeometry

local notation:max "res" D:arg => D ⧸ levelIdeal D 0
local notation:max "red" D:arg => Ideal.Quotient.mk (levelIdeal D 0)

theorem red_zero (t : A) : red A t = 0 ↔ (p : A) ∣ t := by
  rw [Ideal.Quotient.eq_zero_iff_mem, levelIdeal_eq, zero_add, pow_one, Ideal.mem_span_singleton]

theorem red_local (W : CommAlgCat.{u} k) [TauCeti.IsCell p W] :
    IsLocalRing (res W) ∧ IsLocalHom (red W) := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  have : Nontrivial (res W) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [levelIdeal_eq, zero_add, pow_one, Ne, Ideal.span_singleton_eq_top]
    exact TauCeti.IsCell.not_isUnit_p (p := p)
  exact ⟨IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective,
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective⟩

/-- The induced map on special fibres. -/
@[expose] def redMap (f : A ⟶ B) : res A →+* res B :=
  Ideal.Quotient.lift _ ((red B).comp f.hom.toRingHom) fun t ht => by
    have h : (p : A) ∣ t := (red_zero t).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ht)
    apply (red_zero (A := B) (f.hom t)).mpr
    simpa only [map_natCast] using map_dvd f.hom h

theorem redMap_comp_red (f : A ⟶ B) :
    (redMap f).comp (red A) = (red B).comp f.hom.toRingHom := rfl

theorem redMap_apply (f : A ⟶ B) (x : A) : redMap f (red A x) = red B (f.hom x) := rfl

theorem redMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    redMap (f ≫ g) = (redMap g).comp (redMap f) := by
  apply RingHom.ext
  intro t
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
  rfl

@[reassoc] theorem levelPoint_redMap (f : A ⟶ B) :
    Spec.map (CommRingCat.ofHom (redMap f)) ≫ (levelPoint A 0).hom =
      (levelPoint B 0).hom ≫ (sp f).app 0 := by
  have hm : Mono (modelFst A 0) := by
    have : IsClosedImmersion (baseMap P 0) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    exact inferInstanceAs (Mono (pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) (baseMap P 0)))
  apply (cancel_mono (modelFst A 0)).mp
  rw [assoc, assoc, levelPoint_fst, ← levelMap_spec, levelMap_map, ← redMap_comp_red]
  exact (Spec.map_comp (CommRingCat.ofHom (red A)) (CommRingCat.ofHom (redMap f))).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
