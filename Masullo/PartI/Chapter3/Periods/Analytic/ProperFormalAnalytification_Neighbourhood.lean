module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_AtlasMap
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Affine
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Valuative
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# From a valued point to an affinoid neighbourhood

A lift of the field point through an affine open spreads out after
inverting one function. Its non-vanishing is open on Spa. Finitely many
integrality conditions can then be imposed by one rational localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

/-- Contravariance of Spec on unbundled rings. -/
@[expose] def sp (a : A →+* R) : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom a)

theorem sp_comp (a : R →+* S) (b : A →+* R) : sp (a.comp b) = sp a ≫ sp b :=
  AlgebraicGeometry.Spec.map_comp (CommRingCat.ofHom b) (CommRingCat.ofHom a)

theorem sp_inj : Function.Injective (sp (A := A) (R := R)) :=
  fun _ _ h => congrArg CommRingCat.Hom.hom (AlgebraicGeometry.Spec.map_injective h)

variable {Y : Scheme.{0}} {F : Type} [Field F] {B : Test}

private theorem spread (a : Spec (CommRingCat.of R) ⟶ Y)
    (j : Spec (CommRingCat.of A) ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j]
    (ρ : R →+* F) (t : A →+* F) (e : sp ρ ≫ a = sp t ≫ j) :
    ∃ (s : R) (_ : IsUnit (ρ s)) (l : A →+* Localization.Away s),
      sp l ≫ j = sp (algebraMap R (Localization.Away s)) ≫ a := by
  let x := IsLocalRing.closedPoint F
  have hx : sp ρ x ∈ a ⁻¹' Set.range j :=
    ⟨sp t x, congrArg (fun f : Spec (CommRingCat.of F) ⟶ Y => f x) e.symm⟩
  obtain ⟨_, ⟨s, rfl⟩, hs, hu⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hx (j.isOpenEmbedding.isOpen_range.preimage a.continuous)
  have hn : IsUnit (ρ s) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (PrimeSpectrum.mem_basicOpen s _).mp hs
    change ρ s ∈ (IsLocalRing.closedPoint F).asIdeal
    rw [h]
    exact Ideal.zero_mem _
  let g := sp (algebraMap R (Localization.Away s))
  have hsub : Set.range (g ≫ a) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    apply hu
    change g y ∈ PrimeSpectrum.basicOpen s
    rw [← Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R)]
    exact ⟨y, rfl⟩
  obtain ⟨l, hl⟩ := AlgebraicGeometry.Spec.map_surjective
    (AlgebraicGeometry.IsOpenImmersion.lift j (g ≫ a) hsub)
  exact ⟨s, hn, l.hom, (congrArg (fun u => u ≫ j) hl).trans
    (AlgebraicGeometry.IsOpenImmersion.lift_fac j _ hsub)⟩

private theorem invertNear (x : B.space.obj) (s : B.R)
    (hs : s ∉ (B.valuations x).val.supp) :
    ∃ (C : Test) (u : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsUnit ((Test.pull u).toRingHom s) := by
  obtain ⟨C, u, hu, hx, hr⟩ := Local.near B.space.property
    ((isOpen_setOf_notMem_supp B.pair.plus s).preimage B.valuations.continuous) (x := x) hs
  let f : C.space ⟶ B.space := ObjectProperty.homMk u
  refine ⟨C, f, hu, hx, (isUnit_iff_forall_mem_spa_notMem_supp C.pair.plus
    C.pair.isRingOfIntegralElements _).mpr ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := C.valuations.surjective ⟨v, hv⟩
  have hh : s ∉ (B.valuations (f.hom.base y)).val.supp := hr ⟨y, rfl⟩
  rw [Test.valuations_apply, hy, Pair.Hom.spaComap_val, supp_comap] at hh
  exact hh

/-- An affine open lift at a valued field point, with finitely many bounded
functions, extends to an affinoid neighbourhood with the same bounds. -/
theorem liftNear (x : B.space.obj) (a : Spec (CommRingCat.of B.R) ⟶ Y)
    (j : Spec (CommRingCat.of A) ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j]
    (ρ : B.R →+* F) (w : Spv F) (hw : comap ρ w = (B.valuations x).val)
    (t : A →+* F) (e : sp ρ ≫ a = sp t ≫ j)
    {d : ℕ} (z : Fin d → A) (hz : ∀ i, w.toValuativeRel.vle (t (z i)) 1) :
    ∃ (C : Test) (u : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ ∃ φ : A →+* C.R,
      sp φ ≫ j = sp (Test.pull u).toRingHom ≫ a ∧ ∀ i, φ (z i) ∈ C.pair.plus := by
  obtain ⟨s, hs, l, hl⟩ := spread a j ρ t e
  have hn : s ∉ (B.valuations x).val.supp := by
    rw [← hw, supp_comap]
    exact fun h => (inferInstance : w.supp.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ h hs)
  obtain ⟨C, u, hu, ⟨y, rfl⟩, hb⟩ := invertNear x s hn
  let D := Localization.Away s
  let b : D →+* C.R := IsLocalization.Away.lift s hb
  let r : D →+* F := IsLocalization.Away.lift s hs
  have hb' : b.comp (algebraMap B.R D) = (Test.pull u).toRingHom :=
    RingHom.ext (IsLocalization.Away.lift_eq s hb)
  have hr : r.comp (algebraMap B.R D) = ρ := RingHom.ext (IsLocalization.Away.lift_eq s hs)
  have hφ : sp (b.comp l) ≫ j = sp (Test.pull u).toRingHom ≫ a := by
    rw [sp_comp, Category.assoc, hl, ← Category.assoc, ← sp_comp, hb']
  have ht : r.comp l = t := by
    apply sp_inj
    rw [← cancel_mono j, sp_comp, Category.assoc, hl, ← Category.assoc, ← sp_comp, hr, e]
  have hv : comap b (C.valuations y).val = comap r w := by
    apply localization_comap_injective (Submonoid.powers s) D
    rw [← Function.comp_apply (f := comap (algebraMap B.R D)) (g := comap b),
      ← Function.comp_apply (f := comap (algebraMap B.R D)) (g := comap r),
      ← comap_comp, ← comap_comp, hb', hr, hw, Test.valuations_apply, Pair.Hom.spaComap_val]
  let q := fun i => (b.comp l) (z i)
  obtain ⟨L, k, hk, hL⟩ := Test.locus_affinoid (C := C) q
  have hy : y ∈ Set.range k.hom.base := by
    rw [hL, Test.mem_locus]
    intro i
    have hi := hz i
    rw [← ht, RingHom.comp_apply] at hi
    have h : (comap b (C.valuations y).val).toValuativeRel.vle (l (z i)) 1 := by
      rw [hv, comap_vle, map_one]
      exact hi
    rw [comap_vle, map_one] at h
    exact h
  obtain ⟨p, hp⟩ := hy
  refine ⟨L, k ≫ u, ?_, ⟨p, ?_⟩, (Test.pull k).toRingHom.comp (b.comp l), ?_,
    (Test.range_subset_locus q k).mp hL.le⟩
  · change IsOpenImmersion (k.hom ≫ u.hom)
    infer_instance
  · exact congrArg u.hom.base hp
  · rw [sp_comp, Category.assoc, hφ, Test.pull_comp, Pair.Hom.toRingHom_comp, sp_comp,
      Category.assoc]

end Masullo.Foundations.PrismaticSite.Analytification
