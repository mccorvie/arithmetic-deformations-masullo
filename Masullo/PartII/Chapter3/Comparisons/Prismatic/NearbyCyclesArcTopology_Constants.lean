module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Families
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Completion
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion

/-!
# Locally constant functions become constant on a finite punctured arc cover

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

Let `f` be a locally constant function on `Spec (R^[1/p])`. It takes finitely many values, and each
value `a` corresponds to an idempotent `e` of `R^[1/p]`. The image of `R^` in the factor of
`R^[1/p]` cut out by `e` is a ring `S` on whose punctured completion `f` is constant with value `a`.
These rings form a finite punctured arc cover of `R`. The idempotents need not lie in `R^`, so this
cover is not a decomposition of `Spec R^`. If `R^[1/p]` is zero the family is empty.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory PrimeSpectrum
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u v

variable {p : ℕ}

section Complete

variable {R : CommRingCat.{u}} [IsAdicComplete (Ideal.span {(p : R)}) R]

private theorem exists_numerator (b : (Big.punctured p).obj R) :
    ∃ (n : ℕ) (x : R), ((Big.toPunctured p).app R).hom x = (p : (Big.punctured p).obj R) ^ n * b := by
  obtain ⟨i, hi⟩ := Big.punctured_complete p R
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (p : R) (i.symm b)
  refine ⟨n, x, ?_⟩
  rw [← hi, ← hx, map_mul, RingEquiv.apply_symm_apply, map_pow, map_natCast, map_natCast, mul_comm]

private theorem isUnit_punctured (S : CommRingCat.{u}) : IsUnit (p : (Big.punctured p).obj S) := by
  have h : (Big.punctured p).obj S = _ := Big.punctured_obj p S
  rw [h]
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (p : AdicCompletion (Ideal.span {(p : S)}) S)) (p : AdicCompletion (Ideal.span {(p : S)}) S)
  rwa [map_natCast] at this

/-- Ring maps to a field in which `p` is nonzero extend to the punctured completion. -/
private theorem exists_extension {K : Type u} [Field K] (φ : R →+* K) (hp : (p : K) ≠ 0) :
    ∃ β : (Big.punctured p).obj R →+* K, ∀ x, β (((Big.toPunctured p).app R).hom x) = φ x := by
  obtain ⟨i, hi⟩ := Big.punctured_complete p R
  have hu : IsUnit (φ (p : R)) := by
    rw [map_natCast]
    exact hp.isUnit
  refine ⟨(IsLocalization.Away.lift (p : R) hu).comp i.symm.toRingHom, fun x ↦ ?_⟩
  change IsLocalization.Away.lift (p : R) hu (i.symm _) = _
  rw [← hi, RingEquiv.symm_apply_apply, IsLocalization.Away.lift_eq]

private def part (e : (Big.punctured p).obj R) : Ideal R :=
  RingHom.ker ((Ideal.Quotient.mk (Ideal.span {1 - e})).comp ((Big.toPunctured p).app R).hom)

private theorem part_one (e : (Big.punctured p).obj R) :
    ((Big.punctured p).map (CommRingCat.ofHom (Ideal.Quotient.mk (part e)))).hom e = 1 := by
  obtain ⟨n, x, hx⟩ := exists_numerator e
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (part e))
  have h : x - (p : R) ^ n ∈ part e := by
    rw [part, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_pow, map_natCast, hx,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-(p : (Big.punctured p).obj R) ^ n, by ring⟩
  have h₁ : q.hom x = (p : R ⧸ part e) ^ n := by
    have := Ideal.Quotient.eq.mpr h
    rwa [map_pow, map_natCast] at this
  have h₂ : ((Big.punctured p).map q).hom (((Big.toPunctured p).app R).hom x) =
      ((Big.toPunctured p).app _).hom (q.hom x) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((Big.toPunctured p).naturality q)) x).symm
  rw [hx, h₁, map_mul, map_pow, map_pow, map_natCast, map_natCast] at h₂
  exact ((isUnit_punctured (p := p) _).pow n).mul_left_cancel (h₂.trans (mul_one _).symm)

private theorem part_le {K : Type u} [Field K] (e : (Big.punctured p).obj R)
    (he : IsIdempotentElem e) (β : (Big.punctured p).obj R →+* K) (h : β e ≠ 0) (x : R)
    (hx : x ∈ part e) : β (((Big.toPunctured p).app R).hom x) = 0 := by
  have h₁ : β e = 1 := (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map β)).resolve_left h
  rw [part, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  rw [hc, map_mul, map_sub, map_one, h₁, sub_self, zero_mul]

private theorem exists_family {A : Type v}
    (f : LocallyConstant (PrimeSpectrum ((Big.punctured p).obj R)) A) :
    ∃ (ι : Type) (_ : Finite ι) (S : ι → CommRingCat.{u}) (g : ∀ i, R ⟶ S i)
      (y : ι → PrimeSpectrum ((Big.punctured p).obj R)), JointArc p (fun i ↦ (g i).hom) ∧
        ∀ i z, f (comap ((Big.punctured p).map (g i)).hom z) = f (y i) := by
  have hf := f.range_finite
  have : Finite (Set.range f) := hf
  obtain ⟨n, ⟨t⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  choose y hy using fun i : Fin n ↦ (t.symm i).property
  have he (i : Fin n) : ∃ e : (Big.punctured p).obj R, IsIdempotentElem e ∧
      ∀ x : PrimeSpectrum ((Big.punctured p).obj R), e ∉ x.asIdeal ↔ f x = f (y i) := by
    obtain ⟨e, h⟩ := isIdempotentElemEquivClopens.surjective
      (⟨f ⁻¹' {f (y i)}, f.isLocallyConstant.isClopen_fiber (f (y i))⟩ :
        TopologicalSpace.Clopens (PrimeSpectrum ((Big.punctured p).obj R)))
    exact ⟨e.val, e.property, fun x ↦ (SetLike.ext_iff.mp h x)⟩
  choose e hi he using he
  refine ⟨Fin n, inferInstance, fun i ↦ CommRingCat.of (R ⧸ part (e i)),
    fun i ↦ CommRingCat.ofHom (Ideal.Quotient.mk (part (e i))), y, ?_, fun i z ↦ ?_⟩
  · intro V _ _ _ _ hp hu φ
    have hp' : (p : FractionRing V) ≠ 0 := by
      rw [← map_natCast (algebraMap V (FractionRing V))]
      exact (map_ne_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mpr hp
    obtain ⟨β, hβ⟩ := exists_extension ((algebraMap V (FractionRing V)).comp φ) hp'
    let x : PrimeSpectrum ((Big.punctured p).obj R) := ⟨RingHom.ker β, RingHom.ker_isPrime β⟩
    let i := t ⟨f x, x, rfl⟩
    have hx : f x = f (y i) := by
      rw [hy i]
      exact (congrArg Subtype.val (t.symm_apply_apply ⟨f x, x, rfl⟩)).symm
    have hne : β (e i) ≠ 0 := (he i x).mpr hx
    have hk (r : R) (hr : r ∈ part (e i)) : φ r = 0 := by
      have h := part_le (e i) (hi i) β hne r hr
      rw [hβ] at h
      exact (map_eq_zero_iff _ (IsFractionRing.injective V (FractionRing V))).mp h
    exact ⟨i, V, inferInstance, inferInstance, inferInstance, inferInstance, RingHom.id V,
      Ideal.Quotient.lift _ φ hk, Function.injective_id, inferInstance,
      RingHom.ext fun _ ↦ rfl⟩
  · refine (he i _).mp fun h ↦ z.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    have h' : ((Big.punctured p).map (CommRingCat.ofHom (Ideal.Quotient.mk (part (e i))))).hom
      (e i) ∈ z.asIdeal := h
    rwa [part_one] at h'

end Complete

/-- A locally constant function on the spectrum of the punctured completion becomes constant on the
members of a finite punctured arc cover. Its value on each member is one of its values; if the
spectrum is empty then the family is empty. -/
theorem exists_constant_family {R : CommRingCat.{u}} {A : Type v}
    (f : LocallyConstant (PrimeSpectrum ((Big.punctured p).obj R)) A) :
    ∃ (ι : Type) (_ : Finite ι) (S : ι → CommRingCat.{u}) (g : ∀ i, R ⟶ S i)
      (y : ι → PrimeSpectrum ((Big.punctured p).obj R)), JointArc p (fun i ↦ (g i).hom) ∧
        ∀ i z, f (comap ((Big.punctured p).map (g i)).hom z) = f (y i) := by
  let T := (LiftConstants.completion p).obj R
  let c : R ⟶ T := (LiftConstants.unit p).app R
  have hT : IsAdicComplete (Ideal.span {(p : T)}) T := LiftConstants.complete p R
  let k : C(PrimeSpectrum ((Big.punctured p).obj T), PrimeSpectrum ((Big.punctured p).obj R)) :=
    ⟨comap ((Big.punctured p).map c).hom, PrimeSpectrum.continuous_comap _⟩
  obtain ⟨ι, hι, S, g, y, hg, h⟩ := exists_family (f.comap k)
  refine ⟨ι, hι, S, fun i ↦ c ≫ g i, fun i ↦ k (y i), ?_, fun i z ↦ ?_⟩
  · refine (((jointArc_single _).mpr (completion_isArcAt p R)).bind (κ := fun _ : Unit ↦ ι)
      (g := fun _ i ↦ (g i).hom) fun _ ↦ hg).of_factor fun x ↦ ?_
    exact ⟨x.2, RingHom.id _, rfl⟩
  · have e : comap ((Big.punctured p).map (c ≫ g i)).hom z =
        k (comap ((Big.punctured p).map (g i)).hom z) := by
      rw [Functor.map_comp]
      rfl
    rw [e]
    exact h i z

end Masullo.Foundations.PrismaticSite.ArcTopology
