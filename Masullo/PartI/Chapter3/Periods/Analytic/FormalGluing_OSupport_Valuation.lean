module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Henselization
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Valuation_Imports

/-!
# Cohomology with support over absolutely integrally closed valuation domains

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `V` be an absolutely integrally closed
valuation domain and `V ⟶ W` an isomorphism modulo every power of `p`. Then cohomology with
support in the special fibre is the same for `V` and `W`. If `p` is a nonzero nonunit, both
sides vanish. For `W` one passes to the henselization along `p`, which is strictly henselian
and remains so after inverting `p`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open scoped ZeroObject
universe u

variable (p m : ℕ)

/-- If inverting `p` does not change étale cohomology, then cohomology with support vanishes. -/
private theorem acyclic (R : CommRingCat.{u})
    (h : QuasiIso ((etale.{u} m).map ((toAway p).app R))) :
    QuasiIso (0 : (supported p (etale.{u} m)).obj R ⟶ 0) := by
  let S := (sequence p (etale.{u} m)).map ((evaluation _ _).obj R)
  have hs : S.ShortExact := (supported_exact p _ (etale_epi p m)).map_of_exact _
  let E : ShortComplex (CochainComplex AddCommGrpCat.{u+1} ℕ) :=
    ShortComplex.mk (0 : 0 ⟶ S.X₃) (𝟙 S.X₃) zero_comp
  have hE : E.ShortExact :=
    { exact := (ShortComplex.exact_iff_mono E rfl).mpr (inferInstanceAs (Mono (𝟙 S.X₃)))
      mono_f := (isZero_zero _).mono _
      epi_g := inferInstanceAs (Epi (𝟙 S.X₃)) }
  let g : S ⟶ E :=
    { τ₁ := 0, τ₂ := S.g, τ₃ := 𝟙 _
      comm₁₂ := by rw [zero_comp]; exact S.zero.symm
      comm₂₃ := rfl }
  exact ArcTotalExact.left_quasi g hs hE h inferInstance

private theorem of_acyclic {K L : CochainComplex AddCommGrpCat.{u+1} ℕ} (f : K ⟶ L)
    (hK : QuasiIso (0 : K ⟶ 0)) (hL : QuasiIso (0 : L ⟶ 0)) : QuasiIso f := by
  have : QuasiIso (f ≫ (0 : L ⟶ 0)) := by rwa [comp_zero]
  exact quasiIso_of_comp_right f (0 : L ⟶ 0)

private theorem unit_acyclic (R : CommRingCat.{u}) (h : IsUnit (p : R)) :
    QuasiIso (0 : (supported p (etale.{u} m)).obj R ⟶ 0) := by
  apply acyclic
  have : IsIso ((toAway p).app R) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    let e := IsLocalization.atUnit R (Localization.Away (p : R)) (p : R) h
    have he : (fun x : R ↦ algebraMap R (Localization.Away (p : R)) x) = e :=
      funext fun x ↦ (e.commutes x).symm
    change Function.Bijective (fun x : R ↦ algebraMap R (Localization.Away (p : R)) x)
    rw [he]
    exact e.bijective
  infer_instance

/-- Vanishing for henselian rings close to a valuation domain of mixed characteristic. -/
private theorem near_acyclic [NeZero m] {V H : CommRingCat.{u}} [IsDomain V] [ValuationRing V]
    (hV : IsAbsolutelyIntegrallyClosed V) (f : V ⟶ H) (h : NearValuation p f.hom) :
    QuasiIso (0 : (supported p (etale.{u} m)).obj H ⟶ 0) :=
  acyclic p m H (strictlyHenselian_quasi (h.strict hV)
    (loc_strict (L := Localization.Away (p : H)) h hV) _ m)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Let `V` be an absolutely integrally closed
valuation domain of any rank. A map `V ⟶ W` which is an isomorphism modulo every power of `p`
induces an isomorphism on cohomology with support in the special fibre. -/
public theorem valuation_test [NeZero m] {V W : CommRingCat.{u}} [IsDomain V] [ValuationRing V]
    (hV : IsAbsolutelyIntegrallyClosed V) (f : V ⟶ W) (hf : IsoModPowers p f) :
    QuasiIso ((supported p (etale.{u} m)).map f) := by
  by_cases hu : IsUnit (p : V)
  · refine of_acyclic _ (unit_acyclic p m V hu) (unit_acyclic p m W ?_)
    rw [← map_natCast f.hom]
    exact hu.map f.hom
  by_cases h0 : (p : V) = 0
  · have hw : (p : W) = 0 := by rw [← map_natCast f.hom, h0, map_zero]
    have : IsIso f := by
      refine (ConcreteCategory.isIso_iff_bijective f).mpr ⟨?_, fun y ↦ ?_⟩
      · refine (injective_iff_map_eq_zero f.hom).mpr fun x hx ↦ ?_
        have := hf.1 1 x (by rw [hx]; exact dvd_zero _)
        rwa [pow_one, h0, zero_dvd_iff] at this
      · obtain ⟨x, hx⟩ := hf.2 1 y
        rw [pow_one, hw, zero_dvd_iff, sub_eq_zero] at hx
        exact ⟨x, hx.symm⟩
    infer_instance
  have hg := hens_iso_mod p W
  have := valuation_strict hV
  have hp : (p : V) ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hu
  have h1 : NearValuation p (𝟙 V : V ⟶ V).hom :=
    { inj := fun n x hx ↦ hx
      surj := fun n y ↦ ⟨y, by
        rw [CommRingCat.hom_id, RingHom.id_apply, sub_self]; exact dvd_zero _⟩
      ne := h0
      nonunit := hu
      pair := ((henselianPair_iff_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hp)).mpr
        (henselianPair_maximalIdeal V)).1 }
  have h2 : NearValuation p (f ≫ toHens p W).hom :=
    { inj := fun n x hx ↦ hf.1 n x (hg.1 n _ hx)
      surj := fun n y ↦ by
        obtain ⟨w, hw⟩ := hg.2 n y
        obtain ⟨x, hx⟩ := hf.2 n w
        refine ⟨x, ?_⟩
        have := map_dvd (toHens p W).hom hx
        rw [map_pow, map_natCast, map_sub] at this
        have h := dvd_add hw this
        rwa [sub_add_sub_cancel] at h
      ne := h0
      nonunit := hu
      pair := hens_pair p W }
  have hq := hensel_quasi p m W
  have hc : QuasiIso ((supported p (etale.{u} m)).map f ≫
      (supported p (etale.{u} m)).map (toHens p W)) := by
    rw [← Functor.map_comp]
    exact of_acyclic _ (near_acyclic p m hV _ h1) (near_acyclic p m hV _ h2)
  exact quasiIso_of_comp_right _ ((supported p (etale.{u} m)).map (toHens p W))

end Masullo.Complete.BettiLattices.FormalGluing.Support
