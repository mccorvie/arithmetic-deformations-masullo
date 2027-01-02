module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralInvert
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBounds
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBranch
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPresentation

/-!
# Spreading and separating finite étale sections over subproducts
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open AdicConstants Filter

variable {A B R S W : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S] [CommRing W]
    {p : ℕ}

local notation:max "loc" R:arg => Localization.Away (p : R)
local notation:max "j" R:arg => algebraMap R (loc R)

variable [Fact p.Prime] {ι : Type u} {T : ι → Type u} [∀ i, CommRing (T i)]
    [∀ i, TauCeti.IsCell p (T i)] {U : Ultrafilter ι}


theorem Raw.shrink {q : (∀ i, T i) →+* R} (h : Raw U q) [IsDomain R]
    (t : Finset (loc (∀ i, T i))) (ht : ∀ e ∈ t, invertMap p q e = 0) :
    ∃ s ∈ U, ∀ e ∈ t, invertMap p (projectSet T s) e = 0 := by
  choose n b hb using fun e : loc (∀ i, T i) => IsLocalization.Away.surj (p : (∀ i, T i)) e
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := loc R) (p : R)).mpr
    (IsRegular.of_ne_zero h.nonzero)
  have H (e) (he : e ∈ t) : ∀ᶠ i in U, b e i = 0 := by
    apply (h.2 _).mp
    apply hi
    rw [← invertMap_apply, ← hb, map_mul, ht e he, zero_mul, map_zero]
  let s := {i | ∀ e ∈ t, b e i = 0}
  have hs : s ∈ U := (eventually_all_finset t).mpr H
  refine ⟨s, hs, fun e he => ?_⟩
  have hz : projectSet T s (b e) = 0 := funext fun i => i.property e he
  have hu := (IsLocalization.Away.algebraMap_pow_isUnit (p : (∀ i, T i)) (n e)
    (S := loc (∀ i, T i))).map (invertMap p (projectSet T s))
  apply hu.mul_left_inj.mp
  rw [← map_mul, hb, invertMap_apply, hz, map_zero, zero_mul]

variable {a : (∀ i, T i) →+* W} [TauCeti.IsCell p W]

theorem AtLimit.finite (h : AtLimit p U a) (f : A →+* B) (hi : f.IsIntegral)
    (hf : (invertMap p f).Finite) (he : (invertMap p f).Etale)
    (x : A →+* (∀ i, T i)) (y : B →+* W) (hy : y.comp f = a.comp x) :
    ∃ s ∈ U, ∀ v : (∀ i : s, T i.val) →+* W, v.comp (projectSet T s) = a →
      ∃ z : B →+* (∀ i : s, T i.val), z.comp f = (projectSet T s).comp x ∧ v.comp z = y := by
  obtain ⟨R, _, _, _, _, q, u, hq, _, rfl⟩ := h
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : IsDomain (loc W) := Localization.Away.isDomain (TauCeti.IsCell.p_ne_zero (p := p))
  have : IsDomain (loc R) := Localization.Away.isDomain hq.nonzero
  have : TauCeti.IsAbsolutelyIntegrallyClosed (loc R) := inferInstance
  have e : (invertMap p y).comp (invertMap p f) =
      (invertMap p u).comp ((invertMap p q).comp (invertMap p x)) := by
    rw [← invert_comp, hy, RingHom.comp_assoc, ← invert_comp, ← invert_comp]
  obtain ⟨z, hz, hu⟩ := lift_branch (invertMap p f) hf he _ _ _ e
  have hp := (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).2.2
  obtain ⟨t, ht, H⟩ := descend_errors _ hp _ _ (invert_surj _ hq.1) z hz
  obtain ⟨s, hs, hs0⟩ := hq.shrink t ht
  obtain ⟨r, _, hr⟩ := hq.restrict hs
  obtain ⟨m, hm, hrm⟩ := H _ (invertMap p r) (by rw [← invert_comp, hr]) hs0
  have (i : s) : TauCeti.IsCell p (T i.val) := inferInstance
  have hc := cell_product_plus (p := p) (fun i : s => T i.val)
  obtain ⟨l, hl, hlm⟩ := integral_lift f hi ((projectSet T s).comp x) hc.2.2 m
    (hm.trans (invert_comp p _ _).symm)
  refine ⟨s, hs, fun v hv => ⟨l, hl, ?_⟩⟩
  have hvu : v = u.comp r := RingHom.ext fun b => by
    obtain ⟨c, rfl⟩ := projectSet_surjective s b
    exact (RingHom.congr_fun hv c).trans (congrArg u (RingHom.congr_fun hr c).symm)
  apply invert_ext (cell_plus p W).2.1
  rw [invert_comp, hlm, hvu, invert_comp, RingHom.comp_assoc, hrm, hu]

theorem AtLimit.separate (h : AtLimit p U a) (f : A →+* B) (he : (invertMap p f).Etale)
    (x y : B →+* (∀ i, T i)) (hxy : y.comp f = x.comp f) (h₀ : a.comp x = a.comp y) :
    ∃ s ∈ U, (projectSet T s).comp x = (projectSet T s).comp y := by
  obtain ⟨R, _, _, _, _, q, u, hq, _, rfl⟩ := h
  obtain ⟨e, hie, heq⟩ := equalizer _ he (invertMap p x) (invertMap p y)
    (by rw [← invert_comp, ← invert_comp, hxy])
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : IsDomain (loc W) := Localization.Away.isDomain (TauCeti.IsCell.p_ne_zero (p := p))
  have : IsDomain (loc R) := Localization.Away.isDomain hq.nonzero
  have hu : invertMap p u (invertMap p q e) = 1 := by
    rw [← RingHom.comp_apply, ← invert_comp, heq, ← invert_comp, ← invert_comp, h₀]
  have h1 : invertMap p q e = 1 := by
    have hne : invertMap p q e ≠ 0 := fun hz => zero_ne_one
      ((map_zero (invertMap p u)).symm.trans (hz ▸ hu))
    exact mul_left_cancel₀ hne (by rw [mul_one, ← map_mul, hie.eq])
  obtain ⟨s, hs, H⟩ := hq.shrink (p := p) {e - 1} (by simp [h1])
  refine ⟨s, hs, invert_ext (cell_product_plus (p := p) (fun i : s => T i.val)).2.1 ?_⟩
  rw [invert_comp, invert_comp, ← heq]
  simpa only [map_sub, map_one, sub_eq_zero] using H (e - 1) (Finset.mem_singleton_self _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
