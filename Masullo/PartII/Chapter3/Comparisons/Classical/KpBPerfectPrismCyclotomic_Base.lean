module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrism_Target
public import TauCeti.RingTheory.Prismatic.QDeRham
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Residue
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# From the completed base to the q-de Rham prism

Paper: Complete Example II.3.8.4.2, p. 211. Let `G` be a global prism on `A` and let `p` be a prime.
Suppose we are given a ring map `A → ℤ_p⟦X⟧` which sends `I` into `(X)` and `d_p` into `([p]_q)`,
and which intertwines the Adams operation at `p` with the substitution `q ↦ q ^ p`. Then the map
extends to the completed base `B`, and the extension is a map of prisms from `(B, J)` to the q-de
Rham prism.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic

open TauCeti Prismatic
open Masullo.ADIV.Interpolation.CrystallinePullback (completedBase_deltaMap)

local instance cyclotomicBaseFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {A : Type} [CommRing A] {G : GlobalPrism A} (N : Normalization G) (p : Nat.Primes)

/-- Paper: Complete Example II.3.8.4.2, p. 211 (setup). Coefficients of a global prism in the power
series ring `ℤ_p⟦X⟧`, where `q = 1 + X`. -/
structure SeriesMap where
  /-- The ring map on the coefficients before completion. -/
  map : A →+* PowerSeries ℤ_[p.val]
  /-- The ideal `I` goes into the ideal of the point `q = 1`. -/
  map_I (a : A) (h : a ∈ G.I) : map a ∈ Ideal.span {PowerSeries.X}
  /-- The Adams operation at `p` becomes the substitution `q ↦ q ^ p`. -/
  map_phi (a : A) :
    map (G.phi p a) = cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val]) (map a)
  /-- The generator at `p` goes into the ideal of the q-de Rham prism. -/
  map_d : map (N.d p) ∈
    Ideal.span {QCrys.qInteger (1 + PowerSeries.X : PowerSeries ℤ_[p.val]) p.val}

variable {N p}

local notation "𝐁" => CompletedBase G p
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "φD" => cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val])
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "K" => Ideal.comap (PowerSeries.constantCoeff (R := ℤ_[p.val]))
  (Ideal.span ({(p.val : ℤ_[p.val])} : Set ℤ_[p.val]))

private theorem frobenius_coefficient (a : A) :
    completedFrobenius p N (toCompletedBase G p a) = toCompletedBase G p (G.phi p a) := by
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  apply e.injective
  change e (e.symm (DeltaRing.frobenius p.val _ (e (algebraMap A _ a)))) =
    e (algebraMap A _ (G.phi p a))
  rw [e.apply_symm_apply, e.commutes, e.commutes, DeltaRing.frobenius_apply,
    G.completedDeltaRing_apply p (N.bounded p) a]
  simp only [GlobalPrism.phi, G.special.coe_adamsRingHom,
    adams_eq_pow_add_delta G.lambda G.special p a, map_add, map_pow, map_mul, map_natCast]

private theorem fg_base : (H).FG :=
  (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg

private theorem series_complete : IsAdicComplete K Dp :=
  PowerSeries.isAdicComplete_comap_constantCoeff (Ideal.span {(p.val : ℤ_[p.val])})

/-- Two ring maps from the completed base to `ℤ_p⟦X⟧` agree if they agree on `A` and send `I` to
series with constant term divisible by `p`. -/
private theorem series_ext {f g : 𝐁 →+* Dp}
    (h : f.comp (toCompletedBase G p) = g.comp (toCompletedBase G p))
    (hI : ∀ a ∈ G.I, f (toCompletedBase G p a) ∈ K) : f = g := by
  let e := (completedBaseEquiv G p).toRingEquiv
  have := series_complete (p := p)
  have hc (k : 𝐁 →+* Dp) : (k.comp e.symm.toRingHom).comp (algebraMap A _) =
      k.comp (toCompletedBase G p) :=
    RingHom.ext fun a => congrArg k ((completedBaseEquiv G p).symm.commutes a)
  have hK : (H).map (f.comp (toCompletedBase G p)) ≤ K := by
    rw [Ideal.map_le_iff_le_comap, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨?_, hI⟩
    rw [Ideal.mem_comap, map_natCast, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have he : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply AdicCompletion.ringHom_ext (J := K) fg_base
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hc]
      exact hK
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hc, ← h]
      exact hK
    · rw [hc, hc, h]
  apply RingHom.ext
  intro x
  have hx := RingHom.congr_fun he (e x)
  change f (e.symm (e x)) = g (e.symm (e x)) at hx
  rwa [e.symm_apply_apply] at hx

namespace SeriesMap

variable (S : SeriesMap N p)

private theorem map_I_constant (a : A) (h : a ∈ G.I) : S.map a ∈ K := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (S.map_I a h)
  rw [Ideal.mem_comap, hb, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  exact Ideal.zero_mem _

private theorem exists_lift : ∃ f : 𝐁 →+* Dp, f.comp (toCompletedBase G p) = S.map := by
  have := series_complete (p := p)
  have hK : (H).map S.map ≤ K := by
    rw [Ideal.map_le_iff_le_comap, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨?_, S.map_I_constant⟩
    rw [Ideal.mem_comap, map_natCast, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  refine ⟨(AdicCompletion.liftOfComplete S.map hK).comp
    (completedBaseEquiv G p).toRingEquiv.toRingHom, RingHom.ext fun a => ?_⟩
  exact (congrArg (AdicCompletion.liftOfComplete S.map hK)
    ((completedBaseEquiv G p).commutes a)).trans
      (AdicCompletion.liftOfComplete_algebraMap S.map hK a)

/-- Paper: Complete Example II.3.8.4.2, p. 211. The extension of the coefficient map to the
completed base `B`. -/
def lift : 𝐁 →+* Dp := S.exists_lift.choose

/-- On `A` the extension is the given map. -/
theorem lift_apply (a : A) : S.lift (toCompletedBase G p a) = S.map a :=
  RingHom.congr_fun S.exists_lift.choose_spec a

/-- The extension to the completed base is determined by its values on `A`. Continuity is
automatic. -/
theorem lift_unique (f : 𝐁 →+* Dp) (h : ∀ a, f (toCompletedBase G p a) = S.map a) :
    f = S.lift :=
  series_ext (RingHom.ext fun a => (h a).trans (S.lift_apply a).symm)
    fun a ha => (h a).symm ▸ S.map_I_constant a ha

/-- The extension intertwines the Frobenius of the completed base with the substitution
`q ↦ q ^ p`. By continuity it is enough to check this on `A`. -/
theorem lift_frobenius (x : 𝐁) : S.lift (completedFrobenius p N x) = φD (S.lift x) := by
  have h (a : A) : S.lift (completedFrobenius p N (toCompletedBase G p a)) =
      φD (S.lift (toCompletedBase G p a)) := by
    rw [frobenius_coefficient, lift_apply, lift_apply, S.map_phi]
  refine RingHom.congr_fun (series_ext (f := S.lift.comp (completedFrobenius p N))
    (g := (φD).comp S.lift) (RingHom.ext h) fun a ha => ?_) x
  rw [RingHom.comp_apply, h, lift_apply, Ideal.mem_comap, constantCoeff_cyclotomicFrobenius]
  exact S.map_I_constant a ha

/-- Paper: Complete Example II.3.8.4.2, p. 211. The extension is a map of prisms from `(B, J)` to
the q-de Rham prism `(ℤ_p⟦q - 1⟧, ([p]_q))`. -/
def prismHom :
    letI := DeltaRing.qDeRham p.val
    Prism.Hom (completedBP p N).obj.prism (Prism.qDeRham p.val) :=
  letI := DeltaRing.qDeRham p.val
  { toRingHom := S.lift
    isDeltaMap := completedBase_deltaMap (p := p) N
      (PowerSeries.isRegular_natCast_iff.mpr PadicInt.isRegular_natCast_p) S.lift fun x =>
        (S.lift_frobenius x).trans (RingHom.congr_fun DeltaRing.frobenius_qDeRham (S.lift x)).symm
    map_ideal_le := by
      change Ideal.map S.lift ((G.J p).map (toCompletedBase G p)) ≤ _
      rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.map_span,
        Set.image_singleton, Ideal.span_singleton_le_iff_mem, lift_apply, Prism.qDeRham_ideal]
      exact S.map_d }

/-- The ring map underlying the map of prisms is the extension. -/
theorem prismHom_apply (x : 𝐁) :
    letI := DeltaRing.qDeRham p.val
    prismHom S x = S.lift x := by rfl

end SeriesMap

end Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic
