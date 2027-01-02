module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodPrism
public import Masullo.Foundations.PrismaticSite.QCrystallineBase

/-!
# The period prism under the q-de Rham prism

Paper: Complete Example II.3.8.4.2, p. 211; BMS1 Example 3.16. Let `C` be a complete algebraically
closed extension of `ℚ_p` and let `ε = (1, ζ_p, ζ_(p²), …)`. The map `q ↦ [ε]` takes the q-de Rham
prism to the Frobenius twist `(A_inf, (φ(ξ)))` of Fontaine's prism. We compose it with the inverse
of the Witt vector Frobenius. The result is the map `q ↦ [ε^(1/p)]` of the example. It takes `[p]_q`
to the generator `ξ` of the kernel of `θ`, and `θ` takes the image of `q` to `ζ_p`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic

open TauCeti Masullo.ADII.Scholze Masullo.Foundations.PrismaticSite
open scoped NormedField Valued

attribute [local instance] periodDeltaRing
  Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance cyclotomicPeriodFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} (c : Cyclo p)

local notation "O" => valuationRing (Cyclo.C c)

local instance cyclotomicPeriodNonunit : Fact ¬IsUnit (p.val : O) := c.nonunit

local instance cyclotomicPeriodComplete : IsAdicComplete (Ideal.span {(p.val : O)}) O := c.adic

local notation "Tilt" => PreTilt O p.val
local notation "W" => WittVector p.val Tilt
local notation "Φ" => WittVector.frobeniusEquiv p.val Tilt
local notation "θ" => WittVector.fontaineTheta O p.val
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)

/-- The roots of unity in the data `c` form a system in the sense of the period ring. -/
theorem rootSystem : IsRootSystem p.val c.C c.ε := c.roots

/-- Paper: Complete Example II.3.8.4.2, p. 211. Fontaine's prism `(W(𝒪_C^♭), ker θ)`, with the
δ-structure given by the Witt vector Frobenius. -/
@[expose] def fontainePrism : Prism p.val W := periodPrism p.val c.C c.ε (rootSystem c)

/-- Paper: Complete Example II.3.8.4.2, p. 211. The element `ε^(1/p) = (ζ_p, ζ_(p²), …)`. -/
@[expose] def rootTilt : Tilt := (_root_.frobeniusEquiv Tilt p.val).symm c.ε

/-- The ideal of Fontaine's prism is the kernel of `θ`. -/
theorem fontainePrism_ideal : (fontainePrism c).ideal = RingHom.ker θ :=
  (periodPrism_ideal p.val c.C c.ε (rootSystem c)).trans
    (fontaineTheta_ker p.val c.C c.ε (rootSystem c)).2.symm

/-- Fontaine's prism is perfect. -/
theorem fontainePrism_perfect : DeltaRing.IsPerfect p.val W := period_isPerfect p.val c.C

/-- Paper: Complete Example II.3.8.4.2, p. 211. The composite of `q ↦ [ε]` with the inverse of the
Witt vector Frobenius. -/
def periodSeries : Dp →+* W :=
  (Φ).symm.toRingHom.comp (periodPadicBase p.val c.C c.ε (rootSystem c))

/-- After applying Frobenius one recovers the map `q ↦ [ε]`. -/
theorem frobenius_periodSeries (x : Dp) :
    Φ (periodSeries c x) = periodPadicBase p.val c.C c.ε (rootSystem c) x :=
  (Φ).apply_symm_apply _

/-- Paper: Complete Example II.3.8.4.2, p. 211. The image of `q` is `[ε^(1/p)]`. -/
theorem periodSeries_q : periodSeries c qₚ = WittVector.teichmuller p.val (rootTilt c) := by
  apply (Φ).injective
  refine (frobenius_periodSeries c _).trans
    ((periodPadicBase_q p.val c.C c.ε (rootSystem c)).trans ?_)
  rw [WittVector.frobeniusEquiv_apply, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller]
  exact congrArg _ ((_root_.frobeniusEquiv Tilt p.val).apply_symm_apply c.ε).symm

/-- Paper: Complete Example II.3.8.4.2, p. 211. The image of `[p]_q` is the element `ξ` of the
period ring. -/
theorem periodSeries_qInteger :
    periodSeries c (QCrys.qInteger qₚ p.val) = xi p.val c.C c.ε (rootSystem c) := by
  apply (Φ).injective
  exact (frobenius_periodSeries c _).trans
    (periodPadicBase_qInteger p.val c.C c.ε (rootSystem c))

/-- Paper: Complete Example II.3.8.4.2, p. 211. The image of `[p]_q` generates the kernel of
Fontaine's map. -/
theorem ker_theta : RingHom.ker θ =
    Ideal.span {periodSeries c (QCrys.qInteger qₚ p.val)} := by
  rw [periodSeries_qInteger]
  exact (fontaineTheta_ker p.val c.C c.ε (rootSystem c)).2

/-- The composite with inverse Frobenius is again a map of δ-rings. -/
theorem periodSeries_isDeltaMap :
    letI := DeltaRing.qDeRham p.val
    DeltaRing.IsDeltaMap p.val (periodSeries c) := by
  let := DeltaRing.qDeRham p.val
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (period_p_regular p.val c.C) _).mpr
  apply RingHom.ext
  intro x
  apply (Φ).injective
  have h := (periodPadicBase_isDeltaMap p.val c.C c.ε (rootSystem c)).map_frobenius x
  rw [RingHom.comp_apply, frobenius_periodSeries, h, RingHom.comp_apply, period_frobenius]
  exact congrArg Φ (frobenius_periodSeries c x).symm

/-- Paper: Complete Example II.3.8.4.2, p. 211. The map of prisms from the q-de Rham prism to
Fontaine's prism given by `q ↦ [ε^(1/p)]`. -/
def periodHom :
    letI := DeltaRing.qDeRham p.val
    Prism.Hom (Prism.qDeRham p.val) (fontainePrism c) :=
  letI := DeltaRing.qDeRham p.val
  { toRingHom := periodSeries c
    isDeltaMap := periodSeries_isDeltaMap c
    map_ideal_le := by
      rw [Prism.qDeRham_ideal, Ideal.map_span, Set.image_singleton, fontainePrism_ideal,
        ker_theta] }

/-- The underlying ring map. -/
theorem periodHom_apply (x : Dp) :
    letI := DeltaRing.qDeRham p.val
    periodHom c x = periodSeries c x := by rfl

/-- Paper: Complete Example II.3.8.4.2, p. 211. The residue ring of Fontaine's prism is the
valuation ring of the untilt `C`. -/
def residueEquiv : (W ⧸ (fontainePrism c).ideal) ≃+* O :=
  periodPrism_quotient p.val c.C c.ε (rootSystem c)

/-- The identification of the residue ring is induced by `θ`. -/
theorem residueEquiv_mk (x : W) : residueEquiv c (Ideal.Quotient.mk _ x) = θ x :=
  periodPrism_quotient_mk p.val c.C c.ε (rootSystem c) x

/-- The residue ring is not zero. -/
theorem residue_nontrivial : Nontrivial (W ⧸ (fontainePrism c).ideal) :=
  (residueEquiv c).toEquiv.nontrivial

/-- The valuation ring of `C` has characteristic zero. -/
theorem integers_charZero : CharZero O := by
  have h : CharZero c.C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] c.C).injective
  refine ⟨fun m n hmn => Nat.cast_injective (R := c.C) ?_⟩
  simpa only [Subring.coe_natCast] using congrArg (fun a : O => (a : c.C)) hmn

/-- The residue ring has characteristic zero. -/
theorem residue_charZero : CharZero (W ⧸ (fontainePrism c).ideal) := by
  have := integers_charZero c
  exact charZero_of_injective_ringHom (f := (residueEquiv c).symm.toRingHom)
    (residueEquiv c).symm.injective

/-- The prime `p` is not a unit in the residue ring. Together with characteristic zero this says
that the residue ring has mixed characteristic `(0, p)`. -/
theorem residue_prime_not_isUnit : ¬ IsUnit (p.val : W ⧸ (fontainePrism c).ideal) := fun h => by
  have h' := h.map (residueEquiv c)
  rw [map_natCast] at h'
  exact c.nonunit.out h'

/-- Paper: Complete Example II.3.8.4.2, p. 211. On the residue ring the image of `q` is the
sharp `ζ_p` of `ε^(1/p)`. -/
theorem residueEquiv_q :
    residueEquiv c (Ideal.Quotient.mk _ (periodSeries c qₚ)) = PreTilt.untilt (rootTilt c) := by
  rw [residueEquiv_mk, periodSeries_q, WittVector.fontaineTheta_teichmuller]

/-- Paper: Complete Example II.3.8.4.2, p. 211. The sharp of `ε^(1/p)` is a primitive `p`-th root of
unity. -/
theorem rootTilt_primitive : IsPrimitiveRoot (PreTilt.untilt (rootTilt c)) p.val := by
  have h : PreTilt.untilt (rootTilt c) ^ p.val = 1 := by
    rw [← map_pow]
    refine (congrArg PreTilt.untilt ?_).trans c.roots.1
    exact (_root_.frobeniusEquiv Tilt p.val).apply_symm_apply c.ε
  have ho : orderOf (PreTilt.untilt (rootTilt c)) = p.val := orderOf_eq_prime h c.roots.2
  rw [IsPrimitiveRoot.iff_orderOf, ho]

end Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic
