module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrismCyclotomic_Base
public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBPerfectPrismCyclotomic_Period
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.CyclotomicExact
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# The perfect target at the geometric cyclotomic point

Paper: Complete Example II.3.8.4.2, p. 211. We compose the map from the completed base to the q-de
Rham prism with the map `q ↦ [ε^(1/p)]` to Fontaine's prism. This gives a perfect target in the
sense of Theorem II.3.8.4.1 at every prime. There are two sources of coefficients. The first is the
global prism on `ℤ⟦q - 1⟧` of Example II.3.6.3.2. The second is the joint completion of the prism of
all orders on `ℤ[q]`, which is the base in the affine étale comparison.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic

open TauCeti Prismatic Masullo.ADII.Scholze Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements
open Masullo.PartII.Chapter2 (CyclotomicData)

attribute [local instance] periodDeltaRing
  Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance cyclotomicTargetFactPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section Target

variable {A : Type} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
  (S : SeriesMap N p) (c : Cyclo p)

local notation "O" => valuationRing (Cyclo.C c)

local instance cyclotomicTargetNonunit : Fact ¬IsUnit (p.val : O) := c.nonunit

local instance cyclotomicTargetComplete : IsAdicComplete (Ideal.span {(p.val : O)}) O := c.adic

local notation "W" => WittVector p.val (PreTilt O p.val)
local notation "θ" => WittVector.fontaineTheta O p.val
local notation "qₚ" => (1 + PowerSeries.X : PowerSeries ℤ_[p.val])

/-- Paper: Complete Example II.3.8.4.2, p. 211. The map of prisms from the completed base to
Fontaine's prism. -/
@[expose] def cyclotomicHom : Prism.Hom (completedBP p N).obj.prism (fontainePrism c) :=
  letI := DeltaRing.qDeRham p.val
  (periodHom c).comp (SeriesMap.prismHom S)

/-- On the coefficients before completion the map of prisms is the composite of the two evaluations.
-/
theorem cyclotomicHom_apply (a : A) :
    cyclotomicHom S c (toCompletedBase G p a) = periodSeries c (S.map a) := by
  let := DeltaRing.qDeRham p.val
  exact (Prism.Hom.comp_apply (periodHom c) (SeriesMap.prismHom S) (toCompletedBase G p a)).trans
    ((periodHom_apply c _).trans (congrArg (periodSeries c)
      ((SeriesMap.prismHom_apply S _).trans (S.lift_apply a))))

/-- Paper: Complete Example II.3.8.4.2, p. 211. An element of `A` with image `1 + X` goes to
`[ε^(1/p)]`. -/
theorem cyclotomicHom_q (t : A) (ht : S.map t = qₚ) :
    cyclotomicHom S c (toCompletedBase G p t) = WittVector.teichmuller p.val (rootTilt c) :=
  (cyclotomicHom_apply S c t).trans ((congrArg (periodSeries c) ht).trans (periodSeries_q c))

/-- Paper: Complete Example II.3.8.4.2, p. 211. The perfect target given by Fontaine's prism. Its
generator is the image of the chosen generator `d_p` of the completed base. -/
@[expose] def cyclotomicTarget : PerfectTarget p N (changeTarget (cyclotomicHom S c)) :=
  imageTarget (cyclotomicHom S c) (fontainePrism_perfect c)

/-- The generator of the perfect target. -/
theorem cyclotomicTarget_e : (cyclotomicTarget S c).e = periodSeries c (S.map (N.d p)) :=
  cyclotomicHom_apply S c (N.d p)

/-- Paper: Complete Example II.3.8.4.2, p. 211. The image of `d_p` generates the kernel of
Fontaine's map. -/
theorem ker_theta_eq : RingHom.ker θ =
    Ideal.span {cyclotomicHom S c (toCompletedBase G p (N.d p))} :=
  (fontainePrism_ideal c).symm.trans (image_generates (cyclotomicHom S c))

/-- Paper: Complete Example II.3.8.4.2, p. 211. The ring `C₁ = B'/J'` of the perfect target is the
valuation ring of the untilt. -/
def targetResidueEquiv :
    ((changeTarget (cyclotomicHom S c) : Type) ⧸
      (@Prism.ideal p.val _ _ _ (cyclotomicTarget S c).delta (cyclotomicTarget S c).prism)) ≃+* O :=
  residueEquiv c

/-- The residue map `B/J → B'/J'` of the perfect target is induced by `θ`. -/
theorem targetResidueEquiv_residue (a : A) :
    targetResidueEquiv S c ((cyclotomicTarget S c).residue
      (Ideal.Quotient.mk _ (toCompletedBase G p a))) = θ (periodSeries c (S.map a)) :=
  (residueEquiv_mk c _).trans (congrArg θ (cyclotomicHom_apply S c a))

/-- The residue ring of the perfect target is not zero. -/
theorem targetResidue_nontrivial : Nontrivial ((changeTarget (cyclotomicHom S c) : Type) ⧸
    (@Prism.ideal p.val _ _ _ (cyclotomicTarget S c).delta (cyclotomicTarget S c).prism)) :=
  residue_nontrivial c

/-- The residue ring of the perfect target has characteristic zero. -/
theorem targetResidue_charZero : CharZero ((changeTarget (cyclotomicHom S c) : Type) ⧸
    (@Prism.ideal p.val _ _ _ (cyclotomicTarget S c).delta (cyclotomicTarget S c).prism)) :=
  residue_charZero c

/-- The prime `p` is not invertible in the residue ring of the perfect target. -/
theorem targetResidue_prime_not_isUnit :
    ¬ IsUnit (p.val : (changeTarget (cyclotomicHom S c) : Type) ⧸
      (@Prism.ideal p.val _ _ _ (cyclotomicTarget S c).delta (cyclotomicTarget S c).prism)) :=
  residue_prime_not_isUnit c

end Target

section Series

variable {G : GlobalPrism (PowerSeries ℤ)} {N : Normalization G} {p : Nat.Primes}

/-- Paper: Complete Example II.3.8.4.2, p. 211. For the global prism on `ℤ⟦q - 1⟧` the coefficient
map is the inclusion `ℤ⟦X⟧ → ℤ_p⟦X⟧`. -/
def integralSeries (hI : G.I = Ideal.span {PowerSeries.X})
    (hφ : ∀ a, G.phi p a = PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) a)
    (hd : N.d p = QCrys.qInteger (1 + PowerSeries.X : PowerSeries ℤ) p.val) : SeriesMap N p where
  map := PowerSeries.map (Int.castRingHom ℤ_[p.val])
  map_I a ha := by
    rw [hI] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, PowerSeries.map_X]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  map_phi a := by
    have ha : PowerSeries.HasSubst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
          sub_self])
    rw [hφ, cyclotomicFrobenius_apply]
    refine (PowerSeries.map_subst ha a).trans ?_
    have hX : PowerSeries.map (Int.castRingHom ℤ_[p.val])
        ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) = (1 + PowerSeries.X) ^ p.val - 1 := by
      rw [map_sub, map_pow, map_add, map_one, PowerSeries.map_X]
    have hid : PowerSeries.map ((AlgHom.id ℤ_[p.val] ℤ_[p.val] : ℤ_[p.val] →ₐ[ℤ_[p.val]] ℤ_[p.val]) :
        ℤ_[p.val] →+* ℤ_[p.val]) (PowerSeries.map (Int.castRingHom ℤ_[p.val]) a) =
        PowerSeries.map (Int.castRingHom ℤ_[p.val]) a := PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_map]
      rfl
    exact congrArg₂ PowerSeries.subst hX hid.symm
  map_d := by
    rw [hd, QCrys.map_qInteger, map_add, map_one, PowerSeries.map_X]
    exact Ideal.mem_span_singleton_self _

/-- The coefficient map on a power series. -/
theorem integralSeries_map (hI : G.I = Ideal.span {PowerSeries.X})
    (hφ : ∀ a, G.phi p a = PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) a)
    (hd : N.d p = QCrys.qInteger (1 + PowerSeries.X : PowerSeries ℤ) p.val) (a : PowerSeries ℤ) :
    (integralSeries hI hφ hd).map a = PowerSeries.map (Int.castRingHom ℤ_[p.val]) a := by rfl

/-- The coefficient map sends `q` to `1 + X`. -/
theorem integralSeries_q (hI : G.I = Ideal.span {PowerSeries.X})
    (hφ : ∀ a, G.phi p a = PowerSeries.subst ((1 + PowerSeries.X : PowerSeries ℤ) ^ p.val - 1) a)
    (hd : N.d p = QCrys.qInteger (1 + PowerSeries.X : PowerSeries ℤ) p.val) :
    (integralSeries hI hφ hd).map (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  rw [integralSeries_map, map_add, map_one, PowerSeries.map_X]

end Series

section Polynomial

variable {G : AllOrders.Prism (Polynomial ℤ)} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes)

local notation "Sq" => Polynomial ℤ
local notation "Â" => AdicCompletion G.I Sq
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "K" => Ideal.comap (PowerSeries.constantCoeff (R := ℤ_[p.val]))
  (Ideal.span ({(p.val : ℤ_[p.val])} : Set ℤ_[p.val]))

/-- The inclusion `ℤ[q]^ → ℤ_p⟦X⟧` with `q ↦ 1 + X`. -/
def polynomialMap (hG : CyclotomicData G) : Â →+* Dp :=
  (toPadicTaylor p.val).comp (cyclotomicBase (cyclotomicData_ideal hG)).toRingHom

/-- The map sends `q` to `1 + X`. -/
theorem polynomialMap_q (hG : CyclotomicData G) :
    polynomialMap p hG (algebraMap Sq Â Polynomial.X) = 1 + PowerSeries.X :=
  (congrArg (toPadicTaylor p.val) (cyclotomicBase_algebraMap (cyclotomicData_ideal hG) _)).trans
    (toPadicTaylor_q p.val)

private theorem polynomialMap_I (hG : CyclotomicData G) (a : Â) (ha : a ∈ G.I.map (algebraMap Sq Â)) :
    polynomialMap p hG a ∈ Ideal.span {PowerSeries.X} := by
  have h : G.I.map (algebraMap Sq Â) ≤
      (Ideal.span {(PowerSeries.X : Dp)}).comap (polynomialMap p hG) := by
    refine Ideal.map_le_iff_le_comap.mpr (hG.ideal.le.trans ?_)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_comap, map_sub, map_sub,
      map_one, map_one, polynomialMap_q, add_sub_cancel_left]
    exact Ideal.mem_span_singleton_self _
  exact h ha

private theorem polynomialMap_phi (hG : CyclotomicData G) (a : Â) :
    polynomialMap p hG (J.prism.phi p a) =
    cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val]) (polynomialMap p hG a) := by
  have hK : IsAdicComplete K Dp :=
    PowerSeries.isAdicComplete_comap_constantCoeff (Ideal.span {(p.val : ℤ_[p.val])})
  let f := (polynomialMap p hG).comp (J.prism.phi p)
  let g := (cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val])).comp (polynomialMap p hG)
  have h : f.comp (algebraMap Sq Â) = g.comp (algebraMap Sq Â) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · change polynomialMap p hG (J.prism.phi p (algebraMap Sq Â Polynomial.X)) =
        cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val])
          (polynomialMap p hG (algebraMap Sq Â Polynomial.X))
      have hψ : J.prism.phi p (algebraMap Sq Â Polynomial.X) =
          algebraMap Sq Â Polynomial.X ^ p.val := by
        rw [GlobalPrism.phi, J.prism.special.coe_adamsRingHom, J.adams p.val p.property.ne_zero,
          ← G.psi_apply p.val p.property.ne_zero, hG.psi_X, map_pow]
      rw [hψ, map_pow, polynomialMap_q, map_add, map_one, cyclotomicFrobenius_X, add_sub_cancel]
  have hg : G.I.map (g.comp (algebraMap Sq Â)) ≤ K := by
    rw [← Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (polynomialMap_I p hG x hx)
    change PowerSeries.constantCoeff (cyclotomicFrobenius p.val (AlgHom.id ℤ_[p.val] ℤ_[p.val])
      (polynomialMap p hG x)) ∈ Ideal.span {(p.val : ℤ_[p.val])}
    rw [constantCoeff_cyclotomicFrobenius, hb, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      map_zero]
    exact Ideal.zero_mem _
  have hfg : G.I.FG := hG.ideal ▸ Submodule.fg_span_singleton _
  refine RingHom.congr_fun (AdicCompletion.ringHom_ext (J := K) hfg (g := f) (h := g) ?_ ?_ h) a
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, h]
    exact hg
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hg

/-- Paper: Complete Example II.3.8.4.2, p. 211. The coefficient map for the joint completion of the
prism of all orders on `ℤ[q]`. Here `I = (q - 1)`, `ψⁿ(q) = qⁿ` and `J_n = (Φ_n(q))`. -/
def polynomialSeries (hG : CyclotomicData G) : SeriesMap J.normalization p where
  map := polynomialMap p hG
  map_I a ha := polynomialMap_I p hG a (J.ideal_eq ▸ ha)
  map_phi := polynomialMap_phi J p hG
  map_d := by
    have hd : N.d p.val ∈ Ideal.span {Polynomial.cyclotomic p.val ℤ} := by
      rw [← hG.divisor p.val p.property.one_lt, ← N.generates p.val p.property.one_lt]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hd
    have hc : polynomialMap p hG (algebraMap Sq Â (Polynomial.cyclotomic p.val ℤ)) =
        QCrys.qInteger (1 + PowerSeries.X : Dp) p.val := by
      rw [Polynomial.cyclotomic_prime, map_sum, map_sum, QCrys.qInteger_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, polynomialMap_q]
    rw [J.orders, hb, map_mul, map_mul, hc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The coefficient map sends `q` to `1 + X`. -/
theorem polynomialSeries_q (hG : CyclotomicData G) :
    (polynomialSeries J p hG).map (algebraMap Sq Â Polynomial.X) = 1 + PowerSeries.X :=
  polynomialMap_q p hG

end Polynomial

end Masullo.ADIV.PrimeComparison.KpBMarked.Cyclotomic
