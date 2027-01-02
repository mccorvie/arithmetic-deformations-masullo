module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentSaturation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreUntilt
import TauCeti.RingTheory.Perfectoid.Integral.Approximation
import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Sharp approximation on both Laurent charts

Paper: Complete I.3.5.3.1, pp. 102–103. For the rational step of Sch1,
Lemma 4.5(i), pp. 32–33, derive the sharp estimate at precision p (SchPS,
Corollary 6.7(i)) by clearing a power of the prime. Test the two Laurent
conditions after arbitrary morphisms of mixed pairs, including morphisms
to the zero ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity
open TauCeti Huber Perfectoid uniformTilt SharpResidue ValuationSpectrum
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace LaurentApproximation

section Estimates

variable {p : ℕ}

/-- The relative error bound on the full adic spectrum. The second argument
of the difference will be a sharp on the mixed base. -/
@[expose] def Approximates (B : MixedPair p) (h a : B.carrier) : Prop :=
  ∀ w ∈ spa B.pair.plus,
    w.valuation (h - a) ≤ w.valuation p * max (w.valuation a) 1

variable {B : MixedPair p} {h a : B.carrier}

/-- Read the estimate in any ordered value group, independently of its universe. -/
theorem Approximates.bound (H : Approximates B h a)
    {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation B.carrier G)
    (hv : v.IsContinuous) (hb : ∀ x ∈ B.pair.plus, v x ≤ 1) :
    v (h - a) ≤ v p * max (v a) 1 := by
  have hw : ofValuation v ∈ spa B.pair.plus := by
    refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff v).mpr hv, fun x hx => ?_⟩
    rw [vle_ofValuation, map_one]
    exact hb x hx
  have e := H _ hw
  rw [mul_max, mul_one, ← map_mul, le_max_iff] at e ⊢
  exact e.imp (isEquiv_valuation_ofValuation v).le_iff_le.mp
    (isEquiv_valuation_ofValuation v).le_iff_le.mp

/-- The same estimate holds on the target of any continuous pair map. -/
theorem Approximates.map (H : Approximates B h a) {D : MixedPair p}
    (f : Pair.Hom B.pair D.pair) : Approximates D (f.toRingHom h) (f.toRingHom a) := by
  intro w hw
  have hc := (isContinuous_def w).mp ((mem_spa_iff _ w).mp hw).1
  have e := H.bound (w.valuation.comap f.toRingHom) (hc.comap f.continuous_toRingHom)
    (fun x hx => valuation_le_one_of_mem_spa hw (f.map_mem_plus x hx))
  simpa only [Valuation.comap_apply, map_sub, map_natCast] using e

/-- Interchanging the functions preserves the bound. Where the approximant
exceeds one, the ultrametric inequality forces the values to agree. -/
theorem Approximates.symm (H : Approximates B h a) : Approximates B a h := by
  intro w hw
  rw [Valuation.map_sub_swap]
  refine (H w hw).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  refine max_le ?_ (le_max_right _ _)
  rcases le_or_gt (w.valuation a) 1 with ha | ha
  · exact ha.trans (le_max_right _ _)
  have hc := (isContinuous_def w).mp ((mem_spa_iff _ w).mp hw).1
  have hp := hc.lt_one_of_isTopologicallyNilpotent B.nil.out
  have e := H w hw
  rw [max_eq_left ha.le] at e
  have he := w.valuation.map_eq_of_sub_lt
    (e.trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans ha) hp))
  rw [he]
  exact le_max_left _ _

private theorem integral (H : Approximates B h a) (ha : a ∈ B.pair.plus) :
    h ∈ B.pair.plus := by
  refine B.pair.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw => ?_
  rw [← valuation_le_iff, map_one]
  have va := valuation_le_one_of_mem_spa hw ha
  have e := H w hw
  rw [max_eq_right va, mul_one] at e
  have vp := valuation_le_one_of_mem_spa hw (natCast_mem B.pair.plus p)
  exact sub_add_cancel h a ▸ w.valuation.map_add_le (e.trans vp) va

/-- The left Laurent condition. Apply this to `H.map f` on a target pair. -/
theorem Approximates.mem_plus_iff (H : Approximates B h a) :
    h ∈ B.pair.plus ↔ a ∈ B.pair.plus :=
  ⟨integral H.symm, integral H⟩

private theorem nilOfBound {z : B.carrier}
    (hz : ∀ w ∈ spa B.pair.plus, w.valuation z ≤ w.valuation p) :
    IsTopologicallyNilpotent z := by
  obtain ⟨u, hu⟩ := B.unit
  have he : (↑u⁻¹ : B.carrier) * p = 1 := by rw [← hu, Units.inv_mul]
  have hm : (↑u⁻¹ : B.carrier) * z ∈ B.pair.plus := by
    refine B.pair.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw => ?_
    rw [← valuation_le_iff, map_mul]
    exact (mul_le_mul_of_nonneg_left (hz w hw) zero_le).trans_eq (by rw [← map_mul, he])
  have hn := (B.pair.isRingOfIntegralElements.isPowerBounded_of_mem hm).isTopologicallyNilpotent_mul
    B.nil.out
  rwa [mul_right_comm, he, one_mul] at hn

/-- On the right chart the relative error lies in p times the plus ring,
hence is topologically nilpotent. The inverse can be any stage representative. -/
theorem Approximates.close (H : Approximates B h a) {t : B.carrier}
    (ht : t ∈ B.pair.plus) (hi : h * t = 1) :
    IsTopologicallyNilpotent (1 - t * a) := by
  refine nilOfBound (B := B) fun w hw => ?_
  have e := H.symm w hw
  rw [Valuation.map_sub_swap] at e
  rw [show 1 - t * a = t * (h - a) by rw [mul_sub, mul_comm t h, hi], map_mul]
  refine (mul_le_mul_of_nonneg_left e zero_le).trans ?_
  rw [mul_left_comm, mul_max, ← map_mul, mul_comm t h, hi, map_one, mul_one,
    max_eq_left (valuation_le_one_of_mem_spa hw ht), mul_one]

private theorem inverseIntegral (H : Approximates B h a)
    (hi : ∃ t ∈ B.pair.plus, h * t = 1) : ∃ t ∈ B.pair.plus, a * t = 1 := by
  obtain ⟨t, ht, hi⟩ := hi
  have hn := H.close ht hi
  have hm := B.pair.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hn
  have ha : t * a ∈ B.pair.plus := by
    simpa only [sub_sub_cancel] using B.pair.plus.sub_mem B.pair.plus.one_mem hm
  obtain ⟨v, hv, he⟩ := StageChart.exists_inverse_mem_closed B B.pair.plus
    (B.pair.plus.toAddSubgroup.isClosed_of_isOpen B.pair.isRingOfIntegralElements.isOpen)
    ha B.pair.plus.one_mem
    (by rw [one_mul]; exact hn)
  exact ⟨t * v, B.pair.plus.mul_mem ht hv, by rw [← mul_assoc, mul_comm a t, he]⟩

/-- The right Laurent condition, with a witness for the integral inverse.
Apply this to `H.map f` on a target pair. -/
theorem Approximates.inverse_iff (H : Approximates B h a) :
    (∃ t ∈ B.pair.plus, h * t = 1) ↔ ∃ t ∈ B.pair.plus, a * t = 1 :=
  ⟨inverseIntegral H, inverseIntegral H.symm⟩

end Estimates

section Construction

variable {q : ℕ} [Fact q.Prime] (B : MixedPair.{0} q)

local notation "O" => B.pair.plus
local notation "sharp" => coeff q B.carrier 0

private theorem adic : IsAdic (Ideal.span {(q : O)}) := by
  have he : IsPseudoUniformizer ((q : O) : B.carrier) := by
    rw [Subring.coe_natCast, isPseudoUniformizer_iff]
    exact ⟨B.unit, B.nil.out⟩
  have h := B.pair.isRingOfIntegralElements
  exact (O).isAdic_span_singleton_of_isOpen_of_isBounded h.isOpen h.isBounded he (q : O).property

private theorem liftSharp [Fact ¬IsUnit (q : O)] (y : PreTilt O q) :
    ∃ t : uniformTilt q B.carrier, sharp t = (y.untilt : B.carrier) := by
  have h := B.pair.isRingOfIntegralElements
  refine ⟨(plusEquivPreTilt q h).symm y, ?_⟩
  rw [← coe_plusSharp, plusSharp_plusEquivPreTilt_symm]

private theorem integralEstimate [Fact ¬IsUnit (q : O)] (x : O) (m : ℕ) :
    ∃ t : uniformTilt q B.carrier, ∀ w ∈ spa O,
      w.valuation ((x : B.carrier) - sharp t) ≤
        w.valuation q * max (w.valuation (sharp t)) (w.valuation q ^ m) := by
  obtain ⟨y, hy⟩ := IsIntegralPerfectoid.exists_valuation_sub_untilt_le.{0} (p := q) x m
  obtain ⟨t, ht⟩ := liftSharp B y
  refine ⟨t, fun w hw => ?_⟩
  have hc := (isContinuous_def w).mp ((mem_spa_iff _ w).mp hw).1
  have hv : (w.valuation.comap (O).subtype).IsContinuous := hc.comap continuous_subtypeVal
  have e := hy _ (w.valuation.comap (O).subtype)
    (fun _ hb => hv.exists_pow_mul_lt (adic B) (Ideal.mem_span_singleton_self _) hb)
    (fun z => valuation_le_one_of_mem_spa hw z.property)
  rw [ht]
  simpa only [Valuation.comap_apply, map_sub, map_natCast, Subring.subtype_apply] using e

private theorem cancelScale {h a : B.carrier} (m : ℕ)
    (H : ∀ w ∈ spa O, w.valuation (q ^ m * h - q ^ m * a) ≤
      w.valuation q * max (w.valuation (q ^ m * a)) (w.valuation q ^ m)) :
    Approximates B h a := by
  intro w hw
  have e := H w hw
  rw [← mul_sub, map_mul, map_mul, map_pow] at e
  have hu := (B.unit.map w.valuation).pow m
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne zero_le hu.ne_zero.symm)
  rwa [mul_left_comm, mul_max, mul_one]

variable {p : Nat.Primes} [Fact p.val.Prime]

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For the approximation step of
SchPS, Corollary 6.7(i), approximate a fraction with integral numerator.
Divide in the tilt by the m-th power of a compatible system of roots of p
from the ground field. -/
theorem exists_of_fraction (c : Cyclo p) (A : MixedPair.{0} p.val)
    (ι : 𝒪[c.C] →+* A.pair.plus) (h : A.carrier) (m : ℕ) (x : A.pair.plus)
    (hx : (x : A.carrier) = p.val ^ m * h) :
    ∃ s : uniformTilt p.val A.carrier, Approximates A h (coeff p.val A.carrier 0 s) := by
  rcases subsingleton_or_nontrivial A.carrier with hzero | hnonzero
  · refine ⟨0, fun w _ => ?_⟩
    rw [Subsingleton.elim h (coeff p.val A.carrier 0 0), sub_self, map_zero]
    exact zero_le
  have : Fact ¬IsUnit (p.val : A.pair.plus) :=
    ⟨A.pair.isRingOfIntegralElements.not_isUnit_natCast⟩
  obtain ⟨r, hr⟩ := Andre.existsTilt (p := p.val) ι
  obtain ⟨d, hd⟩ := liftSharp A r
  rw [hr, Subring.coe_natCast] at hd
  have hu : IsUnit d := isUnit_iff_coeff_zero.mpr (hd.symm ▸ A.unit)
  obtain ⟨t, ht⟩ := integralEstimate A x m
  let s := (↑(hu.pow m).unit⁻¹ : uniformTilt p.val A.carrier) * t
  have hs : p.val ^ m * coeff p.val A.carrier 0 s = coeff p.val A.carrier 0 t := by
    dsimp only [s]
    rw [← hd, ← map_pow, ← map_mul, ← mul_assoc, (hu.pow m).mul_val_inv, one_mul]
  refine ⟨s, cancelScale A m fun w hw => ?_⟩
  rw [hs, ← hx]
  exact ht w hw

/-- Every mixed function over the ground field admits a single simultaneous
sharp approximant, since some power of p scales it into the plus ring. -/
theorem exists_approximation (c : Cyclo p) (A : MixedPair.{0} p.val)
    (ι : 𝒪[c.C] →+* A.pair.plus) (h : A.carrier) :
    ∃ s : uniformTilt p.val A.carrier, Approximates A h (coeff p.val A.carrier 0 s) := by
  obtain ⟨m, hm⟩ := A.nil.out.exists_pow_mul h
  exact exists_of_fraction c A ι h m
    ⟨_, A.pair.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hm⟩ rfl

end Construction

section Stages

open StageChart

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {V : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] {J : Stages V.obj I}
  {p : Nat.Primes} [Fact p.val.Prime]

/-- Apply the estimate to a localized function on the given ordinary
diagram. The numerator and clearing exponent come from that very stage. -/
theorem exists_atStage (c : Cyclo p) (A : MixedPair.{0} p.val)
    (ι : 𝒪[c.C] →+* A.pair.plus) (J : Stages V.obj I)
    (e : (integralPresheaf S Γ).obj (op V) →+* A.pair.plus) (i : I)
    (h : Localization.Away (p.val : Γ.obj (op (J.F.obj i)))) :
    ∃ s : uniformTilt p.val A.carrier,
      Approximates A (localizedStage J A e i h) (coeff p.val A.carrier 0 s) := by
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (p.val : Γ.obj (op (J.F.obj i))) h
  refine exists_of_fraction c A ι _ m (e (stageMap S Γ (leg S J i) x)) ?_
  rw [← localizedStage_apply J A e i, ← hx, map_mul, map_pow, map_natCast, map_natCast, mul_comm]

variable {q : ℕ} {B : MixedPair q} {h a : B.carrier}

/-- Use the actual finite-stage unit on the right chart or the intersection.
The integral inverse of the sharp gives integrality of this stage inverse. -/
theorem Approximates.closeUnit (H : Approximates B h a) {D : MixedPair.{0} q}
    (f : Pair.Hom B.pair D.pair)
    (e : (integralPresheaf S Γ).obj (op V) →+* D.pair.plus) (i : I)
    (u : (Localization.Away (q : Γ.obj (op (J.F.obj i))))ˣ)
    (hu : localizedStage J D e i u = f.toRingHom h)
    (ha : ∃ t ∈ D.pair.plus, f.toRingHom a * t = 1) :
    CloseUnit J D e (f.toRingHom a) := by
  have hi : f.toRingHom h * localizedStage J D e i ↑u⁻¹ = 1 := by
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  obtain ⟨t, ht, he⟩ := (H.map f).inverse_iff.mpr ha
  have eq := (IsUnit.of_mul_eq_one t he).mul_left_cancel (hi.trans he.symm)
  refine ⟨i, u, (H.map f).close ?_ hi⟩
  rwa [eq]

end Stages

end LaurentApproximation

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
