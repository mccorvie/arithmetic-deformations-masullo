module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.WittVector.RegularSequence
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.WittVector.Quotient
import Mathlib.RingTheory.Valuation.Integral

/-!
# Untilting a faithfully flat residue extension for André's construction

Paper: Complete Theorem I.3.5.3.1, pp. 102–103. We give a single-polynomial reduction
towards André's lemma (BS §§7 and 10). For a compatible system of roots of `p` we use the
generator `[t] - p` of the Fontaine kernel. The polynomial equation over the Witt vectors
and the faithfully flat map on the characteristic-`p` side are inputs.

The hypothesis `Fact ¬IsUnit (p : R)` for `PreTilt` follows from nontriviality by
`IsIntegralPerfectoid.not_isUnit_natCast`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open TauCeti.Perfectoid WittVector Ideal
open scoped nonZeroDivisors Polynomial Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "WQ(" q ", " s ")" => _ ⧸ Ideal.span {teichmuller q s - q}

section Witt

variable {P : Type} [CommRing P] [CharP P p] [PerfectRing P p]

private theorem distinguished (s : P) : (teichmuller p s - p).IsDistinguished := by
  rw [show teichmuller p s - p = teichmuller p s + p * (-1) by
    rw [mul_neg_one, sub_eq_add_neg], isDistinguished_teichmuller_add_p_mul_iff,
    ← constantCoeff_apply, map_neg, map_one]
  exact isUnit_one.neg

private theorem coeffZero (s : P) : (teichmuller p s - p).coeff 0 = s := by
  rw [← constantCoeff_apply, map_sub, map_natCast, CharP.cast_eq_zero P p, sub_zero,
    constantCoeff_apply, teichmuller_coeff_zero]

/-- The quotient by `[s] - p` is integral perfectoid when the perfect base is complete at `s`. -/
theorem quotientPerfectoid (s : P) (hc : IsAdicComplete (span {s}) P) :
    IsIntegralPerfectoid p WQ(p, s) := by
  have : IsAdicComplete (span {(teichmuller p s - p).coeff 0}) P := by
    rw [coeffZero]
    exact hc
  exact (distinguished s).isIntegralPerfectoid_quotient

/-- Regularity of `s` implies regularity of `p` in the untilt. TauCeti reduces a multiple of
`[s] - p` modulo `p`, cancels `s` in the base, and then cancels `p` in the Witt ring. -/
theorem quotientRegular {s : P} (hs : s ∈ P⁰) : (p : WQ(p, s)) ∈ (WQ(p, s))⁰ := by
  have h := mk_natCast_mem_nonZeroDivisors (teichmuller p s - (p : WittVector p P))
    (by rw [coeffZero]; exact hs)
  rw [map_natCast] at h
  exact h

/-- The residue ring of the untilt is the quotient by the zeroth Witt coordinate. -/
def residueEquiv (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] [PerfectRing S p]
    (s : S) : ModP WQ(p, s) p ≃+* S ⧸ span {s} :=
  (span {teichmuller p s - p}).wittVectorQuotientPEquiv.trans
    (quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, constantCoeff_apply, coeffZero]))

/-- On Witt representatives reduction is the constant coefficient modulo `s`. -/
theorem residueEquiv_apply (s : P) (w : WittVector p P) :
    residueEquiv p s (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ w)) =
      Ideal.Quotient.mk _ (w.coeff 0) := by
  rw [residueEquiv, RingEquiv.trans_apply, wittVectorQuotientPEquiv_mk_mk, quotEquivOfEq_mk]

end Witt

section Source

variable {R : Type} [CommRing R] [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
  {t : PreTilt R p}

/-- A system of roots of `p` determines the generator `[t] - p` of the Fontaine kernel. -/
theorem kerTheta (ht : t.untilt = (p : R)) :
    RingHom.ker (fontaineTheta R p) = span {teichmuller p t - p} := by
  apply (IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished ?_).mpr
  · exact distinguished t
  · rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, map_natCast, ht, sub_self]

/-- Regularity of `p` passes to the chosen element of the tilt. -/
theorem tiltRegular (ht : t.untilt = (p : R)) (hreg : (p : R) ∈ R⁰) :
    t ∈ (PreTilt R p)⁰ :=
  PreTilt.mem_nonZeroDivisors_of_untilt (ht.symm ▸ hreg)

/-- The source tilt is already complete at the chosen element. -/
theorem tiltComplete (ht : t.untilt = (p : R)) :
    IsAdicComplete (span {t}) (PreTilt R p) := by
  apply (IsIntegralPerfectoid.isAdicComplete_preTilt_iff (dvd_of_eq ht)).mpr
  rw [ht]
  infer_instance

/-- Transport a compatible system of roots of `p` in the integers of a valued field to `R`. -/
theorem existsTiltOfRoots {C Γ : Type} [Field C] [LinearOrderedCommGroupWithZero Γ]
    [Valued C Γ] (ι : 𝒪[C] →+* R) (r : ℕ → 𝒪[C]) (h0 : r 0 = (p : 𝒪[C]))
    (hr : ∀ n, r (n + 1) ^ p = r n) : ∃ t : PreTilt R p, t.untilt = (p : R) := by
  have hpow (n : ℕ) : ι (r (n + 1)) ^ p = ι (r n) := by rw [← map_pow, hr]
  exact ⟨PreTilt.ofRoots (fun n ↦ ι (r n)) hpow,
    (PreTilt.untilt_ofRoots _ hpow).trans (by rw [h0, map_natCast])⟩

/-- Over the integers of an algebraically closed valued field a suitable system exists. -/
theorem existsTilt {C Γ : Type} [Field C] [LinearOrderedCommGroupWithZero Γ]
    [Valued C Γ] [IsAlgClosed C] (ι : 𝒪[C] →+* R) :
    ∃ t : PreTilt R p, t.untilt = (p : R) := by
  have : IsIntegrallyClosed 𝒪[C] :=
    Valuation.Integers.isIntegrallyClosed_integers (Valued.v (R := C))
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝒪[C] := .of_isIntegrallyClosed_of_isAlgClosed C
  choose f hf using fun x : 𝒪[C] ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  exact existsTiltOfRoots ι (fun n ↦ f^[n] (p : 𝒪[C])) rfl fun n ↦
    (congrArg (· ^ p) (Function.iterate_succ_apply' f n _)).trans (hf _)

/-- Sharp identifies the residue ring on the tilt with the residue ring of the source. -/
def sharpEquiv (ht : t.untilt = (p : R)) : PreTilt R p ⧸ span {t} ≃+* ModP R p :=
  (PreTilt.quotientSpanEquiv (dvd_of_eq ht)).trans (quotEquivOfEq (by rw [ht]))

/-- The source residue isomorphism on representatives. -/
theorem sharpEquiv_apply (ht : t.untilt = (p : R)) (a : PreTilt R p) :
    sharpEquiv ht (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a.untilt := by
  rw [sharpEquiv, RingEquiv.trans_apply, PreTilt.quotientSpanEquiv_mk, quotEquivOfEq_mk]

variable {P : Type} [CommRing P] [CharP P p] [PerfectRing P p] (g : PreTilt R p →+* P)

/-- Reduction of the given map of perfect rings at the chosen element. -/
def tiltResidueMap (t : PreTilt R p) : PreTilt R p ⧸ span {t} →+* P ⧸ span {g t} :=
  quotientMap _ g <| span_le.mpr <| Set.singleton_subset_iff.mpr <|
    mem_comap.mpr (mem_span_singleton_self _)

/-- Reduction acts on representatives by the given map. -/
theorem tiltResidueMap_apply (t a : PreTilt R p) :
    tiltResidueMap g t (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (g a) :=
  quotientMap_mk

/-- The map from `R` into the untilt induced by functoriality of Witt vectors. -/
def untiltMap (ht : t.untilt = (p : R)) : R →+* WQ(p, g t) :=
  (quotientMap (span {teichmuller p (g t) - p}) (WittVector.map g)
    (I := RingHom.ker (fontaineTheta R p)) (by
      rw [kerTheta ht, span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_comap,
        map_sub, map_teichmuller, map_natCast]
      exact mem_span_singleton_self _)).comp
    (RingHom.quotientKerEquivOfSurjective
      IsIntegralPerfectoid.surjective_fontaineTheta).symm.toRingHom

/-- On a Fontaine lift the untilt map applies the Witt functor and takes the quotient. -/
theorem untiltMap_apply (ht : t.untilt = (p : R)) (w : WittVector p (PreTilt R p)) :
    untiltMap g ht (fontaineTheta R p w) = Ideal.Quotient.mk _ (WittVector.map g w) := by
  rw [untiltMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply, quotientMap_mk]

/-- The residue square commutes, as seen on Teichmüller lifts. -/
theorem residueSquare (ht : t.untilt = (p : R)) (a : PreTilt R p ⧸ span {t}) :
    residueEquiv p (g t) (ModP.map p (untiltMap g ht) (sharpEquiv ht a)) =
      tiltResidueMap g t a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [sharpEquiv_apply, ModP.map_mk, ← fontaineTheta_teichmuller, untiltMap_apply,
    map_teichmuller, residueEquiv_apply, teichmuller_coeff_zero, tiltResidueMap_apply]

/-- Faithful flatness on the tilted residue rings gives faithful flatness modulo `p`. -/
theorem faithfullyFlat_modP (ht : t.untilt = (p : R)) (hflat : (tiltResidueMap g t).FaithfullyFlat) :
    (ModP.map p (untiltMap g ht)).FaithfullyFlat := by
  have heq : ModP.map p (untiltMap g ht) =
      (residueEquiv p (g t)).symm.toRingHom.comp
        ((tiltResidueMap g t).comp (sharpEquiv ht).symm.toRingHom) := by
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨b, rfl⟩ := (sharpEquiv ht).surjective a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    exact (RingEquiv.eq_symm_apply _).mpr (residueSquare g ht b)
  rw [heq]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ _
    (RingHom.FaithfullyFlat.respectsIso.2 _ _ hflat)

/-- A monic polynomial of positive degree admits a monic Fontaine lift. Reduction of that lift
modulo `p` (constant Witt coefficient) preserves monicity and the same positive degree. -/
theorem existsMonicLift (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]
    [IsIntegralPerfectoid p S] [Fact ¬IsUnit (p : S)] {f : S[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    ∃ F : (WittVector p (PreTilt S p))[X], F.map (fontaineTheta S p) = f ∧
      F.Monic ∧ F.natDegree = f.natDegree ∧ (F.map constantCoeff).Monic ∧
      (F.map constantCoeff).natDegree = f.natDegree ∧ 0 < (F.map constantCoeff).natDegree := by
  have : Nontrivial (PreTilt S p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hs : Function.Surjective (fontaineTheta S p) := IsIntegralPerfectoid.surjective_fontaineTheta
  obtain ⟨F, hF, heq, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr (Polynomial.map_surjective _ hs f)) hf
  have hdeg := (hm.natDegree_map constantCoeff).trans heq
  exact ⟨F, hF, hm, heq, hm.map _, hdeg, hdeg.symm ▸ hd⟩

/-- The Witt equation makes the image of `[x]` a root of the original polynomial.
This step needs neither monicity nor flatness. -/
theorem rootOfWittEquation (ht : t.untilt = (p : R)) {f : R[X]}
    {F : (WittVector p (PreTilt R p))[X]} (hF : F.map (fontaineTheta R p) = f)
    {x : P} {Y : WittVector p P}
    (heq : teichmuller p (g t) * Y =
      F.eval₂ (WittVector.map g) (teichmuller p x) + p * Y) :
    (f.map (untiltMap g ht)).IsRoot (Ideal.Quotient.mk _ (teichmuller p x)) := by
  have hcomp : (untiltMap g ht).comp (fontaineTheta R p) =
      (Ideal.Quotient.mk (span {teichmuller p (g t) - p})).comp (WittVector.map g) :=
    RingHom.ext (untiltMap_apply g ht)
  rw [Polynomial.IsRoot.def, ← hF, Polynomial.map_map, hcomp, Polynomial.eval_map,
    ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact ⟨Y, by rw [sub_mul, heq, add_sub_cancel_right]⟩

/-- A complete regular extension on the tilted side with faithfully flat special fibre gives
a `p`-regular integral perfectoid extension, faithfully flat modulo `p`, with the specified root. -/
theorem untiltExtension (ht : t.untilt = (p : R)) (hc : IsAdicComplete (span {g t}) P)
    (hreg : g t ∈ P⁰) (hflat : (tiltResidueMap g t).FaithfullyFlat)
    {f : R[X]} {F : (WittVector p (PreTilt R p))[X]} (hF : F.map (fontaineTheta R p) = f)
    {x : P} {Y : WittVector p P}
    (heq : teichmuller p (g t) * Y =
      F.eval₂ (WittVector.map g) (teichmuller p x) + p * Y) :
    IsIntegralPerfectoid p WQ(p, g t) ∧ (p : WQ(p, g t)) ∈ (WQ(p, g t))⁰ ∧
      (ModP.map p (untiltMap g ht)).FaithfullyFlat ∧
      ∃ z : WQ(p, g t), (f.map (untiltMap g ht)).IsRoot z :=
  ⟨quotientPerfectoid _ hc, quotientRegular hreg, faithfullyFlat_modP g ht hflat,
    _, rootOfWittEquation g ht hF heq⟩

end Source

end Masullo.Foundations.PrismaticSite.AOmega.Andre
