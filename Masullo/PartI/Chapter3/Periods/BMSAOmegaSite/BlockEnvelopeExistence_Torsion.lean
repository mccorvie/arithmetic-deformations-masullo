module

public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Envelope
import TauCeti.RingTheory.Prismatic.Crystalline
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Span.Basic
import StacksFrontier.Homology.Tor.Presentation

/-!
# A receiving test over the period base with p-torsion in its residue

Complete, Theorem I.3.5.3.1, p. 102, and BS Lemma 16.10(2), p. 110.
Specialize q to one along A_inf → W(k), for a residue field k of the tilt.
The q-PD ideal is (p) and the residue is k. Thus a universal property on
all pointed tests cannot use cancellation of p in T/J.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti DeltaRing QCrys
open Masullo.ADII.Scholze
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime]

section Crystalline

variable {B : Type} [CommRing B] [DeltaRing p.val B]

private theorem crystalline_pair (hr : IsRegular (p.val : B))
    (hc : IsDerivedComplete (Ideal.span {(p.val : B)}) B) :
    IsQPD (⟨PrismCat.of (Prism.crystalline hr hc), Prism.isBounded_crystalline hr hc⟩ : BP p.val)
      (1 : B) (Ideal.span {(p.val : B)}) := by
  have hq : qInteger (1 : B) p.val = p.val := qInteger_one_left _
  have h0 : Ideal.span {(1 : B) - 1} = ⊥ := by rw [sub_self, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {(p.val : B), qInteger (1 : B) p.val} = Ideal.span {(p.val : B)} := by
    rw [hq, Set.pair_eq_singleton]
  have hf : Ideal.span {(p.val : B)} ≤ frobeniusPreimageIdeal p.val (1 : B) := by
    rw [Ideal.span_singleton_le_iff_mem, mem_frobeniusPreimageIdeal, hq, map_natCast]
  let e := Submodule.quotEquivOfEqBot (Ideal.span {(1 : B) - 1}) h0
  refine ⟨delta_one, ?_, (Prism.crystalline_ideal hr hc).trans (by rw [← hq]), hq.symm ▸ hr,
    hI.symm ▸ hc, ?_, hf, ?_, ?_, ?_⟩
  · change (1 : B) - 1 ∈ _
    rw [sub_self]
    exact zero_mem _
  · change TauCeti.IsDerivedComplete (Ideal.span {(p.val : B), qInteger (1 : B) p.val}) _
    rw [hI]
    exact hc.of_linearEquiv (LinearEquiv.toSpanSingletonOfInjective (p.val : B) hr.right)
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have he := pAnalog_mul_gamma (hf hx)
    have hp : 2 ≤ p.val := p.property.two_le
    refine Ideal.mem_span_singleton.mpr ⟨(p.val : B) ^ (p.val - 2) * y ^ p.val, hr.left ?_⟩
    change (p.val : B) * gamma p.val (1 : B) _ = (p.val : B) * _
    rw [hq, mul_add, DeltaRing.frobenius_apply] at he
    rw [add_right_cancel he, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add,
      Nat.add_sub_cancel' hp]
  · intro x y hxy
    apply e.injective
    apply hr.left
    have h := congrArg e hxy
    change e ((p.val : B ⧸ Ideal.span {(1 : B) - 1}) * x) =
      e ((p.val : B ⧸ Ideal.span {(1 : B) - 1}) * y) at h
    simpa only [← nsmul_eq_mul, map_nsmul] using h
  · have : Module.Flat B (B ⧸ Ideal.span {(1 : B) - 1}) := Module.Flat.of_linearEquiv e
    refine ⟨0, fun N _ i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact isZero_Tor_succ_of_flat _ N k

/-- Restrict the residue map of a base along a map to a q-PD pair. -/
private def testOfHom (s : QBase p) {Z : BP p.val} (φ : Prism.Hom s.P.obj.prism Z.obj.prism)
    (J : Ideal Z.obj.carrier) (h : IsQPD Z (φ.toRingHom s.q) J)
    (ho : s.H ≤ J.comap φ.toRingHom) : QTest s where
  U := Under.mk (ObjectProperty.homMk (X := s.P) (Y := Z) φ)
  J := J
  pair := h
  over := ho
  scalar := (Ideal.quotientMap J φ.toRingHom ho).comp s.quotient.toRingHom
  scalar_reduce x := by
    change Ideal.quotientMap J φ.toRingHom ho (s.quotient (s.reduce x)) = _
    rw [QBase.quotient, RingEquiv.trans_apply,
      RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk]
    exact Ideal.quotientMap_mk

end Crystalline

section Residue

variable {P : Type} [CommRing P] [CharP P p.val] [PerfectRing P p.val]

/-- A perfect residue field in which a parameter becomes one. -/
private theorem residue_field {e : P} (h : ¬IsUnit (e - 1)) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p.val)
      (_ : PerfectRing k p.val) (g : P →+* k), g e = 1 := by
  obtain ⟨m, hm, he⟩ := exists_max_ideal_of_mem_nonunits h
  let _ : Field (P ⧸ m) := Ideal.Quotient.field m
  have : CharP (P ⧸ m) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk m), CharP.cast_eq_zero, map_zero])
  have : PerfectRing (P ⧸ m) p.val := by
    refine PerfectRing.ofSurjective (P ⧸ m) p.val fun x => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := (frobeniusEquiv P p.val).surjective y
    exact ⟨Ideal.Quotient.mk m z, (map_pow (Ideal.Quotient.mk m) z p.val).symm⟩
  refine ⟨P ⧸ m, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mk m, ?_⟩
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk m), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr he

/-- Specialization at q = 1 sends the Frobenius preimage of [p]q to p. -/
private theorem witt_specialize {k : Type} [Field k] [CharP k p.val] [PerfectRing k p.val]
    (g : P →+* k) {e : P} (he : g e = 1) :
    ∃ f : WittVector p.val P →+* WittVector p.val k,
      f (WittVector.teichmuller p.val e) = 1 ∧ IsDeltaMap p.val f ∧
      ∀ x, DeltaRing.frobenius p.val (WittVector p.val P) x =
        qInteger (WittVector.teichmuller p.val e) p.val → f x = p.val := by
  let f : WittVector p.val P →+* WittVector p.val k := WittVector.map g
  have hq : f (WittVector.teichmuller p.val e) = 1 := by
    change WittVector.map g (WittVector.teichmuller p.val e) = 1
    rw [WittVector.map_teichmuller, he, map_one]
  have hd : IsDeltaMap p.val f := isDeltaMap_wittVector f
  refine ⟨f, hq, hd, fun x hx => ?_⟩
  have hi : Function.Injective (DeltaRing.frobenius p.val (WittVector p.val k)) := by
    rw [frobenius_wittVector]
    exact (WittVector.frobenius_bijective p.val k).1
  apply hi
  rw [← hd.map_frobenius, hx, map_qInteger, hq, qInteger_one_left, map_natCast]

private theorem witt_parameter (e : P) :
    (WittVector.teichmuller p.val e - 1 : WittVector p.val P).coeff 0 = e - 1 := by
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]

/-- The quotient of W(k) by p is nonzero and killed by p. -/
private theorem witt_residue (k : Type) [Field k] [CharP k p.val] :
    Nontrivial (WittVector p.val k ⧸ Ideal.span {(p.val : WittVector p.val k)}) ∧
      (p.val : WittVector p.val k ⧸ Ideal.span {(p.val : WittVector p.val k)}) = 0 := by
  constructor
  · refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
    have hu := (Ideal.span_singleton_eq_top.mp h).map
      (WittVector.constantCoeff (p := p.val) (R := k))
    rw [map_natCast, CharP.cast_eq_zero] at hu
    exact not_isUnit_zero hu
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p.val : WittVector p.val k)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

end Residue

variable (c : Cyclo p)

local notation "O♭" => PreTilt (valuationRing c.C) p.val
local notation "W" => WittVector p.val O♭
local notation "b" => QBase.period c

local instance torsionNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance torsionComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable [PeriodPair c]

/-- The parameter ε − 1 is not invertible in the tilt. -/
private theorem parameter_nonunit : ¬IsUnit (c.ε - 1) := by
  intro h
  have hm : IsUnit (mu p.val c.C c.ε) := by
    rw [WittVector.isUnit_iff_isUnit_coeff_zero]
    exact (witt_parameter (p := p) c.ε).symm ▸ h
  have hx : IsUnit c.ξ := by
    rw [period_xi_eq c]
    exact isUnit_of_dvd_unit ⟨_, (xi_spec p.val c.C c.ε c.roots).symm⟩ hm
  have h0 : (b).reduce c.ξ = 0 :=
    RingHom.mem_ker.mp ((b).kernel.ge (Ideal.mem_span_singleton_self c.ξ))
  have hu : IsUnit ((b).reduce c.ξ) := hx.map (b).reduce
  rw [show (b).reduce c.ξ = 0 from h0] at hu
  exact not_isUnit_zero (M₀ := valuationRing c.C) hu

/-- Paper: BS Lemma 16.10(2), p. 110, over the period base of Complete
I.3.5.3.1, p. 102. There is a pointed test whose nonzero residue is killed
by p. The universal property of the period block includes such tests. -/
theorem exists_torsion_test :
    ∃ X : ((qPoints b).obj (op integerPoint)).Elements,
      Nontrivial (X.obj.U.right.obj.carrier ⧸ X.obj.J) ∧
        (p.val : X.obj.U.right.obj.carrier ⧸ X.obj.J) = 0 := by
  obtain ⟨k, _, _, _, g, hg⟩ := residue_field (p := p) (parameter_nonunit c)
  obtain ⟨f, hq, hd, hf⟩ := witt_specialize g hg
  let B := WittVector p.val k
  have hr : IsRegular (p.val : B) := WittVector.isRegular_natCast
  have hc : TauCeti.IsDerivedComplete (Ideal.span {(p.val : B)}) B := .of_isAdicComplete
  let Z : BP p.val := ⟨PrismCat.of (Prism.crystalline hr hc), Prism.isBounded_crystalline hr hc⟩
  have hξ : f c.ξ = p.val := by
    apply hf
    rw [frobenius_wittVector]
    exact (WittVector.frobeniusEquiv p.val O♭).apply_symm_apply _
  let φ : Prism.Hom (b).P.obj.prism Z.obj.prism := ⟨f, hd, by
    rw [(b).pair.prismIdeal]
    refine le_of_eq ((Ideal.map_span f _).trans ?_)
    refine ((congrArg Ideal.span Set.image_singleton).trans ?_).trans
      (Prism.crystalline_ideal hr hc).symm
    exact congrArg (fun z => Ideal.span {z}) ((map_qInteger f (b).q p.val).trans
      ((congrArg (qInteger · p.val) hq).trans (qInteger_one_left _)))⟩
  have ho : (b).H ≤ (Ideal.span {(p.val : B)}).comap f :=
    (Ideal.span_singleton_le_iff_mem ((Ideal.span {(p.val : B)}).comap f)).mpr
      (Ideal.mem_comap.mpr (hξ.symm ▸ Ideal.mem_span_singleton_self _))
  let T : QTest b := testOfHom b φ (Ideal.span {(p.val : B)})
    (Eq.subst (motive := fun z => IsQPD Z z (Ideal.span {(p.val : B)})) hq.symm
      (crystalline_pair hr hc)) ho
  have : IsAdicComplete (Ideal.span {(p.val : (b).V)}) (b).V := c.adic
  refine ⟨((qPoints b).obj (op integerPoint)).elementsMk T
    (CommAlgCat.ofHom (X := (qTarget b).obj integerPoint) (Y := QTest.residue b T)
      ((Algebra.ofId (b).V (QTest.residue b T)).comp (integerTargetEquiv b).toAlgHom)),
    (witt_residue k).1, (witt_residue k).2⟩

end Masullo.Foundations.PrismaticSite
