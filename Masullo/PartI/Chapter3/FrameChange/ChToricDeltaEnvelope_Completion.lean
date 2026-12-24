module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Polynomial
public import TauCeti.RingTheory.DeltaRing.Completion
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Completion_Imports

/-! # Toric δ-maps and regular sequences on completed polynomial rings -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric

open TauCeti DeltaRing MvPolynomial RingTheory.Sequence
variable {S D : Type*} [CommRing S] [CommRing D] {d p : ℕ}
local notation "P" => MvPolynomial (Fin d) S

/-- Write the rank-one coordinates as variables plus chosen constants. -/
def translate (a : Fin d → S) : P ≃ₐ[S] P :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (a i)) (aeval fun i => X i - C (a i))
    (by ext i; simp) (by ext i; simp)

theorem translate_X (a : Fin d → S) (i : Fin d) :
    translate a (X i) = X i + C (a i) := aeval_X _ _

theorem translate_C (a : Fin d → S) (s : S) :
    translate a (C s) = C s := (translate a).commutes _

/-- Translation of the quotient presentation to difference coordinates. -/
def coordinates (a : Fin d → S) : ToricDeltaPoly S d ≃+* P :=
  ((ToricDeltaPoly.poly S d).trans (translate a)).toRingEquiv

theorem coordinates_t (a : Fin d → S) (i : Fin d) :
    coordinates a (ToricDeltaPoly.t S d i) = X i + C (a i) := by
  change translate a (ToricDeltaPoly.poly S d _) = _
  rw [ToricDeltaPoly.poly_t, translate_X]

theorem coordinates_C (a : Fin d → S) (s : S) :
    coordinates a (algebraMap S _ s) = C s := by
  change translate a (ToricDeltaPoly.poly S d _) = _
  rw [ToricDeltaPoly.poly_C, translate_C]

section Completion
variable [Fact p.Prime] [DeltaRing p S] [DeltaRing p D]

/-- δ on the polynomials in the translated parameters. -/
@[instance_reducible] def translatedDelta (p : ℕ) [Fact p.Prime] [DeltaRing p S]
    (a : Fin d → S) : DeltaRing p P := pullDelta p (coordinates a).symm

theorem coordinates_delta (a : Fin d → S) :
    letI := translatedDelta p a
    IsDeltaMap p (coordinates a).toRingHom := by
  let := translatedDelta p a
  refine ⟨fun x => (coordinates a).symm.injective ?_⟩
  have h := (pullDelta_map p (coordinates a).symm).map_delta (coordinates a x)
  change (coordinates a).symm (delta p (coordinates a x)) =
    delta p ((coordinates a).symm (coordinates a x)) at h
  change (coordinates a).symm (coordinates a _) = (coordinates a).symm (delta p (coordinates a x))
  rw [h, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem translated_eval_delta (a : Fin d → S) {c : S →+* D} (hc : IsDeltaMap p c)
    (y : Fin d → D) (hy : ∀ i, delta p (y i + c (a i)) = 0) :
    letI := translatedDelta p a
    IsDeltaMap p (eval₂Hom c y) := by
  let := translatedDelta p a
  apply ((coordinates_delta (p := p) a).comp_iff_of_surjective (coordinates a).surjective).mp
  apply (ToricDeltaPoly.isDeltaMap_iff _).mpr
  constructor
  · have he : ((eval₂Hom c y).comp (coordinates a).toRingHom).comp (algebraMap S _) = c := by
      ext s
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        coordinates_C, eval₂Hom_C]
    rwa [he]
  intro i
  change delta p (eval₂Hom c y (coordinates a _)) = _
  rw [coordinates_t, map_add, eval₂Hom_X', eval₂Hom_C, hy]

local notation "ι(" L ")" => algebraMap P (AdicCompletion L P)
local notation "A(" L ")" => AdicCompletion L P

/-- The δ-structure on either adic completion in the translated coordinates. -/
@[instance_reducible] def completedDelta (a : Fin d → S) {L : Ideal P}
    (hp : (p : P) ∈ L) : DeltaRing p A(L) :=
  letI := translatedDelta p a
  DeltaRing.adicCompletion (p := p) hp

variable {L : Ideal (MvPolynomial (Fin d) S)} {K : Ideal D}

theorem completed_toric (a : Fin d → S) (hp : (p : P) ∈ L) (i : Fin d) :
    letI : DeltaRing p A(L) := completedDelta (p := p) a hp
    delta p (ι(L) (X i + C (a i))) = 0 := by
  let := translatedDelta p a
  let := completedDelta (p := p) a hp
  rw [← coordinates_t]
  exact (((PeriodEnvelope.delta_of (p := p) hp).comp (coordinates_delta a)).map_delta
    (ToricDeltaPoly.t S d i)).symm.trans (by rw [ToricDeltaPoly.delta_t, map_zero])

theorem completed_coeff (a : Fin d → S) (hp : (p : P) ∈ L) :
    letI : DeltaRing p A(L) := completedDelta (p := p) a hp
    IsDeltaMap p ((ι(L)).comp (C : S →+* P)) := by
  let := translatedDelta p a
  let := completedDelta (p := p) a hp
  have hc : C = (coordinates a).toRingHom.comp (algebraMap S _) :=
    RingHom.ext fun x => (coordinates_C a x).symm
  rw [hc]
  exact (PeriodEnvelope.delta_of (p := p) hp).comp
    ((coordinates_delta a).comp (ToricDeltaPoly.delta_base S d p))

/-- The density argument works whenever the ideal defining the completion maps
into an ideal of completeness of the target. -/
theorem completed_lift [IsAdicComplete K D] (a : Fin d → S) (hp : (p : P) ∈ L)
    (fg : L.FG) {c : S →+* D} (hc : IsDeltaMap p c) (y : Fin d → D)
    (hy : ∀ i, delta p (y i + c (a i)) = 0) (hm : L.map (eval₂Hom c y) ≤ K) :
    letI : DeltaRing p A(L) := completedDelta (p := p) a hp
    ∃! f : A(L) →+* D, IsDeltaMap p f ∧ f.comp ((ι(L)).comp (C : S →+* P)) = c ∧
      ∀ i, f (ι(L) (X i)) = y i := by
  let := translatedDelta p a
  let := completedDelta (p := p) a hp
  let f := AdicCompletion.liftOfComplete _ hm
  have he (z) : f (ι(L) z) = eval₂Hom c y z := AdicCompletion.liftOfComplete_algebraMap _ _ _
  refine ⟨f, ⟨PeriodEnvelope.delta_lift fg hp (translated_eval_delta a hc y hy) hm,
    RingHom.ext fun s => (he (C s)).trans (eval₂Hom_C _ _ _),
    fun i => (he (X i)).trans (eval₂Hom_X' _ _ _)⟩, ?_⟩
  rintro g ⟨-,cg,tg⟩
  have eg : g.comp (ι(L)) = eval₂Hom c y :=
    MvPolynomial.ringHom_ext (fun s => (RingHom.congr_fun cg s).trans (eval₂Hom_C c y s).symm)
      (fun i => (tg i).trans (eval₂Hom_X' c y i).symm)
  apply AdicCompletion.liftOfComplete_unique fg _ hm _ eg
  rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, eg]

end Completion

section Reduction

variable {I : Ideal S}
local notation "L" => Ideal.map (C : S →+* P) I
local notation "A" => AdicCompletion L P
local notation "ι" => algebraMap P A
local notation "Q(" n ")" => A ⧸ Ideal.map ι (L ^ n)

/-- Finite reductions are ordinary polynomial algebras over the reduced base.
After translating, the given differences become the standard variables. -/
def reductionEquiv (fg : I.FG) (n : ℕ) (a : Fin d → S) :
    Q(n) ≃+* MvPolynomial (Fin d) (S ⧸ I ^ n) :=
  (AdicCompletion.quotientMapPowAlgEquiv (Ideal.FG.map fg C) n).toRingEquiv.trans
    ((Ideal.quotEquivOfEq (Ideal.map_pow C I n).symm).trans
      ((quotientEquivQuotientMvPolynomial (I ^ n)).symm.toRingEquiv.trans
        (translate (Ideal.Quotient.mk (I ^ n) ∘ a)).toRingEquiv))

theorem reductionEquiv_diff (fg : I.FG) (n : ℕ) (a : Fin d → S) (i : Fin d) :
    reductionEquiv fg n a (Ideal.Quotient.mk (Ideal.map ι (L ^ n)) (ι (X i) - ι (C (a i)))) = X i := by
  rw [← map_sub]
  let e := AdicCompletion.quotientMapPowAlgEquiv (Ideal.FG.map fg (C : S →+* P)) n
  change translate _ ((quotientEquivQuotientMvPolynomial _).symm
    (Ideal.quotEquivOfEq _ (e (Ideal.Quotient.mk _ _)))) = _
  rw [show e (Ideal.Quotient.mk _ (ι (X i - C (a i)))) =
      Ideal.Quotient.mk _ (X i - C (a i)) from e.commutes _,
    Ideal.quotEquivOfEq_mk, quotientEquivQuotientMvPolynomial_symm_mk, map_sub,
    map_X, map_C, map_sub, translate_X, translate_C, Function.comp_apply, add_sub_cancel_right]

/-- Relative weak regularity, including the case of a zero coefficient ring. -/
theorem differences_weaklyRegular (fg : I.FG) (n : ℕ) (a : Fin d → S) :
    IsWeaklyRegular Q(n) ((List.finRange d).map fun i =>
      Ideal.Quotient.mk (Ideal.map ι (L ^ n)) (ι (X i) - ι (C (a i)))) := by
  let e := reductionEquiv fg n a
  have heq (l : List Q(n)) :
      IsWeaklyRegular Q(n) l ↔ IsWeaklyRegular (MvPolynomial (Fin d) (S ⧸ I ^ n)) (l.map e.toRingHom) :=
    e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x => map_mul e r x))
  rw [heq, List.map_map]
  have he : (reductionEquiv fg n a).toRingHom ∘
      (fun i => Ideal.Quotient.mk (Ideal.map ι (L ^ n)) (ι (X i) - ι (C (a i)))) = X :=
    funext (reductionEquiv_diff fg n a)
  rw [he]
  exact isWeaklyRegular_map_X _ (List.nodup_finRange d)

/-- With a nonzero residue ring the generated ideal is proper as well. -/
theorem differences_regular (fg : I.FG) (n : ℕ) [Nontrivial (S ⧸ I ^ n)] (a : Fin d → S) :
    RingTheory.Sequence.IsRegular Q(n) ((List.finRange d).map fun i =>
      Ideal.Quotient.mk (Ideal.map ι (L ^ n)) (ι (X i) - ι (C (a i)))) := by
  let e := reductionEquiv fg n a
  have heq (l : List Q(n)) :
      RingTheory.Sequence.IsRegular Q(n) l ↔
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin d) (S ⧸ I ^ n)) (l.map e.toRingHom) :=
    e.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x => map_mul e r x))
  rw [heq, List.map_map]
  have he : (reductionEquiv fg n a).toRingHom ∘
      (fun i => Ideal.Quotient.mk (Ideal.map ι (L ^ n)) (ι (X i) - ι (C (a i)))) = X :=
    funext (reductionEquiv_diff fg n a)
  rw [he]
  exact isRegular_map_X _ (List.nodup_finRange d)

theorem reductionEquiv_C (fg : I.FG) (n : ℕ) (a : Fin d → S) (s : S) :
    reductionEquiv fg n a (Ideal.Quotient.mk _ (ι (C s))) = C (Ideal.Quotient.mk _ s) := by
  let e := AdicCompletion.quotientMapPowAlgEquiv (Ideal.FG.map fg (C : S →+* P)) n
  change translate _ ((quotientEquivQuotientMvPolynomial _).symm
    (Ideal.quotEquivOfEq _ (e (Ideal.Quotient.mk _ _)))) = _
  rw [show e (Ideal.Quotient.mk _ (ι (C s))) = Ideal.Quotient.mk _ (C s) from e.commutes _,
    Ideal.quotEquivOfEq_mk, quotientEquivQuotientMvPolynomial_symm_mk, map_C, translate_C]

end Reduction

section BaseChange

open scoped TensorProduct
variable {B : Type*} [CommRing B] [Algebra S B]

/-- A polynomial coordinate system is weakly regular after every scalar extension. -/
theorem relative_variables (e : B ≃ₐ[S] P) (x : Fin d → B) (hx : ∀ i, e (x i) = X i)
    (D : Type*) [CommRing D] [Algebra S D] :
    IsWeaklyRegular (D ⊗[S] B) ((List.finRange d).map fun i => (1 : D) ⊗ₜ[S] x i) := by
  let u := Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := D)) e
  let w := u.toRingEquiv.trans (algebraTensorAlgEquiv S D).toRingEquiv
  have hw (i) : w ((1 : D) ⊗ₜ[S] x i) = X i := by
    change algebraTensorAlgEquiv S D (u (_ ⊗ₜ[S] _)) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change algebraTensorAlgEquiv S D ((1 : D) ⊗ₜ[S] e (x i)) = _
    rw [hx, algebraTensorAlgEquiv_tmul, map_X, one_smul]
  have heq (l : List (D ⊗[S] B)) :
      IsWeaklyRegular (D ⊗[S] B) l ↔
        IsWeaklyRegular (MvPolynomial (Fin d) D) (l.map w.toRingHom) :=
    w.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ y => map_mul w r y))
  rw [heq, List.map_map, show w.toRingHom ∘ (fun i => (1 : D) ⊗ₜ[S] x i) = X from funext hw]
  exact isWeaklyRegular_map_X _ (List.nodup_finRange d)

end BaseChange
end Masullo.ADII.Scholze.PComplete.ChToric
