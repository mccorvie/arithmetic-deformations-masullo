module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Series
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChTest
import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Presenter_Imports

/-!
# The toric presenter on a receiving q-PD test

Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. We use the point in its
given direction. In particular the construction works on all the tests
with bijective point in Ch, Definition 1.1.1.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric

open CategoryTheory TauCeti DeltaRing MvPolynomial
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

local instance instChPresenterFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "Rp" => AdicCompletion (Ideal.span {(p.val : R)}) R
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

/-- The coefficient ideal of definition, before adjoining any variables. -/
@[expose] def precision (T : Test p R) : Ideal B(T) :=
  Ideal.span {(p.val : B(T)), QCrys.qInteger (qElt p B(T)) p.val}

theorem precision_fg (T : Test p R) : (precision T).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

theorem precision_p (T : Test p R) : (p.val : B(T)) ∈ precision T :=
  Ideal.subset_span (Set.mem_insert ..)

theorem precision_complete (T : Test p R) : IsAdicComplete (precision T) B(T) := by
  let := T.pair.delta
  have h := Masullo.Foundations.PrismaticSite.PrismReduction.prism_complete
    T.pair.prism T.pair.bounded
  rwa [T.pair.prism_ideal, ← Ideal.span_insert] at h

theorem precision_map {T U : Test p R} (v : T ⟶ U) : (precision T).map ρ(v) = precision U := by
  have hq : ρ(v) (qElt p B(T)) = qElt p B(U) := v.hom.map.hom.commutes _
  rw [precision, precision, Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger, hq]

/-- Every element of the actual q-PD ideal has pth power in the ideal of definition. -/
theorem pd_pow (U : Test p R) {x : B(U)} (hx : x ∈ U.pair.ideal) :
    x ^ p.val ∈ precision U := by
  let := U.pair.delta
  have h := ((QCrys.mem_gammaIdeal U.pair.regular).mp (U.pair.gamma_mem hx)).2.1
  obtain ⟨z,hz⟩ := QCrys.mem_frobeniusPreimageIdeal.mp h
  rw [DeltaRing.frobenius_apply] at hz
  rw [eq_sub_of_add_eq hz]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (precision_p U))

/-- Coordinates in the residue ring of the receiving test. -/
@[expose] def residue (T : Test p R) (F : ZFrame d R) (i : Fin d) : B(T) ⧸ T.pair.ideal :=
  T.point (algebraMap R Rp (F.x (X i)))

/-- A simultaneous choice of lifts. No δ-condition is imposed on them. -/
structure Coordinates (T : Test p R) (F : ZFrame d R) where
  a : Fin d → B(T)
  lift : ∀ i, Ideal.Quotient.mk T.pair.ideal (a i) = residue T F i

/-- Lift the images under the given point by surjectivity of reduction. -/
def chooseCoordinates (T : Test p R) (F : ZFrame d R) : Coordinates T F where
  a i := (Ideal.Quotient.mk_surjective (residue T F i)).choose
  lift i := (Ideal.Quotient.mk_surjective (residue T F i)).choose_spec

local notation "P(" T "," d ")" => MvPolynomial (Fin d) B(T)
local notation "L(" T "," d ")" => Ideal.map (C : B(T) →+* P(T,d)) (precision T)
local notation "A(" T "," d ")" => AdicCompletion L(T,d) P(T,d)

/-- The (p,[p]q)-completed polynomial presenter in the unshifted toric coordinates. -/
@[expose] def ToricPresenter (T : Test p R) (_F : ZFrame d R) := A(T,d)

namespace ToricPresenter

variable (T : Test p R) (F : ZFrame d R)

instance instCommRing : CommRing (ToricPresenter T F) := inferInstanceAs (CommRing A(T,d))

theorem poly_p (T : Test p R) (d : ℕ) : (p.val : P(T,d)) ∈ L(T,d) := by
  rw [← map_natCast (C : B(T) →+* P(T,d))]
  exact Ideal.mem_map_of_mem C (precision_p T)

/-- δ is transported from the quotient before completing. -/
instance instDelta : DeltaRing p.val (ToricPresenter T F) :=
  letI := T.pair.delta
  completedDelta (p := p.val) 0 (poly_p T d)

/-- The coefficient map. -/
def base : B(T) →+* ToricPresenter T F := (algebraMap P(T,d) A(T,d)).comp C

/-- The ith toric coordinate. -/
def t (i : Fin d) : ToricPresenter T F := algebraMap P(T,d) A(T,d) (X i)

theorem base_delta :
    letI := T.pair.delta
    IsDeltaMap p.val (base T F) := by
  let := T.pair.delta
  exact completed_coeff (p := p.val) 0 (poly_p T d)

theorem t_delta (i : Fin d) : delta p.val (t T F i) = 0 := by
  let := T.pair.delta
  have h := completed_toric (p := p.val) 0 (poly_p T d) i
  rw [Pi.zero_apply, map_zero, add_zero] at h
  exact h

theorem complete : IsAdicComplete ((precision T).map (base T F)) (ToricPresenter T F) := by
  change IsAdicComplete ((precision T).map ((algebraMap P(T,d) A(T,d)).comp C)) A(T,d)
  rw [← Ideal.map_map, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Ideal.FG.map (precision_fg T) C)

variable {T F}

/-- The translated coordinates εᵢ = Tᵢ − aᵢ. -/
def eps (b : Coordinates T F) (i : Fin d) : ToricPresenter T F :=
  t T F i - base T F (b.a i)

theorem eps_add (b : Coordinates T F) (i : Fin d) :
    eps b i + base T F (b.a i) = t T F i := sub_add_cancel _ _

/-- Reconstruction: Ch Proposition 1.1.2, p. 3, in the toric case.
TauCeti's addition correction is the negative of the positive binomial sum. -/
theorem eps_delta (b : Coordinates T F) (i : Fin d) :
    delta p.val (eps b i) = -base T F (T.pair.delta.delta (b.a i)) -
      addCorrection p.val (base T F (b.a i)) (eps b i) := by
  let := T.pair.delta
  have h := t_delta T F i
  rw [← eps_add b i, add_comm, delta_add, ← (base_delta T F).map_delta] at h
  exact eq_sub_of_add_eq (by rw [add_assoc, add_comm] at h
                             exact (eq_neg_of_add_eq_zero_left h))

local notation "cut(" T "," F "," n ")" =>
  Ideal.map (base T F) (precision T ^ n)

private theorem cut_eq (T : Test p R) (_F : ZFrame d R) (n : ℕ) :
    Ideal.map ((algebraMap P(T,d) A(T,d)).comp C) (precision T ^ n) =
      Ideal.map (algebraMap P(T,d) A(T,d)) (L(T,d) ^ n) := by
  rw [← Ideal.map_pow, Ideal.map_map]

/-- Every finite reduction is polynomial in the differences over the corresponding
coefficient reduction. This also exhibits relative freeness there. -/
def fibre (b : Coordinates T F) (n : ℕ) :
    (ToricPresenter T F ⧸ cut(T,F,n)) ≃+* MvPolynomial (Fin d) (B(T) ⧸ precision T ^ n) :=
  (Ideal.quotEquivOfEq (R := A(T,d)) (cut_eq T F n)).trans (reductionEquiv (precision_fg T) n b.a)

theorem fibre_eps (b : Coordinates T F) (n : ℕ) (i : Fin d) :
    fibre b n (Ideal.Quotient.mk _ (eps b i)) = X i := by
  change reductionEquiv (precision_fg T) n b.a
    (Ideal.quotEquivOfEq (R := A(T,d)) (cut_eq T F n)
      (Ideal.Quotient.mk _ (algebraMap P(T,d) A(T,d) (X i) - algebraMap P(T,d) A(T,d) (C (b.a i))))) = _
  rw [Ideal.quotEquivOfEq_mk]
  exact reductionEquiv_diff _ _ _ _

theorem fibre_base (b : Coordinates T F) (n : ℕ) (s : B(T)) :
    fibre b n (Ideal.Quotient.mk _ (base T F s)) = C (Ideal.Quotient.mk _ s) := by
  change reductionEquiv (precision_fg T) n b.a
    (Ideal.quotEquivOfEq (R := A(T,d)) (cut_eq T F n)
      (Ideal.Quotient.mk _ (algebraMap P(T,d) A(T,d) (C s)))) = _
  rw [Ideal.quotEquivOfEq_mk]
  exact reductionEquiv_C _ _ _ _

section BaseChange

open scoped TensorProduct
local notation "Rbar(" T "," n ")" => (B(T) ⧸ precision T ^ n)
local notation "Pbar(" T "," F "," n ")" => (ToricPresenter T F ⧸ cut(T,F,n))

/-- Scalar action on the nth reduction via the actual coefficient map. -/
@[instance_reducible] def reducedAlgebra (T : Test p R) (F : ZFrame d R) (n : ℕ) :
    Algebra Rbar(T,n) Pbar(T,F,n) :=
  (Ideal.quotientMap cut(T,F,n) (base T F) Ideal.le_comap_map).toAlgebra

/-- Polynomial coordinates over the reduced base, as an algebra equivalence. -/
def fibreAlg (b : Coordinates T F) (n : ℕ) :
    letI := reducedAlgebra T F n
    Pbar(T,F,n) ≃ₐ[Rbar(T,n)] MvPolynomial (Fin d) Rbar(T,n) := by
  letI := reducedAlgebra T F n
  apply AlgEquiv.ofCommutes (fibre b n)
  intro s
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact fibre_base b n r

/-- Relative regularity over the reduced coefficient ring. This applies in
particular at n = 1 and to every residue field of the special fibre. -/
theorem relativelyRegular (b : Coordinates T F) (n : ℕ)
    (D : Type*) [CommRing D] [Algebra Rbar(T,n) D] :
    letI := reducedAlgebra T F n
    RingTheory.Sequence.IsWeaklyRegular (D ⊗[Rbar(T,n)] Pbar(T,F,n))
      ((List.finRange d).map fun i =>
        (1 : D) ⊗ₜ[Rbar(T,n)] Ideal.Quotient.mk cut(T,F,n) (eps b i)) := by
  let := reducedAlgebra T F n
  exact relative_variables (fibreAlg b n) (fun i => Ideal.Quotient.mk _ (eps b i))
    (fibre_eps b n) D

end BaseChange

/-- Weak regularity on every reduction, without a nontriviality assumption. -/
theorem weaklyRegular (b : Coordinates T F) (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (ToricPresenter T F ⧸ cut(T,F,n))
      ((List.finRange d).map fun i => Ideal.Quotient.mk cut(T,F,n) (eps b i)) := by
  change RingTheory.Sequence.IsWeaklyRegular (A(T,d) ⧸
      Ideal.map ((algebraMap P(T,d) A(T,d)).comp C) (precision T ^ n))
    ((List.finRange d).map fun i =>
      Ideal.Quotient.mk (Ideal.map ((algebraMap P(T,d) A(T,d)).comp C) (precision T ^ n))
        (algebraMap P(T,d) A(T,d) (X i) - algebraMap P(T,d) A(T,d) (C (b.a i))))
  rw [cut_eq T F n]
  exact differences_weaklyRegular (precision_fg T) n b.a

/-- Regularity with properness whenever the corresponding fibre is nonzero. -/
theorem regular (b : Coordinates T F) (n : ℕ) [Nontrivial (B(T) ⧸ precision T ^ n)] :
    RingTheory.Sequence.IsRegular (ToricPresenter T F ⧸ cut(T,F,n))
      ((List.finRange d).map fun i => Ideal.Quotient.mk cut(T,F,n) (eps b i)) := by
  change RingTheory.Sequence.IsRegular (A(T,d) ⧸
      Ideal.map ((algebraMap P(T,d) A(T,d)).comp C) (precision T ^ n))
    ((List.finRange d).map fun i =>
      Ideal.Quotient.mk (Ideal.map ((algebraMap P(T,d) A(T,d)).comp C) (precision T ^ n))
        (algebraMap P(T,d) A(T,d) (X i) - algebraMap P(T,d) A(T,d) (C (b.a i))))
  rw [cut_eq T F n]
  exact differences_regular (precision_fg T) n b.a

/-- Universal property of the completed polynomial presenter. -/
theorem lift (F : ZFrame d R) {U : Test p R} (v : T ⟶ U) (y : Fin d → B(U))
    (hy : ∀ i, U.pair.delta.delta (y i) = 0) :
    letI := U.pair.delta
    ∃! f : ToricPresenter T F →+* B(U), IsDeltaMap p.val f ∧ f.comp (base T F) = ρ(v) ∧
      ∀ i, f (t T F i) = y i := by
  let := T.pair.delta
  let := U.pair.delta
  have := precision_complete U
  have hc : IsDeltaMap p.val ρ(v) := ⟨v.hom.map_delta⟩
  have hm : Ideal.map (eval₂Hom ρ(v) y) L(T,d) ≤ precision U := by
    rw [Ideal.map_map, show (eval₂Hom ρ(v) y).comp C = ρ(v) from RingHom.ext (eval₂Hom_C _ _),
      precision_map]
  exact completed_lift 0 (poly_p T d) (Ideal.FG.map (precision_fg T) C) hc y
    (fun i => by rw [Pi.zero_apply, map_zero, add_zero]; exact hy i) hm

section Comparison

local notation "W(" T "," d ")" => MvPowerSeries (Fin d) B(T)

/-- Translate each toric polynomial generator to the corresponding formal
variable plus the chosen lift, then extend by coefficient-adic density. -/
theorem toSeries_exists (b : Coordinates T F) :
    letI := T.pair.delta
    letI := precision_complete T
    letI := seriesDelta (precision_fg T) (precision_p T) b.a
    ∃! g : ToricPresenter T F →+* W(T,d), IsDeltaMap p.val g ∧
      g.comp (base T F) = MvPowerSeries.C ∧
      ∀ i, g (t T F i) = MvPowerSeries.X i + MvPowerSeries.C (b.a i) := by
  let := T.pair.delta
  have := precision_complete T
  let := seriesDelta (precision_fg T) (precision_p T) b.a
  have := series_complete d (precision T)
  let y := fun i => (MvPowerSeries.X i : W(T,d)) + MvPowerSeries.C (b.a i)
  let c : B(T) →+* W(T,d) := MvPowerSeries.C
  have hm : Ideal.map (eval₂Hom c y) L(T,d) ≤ (precision T).comap MvPowerSeries.constantCoeff := by
    rw [Ideal.map_map, show (eval₂Hom c y).comp C = c from RingHom.ext (eval₂Hom_C _ _)]
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change MvPowerSeries.constantCoeff (MvPowerSeries.C s : W(T,d)) ∈ precision T
    rwa [MvPowerSeries.constantCoeff_C]
  exact completed_lift 0 (poly_p T d) (Ideal.FG.map (precision_fg T) C)
    (series_coeff (precision_fg T) (precision_p T) b.a) y
    (fun i => by
      rw [Pi.zero_apply, map_zero, add_zero]
      exact series_toric (precision_fg T) (precision_p T) b.a i) hm

/-- The canonical map from the coefficient-adic presenter to the full series ring. -/
def toSeries (b : Coordinates T F) : ToricPresenter T F →+* W(T,d) :=
  (toSeries_exists b).exists.choose

theorem toSeries_delta (b : Coordinates T F) :
    letI := T.pair.delta
    letI := precision_complete T
    letI := seriesDelta (precision_fg T) (precision_p T) b.a
    IsDeltaMap p.val (toSeries b) :=
  (toSeries_exists b).exists.choose_spec.1

theorem toSeries_base (b : Coordinates T F) :
    (toSeries b).comp (base T F) = MvPowerSeries.C :=
  (toSeries_exists b).exists.choose_spec.2.1

theorem toSeries_t (b : Coordinates T F) (i : Fin d) :
    toSeries b (t T F i) = MvPowerSeries.X i + MvPowerSeries.C (b.a i) :=
  (toSeries_exists b).exists.choose_spec.2.2 i

theorem toSeries_eps (b : Coordinates T F) (i : Fin d) :
    toSeries b (eps b i) = MvPowerSeries.X i := by
  apply add_right_cancel (b := toSeries b (base T F (b.a i)))
  rw [← map_add, eps_add, toSeries_t]
  exact congrArg (MvPowerSeries.X i + ·) (RingHom.congr_fun (toSeries_base b) _).symm

end Comparison

end ToricPresenter
end Masullo.ADII.Scholze.PComplete.ChToric
