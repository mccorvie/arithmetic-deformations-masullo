module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChTest
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Fibre
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Envelope_Imports

/-!
# The relative envelope and Ch's coefficient retraction

Complete I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. The input to the construction
is the general-base envelope of Ch Proposition 1.1.2, pp. 2–4. In particular
the input includes the classical specialization and the complete flatness
assertions of BS Lemma 16.10. There is no assumption of p-regularity on S.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open CategoryTheory CategoryTheory.Limits TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "qT(" T ")" => qElt _ B(T)
local notation "hT(" T ")" => hElt _ B(T)
local notation "bar(" T ")" => B(T) ⧸ Ideal.span {hT(T)}
local notation "P(" T "," d ")" => MvPowerSeries (Fin d) B(T)
local notation "D(" T "," d ")" => PDPoly (bar(T)) d
local notation "pc(" p "," D ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : D)}) D

local instance instPrimeChRelative (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {T U : Test p R} {F : ZFrame d R}

/-- The joint ideal of the bounded prism. -/
@[expose] def joint (T : Test p R) : Ideal B(T) :=
  Ideal.span {(p.val : B(T)), QCrys.qInteger (qT(T)) p.val}

theorem joint_fg (T : Test p R) : (joint T).FG := Submodule.fg_span (Set.toFinite _)

/-- Classical completeness follows from boundedness and the given orientation. -/
theorem joint_complete (T : Test p R) : IsAdicComplete (joint T) B(T) := by
  let := T.pair.delta
  have hc := ADIV.PrimeComparison.boundedPrism_complete T.pair.prism T.pair.bounded
    ⟨_, T.pair.prism_ideal⟩
  rw [joint, Ideal.span_insert, ← T.pair.prism_ideal]
  exact hc

theorem joint_map (u : T ⟶ U) : (joint T).map ρ(u) = joint U := by
  rw [joint, joint, Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger,
    show ρ(u) (qT(T)) = qT(U) from u.hom.map.hom.commutes _]

theorem joint_complete_over (u : T ⟶ U) :
    letI := ρ(u).toAlgebra
    IsAdicComplete (joint T) B(U) := by
  let := ρ(u).toAlgebra
  apply (IsAdicComplete.map_algebraMap_iff (S := B(U)) _ _).mp
  rw [show algebraMap B(T) B(U) = ρ(u) from rfl, joint_map]
  exact joint_complete U

/-- Paper: Ch Proposition 1.1.2, p. 4. The ideals defining the two
completions are cofinal, including at p = 2. -/
theorem joint_cofinal (T : Test p R) :
    joint T ≤ Ideal.span {(p.val : B(T)), hT(T)} ∧
    ∃ k : ℕ, Ideal.span {(p.val : B(T)), hT(T)} ^ k ≤ joint T := by
  have he : hT(T) = qT(T) - 1 := by rw [hElt, h, map_sub, map_one, map_sub, map_one]; rfl
  rw [he]
  refine ⟨qInt_ideal_le_ph _ _, Ideal.exists_pow_le_of_le_radical_of_fg ?_
    (Submodule.fg_span (Set.toFinite _))⟩
  rw [Ideal.span_le]
  rintro x (rfl | rfl)
  · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert ..))
  · exact ⟨p.val, sub_one_pow_mem_span_qInt _ _⟩

/-- Paper: Ch Proposition 1.1.2, p. 3. A δ-structure on the formal difference
algebra over the receiving test, and the lifted frame map. The constant term
of each lifted parameter is the chosen lift of its residue. -/
structure DifferencePresentation (T : Test p R) (F : ZFrame d R) where
  frame : Lift p F
  delta : DeltaRing p.val P(T,d)
  delta_C : ∀ a, delta.delta (MvPowerSeries.C a) = MvPowerSeries.C (T.pair.delta.delta a)
  tau : B(frame.T) →+* P(T,d)
  tau_delta : ∀ a, delta.delta (tau a) = tau (frame.T.pair.delta.delta a)
  tau_base : ∀ z : AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ), tau (algebraMap _ B(frame.T) z) =
    MvPowerSeries.C (algebraMap _ B(T) z)
  coord : Fin d → B(T)
  residue : ∀ i, T.point (algebraMap R _ (F.x (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (coord i)
  difference : ∀ i, tau (frame.chart (PowerSeries.C
    (algebraMap R _ (F.x (MvPolynomial.X i))))) = MvPowerSeries.C (coord i) + MvPowerSeries.X i

/-- Paper: Ch Proposition 1.1.2, pp. 2–4, BS Lemma 16.10. The relative
envelope in the pointed category. The map from the series ring is initial
among δ-maps over T taking the differences into the target ideal. The
specialization is given on coefficients and variables in the classical
p-completed divided-power polynomial algebra. No basis, retraction or
faithful flatness data are required. -/
structure GeneralEnvelopeWitness (T : Test p R) (F : ZFrame d R) where
  point : Function.Bijective T.point
  presentation : DifferencePresentation T F
  U : Test p R
  residue : Function.Bijective U.point
  base : T ⟶ U
  leg : presentation.frame.T ⟶ U
  series : P(T,d) →+* B(U)
  series_delta : ∀ a, series (presentation.delta.delta a) = U.pair.delta.delta (series a)
  series_C : ∀ a, series (MvPowerSeries.C a) = ρ(base) a
  series_X : ∀ i, series (MvPowerSeries.X i) ∈ U.pair.ideal
  series_tau : series.comp presentation.tau = ρ(leg)
  universal : ∀ (V : Test p R) (f : T ⟶ V) (g : P(T,d) →+* B(V)),
    (∀ a, g (presentation.delta.delta a) = V.pair.delta.delta (g a)) →
    (∀ a, g (MvPowerSeries.C a) = ρ(f) a) →
    (∀ i, g (MvPowerSeries.X i) ∈ V.pair.ideal) →
    ∃! u : U ⟶ V, base ≫ u = f ∧ ρ(u).comp series = g
  flat : letI := ρ(base).toAlgebra
         IsCompletelyFlatModule B(T) (joint T) (ModuleCat.of B(T) B(U))
  special : (B(U) ⧸ Ideal.span {hT(U)}) ≃+* pc(p,D(T,d))
  special_C : ∀ a, special (Ideal.Quotient.mk _ (ρ(base) a)) =
    algebraMap D(T,d) pc(p,D(T,d)) (algebraMap (bar(T)) D(T,d) (Ideal.Quotient.mk _ a))
  special_X : ∀ i, special (Ideal.Quotient.mk _ (series (MvPowerSeries.X i))) =
    algebraMap D(T,d) pc(p,D(T,d)) (PDPoly.X (bar(T)) d i)

namespace GeneralEnvelopeWitness

variable (W : GeneralEnvelopeWitness T F)

local notation "E" => B(W.U)
local notation "A" => B(T)
local notation "scalars" => RingHom.toAlgebra ρ(W.base)

/-- The image of a formal difference variable. -/
@[expose] def epsilon (i : Fin d) : E := W.series (MvPowerSeries.X i)

theorem epsilon_eq (i : Fin d) :
    W.epsilon i = ρ(W.leg) (W.presentation.frame.chart
      (PowerSeries.C (algebraMap R _ (F.x (MvPolynomial.X i))))) - ρ(W.base) (W.presentation.coord i) := by
  rw [← W.series_tau, RingHom.comp_apply, W.presentation.difference, map_add,
    W.series_C, add_sub_cancel_left]
  rfl

/-- Paper: Ch (1.1.1), p. 3. The actual products in the relative envelope. -/
@[expose] def gamma (α : Fin d →₀ ℕ) : E :=
  letI := W.U.pair.delta
  gammaProduct p.val (qT(W.U)) W.epsilon α

theorem gamma_zero : W.gamma 0 = 1 := by
  let := W.U.pair.delta
  exact gammaProduct_zero _ _

theorem gamma_single (i : Fin d) (n : ℕ) :
    letI := W.U.pair.delta
    W.gamma (Finsupp.single i n) = digitPower p.val (qT(W.U)) n (W.epsilon i) := by
  let := W.U.pair.delta
  exact gammaProduct_single _ _ _ _

theorem gamma_single_one (i : Fin d) : W.gamma (Finsupp.single i 1) = W.epsilon i := by
  let := W.U.pair.delta
  rw [W.gamma_single, digitPower_one]

/-- Paper: Ch (1.1.2), p. 4. Specialization modulo h, before reducing at p. -/
theorem gamma_special (α : Fin d →₀ ℕ) :
    W.special (Ideal.Quotient.mk _ (W.gamma α)) =
      algebraMap D(T,d) pc(p,D(T,d)) ((factorialUnit p.val α : (bar(T))) • PDPoly.basis (bar(T)) d α) := by
  let := W.U.pair.delta
  let j := Ideal.Quotient.mk (Ideal.span {hT(W.U)})
  have hq : j (qT(W.U)) = 1 := by
    rw [← sub_eq_zero, ← map_one j, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    rw [hElt, h, map_sub, map_one, map_sub, map_one]
    exact Ideal.mem_span_singleton_self _
  let ι := W.special.symm.toRingHom.comp (algebraMap D(T,d) pc(p,D(T,d)))
  have he (i) : j (W.epsilon i) = ι (PDPoly.X (bar(T)) d i) :=
    (W.special.eq_symm_apply).mpr (W.special_X i)
  have hh := gammaProduct_special j hq W.U.pair.special_regular W.U.pair.regular
    W.U.pair.gamma_mem W.epsilon W.series_X ι he α
  change W.special (j (gammaProduct p.val (qT(W.U)) W.epsilon α)) = _
  rw [hh, map_mul, map_natCast, Algebra.smul_def, map_natCast, map_mul, map_natCast]
  exact congrArg _ (W.special.apply_symm_apply _)

/-- Paper: Ch (1.1.2), p. 4. The actual reduction modulo (p,h). -/
theorem gamma_mod (α : Fin d →₀ ℕ) :
    AdicCompletion.evalOneₐ _ (W.special (Ideal.Quotient.mk _ (W.gamma α))) =
      Ideal.Quotient.mk (Ideal.span {(p.val : D(T,d))})
        ((factorialUnit p.val α : (bar(T))) • PDPoly.basis (bar(T)) d α) := by
  rw [W.gamma_special, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.evalOneₐ_of]

theorem factorial_isUnit (α : Fin d →₀ ℕ) : IsUnit (factorialUnit p.val α : (bar(T))) := by
  have := joint_complete T
  have hp : (p.val : A) ∈ joint T := Ideal.subset_span (Set.mem_insert ..)
  simpa only [map_natCast] using (factorialUnit_isUnit hp α).map
    (Ideal.Quotient.mk (Ideal.span {hT(T)}))

/-- The positive Tor groups of the derived (p,h)-fibre vanish. -/
theorem derived_reduction (n : ℕ) (hn : 0 < n) :
    letI := scalars
    IsZero (((Tor (ModuleCat A) n).obj (ModuleCat.of A E)).obj
      (ModuleCat.of A (A ⧸ Ideal.span {(p.val : A), hT(T)}))) := by
  let := scalars
  exact tor_reduction (joint_cofinal T).1 W.flat n hn

private theorem gamma_bijective :
    letI := scalars
    letI := joint_complete_over W.base
    Function.Bijective (extend (joint T) (Finsupp.linearCombination A W.gamma)) := by
  let := scalars
  have := joint_complete_over W.base
  obtain ⟨h₁, k, h₂⟩ := joint_cofinal T
  let b := (PDPoly.basis (bar(T)) d).isUnitSMul (factorial_isUnit (T := T))
  have he : algebraMap A E (hT(T)) = hT(W.U) := W.base.hom.map.hom.commutes _
  refine bijective_of_classical_fibre (joint_fg T) _ h₁ h₂ W.flat _ he W.special
    W.special_C b W.gamma ?_
  intro i
  rw [W.gamma_special, show b i = _ from Module.Basis.isUnitSMul_apply _ i]

/-- Paper: Ch (1.1.2), p. 4. The completed sum map with its prescribed
generators, over the joint ideal of the receiving bounded prism. -/
def gammaEquiv :
    letI := scalars
    AdicCompletion (joint T) ((Fin d →₀ ℕ) →₀ A) ≃ₗ[A] E :=
  letI := scalars
  letI := joint_complete_over W.base
  LinearEquiv.ofBijective _ W.gamma_bijective

theorem gammaEquiv_toLinearMap :
    letI := scalars
    letI := joint_complete_over W.base
    W.gammaEquiv.toLinearMap = extend (joint T) (Finsupp.linearCombination A W.gamma) := by
  rfl

theorem gammaEquiv_single (α : Fin d →₀ ℕ) (a : A) :
    W.gammaEquiv (AdicCompletion.of (joint T) _ (Finsupp.single α a)) =
      ρ(W.base) a * W.gamma α := by
  let := scalars
  have := joint_complete_over W.base
  change extend (joint T) (Finsupp.linearCombination A W.gamma) _ = _
  rw [extend_of, Finsupp.linearCombination_single, Algebra.smul_def]
  rfl

/-- Paper: Ch Proposition 1.1.2, p. 4. Extract the completed coefficient of
index zero. This is a linear map and does not require a ring splitting. -/
def retract : letI := scalars; E →ₗ[A] A :=
  letI := scalars
  letI := joint_complete T
  extend (joint T) (Finsupp.lapply 0) ∘ₗ W.gammaEquiv.symm.toLinearMap

/-- Projection at zero on an arbitrary completed expansion. -/
theorem retract_expansion (x : AdicCompletion (joint T) ((Fin d →₀ ℕ) →₀ A)) :
    letI := joint_complete T
    W.retract (W.gammaEquiv x) = extend (joint T) (Finsupp.lapply 0) x := by
  let := scalars
  have := joint_complete T
  simp only [retract, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

theorem retract_gammaEquiv (x : (Fin d →₀ ℕ) →₀ A) :
    W.retract (W.gammaEquiv (AdicCompletion.of (joint T) _ x)) = x 0 := by
  have := joint_complete T
  rw [W.retract_expansion, extend_of, Finsupp.lapply_apply]

theorem retract_gamma (α : Fin d →₀ ℕ) :
    W.retract (W.gamma α) = if α = 0 then 1 else 0 := by
  have he := W.retract_gammaEquiv (Finsupp.single α 1)
  rwa [W.gammaEquiv_single, map_one, one_mul, Finsupp.single_apply] at he

theorem retract_epsilon (i : Fin d) : W.retract (W.epsilon i) = 0 := by
  rw [← W.gamma_single_one, W.retract_gamma, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)]

theorem retract_one : W.retract 1 = 1 := by
  rw [← W.gamma_zero, W.retract_gamma, ite_eq_left rfl]

theorem retract_base (a : A) : W.retract (ρ(W.base) a) = a := by
  have he := W.retract_gammaEquiv (Finsupp.single 0 a)
  rwa [W.gammaEquiv_single, W.gamma_zero, mul_one, Finsupp.single_eq_same] at he

section Augmentation

private theorem digit_mem {l : ℕ} [Fact l.Prime] {C : Type} [CommRing C] [DeltaRing l C]
    {q : C} {L : Ideal C} (hr : IsRegular (QCrys.qInteger q l)) (hL : L ≤ QCrys.gammaIdeal hr L)
    {x : C} (hx : x ∈ L) {n : ℕ} (hn : n ≠ 0) : digitPower l q n x ∈ L := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rw [digitPower, dite_eq_right hn]
    by_cases hd : n % l = 0
    · have hpos : n / l ≠ 0 := by
        intro hz
        have h := Nat.div_add_mod n l
        rw [hd, hz, mul_zero, add_zero] at h
        exact hn h.symm
      exact L.mul_mem_left _ (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn)
        (Fact.out : l.Prime).one_lt) ((QCrys.mem_gammaIdeal hr).mp (hL hx)).2.2 hpos)
    · exact L.mul_mem_right _ (Ideal.pow_mem_of_mem L hx _ (Nat.pos_of_ne_zero hd))

/-- Every nonconstant digit product belongs to the q-PD ideal. -/
theorem gamma_mem {α : Fin d →₀ ℕ} (ha : α ≠ 0) : W.gamma α ∈ W.U.pair.ideal := by
  let := W.U.pair.delta
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (⇑α) ≠ (⇑(0 : Fin d →₀ ℕ)) from
    fun e => ha (DFunLike.coe_injective e))
  have hm := digit_mem W.U.pair.regular W.U.pair.gamma_mem (W.series_X i) hi
  exact W.U.pair.ideal.mem_of_dvd (Finset.dvd_prod_of_mem
    (fun j => digitPower p.val (qT(W.U)) (α j) (W.epsilon j)) (Finset.mem_univ i)) hm

private theorem finite_aug (x : (Fin d →₀ ℕ) →₀ A) :
    W.gammaEquiv (AdicCompletion.of (joint T) _ x) - ρ(W.base) (x 0) ∈ W.U.pair.ideal := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, sub_zero, zero_mem]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | single i a =>
    rw [W.gammaEquiv_single, Finsupp.single_apply]
    split
    · rename_i hi
      rw [hi, W.gamma_zero, mul_one, sub_self]
      exact zero_mem _
    · rename_i hi
      rw [map_zero, sub_zero]
      exact W.U.pair.ideal.mul_mem_left _ (W.gamma_mem hi)

/-- The linear retraction agrees with the augmentation on the entire
residue ring, including infinite expansions. -/
theorem augmentation (y : E) : y - ρ(W.base) (W.retract y) ∈ W.U.pair.ideal := by
  let := scalars
  obtain ⟨z, rfl⟩ := W.gammaEquiv.surjective y
  let f := W.gammaEquiv.toLinearMap - (Algebra.linearMap A E ∘ₗ W.retract ∘ₗ W.gammaEquiv.toLinearMap)
  rw [← W.U.ideal_closed_of_bijective W.residue]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨x, hx⟩ := approximate (joint_fg T) z n
  have hm := Submodule.smul_top_le_comap_smul_top ((joint T) ^ n) f hx
  rw [Submodule.mem_comap, map_sub, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    Ideal.map_pow, show algebraMap A E = ρ(W.base) from rfl, joint_map] at hm
  have hi : f (AdicCompletion.of (joint T) _ x) ∈ W.U.pair.ideal := by
    change W.gammaEquiv _ - ρ(W.base) (W.retract (W.gammaEquiv _)) ∈ _
    rw [W.retract_gammaEquiv]
    exact W.finite_aug x
  have hj := Ideal.pow_right_mono (qInt_ideal_le_ph p.val (qT(W.U))) n hm
  exact Submodule.mem_sup.mpr ⟨_, hi, _, hj, add_sub_cancel ..⟩

theorem retract_mem {y : E} (hy : y ∈ W.U.pair.ideal) : W.retract y ∈ T.pair.ideal := by
  have h : ρ(W.base) (W.retract y) ∈ W.U.pair.ideal := by
    simpa only [sub_sub_cancel] using sub_mem hy (W.augmentation y)
  obtain ⟨r, hr⟩ := W.point.surjective (Ideal.Quotient.mk _ (W.retract y))
  have hz : W.U.point r = Ideal.Quotient.mk _ (ρ(W.base) (W.retract y)) := W.base.point r _ hr
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, ← map_zero W.U.point] at hz
  rw [W.residue.injective hz, map_zero] at hr
  exact Ideal.Quotient.eq_zero_iff_mem.mp hr.symm

end Augmentation

end GeneralEnvelopeWitness

section Faithful

open TensorProduct

/-- Complete flatness of a split algebra is automatically faithful. -/
theorem faithful_of_retract {S C : Type} [CommRing S] [CommRing C] [Algebra S C]
    {I : Ideal S} (h : IsCompletelyFlatModule S I (ModuleCat.of S C))
    (r : C →ₗ[S] S) (hr : r 1 = 1) :
    IsCompletelyFaithfullyFlatModule S I (ModuleCat.of S C) := by
  refine ⟨h, (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mpr ⟨h.2, ?_⟩⟩
  intro J hJ
  let f := ((Ideal.Quotient.mkₐ S I).toLinearMap ∘ₗ r).liftBaseChange (S ⧸ I)
  have hx : (1 : S ⧸ I) ⊗ₜ[S] (1 : C) ∈ J • (⊤ : Submodule (S ⧸ I) ((S ⧸ I) ⊗[S] C)) :=
    hJ.symm ▸ Submodule.mem_top
  have hm := Submodule.smul_top_le_comap_smul_top J f hx
  rw [Submodule.mem_comap, Ideal.smul_eq_mul, Ideal.mul_top] at hm
  apply (Ideal.eq_top_iff_one J).mpr
  simpa only [f, LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, hr,
    AlgHom.toLinearMap_apply, map_one] using hm

/-- Paper: Ch Proposition 1.1.2, p. 2. Complete faithful flatness over T. -/
theorem GeneralEnvelopeWitness.faithfullyFlat (W : GeneralEnvelopeWitness T F) :
    letI := ρ(W.base).toAlgebra
    IsCompletelyFaithfullyFlatModule B(T) (joint T) (ModuleCat.of B(T) B(W.U)) := by
  let := ρ(W.base).toAlgebra
  exact faithful_of_retract W.flat W.retract W.retract_one

end Faithful
end Masullo.ADII.Scholze.PComplete.ChRetraction
