module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Ring_Imports

/-!
# Universal toric δ-algebra over a q-PD base

The private polynomial construction and the transfer of prism conditions
below adapt the private lemmas of `ToricEnvelopeFlatnessProof_Presentation`
and `ToricEnvelopeFlatnessProof_Comparison`. Keep the quotient fixed while
varying the evaluation. Cancel [p] in the target to determine the first
jet, then use δ to determine every higher jet. For now give the completed
algebra the entire Frobenius preimage ideal.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite.Toric

open Masullo.ADII.Scholze Masullo.ADII.Scholze.PComplete ChEnvelope
open TauCeti DeltaRing

section
variable {A D : Type} [CommRing A] [CommRing D] {d : ℕ}

/-- The completed algebra represents all translated rank-one coordinates
whose differences have Frobenius divisible by [p]. -/
@[expose] public def Universal (p : ℕ) [Fact p.Prime] [DeltaRing p A] [DeltaRing p D]
    (q : A) (a : Fin d → A) (f : A →+* D) (t : Fin d → D) : Prop :=
  ∀ {E : Type} [CommRing E] [DeltaRing p E] (b : A →+* E) (x : Fin d → E),
    IsDeltaMap p b → IsRegular (QCrys.qInteger (b q) p) →
    IsAdicComplete (Ideal.span {(p : E), QCrys.qInteger (b q) p}) E →
    (∀ i, delta p (x i) = 0) →
    (∀ i, x i - b (a i) ∈ QCrys.frobeniusPreimageIdeal p (b q)) →
    ∃! g : D →+* E, IsDeltaMap p g ∧ g.comp f = b ∧ ∀ i, g (t i) = x i

end

section Equations

open MvPolynomial TaylorCrystal.Relative ChToric
open scoped TensorProduct

variable {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
  {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p E] [DeltaRing p R]
  {d : ℕ}
local notation "P(" S ")" => MvPolynomial (Fin d × ℕ) S

private theorem source (q : A) (hq : delta p q = 0) (a : Fin d → A) :
    ∃ (R : Type) (_ : CommRing R) (_ : DeltaRing p R) (u : R) (c : Fin d → R)
      (r : R →+* A), IsRegular (p : R) ∧ delta p u = 0 ∧ IsDeltaMap p r ∧
      r u = q ∧ ∀ i, r (c i) = a i := by
  let S := FreeDeltaRing p (Fin d)
  let D := ToricDeltaPoly S 1
  let f := FreeDeltaRing.lift p (Fin d) A a
  obtain ⟨r,⟨hr,hc,ht⟩,_⟩ := ToricDeltaPoly.existsUnique_lift f.val f.property
    (fun _ : Fin 1 => q) (fun _ => hq)
  refine ⟨D, inferInstance, inferInstance, ToricDeltaPoly.t S 1 0,
    fun i => algebraMap S D (FreeDeltaRing.X i 0), r, ?_, ToricDeltaPoly.delta_t _ _ _ _,
    hr, ht _, fun i => ?_⟩
  · let e := ToricDeltaPoly.poly S 1
    have hp : IsRegular (p : S) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero)
    have hp' : IsRegular (p : MvPolynomial (Fin 1) S) := by
      rw [← map_natCast (C (σ := Fin 1) (R := S)), C_apply]
      exact hp.monomial
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    apply e.injective
    apply hp'.left
    simpa only [map_mul, map_natCast] using congrArg e h
  · exact (RingHom.congr_fun hc _).trans (FreeDeltaRing.lift_apply_X a i 0)

open TruncatedWittVector in
private theorem jets (A : Type) [CommRing A] [DeltaRing p A] :
    ∃ _ : DeltaRing p P(A), IsDeltaMap p (C : A →+* P(A)) ∧
      ∀ i, delta p (X i : P(A)) = next (Fin d) A i := by
  let w := eval₂Hom ((TruncatedWittVector.map 2 (C : A →+* P(A))).comp (wittSection p A))
    (fun i => TruncatedWittVector.mk p fun j : Fin 2 => if j = 0 then X i else next (Fin d) A i)
  have hw : constantCoeff.comp w = RingHom.id P(A) := by
    apply ringHom_ext
    · intro x
      dsimp only [w]
      rw [RingHom.comp_apply, eval₂Hom_C, RingHom.comp_apply, constantCoeff_apply,
        TruncatedWittVector.map_coeff, wittSection_coeff_zero]
      rfl
    · intro i
      dsimp only [w]
      rw [RingHom.comp_apply, eval₂Hom_X']
      simp only [constantCoeff_apply, TruncatedWittVector.coeff_mk, ↓reduceIte, RingHom.id_apply]
  let dw := ofWittSection w hw
  refine ⟨dw, ⟨fun x => ?_⟩, fun i => ?_⟩
  · rw [delta_ofWittSection]
    dsimp only [w]
    rw [eval₂Hom_C, RingHom.comp_apply, TruncatedWittVector.map_coeff, wittSection_coeff_one]
  · rw [delta_ofWittSection]
    dsimp only [w]
    rw [eval₂Hom_X', TruncatedWittVector.coeff_mk, ite_eq_right (by decide)]

private theorem map_jets {Z : Type} [CommRing Z] [DeltaRing p Z] [DeltaRing p P(A)]
    (hc : IsDeltaMap p (C : A →+* P(A))) (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i)
    (f : P(A) →+* Z) (hf : IsDeltaMap p (f.comp C))
    (hv : ∀ i, f (next (Fin d) A i) = delta p (f (X i))) : IsDeltaMap p f := by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [← hc.map_delta]
    exact hf.map_delta a
  | add a b ha hb =>
    rw [delta_add, map_add, map_add, map_add, delta_add, ha, hb, map_addCorrection]
  | mul_X a i ha =>
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, ha, hx, hv]

private theorem change_jets (hp : IsRegular (p : R)) (r : R →+* A)
    [DeltaRing p P(A)] (hc : IsDeltaMap p (C : A →+* P(A)))
    (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i) (hr : IsDeltaMap p r) :
    letI := structureMap (Fin d) hp
    IsDeltaMap p (MvPolynomial.map (σ := Fin d × ℕ) r) := by
  let := structureMap (Fin d) hp
  apply map_jets (TaylorCrystal.Relative.coeff _ hp) (variable_delta _ hp)
  · rw [show (MvPolynomial.map (σ := Fin d × ℕ) r).comp C = C.comp r from
      RingHom.ext (fun _ => map_C ..)]
    exact hc.comp hr
  · intro i
    rw [map_X, hx, next, next]
    split <;> simp only [map_zero, map_X]

private theorem equations_stable (hp : IsRegular (p : R))
    (u : R) (c : Fin d → R) (r : R →+* A)
    [DeltaRing p P(A)] (hc : IsDeltaMap p (C : A →+* P(A)))
    (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i) (hr : IsDeltaMap p r) :
    ∀ x ∈ Ideal.span (Set.range (reduced hp u c r)),
      delta p x ∈ Ideal.span (Set.range (reduced hp u c r)) := by
  let := structureMap (Fin d) hp
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply Ideal.subset_span
  refine ⟨(i,n+1), ?_⟩
  simp only [reduced, relation, Function.iterate_succ_apply',
        (change_jets hp r hc hx hr).map_delta]

private theorem equation_zero (hp : IsRegular (p : R))
    (u : R) (c : Fin d → R) (r : R →+* A)
    [DeltaRing p P(A)] (hc : IsDeltaMap p (C : A →+* P(A)))
    (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i) (hr : IsDeltaMap p r) (i : Fin d) :
    reduced hp u c r (i,0) = QCrys.qInteger (C (r u)) p * X (i,1) -
      DeltaRing.frobenius p P(A) (X (i,0) - C (r (c i))) := by
  let := structureMap (Fin d) hp
  simp only [reduced, relation, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
    map_C, map_X, (change_jets hp r hc hx hr).map_frobenius]

private theorem flat_equations_over (hp : IsRegular (p : R))
    (u : R) (c : Fin d → R) (r : R →+* A)
    (hu : delta p u = 0) (J : Ideal A)
    (hn : IsNilpotent (Ideal.span {(p : A ⧸ J), Ideal.Quotient.mk J (r u) - 1})) :
    Module.Flat (A ⧸ J) ((A ⧸ J) ⊗[A] (P(A) ⧸ Ideal.span (Set.range (reduced hp u c r)))) := by
  let L := Ideal.span (Set.range (reduced hp u c r))
  apply (Module.Flat.equiv_iff (Ideal.tensorQuotientMvPolynomialEquiv
    (B := A ⧸ J) L).toLinearEquiv).mpr
  have he : (L).map (MvPolynomial.map (algebraMap A (A ⧸ J))) =
      Ideal.span (Set.range (reduced hp u c ((Ideal.Quotient.mk J).comp r))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp only [Function.comp_apply, reduced, MvPolynomial.map_map, Ideal.Quotient.algebraMap_eq]
  dsimp only [L] at he
  rw [he]
  exact flat_thick hp u hu c _ hn

private theorem evaluate_jets (hp : IsRegular (p : R))
    (u : R) (c : Fin d → R) (r : R →+* A)
    [DeltaRing p P(A)] (hc : IsDeltaMap p (C : A →+* P(A)))
    (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i) (hr : IsDeltaMap p r)
    (b : A →+* E) (hb : IsDeltaMap p b) (x : Fin d → E)
    (ht : ∀ i, delta p (x i) = 0)
    (hy : ∀ i, x i - b (r (c i)) ∈ QCrys.frobeniusPreimageIdeal p (b (r u))) :
    ∃ f : P(A) →+* E, IsDeltaMap p f ∧ f.comp C = b ∧ (∀ i, f (X (i,0)) = x i) ∧
      Ideal.span (Set.range (reduced hp u c r)) ≤ RingHom.ker f := by
  let y i := x i - b (r (c i))
  let z i := QCrys.gamma p (b (r u)) (y i) + delta p (y i)
  let v : Fin d × ℕ → E := fun j => match j.2 with
    | 0 => x j.1
    | n+1 => (delta p)^[n] (z j.1)
  let f := eval₂Hom b v
  have fc : f.comp C = b := RingHom.ext (eval₂Hom_C b v)
  have fx (j) : f (X j) = v j := eval₂Hom_X' _ _ _
  have fd : IsDeltaMap p f := by
    apply map_jets hc hx f (fc.symm ▸ hb)
    rintro ⟨i,_|n⟩
    · rw [next, ite_eq_left rfl, map_zero, fx]
      exact (ht i).symm
    · simp only [next, Nat.succ_ne_zero, ↓reduceIte, fx, v, Function.iterate_succ_apply']
  refine ⟨f, fd, fc, fun i => fx (i,0), Ideal.span_le.mpr ?_⟩
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply RingHom.mem_ker.mpr
  induction n with
  | zero =>
    rw [equation_zero hp u c r hc hx hr, map_sub, map_mul, QCrys.map_qInteger,
      fd.map_frobenius, map_sub, fx, fx, ← RingHom.comp_apply f C, ← RingHom.comp_apply f C, fc]
    exact sub_eq_zero.mpr (QCrys.pAnalog_mul_gamma (hy i))
  | succ n ih =>
    have he : reduced hp u c r (i,n+1) = delta p (reduced hp u c r (i,n)) := by
      let := structureMap (Fin d) hp
      simp only [reduced, relation, Function.iterate_succ_apply',
        (change_jets hp r hc hx hr).map_delta]
    rw [he, fd.map_delta, ih, delta_zero]

-- Equality of two evaluations on the quotient can be checked before
-- descending. Only the equation in degree zero needs cancellation.
private theorem jets_ext [DeltaRing p P(A)]
    (hx : ∀ i, delta p (X i : P(A)) = next (Fin d) A i)
    (b : A →+* E) (q : A) (a : Fin d → A) (hr : IsRegular (QCrys.qInteger (b q) p))
    (f g : P(A) →+* E) (fd : IsDeltaMap p f) (gd : IsDeltaMap p g)
    (fc : f.comp C = b) (gc : g.comp C = b)
    (ht : ∀ i, f (X (i,0)) = g (X (i,0)))
    (h : ∀ k : P(A) →+* E, k = f ∨ k = g → ∀ i,
      QCrys.qInteger (b q) p * k (X (i,1)) =
        DeltaRing.frobenius p E (k (X (i,0)) - b (a i))) :
    f = g := by
  apply ringHom_ext (RingHom.congr_fun (fc.trans gc.symm))
  rintro ⟨i,_|n⟩
  · exact ht i
  induction n with
  | zero =>
    exact hr.left ((h f (.inl rfl) i).trans (by rw [ht]; exact (h g (.inr rfl) i).symm))
  | succ n ih =>
    have he : delta p (X (i,n+1) : P(A)) = X (i,n+2) := by
      rw [hx, next, ite_eq_right (Nat.succ_ne_zero _)]
    rw [← he, fd.map_delta, gd.map_delta, ih]

private def Algebraic (p : ℕ) [Fact p.Prime] [DeltaRing p A] {U : Type} [CommRing U]
    [DeltaRing p U] (q : A) (a : Fin d → A) (f : A →+* U) (t : Fin d → U) : Prop :=
  ∀ {E : Type} [CommRing E] [DeltaRing p E] (b : A →+* E) (x : Fin d → E),
    IsDeltaMap p b → IsRegular (QCrys.qInteger (b q) p) →
    (∀ i, delta p (x i) = 0) →
    (∀ i, x i - b (a i) ∈ QCrys.frobeniusPreimageIdeal p (b q)) →
    ∃! g : U →+* E, IsDeltaMap p g ∧ g.comp f = b ∧ ∀ i, g (t i) = x i

private theorem algebraic_model (q : A) (hq : delta p q = 0) (a : Fin d → A) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra A U) (_ : DeltaRing p U)
      (t : Fin d → U),
      IsDeltaMap p (algebraMap A U) ∧ Algebraic p q a (algebraMap A U) t ∧
      (∀ i, delta p (t i) = 0) ∧
      (∀ i, t i - algebraMap A U (a i) ∈ QCrys.frobeniusPreimageIdeal p (algebraMap A U q)) ∧
      ∀ J : Ideal A, IsNilpotent (Ideal.span {(p : A ⧸ J), Ideal.Quotient.mk J q - 1}) →
        Module.Flat (A ⧸ J) ((A ⧸ J) ⊗[A] U) := by
  obtain ⟨R,_,_,u,c,r,hp,hu,hr,rfl,ha⟩ := source q hq a
  obtain rfl : r ∘ c = a := funext ha
  obtain ⟨δ,hc,hx⟩ := jets (p := p) (d := d) A
  let := δ
  let L' := Ideal.span (Set.range (reduced hp u c r))
  let U := P(A) ⧸ L'
  let π := Ideal.Quotient.mk L'
  have hs := equations_stable hp u c r hc hx hr
  let := DeltaRing.quotient L' hs
  have hd : IsDeltaMap p π := isDeltaMap_quotient_mk hs
  have rel (i : Fin d) : QCrys.qInteger (π (C (r u))) p * π (X (i,1)) =
      DeltaRing.frobenius p U (π (X (i,0)) - π (C (r (c i)))) := by
    have he : π (reduced hp u c r (i,0)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,0),rfl⟩)
    rw [equation_zero hp u c r hc hx hr, map_sub, map_mul, QCrys.map_qInteger,
      hd.map_frobenius, map_sub] at he
    exact sub_eq_zero.mp he
  refine ⟨U, inferInstance, inferInstance, inferInstance, fun i => π (X (i,0)),
    hd.comp hc, ?_, ?_, fun i => QCrys.mem_frobeniusPreimageIdeal.mpr
      ⟨π (X (i,1)), (rel i).symm⟩, flat_equations_over hp u c r hu⟩
  · intro E _ _ b x hb hreg ht hy
    obtain ⟨g,gd,gc,gx,gk⟩ := evaluate_jets hp u c r hc hx hr b hb x ht hy
    let f := Ideal.Quotient.lift L' g (fun _ hz => gk hz)
    have fd : IsDeltaMap p f := (hd.comp_iff_of_surjective Ideal.Quotient.mk_surjective).mp gd
    refine ⟨f, ⟨fd,gc,gx⟩, ?_⟩
    rintro w ⟨wd,wc,wx⟩
    have eqn (k : U →+* E) (kd : IsDeltaMap p k) (kc : k.comp (π.comp C) = b) (i : Fin d) :
        QCrys.qInteger (b (r u)) p * k (π (X (i,1))) =
          DeltaRing.frobenius p E (k (π (X (i,0))) - b (r (c i))) := by
      have h := congrArg k (rel i)
      rw [map_mul, QCrys.map_qInteger, kd.map_frobenius, map_sub] at h
      rw [← kc]
      exact h
    apply Ideal.Quotient.ringHom_ext
    apply jets_ext hx b (r u) (r ∘ c) hreg (w.comp π) (f.comp π)
      (wd.comp hd) (fd.comp hd) wc gc (fun i => (wx i).trans (gx i).symm)
    rintro k (rfl | rfl) i
    · exact eqn w wd wc i
    · exact eqn f fd gc i
  · intro i
    rw [← hd.map_delta, hx, next, ite_eq_left rfl, map_zero]

end Equations

section Completion

open scoped TensorProduct

variable {A U E : Type} [CommRing A] [CommRing U] [CommRing E]
variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p E] {d : ℕ}

private theorem map_preimage {q y : A} (b : A →+* E) (hb : IsDeltaMap p b)
    (hy : y ∈ QCrys.frobeniusPreimageIdeal p q) :
    b y ∈ QCrys.frobeniusPreimageIdeal p (b q) := by
  rw [QCrys.mem_frobeniusPreimageIdeal, ← hb.map_frobenius, ← QCrys.map_qInteger]
  exact map_dvd b (QCrys.mem_frobeniusPreimageIdeal.mp hy)

private theorem completed (q : A) (hq : delta p q = 0) (a : Fin d → A)
    (kn : ∃ n : ℕ, Ideal.span {(p : A), q - 1} ^ n ≤
      Ideal.span {(p : A), QCrys.qInteger q p}) :
    let K := Ideal.span {(p : A), QCrys.qInteger q p}
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : DeltaRing p D) (y : Fin d → D),
      IsDeltaMap p (algebraMap A D) ∧ Universal p q a (algebraMap A D) y ∧
      (∀ i, delta p (y i) = 0) ∧
      (∀ i, y i - algebraMap A D (a i) ∈ QCrys.frobeniusPreimageIdeal p (algebraMap A D q)) ∧
      IsAdicComplete K D ∧
      ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D) := by
  intro K
  have fg : K.FG := Submodule.fg_span (Set.toFinite _)
  have kp : (p : A) ∈ K := Ideal.subset_span (Set.mem_insert ..)
  obtain ⟨U,_,_,_,t,hd,univ,td,ty,flat⟩ := algebraic_model q hq a
  let J := K.map (algebraMap A U)
  let D := AdicCompletion J U
  let i := algebraMap U D
  have hj : (p : U) ∈ J := by
    rw [← map_natCast (algebraMap A U)]
    exact Ideal.mem_map_of_mem _ kp
  have fg' := Ideal.FG.map fg (algebraMap A U)
  let := DeltaRing.adicCompletion hj
  have hi : IsDeltaMap p i := PeriodEnvelope.delta_of hj
  have hi' : i.comp (algebraMap A U) = algebraMap A D := (IsScalarTower.algebraMap_eq A U D).symm
  refine ⟨D, inferInstance, inferInstance, inferInstance, fun j => i (t j),
    hi' ▸ hi.comp hd, ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · intro E _ _ b x hb hreg hc ht hy
    have : IsAdicComplete (K.map b) E := by
      dsimp only [K]
      rw [Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger]
      exact hc
    obtain ⟨f,⟨fd,fc,ft⟩,uniq⟩ := univ b x hb hreg ht hy
    have hm : J.map f ≤ K.map b := by rw [Ideal.map_map, fc]
    let g := AdicCompletion.liftOfComplete f hm
    have hg : g.comp i = f := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f hm)
    have gc : g.comp (algebraMap A D) = b := by rw [← hi', ← RingHom.comp_assoc, hg, fc]
    refine ⟨g, ⟨PeriodEnvelope.delta_lift fg' hj fd hm, gc,
      fun j => (RingHom.congr_fun hg _).trans (ft j)⟩, ?_⟩
    rintro w ⟨wd,wc,wt⟩
    have bound (k : D →+* E) (hk : k.comp (algebraMap A D) = b) :
        J.map i ≤ (K.map b).comap k := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_map,
        RingHom.comp_assoc, hi', hk]
    apply AdicCompletion.ringHom_ext fg' (bound w wc) (bound g gc)
    rw [hg]
    exact uniq _ ⟨wd.comp hi, by rw [RingHom.comp_assoc, hi', wc], wt⟩
  · rw [← hi.map_delta, td, map_zero]
  · rw [← hi', RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact map_preimage i hi (ty j)
  · exact (IsAdicComplete.map_algebraMap_iff (S := U) K D).mp
      (AdicCompletion.isAdicComplete fg')
  · intro n _
    obtain ⟨e⟩ := completion_reduction (U := U) fg n
    suffices Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] U) from
      Module.Flat.of_linearEquiv e.symm.toLinearEquiv
    apply flat
    obtain ⟨l,hl⟩ := kn
    refine ⟨l*n, ?_⟩
    have he := Ideal.map_mk_eq_bot_of_le
      (show Ideal.span {(p : A), q - 1} ^ (l*n) ≤ K ^ n by
        rw [pow_mul]; exact Ideal.pow_right_mono hl _)
    rw [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one] at he
    exact he

end Completion

open TensorProduct

section Ideals

variable {D E : Type} [CommRing D] [CommRing E] {K : Ideal D}

private theorem comap_complete {J : Ideal E} (g : D →+* E)
    (hd : IsDerivedComplete K D) (he : IsDerivedComplete (K.map g) (E ⧸ J)) :
    IsDerivedComplete K (J.comap g) := by
  let := g.toAlgebra
  have hh : IsDerivedComplete K (E ⧸ J) := IsDerivedComplete.of_map (S := E) he
  let f := (J.mkQ.restrictScalars D).comp (Algebra.linearMap D E)
  have hf : f.ker = J.comap g := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero J)
  exact hf ▸ hd.ker hh f

variable {p : ℕ} [Fact p.Prime] [DeltaRing p D] [DeltaRing p E]

open scoped Pointwise in
private theorem preimage_complete (q : D) (hd : IsDerivedComplete K D) (hp : (p : D) ∈ K) :
    IsDerivedComplete K (QCrys.frobeniusPreimageIdeal p q) := by
  have hm : K.map (DeltaRing.frobenius p D) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    rw [Ideal.mem_comap, DeltaRing.frobenius_apply]
    exact K.add_mem (K.pow_mem_of_mem hz _ (Fact.out : p.Prime).pos) (K.mul_mem_right _ hp)
  have h := (hd.of_le hm).quotSMulTop (QCrys.qInteger q p)
  change IsDerivedComplete (K.map (DeltaRing.frobenius p D))
    (D ⧸ (QCrys.qInteger q p • (⊤ : Submodule D D))) at h
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at h
  have he : QCrys.frobeniusPreimageIdeal p q =
      (Ideal.span {QCrys.qInteger q p}).comap (DeltaRing.frobenius p D) := by
    ext x
    rw [QCrys.mem_frobeniusPreimageIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]
  rw [he]
  exact comap_complete _ hd h

end Ideals

section Pair

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E] [Algebra A D]
    {p : ℕ} [Fact p.Prime]
local notation "Q(" q ")" => QCrys.qInteger q p
local notation "K(" q ")" => Ideal.span {Nat.cast p, Q(q)}
local notation "H(" q ")" => Ideal.span {q - 1}
local notation "J(" q ")" => (Ideal.span {Nat.cast p} ⊔ H(q))
local notation "ι" => algebraMap A D

private theorem enlarge {I L : Ideal A} (h : I ≤ L)
    (hf : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] D)) :
    Module.Flat (A ⧸ L) ((A ⧸ L) ⊗[A] D) := by
  let := (Ideal.Quotient.factor h).toAlgebra
  have : IsScalarTower A (A ⧸ I) (A ⧸ L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ L) (A ⧸ L) D).symm

private theorem fibre_regular (q : A) (hp : IsLeftRegular (p : A ⧸ H(q)))
    (hle : K(q) ≤ J(q)) (hk : ∃ k : ℕ, J(q) ^ k ≤ K(q))
    [IsAdicComplete K(q) D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K(q) ^ n) ((A ⧸ K(q) ^ n) ⊗[A] D)) :
    IsLeftRegular (p : D ⧸ H(ι q)) := by
  have : Module.Finite A ↥(H(q)) := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  obtain ⟨k,hk⟩ := hk
  have : IsAdicComplete J(q) D :=
    IsAdicComplete.of_pow_le_of_pow_le hk ((pow_one _).le.trans hle)
  have h := regular_of_flat_reductions (D := D)
    (fun n hn => enlarge (Ideal.pow_right_mono hle n) (hf n hn)) hp
  rwa [Ideal.map_span, Set.image_singleton, map_sub, map_one] at h

variable [DeltaRing p A] [DeltaRing p D] [DeltaRing p E]

private theorem new_prism (P : Prism p A) (hb : P.IsBounded) (q : A)
    (hi : P.ideal = Ideal.span {Q(q)}) (hd : IsDeltaMap p ι) [IsAdicComplete K(q) D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K(q) ^ n) ((A ⧸ K(q) ^ n) ⊗[A] D)) :
    (∃ P' : Prism p D, P'.IsBounded ∧ P'.ideal = Ideal.span {Q(ι q)}) ∧
      IsCompletelyFlatModule A K(q) (ModuleCat.of A D) := by
  have he : K(q) = Ideal.span {(p : A)} ⊔ P.ideal := by rw [hi, Ideal.span_insert]
  have : IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) D := he ▸ ‹IsAdicComplete K(q) D›
  rw [he] at hf ⊢
  obtain ⟨⟨P',hb',hi'⟩,hf'⟩ := prism_of_flat_reductions P hb hd hf
  rw [hi, Ideal.map_span, Set.image_singleton, QCrys.map_qInteger] at hi'
  exact ⟨⟨P',hb',hi'⟩,hf'⟩

private theorem maximal_pair (P : Prism p D) (hb : P.IsBounded)
    (q : D) (hq : delta p q = 0) (hi : P.ideal = Ideal.span {Q(q)})
    (hp : IsLeftRegular (p : D ⧸ H(q)))
    (ht : finiteCompleteTor D K(q) (ModuleCat.of D (D ⧸ H(q)))) :
    IsQPD (⟨PrismCat.of P,hb⟩ : BP p) q (QCrys.frobeniusPreimageIdeal p q) := by
  have hd := P.isDerivedComplete
  rw [hi, ← Ideal.span_insert] at hd
  exact ⟨hq, QCrys.sub_one_mem_frobeniusPreimageIdeal hq, hi,
    Prism.Orientation.isRegular (P := P) ⟨_,hi⟩, hd,
    preimage_complete q hd (Ideal.subset_span (Set.mem_insert ..)), le_rfl,
    fun _ hx => TaylorCrystal.Relative.gamma_preimage hq hx, hp, ht⟩

end Pair

section Existence

variable {p : ℕ} [Fact p.Prime] {X : BP.{0} p} {d : ℕ}
local notation "A" => X.obj.carrier
local notation "K(" q ")" => Ideal.span {Nat.cast p, QCrys.qInteger q p}

/-- Classical joint completeness for the target of an evaluation. -/
public theorem complete {q : A} {I : Ideal A} (h : IsQPD X q I) :
    IsAdicComplete K(q) A := by
  have hc := PrismReduction.prism_complete X.obj.prism X.property
  rwa [h.prismIdeal, ← Ideal.span_insert] at hc

/-- Paper: BS Lemma 16.10(1), p. 110. A single completed bounded prism
represents all the translated toric evaluations. Its maximal q-PD ideal
provides a first test for the universal property. -/
public theorem exists_ring {q : A} {I : Ideal A} (h : IsQPD X q I) (a : Fin d → A) :
    ∃ (Z : BP.{0} p) (f : A →+* Z.obj.carrier) (t : Fin d → Z.obj.carrier),
      IsQPD Z (f q) (QCrys.frobeniusPreimageIdeal p (f q)) ∧
      IsDeltaMap p f ∧ Universal p q a f t ∧ (∀ i, delta p (t i) = 0) ∧
      ∀ i, t i - f (a i) ∈ QCrys.frobeniusPreimageIdeal p (f q) := by
  have kp : (p : A) ∈ K(q) := Ideal.subset_span (Set.mem_insert ..)
  have hle := qInt_ideal_le_ph p q
  have hk : ∃ n : ℕ, Ideal.span {(p : A), q - 1} ^ n ≤ K(q) := by
    apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.toFinite _))
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.le_radical kp
    · exact ⟨p, sub_one_pow_mem_span_qInt _ _⟩
  obtain ⟨D,_,_,_,t,hd,hu,ht,hm,hc,flat⟩ := completed q h.delta_q a hk
  obtain ⟨⟨P,hP,hi⟩,hf⟩ := new_prism X.obj.prism X.property q h.prismIdeal hd flat
  rw [show Ideal.span {(p : A), q - 1} = Ideal.span {(p : A)} ⊔ Ideal.span {q - 1} from
    Ideal.span_insert _ _] at hle hk
  have hp := fibre_regular (D := D) q h.pRegular hle hk flat
  have tor := finiteTor_of_flat (q-1) p kp hle h.pRegular
    (by rw [map_sub,map_one]; exact hp) hf h.tor
  rw [Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger, map_sub, map_one] at tor
  have hq : delta p (algebraMap A D q) = 0 := by rw [← hd.map_delta, h.delta_q, map_zero]
  exact ⟨⟨PrismCat.of P,hP⟩, algebraMap A D, t, maximal_pair P hP _ hq hi hp tor,
    hd, hu, ht, hm⟩

end Existence

end Masullo.Foundations.PrismaticSite.Toric
