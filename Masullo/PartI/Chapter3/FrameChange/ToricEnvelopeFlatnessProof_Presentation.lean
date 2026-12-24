module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Presentation_Imports

/-!
# The toric presentation over a possibly p-torsion coefficient ring

Use a free δ-ring with one extra rank-one variable as a p-regular source
for the equations of `TaylorCrystal.Relative`. The degree-zero variable
is toric, and the remaining variables are the jets of φ(x − a)/[p].
A length-two Witt section supplies the polynomial δ-structure after changing
coefficients. The triangular equations specialize to a flat presentation at
every finite precision.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open TauCeti DeltaRing MvPolynomial TaylorCrystal.Relative ChToric
open scoped TensorProduct

section Equations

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
  simp only [reduced, relation, Function.iterate_succ_apply', (change_jets hp r hc hx hr).map_delta]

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
      simp only [reduced, relation, Function.iterate_succ_apply', (change_jets hp r hc hx hr).map_delta]
    rw [he, fd.map_delta, ih, delta_zero]

private theorem algebraic_model (q : A) (hq : delta p q = 0) (a : Fin d → A)
    (b : A →+* E) (hb : IsDeltaMap p b) (x : Fin d → E)
    (ht : ∀ i, delta p (x i) = 0)
    (hy : ∀ i, x i - b (a i) ∈ QCrys.frobeniusPreimageIdeal p (b q)) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra A U) (_ : DeltaRing p U)
      (f : U →+* E) (t : Fin d → U),
      IsDeltaMap p (algebraMap A U) ∧ IsDeltaMap p f ∧ f.comp (algebraMap A U) = b ∧
      (∀ i, f (t i) = x i) ∧ (∀ i, delta p (t i) = 0) ∧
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
  obtain ⟨g,gd,gc,gx,gk⟩ := evaluate_jets hp u c r hc hx hr b hb x ht hy
  let f := Ideal.Quotient.lift L' g (fun _ hz => gk hz)
  have fd : IsDeltaMap p f := (hd.comp_iff_of_surjective Ideal.Quotient.mk_surjective).mp gd
  refine ⟨U, inferInstance, inferInstance, inferInstance, f, fun i => π (X (i,0)),
    hd.comp hc, fd, gc, gx, ?_, ?_, flat_equations_over hp u c r hu⟩
  · intro i
    rw [← hd.map_delta, hx, next, ite_eq_left rfl, map_zero]
  · intro i
    have he : π (reduced hp u c r (i,0)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,0),rfl⟩)
    rw [equation_zero hp u c r hc hx hr, map_sub, map_mul, QCrys.map_qInteger,
      hd.map_frobenius, map_sub] at he
    exact QCrys.mem_frobeniusPreimageIdeal.mpr ⟨π (X (i,1)), (sub_eq_zero.mp he).symm⟩

end Equations

section Completion

variable {A C U D E : Type} [CommRing A] [CommRing C] [CommRing U] [CommRing D] [CommRing E]

private theorem reduction_equiv [Algebra C U] [Algebra C D] [Algebra U D]
    [IsScalarTower C U D] (I : Ideal C)
    (h : Function.Bijective (Ideal.quotientMap (I.map (algebraMap C D)) (algebraMap U D)
      (show I.map (algebraMap C U) ≤ _ from Ideal.map_le_iff_le_comap.mp
        (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])))) :
    Nonempty (((C ⧸ I) ⊗[C] U) ≃ₐ[C ⧸ I] ((C ⧸ I) ⊗[C] D)) := by
  let q : (U ⧸ I.map (algebraMap C U)) →ₐ[C ⧸ I] D ⧸ I.map (algebraMap C D) :=
    { Ideal.quotientMap _ (algebraMap U D)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])) with
      commutes' := by
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk _ (algebraMap U D (algebraMap C U x)) =
          Ideal.Quotient.mk _ (algebraMap C D x)
        rw [← IsScalarTower.algebraMap_apply C U D] }
  let e := ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor U I).symm.trans
    (AlgEquiv.ofBijective q h)).trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I)
  exact ⟨e⟩

/-- Finite reductions are unchanged by completion of the algebra. -/
public theorem completion_reduction [Algebra C U] {I : Ideal C} (hfg : I.FG) (n : ℕ) :
    Nonempty (((C ⧸ I ^ n) ⊗[C] U) ≃ₐ[C ⧸ I ^ n]
      ((C ⧸ I ^ n) ⊗[C] AdicCompletion (I.map (algebraMap C U)) U)) := by
  let D := AdicCompletion (I.map (algebraMap C U)) U
  refine reduction_equiv (D := D) (U := U) (I ^ n) ?_
  suffices ∀ h : (I ^ n).map (algebraMap C U) ≤
      ((I ^ n).map (algebraMap C D)).comap (algebraMap U D),
      Function.Bijective (Ideal.quotientMap _ (algebraMap U D) h) from this _
  rw [Ideal.map_pow, Ideal.map_pow, IsScalarTower.algebraMap_eq C U D, ← Ideal.map_map]
  intro h
  exact AdicCompletion.quotientMap_algebraMap_bijective (Ideal.FG.map hfg _) n

variable {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p E] {d : ℕ}

private theorem map_preimage {q y : A} (b : A →+* E) (hb : IsDeltaMap p b)
    (hy : y ∈ QCrys.frobeniusPreimageIdeal p q) :
    b y ∈ QCrys.frobeniusPreimageIdeal p (b q) := by
  rw [QCrys.mem_frobeniusPreimageIdeal, ← hb.map_frobenius, ← QCrys.map_qInteger]
  exact map_dvd b (QCrys.mem_frobeniusPreimageIdeal.mp hy)

/-- Paper: BS Lemma 16.10(1), p. 110. Complete the relative equations over A.
The chosen evaluation to E extends, and every finite reduction is flat. -/
public theorem toric_presentation (q : A) (hq : delta p q = 0) (a : Fin d → A)
    (b : A →+* E) (hb : IsDeltaMap p b) (x : Fin d → E)
    (ht : ∀ i, delta p (x i) = 0)
    (hy : ∀ i, x i - b (a i) ∈ QCrys.frobeniusPreimageIdeal p (b q))
    (K : Ideal A) (fg : K.FG) (kp : (p : A) ∈ K)
    (kn : ∃ n : ℕ, Ideal.span {(p : A), q - 1} ^ n ≤ K)
    [IsAdicComplete (K.map b) E] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : DeltaRing p D)
      (g : D →+* E) (y : Fin d → D),
      IsDeltaMap p (algebraMap A D) ∧ IsDeltaMap p g ∧ g.comp (algebraMap A D) = b ∧
      (∀ i, g (y i) = x i) ∧ (∀ i, delta p (y i) = 0) ∧
      (∀ i, y i - algebraMap A D (a i) ∈ QCrys.frobeniusPreimageIdeal p (algebraMap A D q)) ∧
      IsAdicComplete K D ∧
      ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D) := by
  obtain ⟨U,_,_,_,f,t,hd,fd,fc,ft,td,ty,flat⟩ := algebraic_model q hq a b hb x ht hy
  let J := K.map (algebraMap A U)
  let D := AdicCompletion J U
  let i := algebraMap U D
  have hj : (p : U) ∈ J := by
    rw [← map_natCast (algebraMap A U)]
    exact Ideal.mem_map_of_mem _ kp
  have fg' := Ideal.FG.map fg (algebraMap A U)
  have hm : J.map f ≤ K.map b := by rw [Ideal.map_map, fc]
  let g := AdicCompletion.liftOfComplete f hm
  have hg (z) : g (i z) = f z := AdicCompletion.liftOfComplete_algebraMap f hm z
  let := DeltaRing.adicCompletion hj
  have hi : IsDeltaMap p i := PeriodEnvelope.delta_of hj
  have hi' : i.comp (algebraMap A U) = algebraMap A D := (IsScalarTower.algebraMap_eq A U D).symm
  refine ⟨D, inferInstance, inferInstance, inferInstance, g, fun j => i (t j),
    hi' ▸ hi.comp hd, PeriodEnvelope.delta_lift fg' hj fd hm, ?_,
    fun j => (hg _).trans (ft j), fun j => ?_, fun j => ?_, ?_, ?_⟩
  · rw [← hi', ← RingHom.comp_assoc, show g.comp i = f from RingHom.ext hg, fc]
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

end Masullo.ADII.Scholze.PComplete.ChEnvelope
