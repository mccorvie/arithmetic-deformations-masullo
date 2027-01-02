module

public import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Ring
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_ToricModel_Imports

/-!
# Linear averages on the universal toric δ-algebra

Adjoin to a q-PD test coordinates t with δ(t) = 0 and φ(t − a) divisible by
[p]. The equations of the first jets are triangular modulo (p, q − 1), so the
quotient of the polynomial algebra has a linear contraction onto itself. A
point with values in the quotient by q − 1 makes the resulting functional
unimodular. This gives a linear retraction to the coefficient ring. Extension
of scalars makes it natural in all tests under the given one.

The polynomial δ-structure and the equations adapt the private construction
of `SmallEnvelopesProof_Ring`.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite.ToricSplit

open Masullo.ADII.Scholze Masullo.ADII.Scholze.PComplete ChEnvelope
open TauCeti DeltaRing MvPolynomial TaylorCrystal.Relative ChToric
open scoped TensorProduct
open TensorProduct

variable {A B E R : Type} [CommRing A] [CommRing B] [CommRing E] [CommRing R]
  {p : ℕ} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B] [DeltaRing p E] [DeltaRing p R]
  {d : ℕ}
local notation "P(" S ")" => MvPolynomial (Fin d × ℕ) S

section Jets

open TruncatedWittVector in
private theorem exists_jets (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [DeltaRing p A] :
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

/-- The free δ-jets of one toric family, over any δ-ring. -/
@[instance_reducible] private def jetDelta (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A]
    [DeltaRing p A] : DeltaRing p P(A) := (exists_jets p A).choose

attribute [local instance] jetDelta

private theorem jet_C : IsDeltaMap p (C : A →+* P(A)) := (exists_jets p A).choose_spec.1

private theorem jet_X (i : Fin d × ℕ) : delta p (X i : P(A)) = next (Fin d) A i :=
  (exists_jets p A).choose_spec.2 i

private theorem map_jets {Z S : Type} [CommRing Z] [CommRing S] [DeltaRing p Z] [DeltaRing p S]
    {δ : DeltaRing p P(S)}
    (hc : IsDeltaMap p (C : S →+* P(S))) (hx : ∀ i, delta p (X i : P(S)) = next (Fin d) S i)
    (f : P(S) →+* Z) (hf : IsDeltaMap p (f.comp C))
    (hv : ∀ i, f (next (Fin d) S i) = delta p (f (X i))) : IsDeltaMap p f := by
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

private theorem map_next {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (i : Fin d × ℕ) :
    MvPolynomial.map f (next (Fin d) S i) = next (Fin d) T i := by
  rw [next, next]
  split <;> simp only [map_zero, map_X]

private theorem jet_map (f : A →+* B) (hf : IsDeltaMap p f) :
    IsDeltaMap p (MvPolynomial.map (σ := Fin d × ℕ) f) := by
  apply map_jets jet_C jet_X
  · rw [show (MvPolynomial.map (σ := Fin d × ℕ) f).comp C = C.comp f from
      RingHom.ext (fun _ => map_C ..)]
    exact jet_C.comp hf
  · intro i
    rw [map_X, jet_X, map_next]

/-- The equation [p] y = φ(t − a) and its iterated δ-derivatives. -/
private def jetRel (p : ℕ) [Fact p.Prime] [DeltaRing p A] (q : A) (a : Fin d → A)
    (j : Fin d × ℕ) : P(A) :=
  (delta p)^[j.2] (QCrys.qInteger (C q) p * X (j.1,1) -
    DeltaRing.frobenius p P(A) (X (j.1,0) - C (a j.1)))

private def jetIdeal (p : ℕ) [Fact p.Prime] [DeltaRing p A] (q : A) (a : Fin d → A) :
    Ideal P(A) := Ideal.span (Set.range (jetRel p q a))

private theorem rel_map (f : A →+* B) (hf : IsDeltaMap p f) (q : A) (a : Fin d → A)
    (j : Fin d × ℕ) : MvPolynomial.map f (jetRel p q a j) = jetRel p (f q) (f ∘ a) j := by
  obtain ⟨i,n⟩ := j
  induction n with
  | zero =>
    simp only [jetRel, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
      map_C, map_X, (jet_map f hf).map_frobenius, Function.comp_apply]
  | succ n ih =>
    simp only [jetRel, Function.iterate_succ_apply'] at ih ⊢
    rw [(jet_map f hf).map_delta, ih]

private theorem ideal_map (f : A →+* B) (hf : IsDeltaMap p f) (q : A) (a : Fin d → A) :
    (jetIdeal p q a).map (MvPolynomial.map f) = jetIdeal p (f q) (f ∘ a) := by
  rw [jetIdeal, Ideal.map_span, ← Set.range_comp, jetIdeal]
  congr 2
  exact funext (rel_map f hf q a)

private theorem ideal_stable (q : A) (a : Fin d → A) :
    ∀ x ∈ jetIdeal p q a, delta p x ∈ jetIdeal p q a := by
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply Ideal.subset_span
  exact ⟨(i,n+1), by simp only [jetRel, Function.iterate_succ_apply']⟩

private theorem rel_reduced (hp : IsRegular (p : R)) (u : R) (c : Fin d → R) (r : R →+* A)
    (hr : IsDeltaMap p r) (j : Fin d × ℕ) :
    reduced hp u c r j = jetRel p (r u) (r ∘ c) j := by
  obtain ⟨i,n⟩ := j
  have hd : @IsDeltaMap p _ _ _ _ (structureMap (Fin d) hp) (jetDelta p A)
      (MvPolynomial.map (σ := Fin d × ℕ) r) := by
    let := structureMap (Fin d) hp
    apply map_jets (TaylorCrystal.Relative.coeff _ hp) (variable_delta _ hp)
    · rw [show (MvPolynomial.map (σ := Fin d × ℕ) r).comp C = C.comp r from
        RingHom.ext (fun _ => map_C ..)]
      exact jet_C.comp hr
    · intro i
      rw [map_X, jet_X, map_next]
  induction n with
  | zero =>
    let := structureMap (Fin d) hp
    simp only [reduced, relation, jetRel, Function.iterate_zero_apply, map_sub, map_mul,
      QCrys.map_qInteger, map_C, map_X, hd.map_frobenius, Function.comp_apply]
  | succ n ih =>
    let := structureMap (Fin d) hp
    simp only [reduced, relation, jetRel, Function.iterate_succ_apply'] at ih ⊢
    rw [hd.map_delta, ih]

private theorem source (q : A) (hq : delta p q = 0) (a : Fin d → A) :
    ∃ (R : Type) (_ : CommRing R) (_ : DeltaRing p R) (u : R) (c : Fin d → R)
      (r : R →+* A), IsRegular (p : R) ∧ delta p u = 0 ∧ IsDeltaMap p r ∧
      r u = q ∧ r ∘ c = a := by
  let S := FreeDeltaRing p (Fin d)
  let D := ToricDeltaPoly S 1
  let f := FreeDeltaRing.lift p (Fin d) A a
  obtain ⟨r,⟨hr,hc,ht⟩,_⟩ := ToricDeltaPoly.existsUnique_lift f.val f.property
    (fun _ : Fin 1 => q) (fun _ => hq)
  refine ⟨D, inferInstance, inferInstance, ToricDeltaPoly.t S 1 0,
    fun i => algebraMap S D (FreeDeltaRing.X i 0), r, ?_, ToricDeltaPoly.delta_t _ _ _ _,
    hr, ht _, funext fun i => ?_⟩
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

private theorem flat_model (q : A) (hq : delta p q = 0) (a : Fin d → A) (J : Ideal A)
    (hn : IsNilpotent (Ideal.span {(p : A ⧸ J), Ideal.Quotient.mk J q - 1})) :
    Module.Flat (A ⧸ J) ((A ⧸ J) ⊗[A] (P(A) ⧸ jetIdeal p q a)) := by
  obtain ⟨R,_,_,u,c,r,hp,hu,hr,rfl,rfl⟩ := source q hq a
  let L := Ideal.span (Set.range (reduced hp u c r))
  have hL : jetIdeal p (r u) (r ∘ c) = L := by
    rw [jetIdeal, ← funext (rel_reduced hp u c r hr)]
  rw [hL]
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

end Jets

section Contraction

variable {ι : Type}

private theorem extend_operator {S T : Type} [CommRing S] [CommRing T] (r : S →+* T)
    (v : MvPolynomial ι S →ₗ[S] MvPolynomial ι S) :
    ∃ V : MvPolynomial ι T →ₗ[T] MvPolynomial ι T,
      ∀ x, V (MvPolynomial.map r x) = MvPolynomial.map r (v x) := by
  let V := (basisMonomials ι T).constr T (fun m => MvPolynomial.map r (v (monomial m 1)))
  have hV (m) : V (monomial m 1) = MvPolynomial.map r (v (monomial m 1)) := by
    have h := (basisMonomials ι T).constr_basis T
      (fun m => MvPolynomial.map r (v (monomial m 1))) m
    rwa [coe_basisMonomials] at h
  refine ⟨V, fun x => ?_⟩
  induction x using MvPolynomial.induction_on' with
  | monomial m s =>
    have h1 : (monomial m s : MvPolynomial ι S) = s • monomial m 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have h2 : (monomial m (r s) : MvPolynomial ι T) = r s • monomial m 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [map_monomial, h2, map_smul, hV, h1, map_smul, smul_eq_C_mul, smul_eq_C_mul,
      map_mul, map_C]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem mem_map_induct {S T : Type} [CommRing S] [CommRing T] (r : S →+* T)
    (L : Ideal (MvPolynomial ι S)) (N : Submodule T (MvPolynomial ι T))
    (h : ∀ x ∈ L, MvPolynomial.map r x ∈ N) (y : MvPolynomial ι T)
    (hy : y ∈ L.map (MvPolynomial.map r)) : y ∈ N := by
  change y ∈ Ideal.span (MvPolynomial.map r '' (L : Set (MvPolynomial ι S))) at hy
  suffices ∀ z, z * y ∈ N by simpa only [one_mul] using this 1
  induction hy using Submodule.span_induction with
  | zero => intro z; rw [mul_zero]; exact N.zero_mem
  | add x y _ _ hx hy => intro z; rw [mul_add]; exact N.add_mem (hx z) (hy z)
  | smul s x _ hx => intro z; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  | mem x hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    intro z
    induction z using MvPolynomial.induction_on' with
    | add y z hy hz => rw [add_mul]; exact N.add_mem hy hz
    | monomial m s =>
      have he : monomial m s = s • MvPolynomial.map r (monomial m 1) := by
        rw [map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
      rw [he, smul_mul_assoc, ← map_mul]
      exact N.smul_mem _ (h _ (L.mul_mem_left _ hx))

/-- The contraction over a p-torsion-free source extends to any δ-ring. -/
private theorem contraction (q : A) (hq : delta p q = 0) (a : Fin d → A) :
    ∃ u : P(A) →ₗ[A] P(A), (∀ x, u x - x ∈ jetIdeal p q a) ∧
      ∀ x ∈ jetIdeal p q a, u x ∈ (Ideal.span {(p : A), q - 1}).map C * jetIdeal p q a := by
  obtain ⟨R,_,_,s,c,r,hp,hs,hr,rfl,rfl⟩ := source q hq a
  let I := Ideal.span {(p : R), s - 1}
  let L := integral hp s c
  obtain ⟨v,h1,h2⟩ := contract hp s hs c
  obtain ⟨V,hV⟩ := extend_operator r v
  have hL : jetIdeal p (r s) (r ∘ c) = L.map (MvPolynomial.map r) := by
    rw [map_integral, jetIdeal, ← funext (rel_reduced hp s c r hr)]
  have hI : (I.map C).map (MvPolynomial.map (σ := Fin d × ℕ) r) =
      (Ideal.span {(p : A), r s - 1}).map C := by
    rw [Ideal.map_map, show (MvPolynomial.map (σ := Fin d × ℕ) r).comp C = C.comp r from
      RingHom.ext (fun _ => map_C ..), ← Ideal.map_map, Ideal.map_span, Set.image_pair,
      map_natCast, map_sub, map_one]
  rw [hL, ← hI, ← Ideal.map_mul]
  refine ⟨V, fun x => ?_, fun x hx => ?_⟩
  · let N := ((L.map (MvPolynomial.map r)).restrictScalars A).comap (V - LinearMap.id)
    refine mem_map_induct r ⊤ N (fun x _ => ?_) x (by rw [Ideal.map_top]; exact Submodule.mem_top)
    change V _ - _ ∈ L.map (MvPolynomial.map r)
    rw [hV, LinearMap.id_apply, ← map_sub]
    exact Ideal.mem_map_of_mem _ (h1 x)
  · refine mem_map_induct r L
      ((((I.map C * L).map (MvPolynomial.map r)).restrictScalars A).comap V)
      (fun x hx => ?_) x hx
    change V _ ∈ (I.map C * L).map (MvPolynomial.map r)
    rw [hV]
    exact Ideal.mem_map_of_mem _ (h2 x hx)

end Contraction

section Generic

variable {U T : Type} [CommRing U] [CommRing T] [DeltaRing p U] [DeltaRing p T]

private theorem completion_lift {J : Ideal U} (fg : J.FG) (hp : (p : U) ∈ J) {K : Ideal T}
    [IsAdicComplete K T] (u : U →+* T) (hu : IsDeltaMap p u) (hm : J.map u ≤ K) :
    letI := DeltaRing.adicCompletion hp
    ∃ g : AdicCompletion J U →+* T, IsDeltaMap p g ∧ ∀ x, g (algebraMap U _ x) = u x :=
  ⟨AdicCompletion.liftOfComplete u hm, PeriodEnvelope.delta_lift fg hp hu hm,
    AdicCompletion.liftOfComplete_algebraMap u hm⟩

private theorem joint_push {S V : Type} [CommRing S] [CommRing V] [Algebra A S] [Algebra B V]
    (f : A →+* B) (u : S →+* V) (h : ∀ x, u (algebraMap A S x) = algebraMap B V (f x))
    (n : ℕ) (q : A) :
    ((Ideal.span {(n : A), q - 1}).map (algebraMap A S)).map u =
      (Ideal.span {(n : B), f q - 1}).map (algebraMap B V) := by
  rw [Ideal.map_map, show u.comp (algebraMap A S) = (algebraMap B V).comp f from RingHom.ext h,
    ← Ideal.map_map, Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one]

private theorem joint_cofinal (p : ℕ) [Fact p.Prime] (q : A) :
    ∃ n : ℕ, Ideal.span {(p : A), q - 1} ^ n ≤ Ideal.span {(p : A), QCrys.qInteger q p} := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.toFinite _))
  rw [Ideal.span_le]
  rintro z (rfl | rfl)
  · exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert ..))
  · exact ⟨p, sub_one_pow_mem_span_qInt _ _⟩

private theorem enlarge {D : Type} [CommRing D] [Algebra A D] {I L : Ideal A} (h : I ≤ L)
    (hf : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] D)) :
    Module.Flat (A ⧸ L) ((A ⧸ L) ⊗[A] D) := by
  let := (Ideal.Quotient.factor h).toAlgebra
  have : IsScalarTower A (A ⧸ I) (A ⧸ L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ L) (A ⧸ L) D).symm

private theorem flat_completion {D : Type} [CommRing D] [Algebra A D] {I : Ideal A} (fg : I.FG)
    {n : ℕ} (hf : Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] D)) :
    Module.Flat (A ⧸ I ^ n) ((A ⧸ I ^ n) ⊗[A] AdicCompletion (I.map (algebraMap A D)) D) := by
  obtain ⟨e⟩ := completion_reduction (U := D) fg n
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

private theorem nilpotent_mod (p : ℕ) (q : A) (n : ℕ) :
    IsNilpotent (Ideal.span {(p : A ⧸ Ideal.span {(p : A), q - 1} ^ n),
      Ideal.Quotient.mk (Ideal.span {(p : A), q - 1} ^ n) q - 1}) := by
  refine ⟨n, ?_⟩
  have he := Ideal.map_mk_eq_bot_of_le (le_refl (Ideal.span {(p : A), q - 1} ^ n))
  rw [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one] at he
  exact he

/-- The conditions on a parameter used to complete the jet equations. -/
private structure Good (p : ℕ) [Fact p.Prime] [DeltaRing p A] (q : A) : Prop where
  toric : delta p q = 0
  prism : ∃ P : Prism p A, P.IsBounded ∧ P.ideal = Ideal.span {QCrys.qInteger q p}

private theorem Good.complete {q : A} (h : Good p q) :
    IsAdicComplete (Ideal.span {(p : A), q - 1}) A := by
  obtain ⟨P,hb,hi⟩ := h.prism
  have hc := PrismReduction.prism_complete P hb
  rw [hi, ← Ideal.span_insert] at hc
  obtain ⟨n,hn⟩ := joint_cofinal p q
  exact IsAdicComplete.of_pow_le_of_pow_le hn
    ((pow_one (Ideal.span {(p : A), QCrys.qInteger q p})).le.trans (qInt_ideal_le_ph p q))

private theorem Good.extend {q : A} (h : Good p q) {D : Type} [CommRing D] [Algebra A D]
    [DeltaRing p D] (hd : IsDeltaMap p (algebraMap A D))
    (hc : IsAdicComplete ((Ideal.span {(p : A), q - 1}).map (algebraMap A D)) D)
    (hf : ∀ n : ℕ, Module.Flat (A ⧸ Ideal.span {(p : A), q - 1} ^ n)
      ((A ⧸ Ideal.span {(p : A), q - 1} ^ n) ⊗[A] D)) :
    IsRegular (QCrys.qInteger (algebraMap A D q) p) ∧
      IsAdicComplete (Ideal.span {(p : D), QCrys.qInteger (algebraMap A D q) p}) D := by
  obtain ⟨P,hb,hi⟩ := h.prism
  let K := Ideal.span {(p : A), QCrys.qInteger q p}
  have he : K = Ideal.span {(p : A)} ⊔ P.ideal := by rw [hi, ← Ideal.span_insert]
  have hc : IsAdicComplete (Ideal.span {(p : A), q - 1}) D :=
    (IsAdicComplete.map_algebraMap_iff (S := D) _ _).mp hc
  obtain ⟨l,hl⟩ := joint_cofinal p q
  have hk : IsAdicComplete K D := IsAdicComplete.of_pow_le_of_pow_le
    ((pow_one K).le.trans (qInt_ideal_le_ph p q)) hl
  have flat (n : ℕ) (_ : 1 ≤ n) : Module.Flat (A ⧸ K ^ n) ((A ⧸ K ^ n) ⊗[A] D) :=
    enlarge (by rw [pow_mul]; exact Ideal.pow_right_mono hl n) (hf (l * n))
  have hk' := (IsAdicComplete.map_algebraMap_iff (S := D) K D).mpr hk
  rw [Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger] at hk'
  refine ⟨?_, hk'⟩
  rw [he] at hk flat
  obtain ⟨⟨Q,_,hQ⟩,_⟩ := prism_of_flat_reductions P hb hd flat
  rw [hi, Ideal.map_span, Set.image_singleton, QCrys.map_qInteger] at hQ
  exact Prism.Orientation.isRegular (P := Q) ⟨_,hQ⟩

end Generic

section Model

attribute [local instance] jetDelta

variable (p) in
private def jetJoint (q : A) (a : Fin d → A) : Ideal (P(A) ⧸ jetIdeal p q a) :=
  (Ideal.span {(p : A), q - 1}).map (algebraMap A _)

local notation "I(" q ")" => Ideal.span {Nat.cast p, q - 1}
local notation "K(" q ")" => Ideal.span {Nat.cast p, QCrys.qInteger q p}
local notation "U(" q "," a ")" => MvPolynomial (Fin d × ℕ) _ ⧸ jetIdeal p q a
local notation "D(" q "," a ")" => AdicCompletion (jetJoint p q a) (U(q,a))

private theorem p_mem_joint (q : A) (a : Fin d → A) : (p : U(q,a)) ∈ jetJoint p q a := by
  rw [← map_natCast (algebraMap A U(q,a))]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert ..))

private theorem joint_fg (q : A) (a : Fin d → A) : (jetJoint p q a).FG :=
  Ideal.FG.map (Submodule.fg_span (Set.toFinite _)) _

@[instance_reducible] private def quotientDelta (q : A) (a : Fin d → A) : DeltaRing p U(q,a) :=
  DeltaRing.quotient _ (ideal_stable (p := p) q a)

attribute [local instance] quotientDelta

@[instance_reducible] private def modelDelta (q : A) (a : Fin d → A) : DeltaRing p D(q,a) :=
  DeltaRing.adicCompletion (p_mem_joint q a)

attribute [local instance] modelDelta

variable (p) in
/-- Evaluation of the jets in the completed quotient. -/
private def jetEval (q : A) (a : Fin d → A) : P(A) →+* D(q,a) :=
  (algebraMap U(q,a) D(q,a)).comp (Ideal.Quotient.mk (jetIdeal p q a))

private theorem unit_delta (q : A) (a : Fin d → A) :
    IsDeltaMap p (algebraMap U(q,a) D(q,a)) := PeriodEnvelope.delta_of (p_mem_joint q a)

private theorem eval_delta (q : A) (a : Fin d → A) : IsDeltaMap p (jetEval p q a) :=
  (unit_delta q a).comp (isDeltaMap_quotient_mk (ideal_stable q a))

private theorem eval_C (q : A) (a : Fin d → A) (x : A) :
    jetEval p q a (C x) = algebraMap A D(q,a) x :=
  (IsScalarTower.algebraMap_apply A U(q,a) D(q,a) x).symm

private theorem base_delta (q : A) (a : Fin d → A) : IsDeltaMap p (algebraMap A D(q,a)) := by
  rw [show algebraMap A D(q,a) = (jetEval p q a).comp C from
    RingHom.ext fun x => (eval_C (p := p) q a x).symm]
  exact (eval_delta q a).comp jet_C

private theorem eval_toric (q : A) (a : Fin d → A) (j : Fin d) :
    delta p (jetEval p q a (X (j,0))) = 0 := by
  rw [← (eval_delta q a).map_delta, jet_X, next, ite_eq_left rfl, map_zero]

private theorem eval_kills (q : A) (a : Fin d → A) (x : P(A)) (hx : x ∈ jetIdeal p q a) :
    jetEval p q a x = 0 := by
  rw [jetEval, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private theorem eval_mem (q : A) (a : Fin d → A) (j : Fin d) :
    jetEval p q a (X (j,0)) - algebraMap A D(q,a) (a j) ∈
      QCrys.frobeniusPreimageIdeal p (algebraMap A D(q,a) q) := by
  have h := eval_kills (p := p) q a _ (Ideal.subset_span ⟨(j,0),rfl⟩)
  rw [jetRel, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
    (eval_delta q a).map_frobenius, map_sub, eval_C, eval_C] at h
  exact QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_, (sub_eq_zero.mp h).symm⟩

private theorem joint_map (q : A) (a : Fin d → A) :
    (jetJoint p q a).map (algebraMap U(q,a) D(q,a)) = (I(q)).map (algebraMap A D(q,a)) := by
  rw [jetJoint, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private theorem model_complete (q : A) (a : Fin d → A) :
    IsAdicComplete ((I(q)).map (algebraMap A D(q,a))) D(q,a) := by
  rw [← joint_map]
  exact (IsAdicComplete.map_algebraMap_iff (S := D(q,a)) (jetJoint p q a) D(q,a)).mpr
    (AdicCompletion.isAdicComplete (joint_fg q a))

private theorem eval_dense (q : A) (a : Fin d → A) (n : ℕ) (y : D(q,a)) :
    ∃ x, y - jetEval p q a x ∈ (I(q)).map (algebraMap A D(q,a)) ^ n := by
  obtain ⟨w,hw⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (joint_fg q a) n y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨z,?_⟩
  rw [← joint_map, ← Ideal.map_pow]
  exact hw

private theorem eval_ker (q : A) (a : Fin d → A) (n : ℕ) (x : P(A))
    (hx : jetEval p q a x ∈ (I(q)).map (algebraMap A D(q,a)) ^ n) :
    x ∈ ((I(q)) ^ n).map C ⊔ jetIdeal p q a := by
  have hj : jetJoint p q a = ((I(q)).map C).map (Ideal.Quotient.mk (jetIdeal p q a)) := by
    rw [Ideal.map_map]
    rfl
  rw [← joint_map, ← Ideal.map_pow, jetEval, RingHom.comp_apply,
    AdicCompletion.algebraMap_mem_map_pow_iff, hj, ← Ideal.map_pow, ← Ideal.map_pow,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hx
  rwa [show Ideal.comap (Ideal.Quotient.mk (jetIdeal p q a)) ⊥ = jetIdeal p q a from
    Ideal.mk_ker] at hx

private theorem exists_map (f : A →+* B) (hf : IsDeltaMap p f) (q : A) (a : Fin d → A) :
    ∃ g : D(q,a) →+* D(f q,f ∘ a), IsDeltaMap p g ∧
      ∀ x, g (jetEval p q a x) = jetEval p (f q) (f ∘ a) (MvPolynomial.map f x) := by
  let k := (jetEval p (f q) (f ∘ a)).comp (MvPolynomial.map f)
  have hk : jetIdeal p q a ≤ RingHom.ker k := by
    intro x hx
    have h : MvPolynomial.map f x ∈ jetIdeal p (f q) (f ∘ a) := by
      rw [← ideal_map f hf]
      exact Ideal.mem_map_of_mem _ hx
    exact RingHom.mem_ker.mpr (eval_kills (f q) (f ∘ a) _ h)
  let u : U(q,a) →+* D(f q,f ∘ a) := Ideal.Quotient.lift _ k (fun _ hx => hk hx)
  have hu : IsDeltaMap p u :=
    ((isDeltaMap_quotient_mk (ideal_stable q a)).comp_iff_of_surjective
      Ideal.Quotient.mk_surjective).mp ((eval_delta _ _).comp (jet_map f hf))
  have hx (x) : u (algebraMap A U(q,a) x) = algebraMap B D(f q,f ∘ a) (f x) :=
    (congrArg (jetEval p (f q) (f ∘ a)) (map_C ..)).trans (eval_C _ _ _)
  have hm := (joint_push f u hx p q).le
  have := model_complete (p := p) (f q) (f ∘ a)
  obtain ⟨g,hg,he⟩ := completion_lift (joint_fg q a) (p_mem_joint q a) u hu hm
  exact ⟨g, hg, fun x => he _⟩

private theorem model_flat {q : A} (hq : delta p q = 0) (a : Fin d → A) (n : ℕ) :
    Module.Flat (A ⧸ I(q) ^ n) ((A ⧸ I(q) ^ n) ⊗[A] D(q,a)) := by
  have h := flat_model q hq a (I(q) ^ n) (nilpotent_mod p q n)
  exact flat_completion (Submodule.fg_span (Set.toFinite _)) h

/-- The completed jets are complete for (p, [p]) and [p] is regular on them. -/
private theorem model_good {q : A} (h : Good p q) (a : Fin d → A) :
    IsRegular (QCrys.qInteger (algebraMap A D(q,a) q) p) ∧
      IsAdicComplete (Ideal.span {(p : D(q,a)), QCrys.qInteger (algebraMap A D(q,a) q) p})
        D(q,a) :=
  h.extend (base_delta q a) (model_complete q a) (model_flat h.toric a)

/-- Evaluate the jets at toric coordinates satisfying the first equation. -/
private theorem evaluate_jets {q : A} {a : Fin d → A} {Z : Type} [CommRing Z] [DeltaRing p Z]
    (i : A →+* Z) (hi : IsDeltaMap p i) (t : Fin d → Z) (ht : ∀ j, delta p (t j) = 0)
    (hm : ∀ j, t j - i (a j) ∈ QCrys.frobeniusPreimageIdeal p (i q)) :
    ∃ k : P(A) →+* Z, (∀ x, k (C x) = i x) ∧ ∀ x ∈ jetIdeal p q a, k x = 0 := by
  choose y hy using fun j => QCrys.mem_frobeniusPreimageIdeal.mp (hm j)
  let v : Fin d × ℕ → Z := fun j => match j.2 with
    | 0 => t j.1
    | n+1 => (delta p)^[n] (y j.1)
  let k := eval₂Hom i v
  have kc (x) : k (C x) = i x := eval₂Hom_C ..
  have kx (j) : k (X j) = v j := eval₂Hom_X' ..
  have kd : IsDeltaMap p k := by
    apply map_jets jet_C jet_X k (by rwa [show k.comp C = i from RingHom.ext kc])
    rintro ⟨j,_|n⟩
    · rw [next, ite_eq_left rfl, map_zero, kx]
      exact (ht j).symm
    · simp only [next, Nat.succ_ne_zero, ↓reduceIte, kx, v, Function.iterate_succ_apply']
  have hr (j n) : k (jetRel p q a (j,n)) = 0 := by
    induction n with
    | zero =>
      rw [jetRel, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
        kd.map_frobenius, map_sub, kx, kx, kc, kc]
      exact sub_eq_zero.mpr (hy j).symm
    | succ n ih =>
      simp only [jetRel, Function.iterate_succ_apply'] at ih ⊢
      rw [kd.map_delta, ih, delta_zero]
  refine ⟨k, kc, fun x hx => ?_⟩
  have h : jetIdeal p q a ≤ RingHom.ker k := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨j,n⟩,rfl⟩
    exact hr j n
  exact h hx

/-- A linear retraction exists once the jets have a point in the quotient
by q − 1. -/
private theorem exists_average {q : A} (h : Good p q) (a : Fin d → A)
    (π : P(A) →+* A ⧸ Ideal.span {q - 1}) (hπ : ∀ x, π (C x) = Ideal.Quotient.mk _ x)
    (hk : ∀ x ∈ jetIdeal p q a, π x = 0) : ∃ r : D(q,a) →ₗ[A] A, r 1 = 1 := by
  have := h.complete
  obtain ⟨u,hs,hc⟩ := contraction q h.toric a
  have hu : π (u 1) = 1 := by
    have h1 := hk _ (hs 1)
    rw [map_sub, map_one π] at h1
    exact sub_eq_zero.mp h1
  let e := (RingEquiv.quotientBot (A ⧸ Ideal.span {q - 1})).symm
  obtain ⟨l,hl⟩ := unimodular (Ideal.span {q - 1}) (⊥ : Ideal (A ⧸ Ideal.span {q - 1}))
    ((Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))).trans
      (IsAdicComplete.le_jacobson (I(q)))) (Ideal.Quotient.mk _) e.toRingHom (fun _ => rfl)
    (fun P => ⟨PrimeSpectrum.comap e.symm.toRingHom P, by
      rw [← PrimeSpectrum.comap_comp_apply,
        show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
        RingHom.ext e.symm_apply_apply, PrimeSpectrum.comap_id]⟩) π hπ (u 1) hu
  exact scalar_retraction (I(q)) _ (jetEval p q a) (eval_C q a) (eval_dense q a) _
    (eval_ker q a) u hs hc l hl

/-- Extension of a linear functional along a δ-map of the coefficients. -/
private theorem extend_average {f : A →+* B} (hf : IsDeltaMap p f) {q : A} (h : Good p (f q))
    (a : Fin d → A) (g : D(q,a) →+* D(f q,f ∘ a))
    (hg : ∀ x, g (jetEval p q a x) = jetEval p (f q) (f ∘ a) (MvPolynomial.map f x))
    (r : D(q,a) →ₗ[A] A) :
    ∃ R : D(f q,f ∘ a) →ₗ[B] B, ∀ x, R (g x) = f (r x) := by
  have := h.complete
  have hb (x) : g (algebraMap A D(q,a) x) = algebraMap B D(f q,f ∘ a) (f x) := by
    rw [← eval_C, hg, map_C, eval_C]
  refine base_average (I(q)) _ (I(f q)) _ f g rfl
    (by rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one])
    (joint_push f g hb p q) (jetEval p q a) (jetEval p (f q) (f ∘ a)) (eval_C q a) (eval_C _ _)
    (fun x => (hg x).symm) (eval_dense q a) (eval_dense _ _) (jetIdeal p q a) (eval_kills q a)
    ?_ r
  intro n x hx
  rw [ideal_map f hf]
  exact eval_ker _ _ n x hx

private theorem linear_mod {D : Type} [CommRing D] [Algebra B D] (l : D →ₗ[B] B) (I : Ideal B)
    (x : D) (hx : x ∈ I.map (algebraMap B D)) : l x ∈ I := by
  change x ∈ (I.map (algebraMap B D)).restrictScalars B at hx
  rw [← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on hx (fun a ha b _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right _ ha
  · rw [map_add]
    exact I.add_mem ha hb

/-- Two extensions of one functional agree after a further change of tests. -/
private theorem average_natural {S : Type} [CommRing S] [DeltaRing p S] {f : A →+* B}
    {f' : A →+* S} (v : B →+* S) (hv : v.comp f = f')
    {q : A} (h' : Good p (f' q)) (a : Fin d → A) (r : D(q,a) →ₗ[A] A)
    (g : D(q,a) →+* D(f q,f ∘ a))
    (hg : ∀ x, g (jetEval p q a x) = jetEval p (f q) (f ∘ a) (MvPolynomial.map f x))
    (g' : D(q,a) →+* D(f' q,f' ∘ a))
    (hg' : ∀ x, g' (jetEval p q a x) = jetEval p (f' q) (f' ∘ a) (MvPolynomial.map f' x))
    (k : D(f q,f ∘ a) →+* D(f' q,f' ∘ a))
    (hk : ∀ x, k (jetEval p (f q) (f ∘ a) x) = jetEval p (f' q) (f' ∘ a) (MvPolynomial.map v x))
    (R : D(f q,f ∘ a) →ₗ[B] B) (hR : ∀ x, R (g x) = f (r x))
    (R' : D(f' q,f' ∘ a) →ₗ[S] S) (hR' : ∀ x, R' (g' x) = f' (r x)) (y : D(f q,f ∘ a)) :
    R' (k y) = v (R y) := by
  have := h'.complete
  have hb (x) : k (algebraMap B D(f q,f ∘ a) x) = algebraMap S D(f' q,f' ∘ a) (v x) := by
    rw [← eval_C, hk, map_C, eval_C]
  have hq : v (f q) = f' q := RingHom.congr_fun hv q
  have hs (x : P(B)) :
      R' (k (jetEval p (f q) (f ∘ a) x)) = v (R (jetEval p (f q) (f ∘ a) x)) := by
    induction x using MvPolynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
    | monomial m b =>
      have he : jetEval p (f q) (f ∘ a) (monomial m b) =
          b • g (jetEval p q a (monomial m 1)) := by
        rw [hg, map_monomial, map_one, Algebra.smul_def, ← eval_C, ← map_mul,
          C_mul_monomial, mul_one]
      have hgg : k (g (jetEval p q a (monomial m 1))) = g' (jetEval p q a (monomial m 1)) := by
        rw [hg, hk, hg', MvPolynomial.map_map, hv]
      rw [he, map_smul R, hR, smul_eq_mul, map_mul, Algebra.smul_def, map_mul, hb, hgg,
        ← Algebra.smul_def, map_smul, hR', smul_eq_mul]
      exact congrArg (v b * ·) (RingHom.congr_fun hv _).symm
  apply (IsHausdorff.eq_iff_smodEq (I := I(f' q))).mpr
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  have hJ : ((I(f q)).map (algebraMap B D(f q,f ∘ a))).map k =
      (I(f' q)).map (algebraMap S D(f' q,f' ∘ a)) :=
    (joint_push v k hb p (f q)).trans (by rw [hq])
  obtain ⟨x,hx⟩ := eval_dense (p := p) (f q) (f ∘ a) n y
  have h1 : R' (k (y - jetEval p (f q) (f ∘ a) x)) ∈ I(f' q) ^ n := by
    apply linear_mod
    rw [Ideal.map_pow, ← hJ, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  have h2 : v (R (y - jetEval p (f q) (f ∘ a) x)) ∈ I(f' q) ^ n := by
    have he : (I(f q)).map v = I(f' q) := by
      rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one, hq]
    rw [← he, ← Ideal.map_pow]
    apply Ideal.mem_map_of_mem
    apply linear_mod
    rw [Ideal.map_pow]
    exact hx
  have h3 := Ideal.sub_mem _ h1 h2
  rwa [map_sub, map_sub, map_sub, map_sub, hs, sub_sub_sub_cancel_right] at h3

end Model

/-- A bounded prism over the given one, together with an algebra representing
translated toric coordinates over it. -/
public structure Cover (p : ℕ) [Fact p.Prime] [DeltaRing p A] (q : A) (a : Fin d → A) where
  /-- The coefficient ring of the test. -/
  B : Type
  [ring : CommRing B]
  [delta : DeltaRing p B]
  /-- Its structure map. -/
  f : A →+* B
  isDelta : IsDeltaMap p f
  prism : ∃ P : Prism p B, P.IsBounded ∧ P.ideal = Ideal.span {QCrys.qInteger (f q) p}
  /-- The ring with coordinates adjoined. -/
  Z : Type
  [ringZ : CommRing Z]
  [deltaZ : DeltaRing p Z]
  /-- The scalars. -/
  i : B →+* Z
  /-- The coordinates. -/
  t : Fin d → Z
  universal : Toric.Universal p (f q) (f ∘ a) i t

attribute [instance] Cover.ring Cover.delta Cover.ringZ Cover.deltaZ

attribute [local instance] jetDelta quotientDelta modelDelta

local notation "D(" q "," a ")" =>
  AdicCompletion (jetJoint p q a) (MvPolynomial (Fin d × ℕ) _ ⧸ jetIdeal p q a)

/-- Paper: BS Remark 16.16, pp. 112–113. The coefficient ring is a direct
summand of each algebra of translated toric coordinates. The projections can
be chosen linear and compatible with all maps under a given test which has
some point modulo q − 1. No ring retraction is asserted. -/
public theorem exists_natural_average {q : A} (hq : delta p q = 0)
    (hP : ∃ P : Prism p A, P.IsBounded ∧ P.ideal = Ideal.span {QCrys.qInteger q p})
    (a : Fin d → A) {Z : Type} [CommRing Z] [DeltaRing p Z] (i : A →+* Z) (hi : IsDeltaMap p i)
    (t : Fin d → Z) (ht : ∀ j, delta p (t j) = 0)
    (hm : ∀ j, t j - i (a j) ∈ QCrys.frobeniusPreimageIdeal p (i q))
    (g : Z →+* A ⧸ Ideal.span {q - 1}) (hg : g.comp i = Ideal.Quotient.mk _) :
    ∃ ρ : ∀ T : Cover p q a, T.Z →+ T.B,
      (∀ T, (∀ b z, ρ T (T.i b * z) = b * ρ T z) ∧ ρ T 1 = 1) ∧
      ∀ (T T' : Cover p q a) (v : T.B →+* T'.B) (w : T.Z →+* T'.Z), IsDeltaMap p v →
        IsDeltaMap p w → v.comp T.f = T'.f → w.comp T.i = T'.i.comp v →
        (∀ j, w (T.t j) = T'.t j) → ∀ z, ρ T' (w z) = v (ρ T z) := by
  obtain ⟨k,kc,kz⟩ := evaluate_jets i hi t ht hm
  obtain ⟨r,hr⟩ := exists_average ⟨hq,hP⟩ a (g.comp k)
    (fun x => (congrArg g (kc x)).trans (RingHom.congr_fun hg x))
    (fun x hx => (congrArg g (kz x hx)).trans (map_zero g))
  have good (T : Cover p q a) : Good p (T.f q) :=
    ⟨by rw [← T.isDelta.map_delta, hq, map_zero], T.prism⟩
  choose e _ hex using fun T : Cover p q a => exists_map T.f T.isDelta q a
  choose R hR using fun T : Cover p q a => extend_average T.isDelta (good T) a (e T) (hex T) r
  choose θ hθ _ using fun T : Cover p q a =>
    T.universal (algebraMap T.B D(T.f q,T.f ∘ a)) (fun j => jetEval p (T.f q) (T.f ∘ a) (X (j,0)))
      (base_delta _ _) (model_good (good T) _).1 (model_good (good T) _).2
      (eval_toric _ _) (eval_mem _ _)
  refine ⟨fun T => (R T).toAddMonoidHom.comp (θ T).toAddMonoidHom, fun T => ⟨fun b z => ?_, ?_⟩, ?_⟩
  · change R T (θ T (T.i b * z)) = b * R T (θ T z)
    rw [map_mul, show θ T (T.i b) = algebraMap T.B _ b from RingHom.congr_fun (hθ T).2.1 b,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  · change R T (θ T 1) = 1
    rw [map_one, ← map_one (e T), hR, hr, map_one]
  intro T T' v w hv hw hf hi hj z
  change R T' (θ T' (w z)) = v (R T (θ T z))
  have hqv : v (T.f q) = T'.f q := RingHom.congr_fun hf q
  obtain ⟨l,ld,hl⟩ : ∃ l : D(T.f q,T.f ∘ a) →+* D(T'.f q,T'.f ∘ a), IsDeltaMap p l ∧
      ∀ x, l (jetEval p (T.f q) (T.f ∘ a) x) =
        jetEval p (T'.f q) (T'.f ∘ a) (MvPolynomial.map v x) := by
    rw [← hf]
    exact exists_map v hv (T.f q) (T.f ∘ a)
  have lb (b) : l (algebraMap T.B D(T.f q,T.f ∘ a) b) =
      algebraMap T'.B D(T'.f q,T'.f ∘ a) (v b) := by
    rw [← eval_C, hl, map_C, eval_C]
  have hc : (θ T').comp w = l.comp (θ T) := by
    refine (T.universal ((algebraMap T'.B D(T'.f q,T'.f ∘ a)).comp v)
      (fun j => jetEval p (T'.f q) (T'.f ∘ a) (X (j,0))) ((base_delta _ _).comp hv)
      ?_ ?_ (eval_toric _ _) ?_).unique ⟨(hθ T').1.comp hw, ?_, fun j => ?_⟩
      ⟨ld.comp (hθ T).1, ?_, fun j => ?_⟩
    · rw [RingHom.comp_apply, hqv]
      exact (model_good (good T') _).1
    · rw [RingHom.comp_apply, hqv]
      exact (model_good (good T') _).2
    · intro j
      rw [RingHom.comp_apply, RingHom.comp_apply, hqv, Function.comp_apply,
        show v (T.f (a j)) = T'.f (a j) from RingHom.congr_fun hf _]
      exact eval_mem _ _ j
    · rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, (hθ T').2.1]
    · rw [RingHom.comp_apply, hj, (hθ T').2.2]
    · rw [RingHom.comp_assoc, (hθ T).2.1]
      exact RingHom.ext lb
    · rw [RingHom.comp_apply, (hθ T).2.2, hl, map_X]
  exact (congrArg (R T') (RingHom.congr_fun hc z)).trans
    (average_natural v hf (good T') a r (e T) (hex T) (e T') (hex T') l hl (R T) (hR T)
      (R T') (hR T') (θ T z))

end Masullo.Foundations.PrismaticSite.ToricSplit
