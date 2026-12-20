module

public import Masullo.AppendixA.PresentationSites.SinglePresentation
import Masullo.AppendixA.PresentationSites.PolynomialDiagonal_Imports

/-! Complete, Appendix A.

ADI v1, §5.4, pp. 61–62 (TeX lines 4136–4185): the polynomial diagonal at a single finite
precision.

Proposition 5.4.5 (`prop:finitepolyqalex`), with both precision changes and the excluded precision
`d = m = N = 1`. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI Masullo.ADI.AffineDiagram
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Proposition 5.4.5: the polynomial diagonal at a single finite precision -/

section FinitePoly

variable (dd : ℕ)

/-- Paper: Complete Proposition A.5.4.6, p. 537. The tensor power `P_p = P^{⊗_S(p+1)}` of `P = S[t₁, …, t_d]`,
with variables `x_{i,k}` (the copy of `t_k` at position `i`, `0 ≤ i ≤ p`). -/
@[expose] def diagRing (p : ℕ) : Type := MvPolynomial (Fin (p + 1) × Fin dd) S

/-- Paper: Complete Proposition A.5.4.6, p. 537. `P_p` is a commutative ring. -/
instance instCommRingDiagRingSec5g (p : ℕ) : CommRing (diagRing dd p) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin (p + 1) × Fin dd) S))

/-- Paper: Complete Proposition A.5.4.6, p. 537. `P_p` is an `S`-algebra. -/
instance instAlgebraDiagRingSec5g (p : ℕ) : Algebra S (diagRing dd p) :=
  inferInstanceAs (Algebra S (MvPolynomial (Fin (p + 1) × Fin dd) S))

/-- Paper: Complete Proposition A.5.4.6, p. 537. The chosen equations: the consecutive differences
`x_{i,k} − x_{i−1,k}` for `1 ≤ i ≤ p`, `1 ≤ k ≤ d`. -/
@[expose] def diagList (p : ℕ) : List (diagRing dd p) :=
  (List.finRange p).flatMap fun i ↦ List.ofFn fun k ↦
    (MvPolynomial.X (i.succ, k) - MvPolynomial.X (i.castSucc, k) : MvPolynomial _ S)

section Sec5gA

open MvPolynomial

/-- A list of distinct coordinate variables of a polynomial ring over a domain is weakly regular. -/
private theorem sec5g_a_variables_weaklyRegular {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} (l : List σ) (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) (l.map (X (R := R))) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro j hj
  have hj' : j < l.length := by simpa only [List.length_map] using hj
  let t : Set σ := {x | x ∈ l.take j}
  have he : Ideal.ofList ((l.map (X (R := R))).take j) = Ideal.span (X '' t) := by
    rw [← List.map_take]
    apply congrArg Ideal.span
    ext x
    change x ∈ (l.take j).map (X (R := R)) ↔ x ∈ X (R := R) '' t
    rw [List.mem_map]
    rfl
  rw [Ideal.smul_eq_mul, Ideal.mul_top, he, List.getElem_map]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro b hb
  apply ((span_X_image_isPrime (R := R) t).mem_or_mem hb).resolve_left
  intro hm
  have hs : Finsupp.single (l[j]) 1 ∈ (X (R := R) (l[j])).support := by
    rw [support_X]
    exact Finset.mem_singleton_self _
  obtain ⟨i, hi, hpow⟩ := mem_ideal_span_X_image.mp hm _ hs
  have hij : i = l[j] := by
    by_contra hne
    exact hpow (Finsupp.single_eq_of_ne hne)
  obtain ⟨n, hn, hni⟩ := List.mem_take_iff_getElem.mp hi
  have hn' : n < j := lt_of_lt_of_le hn (min_le_left _ _)
  have := (hl.getElem_inj_iff (hi := lt_trans hn' hj') (hj := hj')).mp (hni.trans hij)
  omega

/-- The augmentation `x_{i,k} ↦ t_k`. -/
private def sec5g_a_aug (dd p : ℕ) : MvPolynomial (Fin (p + 1) × Fin dd) S →ₐ[S] P[dd] :=
  aeval fun ik ↦ X ik.2

/-- The consecutive differences generate the kernel of the augmentation. -/
private theorem sec5g_a_ker (dd p : ℕ) :
    Ideal.span {x : MvPolynomial (Fin (p + 1) × Fin dd) S | x ∈ diagList dd p} =
      RingHom.ker (sec5g_a_aug dd p).toRingHom := by
  let I : Ideal (MvPolynomial (Fin (p + 1) × Fin dd) S) :=
    Ideal.span {x : MvPolynomial (Fin (p + 1) × Fin dd) S | x ∈ diagList dd p}
  have hmem : ∀ (j : Fin p) (k : Fin dd),
      (X (j.succ, k) - X (j.castSucc, k) : MvPolynomial (Fin (p + 1) × Fin dd) S) ∈ I := by
    intro j k
    apply Ideal.subset_span
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_ofFn.mpr ⟨k, rfl⟩⟩
  have hle : I ≤ RingHom.ker (sec5g_a_aug dd p).toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    apply RingHom.mem_ker.mpr
    change sec5g_a_aug dd p _ = 0
    simp only [sec5g_a_aug, map_sub, aeval_X, sub_self]
  let m := Ideal.Quotient.mkₐ S I
  let s : P[dd] →ₐ[S] MvPolynomial (Fin (p + 1) × Fin dd) S := rename fun k ↦ (0, k)
  have hX : ∀ (k : Fin dd) (i : Fin (p + 1)), m (X (i, k)) = m (X (0, k)) := by
    intro k i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h0 : m (X (j.succ, k) - X (j.castSucc, k)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem j k)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.trans ih
  have hm : m.comp (s.comp (sec5g_a_aug dd p)) = m := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, k⟩
    simp only [AlgHom.comp_apply, sec5g_a_aug, aeval_X, s, rename_X]
    exact (hX k i).symm
  refine le_antisymm hle (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  have he := DFunLike.congr_fun hm x
  have hx' : sec5g_a_aug dd p x = 0 := RingHom.mem_ker.mp hx
  change m (s (sec5g_a_aug dd p x)) = m x at he
  rw [hx', map_zero, map_zero] at he
  exact he.symm

/-- The triangular substitution `x_{0,k} ↦ x_{0,k}`, `x_{i+1,k} ↦ x_{i+1,k} − x_{i,k}`. -/
private def sec5g_a_fwd (dd p : ℕ) :
    MvPolynomial (Fin (p + 1) × Fin dd) S →ₐ[S] MvPolynomial (Fin (p + 1) × Fin dd) S :=
  aeval fun ik ↦ Fin.cases (motive := fun _ ↦ MvPolynomial (Fin (p + 1) × Fin dd) S)
    (X (0, ik.2)) (fun j ↦ X (j.succ, ik.2) - X (j.castSucc, ik.2)) ik.1

/-- The partial sums `x_{0,k} + ⋯ + x_{i,k}`. -/
private def sec5g_a_g (dd p : ℕ) (k : Fin dd) (i : Fin (p + 1)) :
    MvPolynomial (Fin (p + 1) × Fin dd) S :=
  Fin.induction (motive := fun _ ↦ MvPolynomial (Fin (p + 1) × Fin dd) S)
    (X (0, k)) (fun j acc ↦ X (j.succ, k) + acc) i

/-- The inverse substitution `x_{i,k} ↦ x_{0,k} + ⋯ + x_{i,k}`. -/
private def sec5g_a_bwd (dd p : ℕ) :
    MvPolynomial (Fin (p + 1) × Fin dd) S →ₐ[S] MvPolynomial (Fin (p + 1) × Fin dd) S :=
  aeval fun ik ↦ sec5g_a_g dd p ik.2 ik.1

private theorem sec5g_a_fwd_X_zero (dd p : ℕ) (k : Fin dd) :
    sec5g_a_fwd dd p (X (0, k)) = X (0, k) := by
  simp only [sec5g_a_fwd, aeval_X, Fin.cases_zero]

private theorem sec5g_a_fwd_X_succ (dd p : ℕ) (j : Fin p) (k : Fin dd) :
    sec5g_a_fwd dd p (X (j.succ, k)) = X (j.succ, k) - X (j.castSucc, k) := by
  simp only [sec5g_a_fwd, aeval_X, Fin.cases_succ]

private theorem sec5g_a_g_zero (dd p : ℕ) (k : Fin dd) : sec5g_a_g dd p k 0 = X (0, k) := by
  simp only [sec5g_a_g, Fin.induction_zero]

private theorem sec5g_a_g_succ (dd p : ℕ) (k : Fin dd) (j : Fin p) :
    sec5g_a_g dd p k j.succ = X (j.succ, k) + sec5g_a_g dd p k j.castSucc := by
  simp only [sec5g_a_g, Fin.induction_succ]

private theorem sec5g_a_bwd_X (dd p : ℕ) (i : Fin (p + 1)) (k : Fin dd) :
    sec5g_a_bwd dd p (X (i, k)) = sec5g_a_g dd p k i := by
  simp only [sec5g_a_bwd, aeval_X]

private theorem sec5g_a_fwd_bwd (dd p : ℕ) :
    (sec5g_a_fwd dd p).comp (sec5g_a_bwd dd p) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, k⟩
  rw [AlgHom.comp_apply, AlgHom.id_apply, sec5g_a_bwd_X]
  induction i using Fin.induction with
  | zero => rw [sec5g_a_g_zero, sec5g_a_fwd_X_zero]
  | succ j ih => rw [sec5g_a_g_succ, map_add, sec5g_a_fwd_X_succ, ih, sub_add_cancel]

private theorem sec5g_a_bwd_fwd (dd p : ℕ) :
    (sec5g_a_bwd dd p).comp (sec5g_a_fwd dd p) = AlgHom.id S _ := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, k⟩
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [sec5g_a_fwd_X_zero, sec5g_a_bwd_X, sec5g_a_g_zero]
  · rw [sec5g_a_fwd_X_succ, map_sub, sec5g_a_bwd_X, sec5g_a_bwd_X, sec5g_a_g_succ,
      add_sub_cancel_right]

/-- The triangular change of variables as an automorphism. -/
private def sec5g_a_equiv (dd p : ℕ) :
    MvPolynomial (Fin (p + 1) × Fin dd) S ≃ₐ[S] MvPolynomial (Fin (p + 1) × Fin dd) S :=
  AlgEquiv.ofAlgHom (sec5g_a_fwd dd p) (sec5g_a_bwd dd p) (sec5g_a_fwd_bwd dd p)
    (sec5g_a_bwd_fwd dd p)

private theorem sec5g_a_equiv_X_succ (dd p : ℕ) (j : Fin p) (k : Fin dd) :
    sec5g_a_equiv dd p (X (j.succ, k)) = X (j.succ, k) - X (j.castSucc, k) :=
  sec5g_a_fwd_X_succ dd p j k

/-- The variables `x_{i+1,k}` in the order of the list of consecutive differences. -/
private def sec5g_a_vars (dd p : ℕ) : List (Fin (p + 1) × Fin dd) :=
  (List.finRange p).flatMap fun i ↦ List.ofFn fun k : Fin dd ↦ (i.succ, k)

private theorem sec5g_a_vars_nodup (dd p : ℕ) : (sec5g_a_vars dd p).Nodup := by
  rw [sec5g_a_vars, List.nodup_flatMap]
  refine ⟨fun i _ ↦ List.nodup_ofFn.mpr (fun k k' hkk ↦ (Prod.mk.inj hkk).2), ?_⟩
  refine (List.nodup_finRange p).imp ?_
  intro i j hij x hx hy
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨k', hk'⟩ := List.mem_ofFn.mp hy
  exact hij (Fin.succ_injective _ (Prod.mk.inj hk').1).symm

private theorem sec5g_a_diagList_eq (dd p : ℕ) :
    (diagList dd p : List (MvPolynomial (Fin (p + 1) × Fin dd) S)) =
      ((sec5g_a_vars dd p).map X).map (sec5g_a_equiv dd p) := by
  rw [List.map_map, sec5g_a_vars, List.map_flatMap, diagList]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun k ↦ ?_)
  exact (sec5g_a_equiv_X_succ dd p i k).symm

/-- The consecutive differences form a regular sequence. -/
private theorem sec5g_a_regular (dd p : ℕ) :
    RingTheory.Sequence.IsRegular (R := MvPolynomial (Fin (p + 1) × Fin dd) S)
      (MvPolynomial (Fin (p + 1) × Fin dd) S) (diagList dd p) := by
  refine ⟨?_, ?_⟩
  · rw [sec5g_a_diagList_eq]
    have hc : List.Forall₂
        (fun r s : MvPolynomial (Fin (p + 1) × Fin dd) S ↦
          ∀ x : MvPolynomial (Fin (p + 1) × Fin dd) S,
            (sec5g_a_equiv dd p) (r • x) = s • (sec5g_a_equiv dd p) x)
        ((sec5g_a_vars dd p).map X) (((sec5g_a_vars dd p).map X).map (sec5g_a_equiv dd p)) := by
      rw [List.forall₂_map_right_iff, List.forall₂_same]
      intro r _ x
      rw [smul_eq_mul, smul_eq_mul, map_mul]
    exact ((sec5g_a_equiv dd p).toAddEquiv.isWeaklyRegular_congr hc).mp
      (sec5g_a_variables_weaklyRegular _ (sec5g_a_vars_nodup dd p))
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    intro htop
    exact RingHom.ker_ne_top (sec5g_a_aug dd p).toRingHom
      ((sec5g_a_ker dd p).symm.trans htop.symm)

end Sec5gA

/-- Paper: Complete Proposition A.5.4.6, p. 537. `P_p` with its toric structure, augmented to `P` by
`x_{i,k} ↦ t_k`, is a presentation of `P` whose consecutive differences form a regular list (regularity
is part of `SitePresentation`). -/
theorem exists_diagPres (p : ℕ) :
    ∃ U : SitePresentation (diagRing dd p) P[dd],
      List.ofFn U.equation = diagList dd p ∧
      (∀ i k, U.ε (MvPolynomial.X (i, k) : MvPolynomial _ S) = MvPolynomial.X k) ∧
      ∀ i k, U.lambda.IsLine (MvPolynomial.X (i, k) : MvPolynomial _ S) := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (p + 1) × Fin dd)
  let U : SitePresentation (diagRing dd p) P[dd] :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstanceAs (Module.Flat S (MvPolynomial (Fin (p + 1) × Fin dd) S))
      ε := sec5g_a_aug dd p
      onto := fun x ↦ ⟨MvPolynomial.rename (fun k ↦ ((0 : Fin (p + 1)), k)) x, by
        have hc : (sec5g_a_aug dd p).comp (MvPolynomial.rename fun k ↦ ((0 : Fin (p + 1)), k)) =
            AlgHom.id S P[dd] := by
          apply MvPolynomial.algHom_ext
          intro k
          simp only [AlgHom.comp_apply, sec5g_a_aug, MvPolynomial.rename_X, MvPolynomial.aeval_X,
            AlgHom.id_apply]
        exact DFunLike.congr_fun hc x⟩
      arity := (diagList dd p).length
      equation := (diagList dd p).get
      generates := by
        rw [Set.range_list_get]
        exact sec5g_a_ker dd p
      regular := by
        rw [List.ofFn_get]
        exact sec5g_a_regular dd p }
  exact ⟨U, List.ofFn_get _, fun i k ↦ MvPolynomial.aeval_X _ _, fun i k ↦ hline (i, k)⟩

/-- Paper: Complete Proposition A.5.4.6, p. 537. The presentation `(P_p ↠ P, consecutive differences)`. -/
def diagPres (p : ℕ) : SitePresentation (diagRing dd p) P[dd] := (exists_diagPres dd p).choose

/-- Paper: Complete Proposition A.5.4.6, p. 537. The characterizing properties of `diagPres`: its list is the
list of consecutive differences, the augmentation sends `x_{i,k}` to `t_k`, and the `x_{i,k}` are
line elements. -/
theorem diagPres_spec (p : ℕ) :
    List.ofFn (diagPres dd p).equation = diagList dd p ∧
      (∀ i k, (diagPres dd p).ε (MvPolynomial.X (i, k) : MvPolynomial _ S) = MvPolynomial.X k) ∧
      ∀ i k, (diagPres dd p).lambda.IsLine (MvPolynomial.X (i, k) : MvPolynomial _ S) :=
  (exists_diagPres dd p).choose_spec

section Sec5gB

open TauCeti

/-- `q` is a line element of any ambient structure on a finite polynomial ring over `S`. -/
private theorem sec5g_b_isLine_q {σ : Type} [Finite σ] (U : Masullo.ADII.Ambient (MvPolynomial σ S)) :
    U.lambda.IsLine (MvPolynomial.C Polynomial.X : MvPolynomial σ S) := by
  let V : Masullo.ADI.Presentation (MvPolynomial σ S) (MvPolynomial σ S) :=
    { toAmbient := U
      finiteType := inferInstance
      smooth := ⟨inferInstance, inferInstance⟩
      ε := AlgHom.id S _
      onto := Function.surjective_id
      arity := 0
      equation := Fin.elim0
      generates := by
        rw [Set.range_eq_empty, Ideal.span_empty]
        exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm }
  have hq := V.isLine_q
  rwa [MvPolynomial.algebraMap_eq] at hq

/-- `q` and the variables generate a polynomial ring over `S = ℤ[q]` as a ring. -/
private theorem sec5g_b_closure (σ : Type) :
    Subring.closure ({MvPolynomial.C Polynomial.X} ∪ Set.range MvPolynomial.X :
      Set (MvPolynomial σ S)) = ⊤ := by
  rw [eq_top_iff]
  intro y hy
  clear hy
  induction y using MvPolynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n z =>
      have hz : (MvPolynomial.C (Polynomial.monomial n z) : MvPolynomial σ S) =
          (z : MvPolynomial σ S) * (MvPolynomial.C Polynomial.X) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        congr 1
      rw [hz]
      exact mul_mem (intCast_mem _ z) (pow_mem (Subring.subset_closure (Or.inl rfl)) n)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

/-- Renaming variables commutes with the exterior powers of two special structures for which `q`
and the variables are line elements. -/
private theorem sec5g_b_lambda_rename {σ τ : Type} (Λ : PreLambdaStructure (MvPolynomial σ S))
    (Λ' : PreLambdaStructure (MvPolynomial τ S)) (hs : Λ.IsSpecial) (hs' : Λ'.IsSpecial)
    (hq : Λ.IsLine (MvPolynomial.C Polynomial.X))
    (hq' : Λ'.IsLine (MvPolynomial.C Polynomial.X))
    (hX : ∀ i, Λ.IsLine (MvPolynomial.X i)) (hX' : ∀ i, Λ'.IsLine (MvPolynomial.X i))
    (g : σ → τ) (n : ℕ) (x : MvPolynomial σ S) :
    MvPolynomial.rename g (Λ.lambda n x) = Λ'.lambda n (MvPolynomial.rename g x) := by
  let f : MvPolynomial σ S →+* MvPolynomial τ S :=
    (MvPolynomial.rename g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom
  have hfC : f (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
    MvPolynomial.rename_C g _
  have hfX : ∀ i, f (MvPolynomial.X i) = MvPolynomial.X (g i) := fun i ↦
    MvPolynomial.rename_X g i
  let M : Submonoid (MvPolynomial σ S) :=
    { carrier := {y | Λ.IsLine y ∧ Λ'.IsLine (f y)}
      one_mem' := ⟨hs.isLine_one, by rw [map_one]; exact hs'.isLine_one⟩
      mul_mem' := fun ha hb ↦ ⟨ha.1.mul hs hb.1, by rw [map_mul]; exact ha.2.mul hs' hb.2⟩ }
  have hM : ({MvPolynomial.C Polynomial.X} ∪ Set.range MvPolynomial.X :
      Set (MvPolynomial σ S)) ⊆ M := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨hq, by rw [hfC]; exact hq'⟩
    · exact ⟨hX i, by rw [hfX]; exact hX' (g i)⟩
  have hcl : AddSubgroup.closure (M : Set (MvPolynomial σ S)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subring.closure ({MvPolynomial.C Polynomial.X} ∪ Set.range MvPolynomial.X :
        Set (MvPolynomial σ S)) := by rw [sec5g_b_closure]; exact Subring.mem_top y
    exact AddSubgroup.closure_mono (Submonoid.closure_le.mpr hM) (Subring.mem_closure_iff.mp hy)
  have key := (PreLambdaHom.ofClosure (Λ := Λ) (Λ' := Λ') f hcl (fun y hy ↦ by
    rw [hy.1.totalSeries_eq, hy.2.totalSeries_eq, map_add, map_mul, map_one, PowerSeries.map_C,
      PowerSeries.map_X])).map_lambda n x
  rw [PreLambdaHom.coe_ofClosure] at key
  exact key

/-- Telescoping sum of consecutive differences over an interval of `ℕ`. -/
private theorem sec5g_b_tele_nat {M : Type} [AddCommGroup M] (g : ℕ → M) (a N : ℕ) :
    ∀ b, a ≤ b → b ≤ N →
      ∑ l ∈ Finset.range N, (if a ≤ l ∧ l + 1 ≤ b then g (l + 1) - g l else 0) = g b - g a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self]
    exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right (by omega)
  | succ b hab ih =>
    intro hb
    have hstep : ∀ l, (if a ≤ l ∧ l + 1 ≤ b + 1 then g (l + 1) - g l else 0) =
        (if a ≤ l ∧ l + 1 ≤ b then g (l + 1) - g l else 0) +
          (if l = b then g (b + 1) - g b else 0) := by
      intro l
      by_cases h1 : l = b
      · subst h1
        rw [ite_eq_left ⟨hab, le_rfl⟩, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
      · rw [ite_eq_right h1, add_zero]
        by_cases h2 : a ≤ l ∧ l + 1 ≤ b
        · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl fun l _ ↦ hstep l, Finset.sum_add_distrib, ih (by omega),
      Finset.sum_ite_eq' (Finset.range N) b, ite_eq_left (Finset.mem_range.mpr (by omega))]
    abel

/-- Telescoping sum of consecutive differences over an interval of `Fin (N + 1)`. -/
private theorem sec5g_b_tele {M : Type} [AddCommGroup M] {N : ℕ} (f : Fin (N + 1) → M)
    (a b : Fin (N + 1)) (hab : a ≤ b) :
    ∑ l : Fin N, (if a ≤ l.castSucc ∧ l.succ ≤ b then f l.succ - f l.castSucc else 0) =
      f b - f a := by
  let g : ℕ → M := fun m ↦ if hm : m < N + 1 then f ⟨m, hm⟩ else 0
  have hg : ∀ x : Fin (N + 1), g x.val = f x := fun x ↦ dite_eq_left x.isLt
  have key := sec5g_b_tele_nat g a.val N b.val hab (Nat.lt_succ_iff.mp b.isLt)
  rw [← Fin.sum_univ_eq_sum_range
    (fun l ↦ if a.val ≤ l ∧ l + 1 ≤ b.val then g (l + 1) - g l else 0) N, hg, hg] at key
  rw [← key]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : g (l.val + 1) = f l.succ := hg l.succ
  have h2 : g l.val = f l.castSucc := hg l.castSucc
  rw [h1, h2]
  rfl

/-- The list of consecutive differences, indexed by `Fin (p * dd)`. -/
private theorem sec5g_b_diagList (dd p : ℕ) :
    (diagList dd p : List (MvPolynomial (Fin (p + 1) × Fin dd) S)) = List.ofFn (fun j : Fin (p * dd) ↦
      (MvPolynomial.X ((finProdFinEquiv.symm j).1.succ, (finProdFinEquiv.symm j).2) -
        MvPolynomial.X ((finProdFinEquiv.symm j).1.castSucc, (finProdFinEquiv.symm j).2) :
        MvPolynomial (Fin (p + 1) × Fin dd) S)) := by
  rw [List.ofFn_mul, List.ofFn_eq_map]
  refine Eq.trans List.flatMap_def ?_
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  congr 1
  funext k
  have hk : finProdFinEquiv.symm (⟨i * dd + k, by
      calc (i : ℕ) * dd + k < (i + 1) * dd :=
            (Nat.add_lt_add_left k.prop _).trans_eq (by rw [Nat.add_mul, Nat.one_mul])
        _ ≤ _ := Nat.mul_le_mul_right _ i.prop⟩ : Fin (p * dd)) = (i, k) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring)
  rw [hk]

/-- A presentation whose list is the list of consecutive differences has its equations indexed
by `Fin p × Fin dd`. -/
private theorem sec5g_b_index (dd p : ℕ)
    (U : SitePresentation (MvPolynomial (Fin (p + 1) × Fin dd) S) P[dd])
    (hU : List.ofFn U.equation = (diagList dd p : List (MvPolynomial (Fin (p + 1) × Fin dd) S))) :
    ∃ c : Fin U.arity ≃ Fin p × Fin dd, ∀ j, U.equation j =
      (MvPolynomial.X ((c j).1.succ, (c j).2) - MvPolynomial.X ((c j).1.castSucc, (c j).2) :
        MvPolynomial (Fin (p + 1) × Fin dd) S) := by
  rw [sec5g_b_diagList] at hU
  have hlen : U.arity = p * dd := by
    have := congrArg List.length hU
    rwa [List.length_ofFn, List.length_ofFn] at this
  refine ⟨(finCongr hlen).trans finProdFinEquiv.symm, fun j ↦ ?_⟩
  have h1 := List.getElem_of_eq hU (i := j.val) (by rw [List.length_ofFn]; exact j.isLt)
  rw [List.getElem_ofFn, List.getElem_ofFn] at h1
  exact h1

/-- Renaming positions along an increasing injection is admissible between presentations by
consecutive differences. -/
private theorem sec5g_b_admissible (dd p p' : ℕ) (em : Fin (p + 1) ↪o Fin (p' + 1))
    (U : SitePresentation (MvPolynomial (Fin (p + 1) × Fin dd) S) P[dd])
    (U' : SitePresentation (MvPolynomial (Fin (p' + 1) × Fin dd) S) P[dd])
    (hU : List.ofFn U.equation = (diagList dd p : List (MvPolynomial (Fin (p + 1) × Fin dd) S)) ∧
      (∀ i k, U.ε (MvPolynomial.X (i, k) : MvPolynomial _ S) = MvPolynomial.X k) ∧
      ∀ i k, U.lambda.IsLine (MvPolynomial.X (i, k) : MvPolynomial _ S))
    (hU' : List.ofFn U'.equation =
        (diagList dd p' : List (MvPolynomial (Fin (p' + 1) × Fin dd) S)) ∧
      (∀ i k, U'.ε (MvPolynomial.X (i, k) : MvPolynomial _ S) = MvPolynomial.X k) ∧
      ∀ i k, U'.lambda.IsLine (MvPolynomial.X (i, k) : MvPolynomial _ S)) :
    IsAdmissible U U' (MvPolynomial.rename (Prod.map em id)) := by
  obtain ⟨hl, hε, hline⟩ := hU
  obtain ⟨hl', hε', hline'⟩ := hU'
  obtain ⟨c, hc⟩ := sec5g_b_index dd p U hl
  obtain ⟨c', hc'⟩ := sec5g_b_index dd p' U' hl'
  refine isAdmissible_of_disjoint (T := fun j ↦ (Finset.univ.filter fun lk : Fin p' × Fin dd ↦
    lk.2 = (c j).2 ∧ em (c j).1.castSucc ≤ lk.1.castSucc ∧ lk.1.succ ≤ em (c j).1.succ).map
      c'.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro m x
    exact sec5g_b_lambda_rename U.lambda U'.lambda U.special U'.special
      (sec5g_b_isLine_q U.toAmbient) (sec5g_b_isLine_q U'.toAmbient)
      (fun x ↦ hline x.1 x.2) (fun x ↦ hline' x.1 x.2) (Prod.map em id) m x
  · apply MvPolynomial.algHom_ext
    rintro ⟨i, k⟩
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact (hε' (em i) k).trans (hε i k).symm
  · intro j j' hjj'
    rw [Finset.disjoint_map, Finset.disjoint_filter]
    rintro ⟨l, k⟩ _ ⟨hk, h1, h2⟩ ⟨hk', h1', h2'⟩
    have hne : (c j).1 ≠ (c j').1 := fun hi ↦
      hjj' (c.injective (Prod.ext hi (hk.symm.trans hk')))
    have hl1 := Fin.castSucc_lt_succ (i := l)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm : em (c j).1.succ ≤ em (c j').1.castSucc :=
        em.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      exact absurd (h2.trans (hm.trans h1')) (not_le.mpr hl1)
    · have hm : em (c j').1.succ ≤ em (c j).1.castSucc :=
        em.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      exact absurd (h2'.trans (hm.trans h1)) (not_le.mpr hl1)
  · intro j
    rw [Finset.sum_map, hc j, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]
    have hsum : ∀ lk : Fin p' × Fin dd, U'.equation (c'.symm.toEmbedding lk) =
        (MvPolynomial.X (lk.1.succ, lk.2) - MvPolynomial.X (lk.1.castSucc, lk.2) :
          MvPolynomial (Fin (p' + 1) × Fin dd) S) := by
      intro lk
      have := hc' (c'.symm lk)
      rwa [Equiv.apply_symm_apply] at this
    rw [Finset.sum_congr rfl fun lk _ ↦ hsum lk, Finset.sum_filter, Fintype.sum_prod_type]
    have hab : em (c j).1.castSucc ≤ em (c j).1.succ :=
      em.monotone (Fin.castSucc_lt_succ (i := (c j).1)).le
    refine Eq.trans ?_ (Eq.symm (Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
      (sec5g_b_tele (fun l ↦ (MvPolynomial.X (l, (c j).2) :
        MvPolynomial (Fin (p' + 1) × Fin dd) S)) _ _ hab)))
    · rfl
    · simp only [ite_and]
      rw [Finset.sum_ite_eq' Finset.univ (c j).2, ite_eq_left (Finset.mem_univ _)]

end Sec5gB

/-- Paper: Complete Proposition A.5.4.6, p. 537. The order-preserving cofaces act by renaming positions; a
difference across an inserted position becomes the sum of two consecutive differences, so by the
addition formula (distinct edges use disjoint intervals) the cofaces are admissible. -/
theorem diagMap_admissible {n n' : DeltaInj} (e : n ⟶ n') :
    IsAdmissible (diagPres dd (Word.len (I := Unit) n)) (diagPres dd (Word.len (I := Unit) n'))
      (MvPolynomial.rename (Prod.map e.emb id)) := by
  exact sec5g_b_admissible dd _ _ e.emb _ _ (diagPres_spec dd _) (diagPres_spec dd _)

/-- Paper: Complete Proposition A.5.4.6, p. 537. The object `(P_p ↠ P, consecutive differences)` of `𝒯_P`. -/
@[expose] def diagObj (p : ℕ) : MarkedObj P[dd] :=
  ⟨CommAlgCat.of S (diagRing dd p), diagPres dd p⟩

/-- Paper: Complete Proposition A.5.4.6, p. 537. The identity of `[p]` renames trivially. -/
theorem diagMap_id (n : DeltaInj) :
    (MvPolynomial.rename (Prod.map (𝟙 n : n ⟶ n).emb id) :
      diagRing dd (Word.len (I := Unit) n) →ₐ[S] diagRing dd (Word.len (I := Unit) n)) =
      AlgHom.id S _ := by
  have hid : (Prod.map (𝟙 n : n ⟶ n).emb id :
      Fin (Word.len (I := Unit) n + 1) × Fin dd → Fin (Word.len (I := Unit) n + 1) × Fin dd) = id :=
    funext fun x ↦ rfl
  rw [hid]
  exact MvPolynomial.rename_id

/-- Paper: Complete Proposition A.5.4.6, p. 537. Renaming along composite cofaces composes. -/
theorem diagMap_comp {n n' n'' : DeltaInj} (e : n ⟶ n') (e' : n' ⟶ n'') :
    (MvPolynomial.rename (Prod.map (e ≫ e').emb id) :
      diagRing dd (Word.len (I := Unit) n) →ₐ[S] diagRing dd (Word.len (I := Unit) n'')) =
      (MvPolynomial.rename (Prod.map e'.emb id)).comp (MvPolynomial.rename (Prod.map e.emb id)) := by
  have hc : (Prod.map (e ≫ e').emb id :
      Fin (Word.len (I := Unit) n + 1) × Fin dd → Fin (Word.len (I := Unit) n'' + 1) × Fin dd) =
      Prod.map e'.emb id ∘ Prod.map e.emb id :=
    funext fun x ↦ rfl
  rw [hc]
  exact (MvPolynomial.rename_comp_rename _ _).symm

/-- Paper: Complete Proposition A.5.4.6, p. 537. The diagram `[p] ↦ (P_p ↠ P)` on `Δ_inj`. -/
@[expose] def diagDiagram : DeltaInj ⥤ MarkedObj P[dd] where
  obj n := diagObj dd (Word.len (I := Unit) n)
  map e := ⟨MvPolynomial.rename (Prod.map e.emb id), diagMap_admissible dd e⟩
  map_id n := Subtype.ext (diagMap_id dd n)
  map_comp e e' := Subtype.ext (diagMap_comp dd e e')

/-- Paper: Complete Proposition A.5.4.6, p. 537 ("the comparisons commute with the quotient maps when either
precision increases"). The quotient maps `𝒪_{q;m,N+1} → 𝒪_{q;m,N}` are natural on `𝒯_R`. -/
theorem factorialStep_naturality {R : Type} [CommRing R] [Algebra S R] (m N : ℕ)
    {X Y : MarkedObj R} (f : X ⟶ Y) :
    (structureFunctor R m (N + 1)).map f ≫
        ModuleCat.ofHom ((transition Y.U le_rfl (Nat.le_succ N)).restrictScalars S) =
      ModuleCat.ofHom ((transition X.U le_rfl (Nat.le_succ N)).restrictScalars S) ≫
        (structureFunctor R m N).map f := by
  ext x
  exact f.2.inducedMap_transition le_rfl (Nat.le_succ N) x

/-- Paper: Complete Proposition A.5.4.6, p. 537. The quotient map `𝒪_{q;m,N+1} → 𝒪_{q;m,N}` of structure sheaves. -/
@[expose] def factorialStep {R : Type} [CommRing R] [Algebra S R] (m N : ℕ) :
    structureFunctor R m (N + 1) ⟶ structureFunctor R m N where
  app X := ModuleCat.ofHom ((transition X.U le_rfl (Nat.le_succ N)).restrictScalars S)
  naturality _ _ f := factorialStep_naturality m N f

/-- Paper: Complete Proposition A.5.4.6, p. 537. The polynomial Aomoto–Jackson complex of `P` modulo `hᵐ`, as a
complex of `S`-modules. -/
@[expose] def polyJacksonMod (m : ℕ) : CochainComplex (ModuleCat.{0} S) ℕ :=
  (resC m).obj ((toSmC m).obj (Graph.identityChart dd).complex)

/-- Paper: Complete Proposition A.5.4.6, p. 537 ("when either precision increases"). The quotient maps
`𝒪_{q;m+1,N} → 𝒪_{q;m,N}` of structure sheaves on `𝒯_P`. -/
@[expose] def hStep (m N : ℕ) :
    structureFunctor P[dd] (m + 1) N ⟶ structureFunctor P[dd] m N where
  app X := ModuleCat.ofHom ((transition X.U (Nat.le_succ m) le_rfl).restrictScalars S)
  naturality := by
    intro X Y f
    ext x
    exact f.2.inducedMap_transition (Nat.le_succ m) le_rfl x

/-- Paper: Complete Proposition A.5.4.6, p. 537. The canonical reduction of the polynomial Aomoto–Jackson
complex modulo `h^{m+1}` to the one modulo `hᵐ` (`1 ⊗ x ↦ 1 ⊗ x`, `toSmStep`), as a map of complexes of
`S`-modules. -/
@[expose] def polyStep (m : ℕ) : polyJacksonMod dd (m + 1) ⟶ polyJacksonMod dd m :=
  (resC (m + 1)).map ((toSmStep m).app (Graph.identityChart dd).complex) ≫
    (Functor.mapHomologicalComplexCompIso
      (ModuleCat.restrictScalarsComp' (algebraMap S (Sm (m + 1))) (smStep m)
        (algebraMap S (Sm m)) (RingHom.ext fun x ↦ (smStep_algebraMap m x).symm)).symm
      (.up ℕ)).hom.app ((toSmC m).obj (Graph.identityChart dd).complex)

/-- Paper: Complete Proposition A.5.4.6, p. 537, `prop:finitepolyqalex`, ADI TeX lines 4138–4180. For `m ≥ 1` and
`N > d`, the alternating complex `C_{m,N}` on the order-preserving cofaces of
`C^p_{m,N} = D_p/(hᵐ D_p + [N]_q! F^N D_p)` is quasi-isomorphic over `S/(hᵐ)` to the polynomial
Aomoto–Jackson complex of `P` modulo `hᵐ`: both map by quasi-isomorphisms `l`, `r` to a common target
`B_{m,N}` (as on p. 62) killed by `hᵐ`, so that both arrows are linear over `S/(hᵐ)`; and the
comparisons commute with the quotient maps when either precision increases: there are transitions
`t : B_{m,N+1} → B_{m,N}` and `u : B_{m+1,N} → B_{m,N}` commuting with `l` along the quotient maps of
the coefficients, with `r` along the identity (for `t`) and the canonical reduction `polyStep` of the
Jackson complexes (for `u`), and with each other.

Deviation: the double complex `B^{p,r}` of the proof (with the fixed scalar `[N]_q!` and the shifted
tail `F^{N−r}`) is not constructed; the common target is existential. -/
theorem finiteCorrect :
    let C := fun m N ↦ altComplex (diagDiagram dd ⋙ structureFunctor P[dd] m N)
    ∃ (B : ℕ → ℕ → CochainComplex (ModuleCat.{0} S) ℕ) (l : ∀ m N, C m N ⟶ B m N)
      (r : ∀ m N, polyJacksonMod dd m ⟶ B m N)
      (t : ∀ m N, B m (N + 1) ⟶ B m N) (u : ∀ m N, B (m + 1) N ⟶ B m N),
      ∀ m N, 1 ≤ m → dd < N →
        (∀ i (x : (B m N).X i), (h ^ m : S) • x = 0) ∧
        QuasiIso (l m N) ∧ QuasiIso (r m N) ∧
        l m (N + 1) ≫ t m N =
          altMap (Functor.whiskerLeft (diagDiagram dd) (factorialStep m N)) ≫ l m N ∧
        r m (N + 1) ≫ t m N = r m N ∧
        l (m + 1) N ≫ u m N =
          altMap (Functor.whiskerLeft (diagDiagram dd) (hStep dd m N)) ≫ l m N ∧
        r (m + 1) N ≫ u m N = polyStep dd m ≫ r m N ∧
        u m (N + 1) ≫ t m N = t (m + 1) N ≫ u m N := by
  sorry

section

open scoped Pointwise

/-- The scalar denominators have nonzero value under any ring map to `ℤ` extending `q ↦ 1`. -/
private theorem sec5g_c_denoms_ne_zero {A : Type} [CommRing A] [Algebra S A] (ev : A →+* ℤ)
    (hev : ∀ s : S, ev (algebraMap S A s) = s.eval 1) {s : A} (hs : s ∈ scalarDenoms A) :
    ev s ≠ 0 := by
  rw [scalarDenoms] at hs
  refine Submonoid.closure_induction (motive := fun x _ ↦ ev x ≠ 0) ?_ ?_ ?_ hs
  · rintro _ ⟨n, rfl⟩
    rw [hev, Masullo.ADII.qInt_eq_sum, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.succ_ne_zero n
  · rw [map_one]; exact one_ne_zero
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_ne_zero hx hy

/-- With an empty list the class of the symbol `1` is nonzero at positive precision, as soon as the
ambient has a point over `q = 1`. -/
private theorem sec5g_c_generator_ne_zero {A R : Type} [CommRing A] [Algebra S A] [CommRing R]
    [Algebra S R] (U : SitePresentation A R) (harity : U.arity = 0) (ev : A →+* ℤ)
    (hev : ∀ s : S, ev (algebraMap S A s) = s.eval 1) (ν : Fin U.arity → ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) : structureMk U a b (U.generator ν) ≠ 0 := by
  intro h0
  have hmem : U.generator ν ∈ U.level a b := (Submodule.Quotient.mk_eq_zero _).mp h0
  have hemp : IsEmpty (Fin U.arity) := by rw [harity]; infer_instance
  have hmixed : ∀ μ, U.mixed μ = 1 := fun μ ↦ by
    rw [SitePresentation.mixed, Finset.univ_eq_empty, Finset.prod_empty]
  have htail : U.tail b = ⊥ := by
    have hset : {μ : Fin U.arity → ℕ | b ≤ ∑ i, μ i} = ∅ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_empty_iff_false,
        iff_false]
      omega
    rw [SitePresentation.tail, hset, Set.image_empty, Submodule.span_empty]
  rw [SitePresentation.level, htail, Submodule.smul_bot', sup_bot_eq] at hmem
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hy' : (algebraMap S A h ^ a) • (y : Localization (scalarDenoms A)) = U.mixed ν :=
    congrArg Subtype.val hy
  have hy1 : (y : Localization (scalarDenoms A)) ∈
      Submodule.span A {(1 : Localization (scalarDenoms A))} := by
    have hy2 : (y : Localization (scalarDenoms A)) ∈ Submodule.span A (Set.range U.mixed) := y.2
    refine Submodule.span_mono ?_ hy2
    rintro _ ⟨μ, rfl⟩
    exact hmixed μ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy1
  rw [← hc, hmixed, smul_smul, Algebra.smul_def, mul_one] at hy'
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists (scalarDenoms A)
    (Localization (scalarDenoms A))).mp (hy'.trans (map_one _).symm)
  have hs' := congrArg ev hs
  have hh : ev (algebraMap S A h) = 0 := by
    rw [hev, Masullo.ADII.h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  rw [map_mul, map_mul, map_pow, hh, zero_pow ha.ne', zero_mul, mul_zero, mul_one] at hs'
  exact sec5g_c_denoms_ne_zero ev hev s.2 hs'.symm

/-- The point `q ↦ 1`, `x ↦ 0` of `P₀` for `d = 1`. -/
private def sec5g_c_ev : MvPolynomial (Fin (0 + 1) × Fin 1) S →+* ℤ :=
  (Polynomial.evalRingHom (1 : ℤ)).comp
    (MvPolynomial.eval₂Hom (RingHom.id S) (fun _ : Fin (0 + 1) × Fin 1 ↦ (0 : S)))

private theorem sec5g_c_ev_C (s : S) : sec5g_c_ev (MvPolynomial.C s) = s.eval 1 := by
  rw [sec5g_c_ev, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rfl

private theorem sec5g_c_arity : (diagPres 1 0).arity = 0 := by
  have h1 := congrArg List.length (diagPres_spec 1 0).1
  rw [List.length_ofFn] at h1
  rw [h1]
  rfl

private theorem sec5g_c_class_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    structureMk (diagPres 1 0) a b ((diagPres 1 0).generator fun _ ↦ 0) ≠ 0 :=
  sec5g_c_generator_ne_zero _ sec5g_c_arity sec5g_c_ev (fun s ↦ sec5g_c_ev_C s) _ ha hb

end

section

open scoped ChangeOfRings

/-- The point `q ↦ 1`, `t ↦ 0` of the completed coefficient ring of the line, with values in
`S₁ = S/(h)`. -/
private theorem sec5g_c_exists_point :
    ∃ ψ : AdicCompletion (hIdeal P[1]) P[1] →ₐ[S] Sm 1, ψ 1 = 1 := by
  have hf : ∀ a : P[1], a ∈ hIdeal P[1] →
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : Sm 1)) : P[1] →ₐ[S] Sm 1) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, AlgHom.commutes]
    have h0 : algebraMap S (Sm 1) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_of_eq (pow_one h)))
    rw [h0, zero_mul]
  exact ⟨(Ideal.Quotient.liftₐ (hIdeal P[1]) _ hf).comp
    ((AdicCompletion.evalOneₐ (hIdeal P[1])).restrictScalars S), map_one _⟩

/-- `1 ⊗ 1` is nonzero in the degree zero term of the polynomial Aomoto–Jackson complex of the line
modulo `h`. -/
private theorem sec5g_c_tmul_ne_zero :
    ((1 : Sm 1) ⊗ₜ[S, algebraMap S (Sm 1)]
        ((fun _ ↦ 1 : (Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1]) :
          (Graph.identityChart 1).complex.X 0) :
      ((toSmC 1).obj (Graph.identityChart 1).complex).X 0) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := sec5g_c_exists_point
  let N : ModuleCat.{0} (Sm 1) := ModuleCat.of (Sm 1) (Sm 1)
  let β : (Graph.identityChart 1).complex.X 0 ⟶
      (ModuleCat.restrictScalars (algebraMap S (Sm 1))).obj N :=
    ModuleCat.ofHom
      { toFun := fun ω ↦ ψ (ω (Fin.castLEOrderEmb (Nat.zero_le 1)))
        map_add' := fun ω ω' ↦ map_add ψ _ _
        map_smul' := fun s ω ↦ (map_smul ψ s _).trans (Algebra.smul_def s _) }
  let Λ : (ModuleCat.extendScalars (algebraMap S (Sm 1))).obj
      ((Graph.identityChart 1).complex.X 0) ⟶ N :=
    (ModuleCat.extendScalars (algebraMap S (Sm 1))).map β ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm 1))).counit.app N
  have hΛ : Λ ((1 : Sm 1) ⊗ₜ[S, algebraMap S (Sm 1)]
      ((fun _ ↦ 1 : (Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1]) :
        (Graph.identityChart 1).complex.X 0)) = (1 : Sm 1) :=
    (ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
      (algebraMap S (Sm 1)) N (β _)).trans hψ
  intro h0
  have h1 := congrArg Λ h0
  have : Nontrivial (Sm 1) := Sm_witness.1
  exact one_ne_zero (hΛ.symm.trans (h1.trans (map_zero Λ.hom)))

private theorem sec5g_c_polyStep_apply :
    ((polyStep 1 1).f 0).hom ((1 : Sm 2) ⊗ₜ[S, algebraMap S (Sm 2)]
        ((fun _ ↦ 1 : (Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1]) :
          (Graph.identityChart 1).complex.X 0)) =
      ((1 : Sm 1) ⊗ₜ[S, algebraMap S (Sm 1)]
        ((fun _ ↦ 1 : (Fin 0 ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1]) :
          (Graph.identityChart 1).complex.X 0) :
      ((toSmC 1).obj (Graph.identityChart 1).complex).X 0) :=
  toSmStep_spec 1 (Graph.identityChart 1).complex 0 _

end

/-- Paper: Complete Proposition A.5.4.6, p. 537 (joint non-vacuity). For `d = 1` at `(m, N) = (1, 2)` the degree
zero term of the alternating complex is nonzero, and the two precision maps of the coefficients and
the reduction of the Jackson complexes are nonzero in degree zero. -/
theorem precisionWitness :
    Nontrivial ((altComplex (diagDiagram 1 ⋙ structureFunctor P[1] 1 2)).X 0) ∧
      (altMap (Functor.whiskerLeft (diagDiagram 1) (factorialStep 1 2))).f 0 ≠ 0 ∧
      (altMap (Functor.whiskerLeft (diagDiagram 1) (hStep 1 1 2))).f 0 ≠ 0 ∧
      (polyStep 1 1).f 0 ≠ 0 := by
  have hne : structureMk (diagPres 1 0) 1 2 ((diagPres 1 0).generator fun _ ↦ 0) ≠ 0 :=
    sec5g_c_class_ne_zero Nat.one_pos Nat.two_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(fun _ ↦ structureMk (diagPres 1 0) 1 2 ((diagPres 1 0).generator fun _ ↦ 0) :
      ∀ _ : Fin 1 → Unit, structureModule (diagPres 1 0) 1 2), 0, fun heq ↦ ?_⟩⟩
    exact hne (congrFun heq fun _ ↦ ())
  · intro h0
    have h1 := congrArg (fun f ↦ f.hom
      (fun _ ↦ structureMk (diagPres 1 0) 1 3 ((diagPres 1 0).generator fun _ ↦ 0) :
        ∀ _ : Fin 1 → Unit, structureModule (diagPres 1 0) 1 3)) h0
    exact hne (congrFun h1 fun _ ↦ ())
  · intro h0
    have h1 := congrArg (fun f ↦ f.hom
      (fun _ ↦ structureMk (diagPres 1 0) 2 2 ((diagPres 1 0).generator fun _ ↦ 0) :
        ∀ _ : Fin 1 → Unit, structureModule (diagPres 1 0) 2 2)) h0
    exact hne (congrFun h1 fun _ ↦ ())
  · intro h0
    have h1 := sec5g_c_polyStep_apply
    rw [h0] at h1
    exact sec5g_c_tmul_ne_zero h1.symm

section

open scoped Pointwise

private theorem pd346_generator_zero {A R : Type} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (U : SitePresentation A R) :
    (U.generator (fun _ ↦ 0) : Localization (scalarDenoms A)) = 1 := by
  show (∏ i, U.power 0 (U.equation i)) = 1
  exact Finset.prod_eq_one fun i _ ↦ (U.power_spec (U.equation i)).1

private theorem pd346_power_one {A R : Type} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (U : SitePresentation A R) (v : A) :
    U.power 1 v = algebraMap A _ v := by
  have hq : qInt 1 = 1 := by
    rw [Masullo.ADII.qInt_eq_sum, Finset.sum_range_one, pow_zero]
  have hv := (U.power_spec v).2 1 Nat.one_pos
  rwa [Finset.Icc_self, Finset.sum_singleton, hq, map_one, map_one, one_mul,
    Nat.sub_self, pow_zero, one_mul, U.lambda.lambda_one, (U.power_spec v).1, mul_one] at hv

private def pd346_class {A R : Type} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (U : SitePresentation A R) (a : A) :
    structureModule U 1 1 :=
  structureMk U 1 1 (a • U.generator (fun _ ↦ 0))

private theorem pd346_class_eq_zero {A R : Type} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (U : SitePresentation A R) (i : Fin U.arity) :
    pd346_class U (U.equation i) = 0 := by
  classical
  let ν : Fin U.arity → ℕ := fun j ↦ if j = i then 1 else 0
  have hν : ∑ j, ν j = 1 := by
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left rfl
    · exact fun j _ hj ↦ ite_eq_right hj
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have hgen : U.equation i • U.generator (fun _ ↦ 0) = U.generator ν := by
    apply Subtype.ext
    rw [Submodule.coe_smul, pd346_generator_zero, Algebra.smul_def, mul_one]
    change _ = ∏ j, U.power (ν j) (U.equation j)
    rw [Finset.prod_eq_single i]
    · rw [show ν i = 1 from ite_eq_left rfl, pd346_power_one]
    · intro j _ hj
      rw [show ν j = 0 from ite_eq_right hj, (U.power_spec (U.equation j)).1]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have ht : U.generator ν ∈ U.tail 1 :=
    Submodule.subset_span ⟨ν, hν.ge, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero (U.level 1 1)).2
  rw [hgen, level_one, Nat.factorial_one, Nat.cast_one, one_smul]
  exact Submodule.mem_sup_right ht

private theorem pd346_class_map {A A' R : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] [CommRing R] [Algebra S R]
    {U : SitePresentation A R} {V : SitePresentation A' R} {ρ : A →ₐ[S] A'}
    (hρ : IsAdmissible U V ρ) (a : A) :
    hρ.inducedMapS 1 1 (pd346_class U a) = pd346_class V (ρ a) := by
  have hOver : IsAdmissibleOver U V (AlgHom.id S R) ρ := hρ
  have hgen : hOver.dMap (U.generator (fun _ ↦ 0)) = V.generator (fun _ ↦ 0) := by
    apply Subtype.ext
    change locMap ρ (U.generator (fun _ ↦ 0) : Localization (scalarDenoms A)) =
      (V.generator (fun _ ↦ 0) : Localization (scalarDenoms A'))
    rw [pd346_generator_zero, pd346_generator_zero, map_one]
  change hOver.inducedMap 1 1 (pd346_class U a) = _
  rw [pd346_class, hOver.inducedMap_mk, map_smulₛₗ, hgen]
  rfl

private theorem pd346_class_kernel {A R : Type} [CommRing A] [Algebra S A]
    [CommRing R] [Algebra S R] (U : SitePresentation A R) (harity : U.arity = 0)
    (ev : A →+* ℤ) (hev : ∀ s : S, ev (algebraMap S A s) = s.eval 1)
    {a : A} (ha : pd346_class U a = 0) : ev a = 0 := by
  have hemp : IsEmpty (Fin U.arity) := by rw [harity]; infer_instance
  have htail : U.tail 1 = ⊥ := by
    have he : {μ : Fin U.arity → ℕ | 1 ≤ ∑ i, μ i} = ∅ := by
      ext μ
      change (1 ≤ ∑ i, μ i) ↔ False
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact iff_false_intro (Nat.not_succ_le_zero 0)
    rw [SitePresentation.tail, he, Set.image_empty, Submodule.span_empty]
  have ha' := (Submodule.Quotient.mk_eq_zero (U.level 1 1)).1 ha
  rw [SitePresentation.level, htail, Submodule.smul_bot', sup_bot_eq, pow_one] at ha'
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha'
  have hy' := congrArg Subtype.val hy
  change (algebraMap S A h • (y : Localization (scalarDenoms A))) =
    a • (U.generator (fun _ ↦ 0) : Localization (scalarDenoms A)) at hy'
  have hy1 : (y : Localization (scalarDenoms A)) ∈
      Submodule.span A {(1 : Localization (scalarDenoms A))} := by
    refine Submodule.span_mono ?_ y.2
    rintro _ ⟨μ, rfl⟩
    exact Set.mem_singleton_iff.mpr (Finset.prod_eq_one fun i _ ↦ isEmptyElim i)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy1
  rw [← hc, pd346_generator_zero, smul_smul, Algebra.smul_def, Algebra.smul_def,
    mul_one, mul_one] at hy'
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists (scalarDenoms A)
    (Localization (scalarDenoms A))).mp hy'
  have hh : ev (algebraMap S A h) = 0 := by
    rw [hev, Masullo.ADII.h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  have hs' := congrArg ev hs
  simp only [map_mul, hh, zero_mul, mul_zero] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (sec5g_c_denoms_ne_zero ev hev s.2)

private def pd346_alt := altComplex (diagDiagram 1 ⋙ structureFunctor P[1] 1 1)

private def pd346_value (a : diagRing 1 0) : pd346_alt.X 0 :=
  fun _ ↦ pd346_class (diagPres 1 0) a

private theorem pd346_value_cycle (a : diagRing 1 0)
    (ha : a = 1 ∨ a = MvPolynomial.X (0, 0)) :
    (pd346_alt.d 0 1).hom (pd346_value a) = 0 := by
  let F : Word Unit ⥤ ModuleCat.{0} S := diagDiagram 1 ⋙ structureFunctor P[1] 1 1
  have hd : pd346_alt.d 0 1 = altD F 0 := CochainComplex.of_d (altTerm F) (altD F) 0
  rw [hd]
  funext w
  let e (i : Fin 2) := faceHom w i
  have he (i : Fin 2) :
      (F.map (e i)).hom
          (pd346_value a (w ∘ i.succAbove)) =
        pd346_class (diagPres 1 1) ((MvPolynomial.rename (Prod.map (e i).emb id)) a) :=
    pd346_class_map (diagMap_admissible 1 (e i)) a
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (F.map (e i)).hom
    (pd346_value a (w ∘ i.succAbove))) = (0 : structureModule (diagPres 1 1) 1 1)
  simp only [he, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  change (1 : ℤ) • pd346_class (diagPres 1 1) _ +
    (-1 : ℤ) • pd346_class (diagPres 1 1) _ = (0 : structureModule (diagPres 1 1) 1 1)
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
  rcases ha with rfl | rfl
  · have hrename (i : Fin 2) :
        (MvPolynomial.rename (R := S) (Prod.map (e i).emb id)) (1 : diagRing 1 0) =
          (1 : diagRing 1 1) := map_one _
    rw [hrename 0, hrename 1]
  · rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
    let x₁ : diagRing 1 1 := MvPolynomial.X (1, 0)
    let x₀ : diagRing 1 1 := MvPolynomial.X (0, 0)
    change pd346_class (diagPres 1 1) x₁ = pd346_class (diagPres 1 1) x₀
    have hm : x₁ - x₀ ∈ diagList 1 1 := by
      apply List.mem_flatMap.mpr
      exact ⟨0, List.mem_finRange 0, List.mem_ofFn.mpr ⟨0, rfl⟩⟩
    rw [← (diagPres_spec 1 1).1, List.mem_ofFn] at hm
    obtain ⟨i, hi⟩ := hm
    have hz := pd346_class_eq_zero (diagPres 1 1) i
    rw [hi, pd346_class, sub_smul, map_sub] at hz
    exact sub_eq_zero.mp hz

private def pd346_kernel_iso :
    pd346_alt.homology 0 ≅ ModuleCat.of S (LinearMap.ker (pd346_alt.d 0 1).hom) :=
  (pd346_alt.isoHomologyπ 0 0
    ((ComplexShape.up ℕ).prev_eq_self' 0 (fun n ↦ Nat.succ_ne_zero n))
    (pd346_alt.shape 0 0 (by decide))).symm ≪≫
    (limit.isoLimitCone ⟨_, pd346_alt.cyclesIsKernel 0 1
      (ComplexShape.up ℕ |>.next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))⟩).symm ≪≫
    ModuleCat.kernelIsoKer _

open scoped ChangeOfRings in
private theorem pd346_jackson_quotient (I : Ideal S) (hI : I = hIdeal S ^ (0 + 1)) :
    let π := Ideal.Quotient.mk I
    let g := Graph.identityChart 1
    let E := ModuleCat.extendScalars.{0,0,0} π
    let R := ModuleCat.restrictScalars.{0,0,0} π
    Nonempty ((((R.mapHomologicalComplex (.up ℕ)).obj
      ((E.mapHomologicalComplex (.up ℕ)).obj g.complex)).homology 0) ≃ₗ[S] (S ⧸ I)) := by
  subst I
  let I := hIdeal S ^ (0 + 1)
  let π := Ideal.Quotient.mk I
  let g := Graph.identityChart 1
  let emb := ComplexShape.embeddingUpNat
  let K := g.complex.extend emb
  let E := ModuleCat.extendScalars.{0,0,0} π
  let R := ModuleCat.restrictScalars.{0,0,0} π
  let L := (E.mapHomologicalComplex (.up ℕ)).obj g.complex
  let M := (R.mapHomologicalComplex (.up ℕ)).obj L
  let L' := (E.mapHomologicalComplex (.up ℤ)).obj K
  let M' := (R.mapHomologicalComplex (.up ℤ)).obj L'
  let H := AdicCompletion (hIdeal P[1]) P[1]
  let : IsNoetherianRing P[1] := Algebra.FiniteType.isNoetherianRing S _
  let : Module.Flat S H := Module.Flat.trans S P[1] H
  let (r : ℕ) : Finite (Fin r ↪o Fin 1) :=
    Finite.of_injective (fun J ↦ (J : Fin r → Fin 1))
      (fun _ _ hJ ↦ RelEmbedding.ext (congrFun hJ))
  have hflat (r : ℕ) : Module.Flat S (g.complex.X r) :=
    Module.Flat.trans S H ((Fin r ↪o Fin 1) → H)
  let (i : ℤ) : Module.Flat S (K.X i) := by
    by_cases hi : 0 ≤ i
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      let := hflat r
      exact Module.Flat.of_linearEquiv (g.complex.extendXIso emb (i := r) rfl).toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp (g.complex.isZero_extend_X emb i
        (fun r hr ↦ hi (hr ▸ Int.natCast_nonneg r)))
      infer_instance
  let : CochainComplex.IsStrictlyLE K 1 := (CochainComplex.isStrictlyLE_iff K 1).2 (fun i hi ↦ by
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    have : IsEmpty (Fin r ↪o Fin 1) := ⟨fun J ↦ by
      have hcard := Fintype.card_le_of_injective J J.injective
      simp only [Fintype.card_fin] at hcard
      omega⟩
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of S ((Fin r ↪o Fin 1) → H))).of_iso
      (g.complex.extendXIso emb (i := r) rfl))
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} π
  have := D.comparison_isIso_of_kFlat K (CochainComplex.KFlat.kFlat_of_flat K 1)
  obtain ⟨s⟩ := Derived.stage_iso_derivedTensor K 0
  obtain ⟨e⟩ := Line.finite_H0 g (Graph.identityChart_map 1) 0
  let a : M.extend emb ≅ M' :=
    HomologicalComplex.mapHomologicalComplexExtendIso R L emb ≪≫
      (R.mapHomologicalComplex (.up ℤ)).mapIso (HomologicalComplex.mapHomologicalComplexExtendIso E g.complex emb)
  let b : DerivedCategory.Q.obj (Derived.stage K 0) ≅ DerivedCategory.Q.obj M' :=
    s ≪≫ R.mapDerivedCategory.mapIso (asIso (D.comparison.app K)) ≪≫ R.mapDerivedCategoryFactors.app L'
  let c := HomologicalComplex.homologyFunctor (ModuleCat.{0} S) (.up ℤ) 0
  let q := DerivedCategory.homologyFunctor (ModuleCat.{0} S) 0
  let f := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} S) 0
  exact ⟨((M.extendHomologyIso emb (j := 0) (j' := 0) rfl).symm ≪≫ c.mapIso a ≪≫
    (f.app M').symm ≪≫ q.mapIso b.symm ≪≫ f.app (Derived.stage K 0)).toLinearEquiv.trans e⟩

open scoped ChangeOfRings in
private theorem pd346_jackson_homology :
    Nonempty (((polyJacksonMod 1 1).homology 0) ≃ₗ[S] Sm 1) := by
  apply pd346_jackson_quotient (Ideal.span {h ^ 1})
  rw [hIdeal, Algebra.algebraMap_self_apply, Ideal.span_singleton_pow]

end

/-- Paper: Complete Proposition A.5.4.6, proof, last paragraph, p. 537 (excluded precision). For
`d = m = N = 1` the comparison fails: the coefficient diagram is constant with value `ℤ[x₀]`, so the
alternating complex has `H⁰ = ℤ[x₀]`, whereas the polynomial de Rham complex has `H⁰ = ℤ`. Thus the
condition `N > d` cannot simply be dropped. -/
theorem finitePoly_excluded :
    ¬ Nonempty ((altComplex (diagDiagram 1 ⋙ structureFunctor P[1] 1 1)).homology 0 ≅
      (polyJacksonMod 1 1).homology 0) := by
  rintro ⟨i⟩
  obtain ⟨j⟩ := pd346_jackson_homology
  let e := (pd346_kernel_iso.symm ≪≫ i).toLinearEquiv.trans j
  let v : diagRing 1 0 := MvPolynomial.X (0, 0)
  let x : LinearMap.ker (pd346_alt.d 0 1).hom :=
    ⟨pd346_value 1, pd346_value_cycle 1 (Or.inl rfl)⟩
  let y : LinearMap.ker (pd346_alt.d 0 1).hom :=
    ⟨pd346_value v, pd346_value_cycle _ (Or.inr rfl)⟩
  let evTerm : pd346_alt.X 0 →ₗ[S] structureModule (diagPres 1 0) 1 1 :=
    LinearMap.proj (φ := fun _ : Fin 1 → Unit ↦ structureModule (diagPres 1 0) 1 1) (fun _ ↦ ())
  let evCycle := evTerm.comp (LinearMap.ker (pd346_alt.d 0 1).hom).subtype
  have hex : evCycle x = pd346_class (diagPres 1 0) 1 := by rfl
  have hey : evCycle y = pd346_class (diagPres 1 0) v := by rfl
  obtain ⟨a, ha⟩ := algebraMap_Sm_surjective 1 (e x)
  obtain ⟨b, hb⟩ := algebraMap_Sm_surjective 1 (e y)
  have hrel : b • x = a • y := by
    apply e.injective
    rw [map_smul, map_smul, ← ha, ← hb, Algebra.smul_def, Algebra.smul_def, mul_comm]
  have hz := congrArg evCycle hrel
  rw [map_smul, map_smul, hex, hey] at hz
  have hc : pd346_class (diagPres 1 0)
      (algebraMap S (diagRing 1 0) b -
        algebraMap S (diagRing 1 0) a * v) = 0 := by
    let U := diagPres 1 0
    let f : diagRing 1 0 →ₗ[S] structureModule U 1 1 :=
      ((structureMk U 1 1).comp (LinearMap.toSpanSingleton _ _ (U.generator fun _ ↦ 0))).restrictScalars S
    have hfb : f 1 = pd346_class U 1 := by rfl
    have hfa : f v = pd346_class U v := by rfl
    have hb' : algebraMap S (diagRing 1 0) b = b • (1 : diagRing 1 0) := by
      rw [Algebra.smul_def, mul_one]
    change f (algebraMap S (diagRing 1 0) b - algebraMap S (diagRing 1 0) a * v) = 0
    rw [hb', ← Algebra.smul_def, map_sub, map_smul, map_smul, hfb, hfa, sub_eq_zero]
    exact hz
  let ev (v : ℤ) : diagRing 1 0 →+* ℤ :=
    MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ v)
  have hev (v : ℤ) (s : S) : ev v (algebraMap S (diagRing 1 0) s) = s.eval 1 :=
    MvPolynomial.eval₂_C _ _ _
  have h0 := pd346_class_kernel (diagPres 1 0) sec5g_c_arity (ev 0) (hev 0) hc
  have h1 := pd346_class_kernel (diagPres 1 0) sec5g_c_arity (ev 1) (hev 1) hc
  have hx (n : ℤ) : ev n v = n :=
    MvPolynomial.eval₂_X _ _ _
  simp only [map_sub, map_mul, hev, hx, mul_zero, sub_zero] at h0
  simp only [map_sub, map_mul, hev, hx, mul_one, h0, zero_sub, neg_eq_zero] at h1
  have hadvd : h ∣ a := by
    rw [Masullo.ADII.h, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot]
    exact h1
  have ha0 : algebraMap S (Sm 1) a = 0 :=
    RingHom.mem_ker.mp (by rw [ker_algebraMap_Sm, pow_one, Ideal.mem_span_singleton]; exact hadvd)
  have he0 : e x = 0 := ha.symm.trans ha0
  have hx0 := congrArg evCycle (e.map_eq_zero_iff.mp he0)
  rw [hex, map_zero] at hx0
  exact sec5g_c_class_ne_zero Nat.one_pos Nat.one_pos (by
    simpa only [pd346_class, one_smul] using hx0)

end FinitePoly

end Masullo.ADI.Globalization
