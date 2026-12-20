module

public import Masullo.AppendixA.Envelopes.WeightedFiltration
public import Masullo.AppendixA.Graphs.JacksonMaps
import Masullo.AppendixA.Envelopes.ExactLayers_Imports
import Masullo.AppendixA.Envelopes.ExactLayers.Layers

/-! Complete, Appendix A.

ADI v1, §3.3.1. Exact h-layers and the differential at the two-precision limit. -/

public section
noncomputable section
namespace Masullo.ADI
open Masullo.ADII (h qInt jacksonPolynomial jacksonComplex)
open CategoryTheory
open scoped Classical Pointwise
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace Presentation
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R] (U : Presentation A R)
local notation "hA" => algebraMap S A h
local notation "M" => U.completedModule
local notation "V" => (Fin U.arity → ℕ) →₀ A

section

private theorem s3d_smul_le_of_dvd {E : Type*} [AddCommGroup E] [Module A E]
    {a b : A} (hab : a ∣ b) (W : Submodule A E) : b • W ≤ a • W := by
  obtain ⟨c, rfl⟩ := hab
  rw [mul_smul]
  exact smul_mono_right a (W.smul_le_self_of_tower c)

private theorem s3d_weighted_succ_le (m : ℕ+) (n : ℕ) :
    U.weighted ((m : ℕ) + 1) (n+1) ≤ hA ^ 1 • (⊤ : Submodule A V) ⊔ U.weighted 1 (n+1) := by
  rw [weighted]
  refine sup_le (le_sup_of_le_left (s3d_smul_le_of_dvd (pow_dvd_pow hA (by omega)) _))
    (iSup_le fun j ↦ ?_)
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · refine le_sup_of_le_right ?_
    rw [weighted]
    refine le_sup_of_le_right (le_iSup_of_le (⟨0, Nat.one_pos⟩ : Fin 1) ?_)
    rw [hj]
  · exact le_sup_of_le_left ((s3d_smul_le_of_dvd (pow_dvd_pow hA hj) _).trans
      (smul_mono_right _ le_top))

end

/-- Paper: Complete Lemma A.3.3.7, p. 472. Projection to the hᵐ-layer on compatible residues.
Its values on free symbols characterize the continuous projection together with the
finite-level formulas in the cofinality comparison. -/
theorem exists_layerProjection (_hr : U.RegularEquations) (m : ℕ+) :
    ∃ π : M →ₗ[A] U.layer m, Function.Surjective π ∧
      LinearMap.ker π = hA ^ (m : ℕ) • (⊤ : Submodule A M) ∧
      ∀ (v : V) n, (π (U.toCompleted (U.realize v))).val n =
        (U.weightedLevel m (n+1) (n+1)).mkQ v := by
  obtain ⟨_, π, hsurj, hker, hπ⟩ := U.exact_diagonal_sections _hr m
  obtain ⟨e, he⟩ := U.layer_equiv _hr m
  refine ⟨e.symm.toLinearMap.comp π, e.symm.surjective.comp hsurj, ?_, ?_⟩
  · rw [← hker]
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.symm.map_eq_zero_iff, LinearMap.mem_ker]
  · intro v n
    let y : U.layer m := ⟨fun k ↦ (U.weightedLevel m (k+1) (k+1)).mkQ v, fun _ ↦ rfl⟩
    have hy : π (U.toCompleted (U.realize v)) = e y := by
      exact Subtype.ext (funext fun k ↦ (hπ _ k).trans (he v y (fun _ ↦ rfl) k).symm)
    rw [LinearMap.comp_apply, hy, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Paper: Complete Lemma A.3.3.7, p. 472. Reduction to h-precision one respects the weighted cutoffs. -/
theorem weightedLevel_precision (m : ℕ+) (n : ℕ) :
    U.weightedLevel (m+1) (n+1) (n+1) ≤ U.weightedLevel 1 (n+1) (n+1) := by
  have hw : U.weighted ((m : ℕ) + 1) (n+1) ≤ hA ^ 1 • (⊤ : Submodule A V) ⊔ U.weighted 1 (n+1) :=
    s3d_weighted_succ_le U m n
  rw [weightedLevel, weightedLevel]
  refine sup_le_sup_right (sup_le ?_ ?_) _
  · exact le_sup_of_le_left (s3d_smul_le_of_dvd (pow_dvd_pow hA (by omega)) _)
  · intro x hx
    obtain ⟨w, hw', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hw hw')
    rw [smul_add]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_of_tower_mem _ _ ha))
      (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hb))

/-- Paper: Complete Lemma A.3.3.7, p. 472. Consecutive layers form the short exact sequence (A.3.3.11).
The first arrow multiplies a lift by h and the second reduces that lift. -/
theorem layer_exact (_hr : U.RegularEquations) (m : ℕ+) :
    ∃ (i : U.layer m →ₗ[A] U.layer (m+1)) (p : U.layer (m+1) →ₗ[A] U.layer 1),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
      (∀ v : V, ∀ x : U.layer m, (∀ n, x.val n = (U.weightedLevel m (n+1) (n+1)).mkQ v) →
        ∀ n, (i x).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ (hA • v)) ∧
      (∀ x n, (p x).val n = Submodule.factor
        (show U.weightedLevel (m+1) (n+1) (n+1) ≤ U.weightedLevel 1 (n+1) (n+1) from
          weightedLevel_precision U m n) (x.val n)) := by
  obtain ⟨i, p, hinj, hex, hsurj, hi, hp⟩ :=
    U.exact_weighted_sections _hr m (U.weightedLevel_precision m)
  exact ⟨i, p, hinj, hex, hsurj, fun v x hx n ↦ hi x n v (hx n), hp⟩

/-- Paper: Complete Lemma A.3.3.7 and Proposition A.3.3.8, pp. 472–473. Multiplication by h on the
two-precision limit is injective. -/
theorem completed_regular (_hr : U.RegularEquations) : IsSMulRegular M hA := by
  simpa only [PNat.val_ofNat, pow_one] using (U.exact_diagonal_sections _hr 1).1

section

private theorem s3d_val_smul_pow_eq_zero {k n : ℕ} (hk : n+1 ≤ k) (x : M)
    (hx : x ∈ hA ^ k • (⊤ : Submodule A M)) : x.val n = 0 := by
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (y.val n)
  rw [Submodule.coe_smul, Pi.smul_apply, ← hd, ← LinearMap.map_smul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, level]
  exact Submodule.mem_sup_left (s3d_smul_le_of_dvd (pow_dvd_pow hA hk) _
    (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

private theorem s3d_eq_zero_of_forall (x : M)
    (hx : ∀ n, x ∈ hA ^ (n+1) • (⊤ : Submodule A M)) : x = 0 :=
  Subtype.ext (funext fun n ↦ s3d_val_smul_pow_eq_zero U le_rfl x (hx n))

private theorem s3d_val_sub (x y : M) (n : ℕ) : (x - y).val n = x.val n - y.val n := rfl

private theorem s3d_val_smul (a : A) (x : M) (n : ℕ) : (a • x).val n = a • x.val n := rfl

private theorem s3d_compat (x : M) (k : ℕ) :
    Submodule.factor (U.level_anti (Nat.succ_le_succ (Nat.le_succ k))
      (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k :=
  x.2 k

private theorem s3d_val_eq_of_sub_mem {k n : ℕ} (hk : n+1 ≤ k) (x y : M)
    (h : x - y ∈ hA ^ k • (⊤ : Submodule A M)) : x.val n = y.val n := by
  rw [← sub_eq_zero, ← s3d_val_sub]
  exact s3d_val_smul_pow_eq_zero U hk _ h

/-- Componentwise limit of an h-adically Cauchy sequence in the two-precision limit. -/
private theorem s3d_exists_limit (g : ℕ → M)
    (hg : ∀ m m', m ≤ m' → g m' - g m ∈ hA ^ (m+1) • (⊤ : Submodule A M)) :
    ∃ Y : M, ∀ k, Y.val k = (g k).val k := by
  refine ⟨⟨fun k ↦ (g k).val k, fun k ↦ ?_⟩, fun k ↦ rfl⟩
  have h1 := s3d_compat U (g (k+1)) k
  have h2 := s3d_val_eq_of_sub_mem U le_rfl _ _ (hg k (k+1) (Nat.le_succ k))
  exact h1.trans h2

private theorem s3d_tail_mem (hreg : IsSMulRegular M hA) (f : ℕ → M)
    (hf : ∀ {m n}, m ≤ n → f m - f n ∈ hA ^ m • (⊤ : Submodule A M))
    (L : M) (hL : ∀ k, L.val k = (f (k+1)).val k) (n : ℕ) :
    f n - L ∈ hA ^ n • (⊤ : Submodule A M) := by
  have hy (j : ℕ) : ∃ y : M, hA ^ n • y = f (n+j) - f n := by
    have := hf (Nat.le_add_right n j)
    rw [← neg_mem_iff, neg_sub] at this
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    exact ⟨y, hy⟩
  choose y hy using hy
  have hreg' := hreg.pow n
  have hcauchy (m m' : ℕ) (hmm' : m ≤ m') :
      y (m'+1) - y (m+1) ∈ hA ^ (m+1) • (⊤ : Submodule A M) := by
    have := hf (show n + (m+1) ≤ n + (m'+1) by omega)
    rw [← neg_mem_iff, neg_sub] at this
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    have heq : y (m'+1) - y (m+1) = hA ^ (m+1) • z := by
      apply hreg'
      change hA ^ n • (y (m'+1) - y (m+1)) = hA ^ n • (hA ^ (m+1) • z)
      rw [smul_sub, hy, hy, smul_smul, ← pow_add, hz]
      abel
    rw [heq]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  obtain ⟨Y, hY⟩ := s3d_exists_limit U (fun k ↦ y (k+1)) hcauchy
  have hLY : L - f n = hA ^ n • Y := by
    refine Subtype.ext (funext fun k ↦ ?_)
    rw [s3d_val_sub, s3d_val_smul, hY, ← s3d_val_smul, hy, s3d_val_sub, hL]
    congr 1
    refine s3d_val_eq_of_sub_mem U le_rfl _ _ ?_
    have := hf (show k+1 ≤ n + (k+1) by omega)
    exact this
  rw [← neg_mem_iff, neg_sub, hLY]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. The two-precision limit is h-adically separated. -/
theorem completed_separated (_hr : U.RegularEquations) :
    (⨅ m : ℕ, hA ^ (m+1) • (⊤ : Submodule A M)) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot A).2 (s3d_eq_zero_of_forall U x fun n ↦ ?_)
  exact (Submodule.mem_iInf _).1 hx n

/-- Paper: Complete Proposition A.3.3.8, p. 473. The two-precision limit is h-adically complete. -/
theorem completed_complete (_hr : U.RegularEquations) : IsAdicComplete (hIdeal A) M := by
  have hI (n : ℕ) : (hIdeal A ^ n • ⊤ : Submodule A M) = hA ^ n • (⊤ : Submodule A M) := by
    rw [hIdeal, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  have hH : IsHausdorff (hIdeal A) M := ⟨fun x hx ↦ s3d_eq_zero_of_forall U x fun n ↦ by
    have := (SModEq.sub_mem.1 (hx (n+1)))
    rwa [sub_zero, hI] at this⟩
  refine @IsAdicComplete.mk _ _ _ _ _ _ hH ⟨fun f hf ↦ ?_⟩
  · obtain ⟨L, hL⟩ := s3d_exists_limit U (fun k ↦ f (k+1)) fun m m' hmm' ↦ by
      have := SModEq.sub_mem.1 (hf (Nat.succ_le_succ hmm'))
      rw [hI, ← neg_mem_iff, neg_sub] at this
      exact this
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, hI]
    exact s3d_tail_mem U (completed_regular U _hr) f (fun hmn ↦ by
      have := SModEq.sub_mem.1 (hf hmn); rwa [hI] at this) L hL n

section

private theorem s3d_symbolTail_le_weighted_one (N : ℕ) : U.symbolTail N ≤ U.weighted 1 N := by
  rw [weighted]
  refine le_sup_of_le_right (le_iSup_of_le (⟨0, Nat.one_pos⟩ : Fin 1) ?_)
  rw [show ((⟨0, Nat.one_pos⟩ : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_smul, Nat.sub_zero]

/-- Modulo `hV + relations`, the precision-one weighted level is the factorial multiple of
the image of the degree tail. -/
private theorem s3d_mem_weightedLevel_one_iff {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (hN0 : N0 = hA • (⊤ : Submodule A V) ⊔ U.relations) (e : (V ⧸ N0) ≃+ Eo) (J : ℕ → Ideal Eo)
    (hJ : ∀ k, (fun v ↦ e (N0.mkQ v)) '' (U.symbolTail k : Set V) = (J k : Set Eo))
    (ℓ N : ℕ) (v : V) :
    v ∈ U.weightedLevel 1 ℓ N ↔ e (N0.mkQ v) ∈ (ℓ.factorial : Eo) • J N := by
  have hsmul (t : V) : e (N0.mkQ ((ℓ.factorial : A) • t)) = (ℓ.factorial : Eo) * e (N0.mkQ t) := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul]
  constructor
  · intro hv
    rw [weightedLevel] at hv
    obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a, ha, w', hw', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw'
    rw [weighted, iSup_unique] at hw
    obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
    have ht' : t ∈ U.symbolTail N := by
      rwa [show ((default : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_smul, Nat.sub_zero] at ht
    have hq : N0.mkQ (a + (ℓ.factorial : A) • (b + t) + r) = N0.mkQ ((ℓ.factorial : A) • t) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have : a + (ℓ.factorial : A) • (b + t) + r - (ℓ.factorial : A) • t =
          (a + (ℓ.factorial : A) • b) + r := by rw [smul_add]; abel
      rw [this, hN0]
      refine add_mem (Submodule.mem_sup_left (add_mem ?_ ?_)) (Submodule.mem_sup_right hr)
      · rwa [pow_one] at ha
      · exact Submodule.smul_of_tower_mem _ _ (by rwa [pow_one] at hb)
    rw [hq, hsmul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (by rw [← SetLike.mem_coe, ← hJ]; exact ⟨t, ht', rfl⟩)
  · intro hv
    obtain ⟨y, hy, hyv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
    rw [← SetLike.mem_coe, ← hJ] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hq : N0.mkQ v = N0.mkQ ((ℓ.factorial : A) • t) :=
      e.injective (by rw [hsmul, ← hyv, smul_eq_mul])
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hN0] at hq
    obtain ⟨c, hc, r, hr, hcr⟩ := Submodule.mem_sup.1 hq
    have hv' : v = (c + (ℓ.factorial : A) • t) + r := by
      rw [add_right_comm, hcr]; abel
    rw [hv', weightedLevel]
    exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (by rwa [pow_one])))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _
        (s3d_symbolTail_le_weighted_one U N ht))))) (Submodule.mem_sup_right hr)

/-- Paper: Complete Lemma A.3.3.5, p. 471. The precision-one layer is the factorial limit of the
classical quotient: for the classical presentation `V ⧸ (h V + relations) ≃+ Eo` with the
degree tails `J k` and a system `G` whose levels are `n! • J n`, there is an additive bijection
`Φ` from the precision-one layer onto `G.limit`, computed on representatives by the classical
evaluation `e ∘ mkQ`. -/
theorem s3d_layerOne_equiv {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (hN0 : N0 = hA • (⊤ : Submodule A V) ⊔ U.relations) (e : (V ⧸ N0) ≃+ Eo) (J : ℕ → Ideal Eo)
    (hJ : ∀ k, (fun v ↦ e (N0.mkQ v)) '' (U.symbolTail k : Set V) = (J k : Set Eo))
    (G : System Eo) (hG : ∀ n, G.level n = (n.factorial : Eo) • J n) :
    ∃ Φ : U.layer 1 →+ G.limit, Function.Bijective Φ ∧
      ∀ (z : U.layer 1) (v : ℕ → V),
        (∀ n, z.val n = (U.weightedLevel 1 (n+1) (n+1)).mkQ (v n)) →
        ∀ n, (Φ z).val n = Ideal.Quotient.mk (G.level n) (e (N0.mkQ (v n))) := by
  have hiff := s3d_mem_weightedLevel_one_iff U hN0 e J hJ
  have hC (n : ℕ) (v w : V)
      (h : (U.weightedLevel 1 (n+1) (n+1)).mkQ v = (U.weightedLevel 1 (n+1) (n+1)).mkQ w) :
      Ideal.Quotient.mk (G.level n) (e (N0.mkQ v)) =
        Ideal.Quotient.mk (G.level n) (e (N0.mkQ w)) := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
    rw [Ideal.Quotient.eq, ← map_sub e, ← map_sub N0.mkQ]
    exact G.anti (Nat.le_succ n) (by rw [hG]; exact (hiff _ _ _).1 h)
  choose lift hlift using fun n (c : V ⧸ U.weightedLevel 1 (n+1) (n+1)) ↦
    Submodule.mkQ_surjective _ c
  have hdesc (z : U.layer 1) (n : ℕ) :
      (U.weightedLevel 1 (n+1) (n+1)).mkQ (lift (n+1) (z.val (n+1))) = z.val n := by
    have h1 := hlift (n+1) (z.val (n+1))
    have h2 : Submodule.factor (U.weightedLevel_anti 1 (Nat.le_succ n)) (z.val (n+1)) = z.val n :=
      z.2 n
    generalize lift (n+1) (z.val (n+1)) = x at h1 ⊢
    rw [← h2, ← h1, Submodule.factor_mk]
  have hmem (z : U.layer 1) :
      (fun n ↦ Ideal.Quotient.mk (G.level n) (e (N0.mkQ (lift n (z.val n))))) ∈ G.limit := by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [System.step, Ideal.Quotient.factor_mk]
    exact hC n _ _ (by rw [hdesc, hlift])
  have hchar (z : U.layer 1) (v : ℕ → V)
      (hv : ∀ n, z.val n = (U.weightedLevel 1 (n+1) (n+1)).mkQ (v n)) (n : ℕ) :
      Ideal.Quotient.mk (G.level n) (e (N0.mkQ (lift n (z.val n)))) =
        Ideal.Quotient.mk (G.level n) (e (N0.mkQ (v n))) :=
    hC n _ _ (by rw [hlift, hv])
  let Φ : U.layer 1 →+ G.limit := AddMonoidHom.mk' (fun z ↦ ⟨_, hmem z⟩) fun z z' ↦
    Subtype.ext (funext fun n ↦ by
      have := hchar (z + z') (fun n ↦ lift n (z.val n) + lift n (z'.val n))
        (fun n ↦ by rw [map_add, hlift, hlift]; rfl) n
      refine this.trans ?_
      rw [map_add N0.mkQ, map_add e, map_add (Ideal.Quotient.mk _)]
      rfl)
  refine ⟨Φ, ⟨(injective_iff_map_eq_zero Φ).2 fun z hz ↦ ?_, fun y ↦ ?_⟩, hchar⟩
  · refine Subtype.ext (funext fun n ↦ ?_)
    have h0 : Ideal.Quotient.mk (G.level (n+1)) (e (N0.mkQ (lift (n+1) (z.val (n+1))))) = 0 :=
      congrArg (fun w : G.limit ↦ w.val (n+1)) hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hG, ← hiff] at h0
    rw [← hdesc z n, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 h0
  · choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (y.val (n+1))
    choose w hw using fun n ↦ Submodule.mkQ_surjective N0 (e.symm (a n))
    have hew (n : ℕ) : e (N0.mkQ (w n)) = a n := by rw [hw, e.apply_symm_apply]
    have hstep (n : ℕ) : Ideal.Quotient.mk (G.level (n+1)) (a n) =
        Ideal.Quotient.mk (G.level (n+1)) (a (n+1)) := by
      rw [ha n, ← G.compat y (Nat.le_succ (n+1)), ← ha (n+1), Ideal.Quotient.factor_mk]
    have hzmem : (fun n ↦ (U.weightedLevel 1 (n+1) (n+1)).mkQ (w n)) ∈ U.layer 1 := by
      intro n
      beta_reduce
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        hiff, map_sub, map_sub, hew, hew, ← hG]
      exact Ideal.Quotient.eq.1 (hstep n).symm
    refine ⟨⟨_, hzmem⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    refine (hchar ⟨_, hzmem⟩ w (fun _ ↦ rfl) n).trans ?_
    rw [hew, ← G.compat y (Nat.le_succ n), ← ha n, Ideal.Quotient.factor_mk]

/-- The classical evaluation is linear over the reduction of A. -/
private theorem s3d_classical_smul {Eo : Type*} [CommRing Eo] {N0 : Submodule A V}
    (e : (V ⧸ N0) ≃+ Eo) (φ : A →+* Eo) (Pν : (Fin U.arity → ℕ) → Eo)
    (he : ∀ ν (c : A), e (N0.mkQ (Finsupp.single ν c)) = φ c * Pν ν) (b : A) (v : V) :
    e (N0.mkQ (b • v)) = φ b * e (N0.mkQ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [smul_zero, map_zero, mul_zero]
  | add v w hv hw => simp only [smul_add, map_add, hv, hw, mul_add]
  | single ν c => rw [Finsupp.smul_single, smul_eq_mul, he, he, map_mul, mul_assoc]

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. The canonical specialization has kernel hM and
is onto the factorial PD completion. It evaluates every polynomial multiple of a mixed symbol. -/
theorem completed_special (_hr : U.RegularEquations) :
    let E := U.classicalEnvelope
    let F := pdSystem E.object.dividedPowers
    let red := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))
    ∃ ρ : M →+ F.limit, Function.Surjective ρ ∧ (∀ x, ρ x = 0 ↔ ∃ y, x = hA • y) ∧
      (∀ b : A, ∀ x, ρ (b • x) = F.of (red b) * ρ x) ∧
      ∀ ν, ρ (U.toCompleted (U.generator ν)) =
        F.of (∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i))) := by
  intro E F red
  obtain ⟨e, he, hfilt⟩ := relations_classical U _hr
  have hπ := exists_layerProjection U _hr 1
  rw [PNat.one_coe] at hπ
  obtain ⟨π, hπs, hπk, hπv⟩ := hπ
  obtain ⟨Φ, ⟨hΦi, hΦs⟩, hΦv⟩ := s3d_layerOne_equiv U rfl e _ hfilt F (fun _ ↦ rfl)
  have he' : ∀ ν (c : A), e ((hA • (⊤ : Submodule A V) ⊔ U.relations).mkQ (Finsupp.single ν c)) =
      red c * ∏ i, E.object.dividedPowers.dpow (ν i) (red (U.equation i)) := fun ν c ↦ he ν c
  refine ⟨Φ.comp π.toAddMonoidHom, hΦs.comp hπs, fun x ↦ ?_, fun b x ↦ ?_, fun ν ↦ ?_⟩
  · rw [AddMonoidHom.comp_apply, map_eq_zero_iff Φ hΦi, LinearMap.toAddMonoidHom_coe,
      ← LinearMap.mem_ker, hπk, pow_one]
    constructor
    · intro hx
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
    choose v hv using fun n ↦ Submodule.mkQ_surjective (U.weightedLevel 1 (n+1) (n+1)) ((π x).val n)
    refine Subtype.ext (funext fun n ↦ ?_)
    rw [hΦv (b • π x) (fun n ↦ b • v n) (fun n ↦ by rw [map_smul, hv]; rfl) n,
      s3d_classical_smul U e red _ he' b, map_mul]
    change _ = (F.of (red b)).val n * (Φ (π x)).val n
    rw [hΦv (π x) v (fun n ↦ (hv n).symm) n]
    rfl
  · have hg : U.generator ν = U.realize (Finsupp.single ν 1) := by
      rw [realize, Finsupp.linearCombination_single, one_smul]
    refine Subtype.ext (funext fun n ↦ ?_)
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hg, hΦv _ (fun _ ↦ Finsupp.single ν 1) (hπv _) n, he', map_one, one_mul]
    rfl

section

private theorem s3d_val_eq_zero_of_le (x : M) {n k : ℕ} (hnk : n ≤ k) (hx : x.val k = 0) :
    x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih => exact ih (by rw [← s3d_compat U x k, hx, map_zero])

private theorem s3d_exists_approx (x : M) (k : ℕ) :
    ∃ d : U.mixedSpan, (x - U.toCompleted d).val k = 0 := by
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val k)
  exact ⟨d, by rw [s3d_val_sub, ← hd]; exact sub_self _⟩

private theorem s3d_val_of_le (x : M) (d : U.mixedSpan) {i j : ℕ} (hij : i ≤ j)
    (h : x.val j = (U.level (j+1) (j+1)).mkQ d) : x.val i = (U.level (i+1) (i+1)).mkQ d := by
  have h1 : (x - U.toCompleted d).val j = 0 := by rw [s3d_val_sub, h]; exact sub_self _
  have h2 := s3d_val_eq_zero_of_le U _ hij h1
  rw [s3d_val_sub] at h2
  exact sub_eq_zero.1 h2

/-- An S-linear operator on D that is continuous for the diagonal precisions extends to
the two-precision limit. -/
private theorem s3d_exists_extension (δ : U.mixedSpan →ₗ[S] U.mixedSpan) (κ : ℕ → ℕ)
    (hκ : Monotone κ)
    (hest : ∀ n, ∀ x ∈ U.level (κ n + 1) (κ n + 1), δ x ∈ U.level (n+1) (n+1)) :
    ∃ F : M →ₗ[S] M, (∀ x, F (U.toCompleted x) = U.toCompleted (δ x)) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (F x).val n = 0 := by
  choose lift hlift using fun n (c : U.mixedSpan ⧸ U.level (n+1) (n+1)) ↦
    Submodule.mkQ_surjective _ c
  have hchar (x : M) (n : ℕ) (d : U.mixedSpan)
      (hd : x.val (κ n) = (U.level (κ n + 1) (κ n + 1)).mkQ d) :
      (U.level (n+1) (n+1)).mkQ (δ (lift (κ n) (x.val (κ n)))) =
        (U.level (n+1) (n+1)).mkQ (δ d) := by
    have h1 := (hlift (κ n) (x.val (κ n))).trans hd
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    exact hest n _ h1
  have hmem (x : M) : (fun n ↦ (U.level (n+1) (n+1)).mkQ (δ (lift (κ n) (x.val (κ n))))) ∈
      U.completedModule := by
    intro n
    beta_reduce
    have hd := s3d_val_of_le U x (lift (κ (n+1)) (x.val (κ (n+1)))) (hκ (Nat.le_succ n))
      (hlift _ _).symm
    rw [Submodule.factor_mk, hchar x n _ hd]
  refine ⟨{ toFun := fun x ↦ ⟨_, hmem x⟩, map_add' := fun x y ↦ ?_, map_smul' := fun c x ↦ ?_ },
    fun x ↦ Subtype.ext (funext fun n ↦ hchar _ n x rfl), fun n ↦ ⟨κ n, fun x hx ↦ ?_⟩⟩
  · refine Subtype.ext (funext fun n ↦ ?_)
    refine (hchar (x + y) n (lift (κ n) (x.val (κ n)) + lift (κ n) (y.val (κ n)))
      (by rw [map_add, hlift, hlift]; rfl)).trans ?_
    rw [map_add, map_add]
    rfl
  · refine Subtype.ext (funext fun n ↦ ?_)
    refine (hchar (c • x) n (c • lift (κ n) (x.val (κ n)))
      (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul, ← Submodule.mkQ_apply, hlift]; rfl)).trans ?_
    rw [map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
    rfl
  · refine (hchar x n 0 (by rw [hx]; exact (map_zero _).symm)).trans ?_
    rw [map_zero, map_zero]

/-- Continuous operators agreeing on the dense image of D agree. -/
private theorem s3d_ext_unique (F G : M →ₗ[S] M)
    (hFG : ∀ x, F (U.toCompleted x) = G (U.toCompleted x))
    (hF : ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (F x).val n = 0)
    (hG : ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (G x).val n = 0) : F = G := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨k1, hk1⟩ := hF n
  obtain ⟨k2, hk2⟩ := hG n
  obtain ⟨d, hd⟩ := s3d_exists_approx U x (max k1 k2)
  have e1 := hk1 _ (s3d_val_eq_zero_of_le U _ (le_max_left _ _) hd)
  have e2 := hk2 _ (s3d_val_eq_zero_of_le U _ (le_max_right _ _) hd)
  rw [map_sub, s3d_val_sub, sub_eq_zero] at e1 e2
  rw [e1, e2, hFG]

end

section

private theorem hk2_weighted_succ_le (m N : ℕ) : U.weighted (m+1) N ≤ U.weighted m N := by
  rw [weighted, weighted]
  refine sup_le ((s3d_smul_le_of_dvd (pow_dvd_pow hA (Nat.le_succ m)) _).trans le_sup_left)
    (iSup_le fun j ↦ ?_)
  by_cases hj : j.val < m
  · exact le_sup_of_le_right
      (le_iSup (fun t : Fin m ↦ hA ^ t.val • U.symbolTail (N - t.val)) ⟨j.val, hj⟩)
  · have hjm : j.val = m := by have := j.2; omega
    exact le_sup_of_le_left (by rw [hjm]; exact smul_mono_right _ le_top)

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. Raising the h-precision shrinks the weighted kernel
`weightedLevel`, so every layer reduces to the previous one. -/
theorem weightedLevel_succ_le (m ℓ N : ℕ) :
    U.weightedLevel (m+1) ℓ N ≤ U.weightedLevel m ℓ N := by
  rw [weightedLevel, weightedLevel]
  exact sup_le_sup (sup_le_sup (s3d_smul_le_of_dvd (pow_dvd_pow hA (Nat.le_succ m)) _)
    (smul_mono_right _ (hk2_weighted_succ_le U m N))) le_rfl

/-- Paper: Complete Lemma A.3.3.5, p. 471. The reduction `Mₘ₊₁ → Mₘ` of layers, given on each
component by the quotient map between the weighted levels
`V ⧸ weightedLevel (m+1) (n+1) (n+1) → V ⧸ weightedLevel m (n+1) (n+1)`. The layer index is
shifted by one in the limit statement `completedModule_equiv_layerLimit` so that only
positive h-precisions occur. -/
@[expose] def layerStep (m : ℕ) : U.layer (m+1) →ₗ[A] U.layer m where
  toFun x := ⟨fun n ↦ Submodule.factor (U.weightedLevel_succ_le m (n+1) (n+1)) (x.val n),
    fun n ↦ by
      beta_reduce
      rw [Submodule.factor_comp_apply, ← x.2 n, Submodule.factor_comp_apply]⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add _ (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n ↦ map_smul _ a (x.val n))

/-- Paper: Complete Lemma A.3.3.5, p. 471. The `n`-th component of the layer reduction is the
quotient map between the weighted levels at precision `(n+1, n+1)`. -/
theorem layerStep_val (m : ℕ) (x : U.layer (m+1)) (n : ℕ) :
    (U.layerStep m x).val n =
      Submodule.factor (U.weightedLevel_succ_le m (n+1) (n+1)) (x.val n) := by rfl

/-- Paper: Complete Lemma A.3.3.5, p. 471. The tower of positive-precision layers
`⋯ → Mₘ₊₂ → Mₘ₊₁ → ⋯ → M₁`, as a submodule of the product: families `f m ∈ Mₘ₊₁` with
`layerStep (m+1) (f (m+1)) = f m`. -/
@[expose] def layerLimit : Submodule A (∀ m : ℕ, U.layer (m+1)) where
  carrier := {f | ∀ m, U.layerStep (m+1) (f (m+1)) = f m}
  add_mem' hf hg m := by simp only [Pi.add_apply, map_add, hf m, hg m]
  zero_mem' m := by simp only [Pi.zero_apply, map_zero]
  smul_mem' a f hf m := by simp only [Pi.smul_apply, map_smul, hf m]

/-- Paper: Complete Lemma A.3.3.5, p. 471. Membership in the limit of the layer tower. -/
theorem mem_layerLimit_iff (f : ∀ m : ℕ, U.layer (m+1)) :
    f ∈ U.layerLimit ↔ ∀ m, U.layerStep (m+1) (f (m+1)) = f m := by rfl

section

private theorem exl314_realize_surjective : Function.Surjective U.realize := by
  rw [← LinearMap.range_eq_top, realize, Finsupp.range_linearCombination, eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ν, rfl⟩ := hx
    exact Submodule.subset_span ⟨ν, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul a x hx ihx => exact Submodule.smul_mem _ a ihx

private theorem exl314_tail_eq (N : ℕ) : U.tail N = (U.symbolTail N).map U.realize := by
  rw [tail, symbolTail, realize, Finsupp.span_image_eq_map_linearCombination]

/-- A symbol whose realization is small for the diagonal precision is small for the
weighted filtration. -/
private theorem exl314_mem_weightedLevel (hr : U.RegularEquations) (m n : ℕ) :
    ∃ k, ∀ v : V, U.realize v ∈ U.level (k+1) (k+1) →
      v ∈ U.weightedLevel (m+1) (n+1) (n+1) := by
  obtain ⟨k, hk⟩ := (U.weighted_cofinal m.succPNat).1 n.succPNat n.succPNat
  refine ⟨max m k, fun v hv ↦ ?_⟩
  have hv' := U.level_anti (show m+1 ≤ max m k + 1 by omega) (show (k : ℕ) ≤ max m k + 1 by omega) hv
  rw [level, exl314_tail_eq] at hv'
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv'
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
  obtain ⟨t, ht, rfl⟩ := hc
  obtain ⟨e, he⟩ := U.relations_mod hr m.succPNat
  have hs : U.realize (v - algebraMap S A (Masullo.ADII.d k) • t) ∈
      hA ^ (m+1) • (⊤ : Submodule A U.mixedSpan) := by
    rw [map_sub, map_smul, ← hab, add_sub_cancel_right]
    exact ha
  have h0 := (he (v - algebraMap S A (Masullo.ADII.d k) • t)).trans
    ((Submodule.Quotient.mk_eq_zero _).2 hs)
  rw [e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have h1 := hk (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ht))
  have h2 : v - algebraMap S A (Masullo.ADII.d k) • t ∈ U.weightedLevel (m+1) (n+1) (n+1) :=
    (sup_le_sup_right le_sup_left U.relations :
      hA ^ (m+1) • (⊤ : Submodule A V) ⊔ U.relations ≤ _) h0
  have h3 : algebraMap S A (Masullo.ADII.d k) • t ∈ U.weightedLevel (m+1) (n+1) (n+1) :=
    Submodule.mem_sup_left h1
  exact sub_add_cancel v (algebraMap S A (Masullo.ADII.d k) • t) ▸ add_mem h2 h3

private theorem exl314_weighted_anti (m : ℕ) {N N' : ℕ} (hN : N ≤ N') :
    U.weighted m N' ≤ U.weighted m N := by
  rw [weighted, weighted]
  exact sup_le_sup le_rfl (iSup_mono fun j ↦ smul_mono_right _
    (Finsupp.supported_mono fun _ hν ↦ (Nat.sub_le_sub_right hN _).trans hν))

/-- The weighted filtration at h-precision `k+1` refines the diagonal precision `k`. -/
private theorem exl314_realize_mem_level (hr : U.RegularEquations) (k : ℕ) :
    ∃ n, ∀ v ∈ U.weightedLevel (k+1) (n+1) (n+1), U.realize v ∈ U.level (k+1) (k+1) := by
  obtain ⟨ℓ, N, hG⟩ := (U.weighted_cofinal k.succPNat).2 k.succPNat
  refine ⟨max (ℓ : ℕ) N, fun v hv ↦ ?_⟩
  have hpow (a : V) (ha : a ∈ hA ^ (k+1) • (⊤ : Submodule A V)) :
      U.realize a ∈ U.level (k+1) (k+1) := by
    obtain ⟨b, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
    rw [map_smul, level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  rw [weightedLevel] at hv
  obtain ⟨y, hy, r, hrel, rfl⟩ := Submodule.mem_sup.1 hv
  have hr0 : U.realize r ∈ hA ^ (k+1) • (⊤ : Submodule A U.mixedSpan) := by
    obtain ⟨e, he⟩ := U.relations_mod hr k.succPNat
    have h0 := he r
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right hrel),
      map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hy' := hG (sup_le_sup le_rfl ((s3d_smul_le_of_dvd (Nat.cast_dvd_cast
    (Nat.factorial_dvd_factorial (show (ℓ : ℕ) ≤ max (ℓ : ℕ) N + 1 by omega))) _).trans
      (smul_mono_right _ (exl314_weighted_anti U _ (show (N : ℕ) ≤ max (ℓ : ℕ) N + 1 by omega)))) hy)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
  rw [map_add, map_add, map_smul]
  refine add_mem (add_mem (hpow a ha) ?_) (by rw [level]; exact Submodule.mem_sup_left hr0)
  rw [level, exl314_tail_eq]
  exact Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ⟨t, ht, rfl⟩)

private theorem exl314_exists_symbol (x : M) (k : ℕ) :
    ∃ v : V, x.val k = (U.level (k+1) (k+1)).mkQ (U.realize v) := by
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val k)
  obtain ⟨v, rfl⟩ := exl314_realize_surjective U d
  exact ⟨v, hd.symm⟩

private theorem exl314_layer_val_of_le {m : ℕ} (z : U.layer m) {n N : ℕ} (hn : n ≤ N) (v : V)
    (h : z.val N = (U.weightedLevel m (N+1) (N+1)).mkQ v) :
    z.val n = (U.weightedLevel m (n+1) (n+1)).mkQ v := by
  induction N, hn using Nat.le_induction with
  | base => exact h
  | succ N _ ih => exact ih (by rw [← z.2 N, h, Submodule.factor_mk])

private theorem exl314_limit_val_of_le (f : U.layerLimit) {m m' n N : ℕ} (hm : m ≤ m')
    (hn : n ≤ N) (v : V)
    (h : (f.val m').val N = (U.weightedLevel (m'+1) (N+1) (N+1)).mkQ v) :
    (f.val m).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v := by
  refine exl314_layer_val_of_le U _ hn v ?_
  induction m', hm using Nat.le_induction with
  | base => exact h
  | succ m' _ ih =>
    exact ih (by rw [← (U.mem_layerLimit_iff _).1 f.2 m', layerStep_val, h, Submodule.factor_mk])

/-- The comparison map, characterized on every representing free symbol. -/
private theorem exl314_exists_map (κ : ℕ → ℕ → ℕ)
    (hκ : ∀ m n, ∀ v : V, U.realize v ∈ U.level (κ m n + 1) (κ m n + 1) →
      v ∈ U.weightedLevel (m+1) (n+1) (n+1)) :
    ∃ e : M →ₗ[A] U.layerLimit, ∀ (x : M) (m n : ℕ) (v : V),
      x.val (κ m n) = (U.level (κ m n + 1) (κ m n + 1)).mkQ (U.realize v) →
      ((e x).val m).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v := by
  choose w hw using exl314_exists_symbol U
  have hchar (x : M) (m n : ℕ) (v : V)
      (hv : x.val (κ m n) = (U.level (κ m n + 1) (κ m n + 1)).mkQ (U.realize v)) :
      (U.weightedLevel (m+1) (n+1) (n+1)).mkQ (w x (κ m n)) =
        (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v := by
    have h1 := (hw x (κ m n)).symm.trans hv
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub] at h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact hκ m n _ h1
  have hcommon (x : M) (m n m' n' : ℕ) : ∃ v : V,
      (U.weightedLevel (m+1) (n+1) (n+1)).mkQ (w x (κ m n)) =
        (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v ∧
      (U.weightedLevel (m'+1) (n'+1) (n'+1)).mkQ (w x (κ m' n')) =
        (U.weightedLevel (m'+1) (n'+1) (n'+1)).mkQ v :=
    ⟨w x (max (κ m n) (κ m' n')),
      hchar x m n _ (s3d_val_of_le U x _ (le_max_left _ _) (hw x _)),
      hchar x m' n' _ (s3d_val_of_le U x _ (le_max_right _ _) (hw x _))⟩
  have hlayer (x : M) (m : ℕ) :
      (fun n ↦ (U.weightedLevel (m+1) (n+1) (n+1)).mkQ (w x (κ m n))) ∈ U.layer (m+1) := by
    intro n
    beta_reduce
    obtain ⟨v, h1, h2⟩ := hcommon x m (n+1) m n
    rw [h1, h2, Submodule.factor_mk]
  have hlim (x : M) : (fun m ↦ (⟨_, hlayer x m⟩ : U.layer (m+1))) ∈ U.layerLimit := by
    rw [mem_layerLimit_iff]
    refine fun m ↦ Subtype.ext (funext fun n ↦ ?_)
    rw [layerStep_val]
    obtain ⟨v, h1, h2⟩ := hcommon x (m+1) n m n
    exact ((congrArg _ h1).trans (Submodule.factor_mk _ _)).trans h2.symm
  refine ⟨{ toFun := fun x ↦ ⟨_, hlim x⟩, map_add' := fun x y ↦ ?_, map_smul' := fun a x ↦ ?_ },
    hchar⟩
  · refine Subtype.ext (funext fun m ↦ Subtype.ext (funext fun n ↦ ?_))
    refine (hchar (x + y) m n (w x (κ m n) + w y (κ m n)) ?_).trans (map_add _ _ _)
    rw [map_add, map_add, ← hw, ← hw]
    rfl
  · refine Subtype.ext (funext fun m ↦ Subtype.ext (funext fun n ↦ ?_))
    refine (hchar (a • x) m n (a • w x (κ m n)) ?_).trans (map_smul _ _ _)
    rw [map_smul, map_smul, ← hw]
    rfl

private theorem exl314_injective (hr : U.RegularEquations) (κ : ℕ → ℕ → ℕ) (e : M →ₗ[A] U.layerLimit)
    (he : ∀ (x : M) (m n : ℕ) (v : V),
      x.val (κ m n) = (U.level (κ m n + 1) (κ m n + 1)).mkQ (U.realize v) →
      ((e x).val m).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v) :
    Function.Injective e := by
  refine (injective_iff_map_eq_zero e).2 fun x hx ↦ Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨n, hn⟩ := exl314_realize_mem_level U hr k
  obtain ⟨v, hv⟩ := exl314_exists_symbol U x (max k (κ k n))
  have h1 := he x k n v (s3d_val_of_le U x _ (le_max_right _ _) hv)
  have h2 : ((e x).val k).val n = 0 := by rw [hx]; rfl
  rw [h2, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  rw [s3d_val_of_le U x _ (le_max_left _ _) hv, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).2 (hn v h1)

private theorem exl314_surjective (hr : U.RegularEquations) (κ : ℕ → ℕ → ℕ) (e : M →ₗ[A] U.layerLimit)
    (he : ∀ (x : M) (m n : ℕ) (v : V),
      x.val (κ m n) = (U.level (κ m n + 1) (κ m n + 1)).mkQ (U.realize v) →
      ((e x).val m).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v) :
    Function.Surjective e := by
  intro f
  choose u hu using exl314_realize_mem_level U hr
  choose w hw using fun m n ↦ Submodule.mkQ_surjective _ ((f.val m).val n)
  have hchar (k : ℕ) (v : V)
      (hv : (f.val k).val (u k) = (U.weightedLevel (k+1) (u k + 1) (u k + 1)).mkQ v) :
      (U.level (k+1) (k+1)).mkQ (U.realize (w k (u k))) =
        (U.level (k+1) (k+1)).mkQ (U.realize v) := by
    have h1 := (hw k (u k)).trans hv
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    exact hu k _ h1
  have hmem : (fun k ↦ (U.level (k+1) (k+1)).mkQ (U.realize (w k (u k)))) ∈
      U.completedModule := by
    intro k
    have h := (hw (k+1) (max (u k) (u (k+1)))).symm
    beta_reduce
    rw [hchar (k+1) _ (exl314_limit_val_of_le U f le_rfl (le_max_right _ _) _ h),
      hchar k _ (exl314_limit_val_of_le U f (Nat.le_succ k) (le_max_left _ _) _ h),
      Submodule.factor_mk]
  refine ⟨⟨_, hmem⟩, Subtype.ext (funext fun m ↦ Subtype.ext (funext fun n ↦ ?_))⟩
  have h := (hw (max m (κ m n)) (max n (u (κ m n)))).symm
  rw [exl314_limit_val_of_le U f (le_max_left _ _) (le_max_left _ _) _ h]
  exact he _ m n _ (hchar _ _
    (exl314_limit_val_of_le U f (le_max_right _ _) (le_max_right _ _) _ h))

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. The two-precision limit is the inverse limit of its
positive-precision layers. Under the identification the `m`-th component of `x` is the
projection to the layer `Mₘ₊₁`: once the diagonal residue `x.val k` of `x` is represented by
the image of a free symbol `v`, the component at weighted level `n` is the class of `v`. -/
theorem completedModule_equiv_layerLimit (_hr : U.RegularEquations) :
    ∃ e : M ≃ₗ[A] U.layerLimit, ∀ (x : M) (m n : ℕ), ∃ k, ∀ v : V,
      x.val k = (U.level (k+1) (k+1)).mkQ (U.realize v) →
      ((e x).val m).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v := by
  choose κ hκ using exl314_mem_weightedLevel U _hr
  obtain ⟨e, he⟩ := exl314_exists_map U κ hκ
  exact ⟨LinearEquiv.ofBijective e ⟨exl314_injective U _hr κ e he, exl314_surjective U _hr κ e he⟩,
    fun x m n ↦ ⟨κ m n, he x m n⟩⟩

/-- Paper: Complete Lemma A.3.3.5, p. 471. The identification of the two-precision limit with the
layer limit takes the image of a free symbol to its constant family of residues. -/
theorem completedModule_equiv_layerLimit_realize (_hr : U.RegularEquations) :
    ∃ e : M ≃ₗ[A] U.layerLimit, ∀ (v : V) (m n : ℕ),
      ((e (U.toCompleted (U.realize v))).val m).val n =
        (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v := by
  obtain ⟨e, he⟩ := U.completedModule_equiv_layerLimit _hr
  refine ⟨e, fun v m n ↦ ?_⟩
  obtain ⟨k, hk⟩ := he (U.toCompleted (U.realize v)) m n
  exact hk v rfl

end Presentation

/-! The next two sections restate, for a general toric polynomial presentation, the private
shift/λ-operation lemmas behind `Sec3b`'s `localPartial_power` (not exported by that module). -/

section
open TauCeti MvPolynomial PreLambdaStructure
variable {B : Type*} [CommRing B]

private def s3d_sweepNewton (a : ℕ → B) (n : ℕ) : B :=
  aeval a (lambdaAdamsPoly (n + 1))

private theorem s3d_sweepNewton_sub {a b : ℕ → B} {n : ℕ}
    (h : ∀ i < n, a i = b i) :
    s3d_sweepNewton a n - s3d_sweepNewton b n = (-1 : B) ^ (n + 1 + 1) * (n + 1 : ℕ) * (a n - b n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp only [s3d_sweepNewton, lambdaAdamsPoly_eq_sum (n + 1), map_add, map_sum, map_mul, map_pow,
      map_neg, map_one, map_natCast, aeval_X, Nat.add_sub_cancel]
    have hs : ∑ i ∈ Finset.Ico 1 (n + 1),
        (-1 : B) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (n + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (n + 1),
        (-1 : B) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (n + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hval := ih (n + 1 - i - 1) (by omega) (fun j hj => h j (by omega))
      rw [h _ (by omega), show n + 1 - i = (n + 1 - i - 1) + 1 by omega]
      rw [h _ (by omega), sub_self, mul_zero] at hval
      exact congrArg (_ * ·) (sub_eq_zero.mp hval)
    rw [hs]
    push_cast
    ring

private theorem s3d_sweepNewton_eq_before [IsAddTorsionFree B] {a b : ℕ → B} (n : ℕ)
    (h : ∀ i ≤ n, s3d_sweepNewton a i = s3d_sweepNewton b i) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd := s3d_sweepNewton_sub fun i hi => ih i hi fun j hj => h j (hj.trans hi.le)
    rw [h n le_rfl, sub_self, mul_sub, mul_assoc, mul_assoc] at hd
    have hu : IsUnit ((-1 : B) ^ (n + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero n) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hu.mul_left_cancel (sub_eq_zero.mp hd.symm))

private theorem s3d_sweepNewton_map {D : Type*} [CommRing D] (f : B →+* D) (v : ℕ → B) (n : ℕ) :
    s3d_sweepNewton (fun i => f (v i)) n = f (s3d_sweepNewton v n) :=
  (comp_aeval_apply v f.toIntAlgHom (lambdaAdamsPoly (n + 1))).symm

/-- A ring map into a torsion-free ring commuting with all Adams operations commutes with λ. -/
private theorem s3d_sweep_lambda_map_of_adams {D : Type*} [CommRing D] [IsAddTorsionFree D]
    (Λ : PreLambdaStructure B) (Λ' : PreLambdaStructure D) (f : B →+* D)
    (hf : ∀ n, n ≠ 0 → ∀ x, Λ'.adams n (f x) = f (Λ.adams n x)) (j : ℕ) (x : B) :
    Λ'.lambda j (f x) = f (Λ.lambda j x) := by
  cases j with
  | zero => rw [Λ'.lambda_zero, Λ.lambda_zero, map_one]
  | succ j =>
    apply s3d_sweepNewton_eq_before (a := fun i => Λ'.lambda (i + 1) (f x))
      (b := fun i => f (Λ.lambda (i + 1) x))
    intro n _
    rw [s3d_sweepNewton_map, s3d_sweepNewton, s3d_sweepNewton, ← Λ'.adams_eq_aeval_lambdaAdamsPoly,
      ← Λ.adams_eq_aeval_lambdaAdamsPoly, hf _ (Nat.succ_ne_zero n)]

private theorem s3d_sweep_addTorsionFree_of_flat (B : Type*) [CommRing B] [Algebra S B]
    [Module.Flat S B] : IsAddTorsionFree B := by
  refine ⟨fun {n} hn {x y} _ hxy => ?_⟩
  have hr : IsRegular (n : S) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hn)
  apply Module.Flat.isSMulRegular_of_isRegular (M := B) hr
  change (n : S) • x = (n : S) • y
  simpa only [Nat.cast_smul_eq_nsmul] using hxy

private theorem s3d_sweep_lambda_line_mul {T : Type*} [CommRing T] [IsAddTorsionFree T]
    (Λ : PreLambdaStructure T) (hΛ : Λ.IsSpecial) {q : T} (hq : Λ.IsLine q)
    (z : T) (n : ℕ) : Λ.lambda n (q * z) = q ^ n * Λ.lambda n z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp only [hn, Λ.lambda_zero, pow_zero, one_mul]
    have had (k : ℕ) (hk : k ≠ 0) : Λ.adams k (q * z) = q ^ k * Λ.adams k z := by
      rw [hΛ.adams_mul, hq.adams_eq_pow hk]
    have hs :
        (∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i (q * z) * Λ.adams (n - i) (q * z)) =
        q ^ n * ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i z * Λ.adams (n - i) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil := (Finset.mem_Ico.mp hi).2
      rw [ih i hil, had _ (by omega),
        show q ^ n = q ^ i * q ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hil.le]]
      ac_rfl
    have he := congrArg (q ^ n * ·) (Λ.adams_eq_sum n z)
    rw [← had n hn, mul_add, ← hs, Λ.adams_eq_sum n (q * z)] at he
    have hc := add_left_cancel he
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    have hs' : IsUnit ((-1 : T) ^ (n + 1)) := (isUnit_one.neg).pow _
    apply hs'.mul_left_cancel
    convert hc using 1 <;> simp only [nsmul_eq_mul] <;> ac_rfl

private theorem s3d_sweep_lambda_add_Icc {T : Type*} [CommRing T] (Λ : PreLambdaStructure T)
    (x z : T) (n : ℕ) :
    Λ.lambda n (x + z) =
      Λ.lambda n z + ∑ r ∈ Finset.Icc 1 n, Λ.lambda r x * Λ.lambda (n - r) z := by
  have hi : insert 0 (Finset.Icc 1 n) = Finset.range (n + 1) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have h0 : 0 ∉ Finset.Icc 1 n := fun hr ↦ Nat.not_succ_le_zero _ (Finset.mem_Icc.mp hr).1
  rw [Λ.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hi, Finset.sum_insert h0]
  simp only [Λ.lambda_zero, Nat.sub_zero, one_mul]
end

section Shift
open TauCeti PreLambdaStructure
open Masullo.ADII (jacksonShift)
variable {N : ℕ} {R : Type*} [CommRing R] [Algebra S R] (U : Presentation P[N] R)
local notation "L" => Localization (scalarDenoms P[N])
local notation "L'" => Localization (powerDenoms P[N])
local notation "ι" => algebraMap P[N] L
local notation "α" => algebraMap P[N] L'
local notation "hA" => algebraMap S P[N] h

private theorem s3d_shift_fix_closure (j : Fin N) (g : ℕ → S) (x : P[N])
    (hx : x ∈ Submonoid.closure (Set.range fun n : ℕ ↦ algebraMap S P[N] (g n))) :
    jacksonShift j x = x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact (jacksonShift j).commutes _
  | one => exact map_one _
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private theorem s3d_shift_scalarDenoms_le (j : Fin N) :
    scalarDenoms P[N] ≤ (scalarDenoms P[N]).comap (jacksonShift j).toRingHom := fun x hx ↦ by
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    s3d_shift_fix_closure j _ x hx]
  exact hx

private theorem s3d_shift_powerDenoms_le (j : Fin N) :
    powerDenoms P[N] ≤ (powerDenoms P[N]).comap (jacksonShift j).toRingHom := fun x hx ↦ by
  rw [Submonoid.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    s3d_shift_fix_closure j _ x hx]
  exact hx

/-- The Jackson shift on the scalar localization. -/
private def s3d_shiftL (j : Fin N) : L →+* L :=
  IsLocalization.map L (jacksonShift j).toRingHom (s3d_shift_scalarDenoms_le j)

/-- The Jackson shift on the power localization. -/
private def s3d_shiftL' (j : Fin N) : L' →+* L' :=
  IsLocalization.map L' (jacksonShift j).toRingHom (s3d_shift_powerDenoms_le j)

private theorem s3d_shiftL_alg (j : Fin N) (x : P[N]) : s3d_shiftL j (ι x) = ι (jacksonShift j x) :=
  IsLocalization.map_eq _ _

private theorem s3d_shiftL'_alg (j : Fin N) (x : P[N]) :
    s3d_shiftL' j (algebraMap P[N] L' x) = algebraMap P[N] L' (jacksonShift j x) :=
  IsLocalization.map_eq _ _

private theorem s3d_shiftL'_comp (j : Fin N) :
    (s3d_shiftL' j).comp (toPowerLocalization P[N]) = (toPowerLocalization P[N]).comp (s3d_shiftL j) := by
  apply IsLocalization.ringHom_ext (scalarDenoms P[N])
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, toPowerLocalization_numerator, s3d_shiftL_alg, s3d_shiftL'_alg]

/-- The Jackson derivative on the scalar localization is the scaled shift difference. -/
private theorem s3d_localPartial_difference (j : Fin N) (z : L) :
    ι (MvPolynomial.C h * MvPolynomial.X j) * localPartial j z = s3d_shiftL j z - z := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms P[N]) z
  dsimp only
  have hs : jacksonShift j (s : P[N]) = s := s3d_shift_fix_closure j _ _ s.2
  have hu : s3d_shiftL j (IsLocalization.mk' L (1 : P[N]) s) = IsLocalization.mk' L (1 : P[N]) s := by
    have h1 : ι (s : P[N]) * IsLocalization.mk' L (1 : P[N]) s = 1 :=
      (IsLocalization.mk'_spec' L (1 : P[N]) s).trans (map_one _)
    have h2 := congrArg (s3d_shiftL j) h1
    rw [map_mul, map_one, s3d_shiftL_alg, hs] at h2
    exact (IsUnit.mul_left_cancel (IsLocalization.map_units L s) (h2.trans h1.symm))
  have hz (q : P[N]) : IsLocalization.mk' L q s = ι q * IsLocalization.mk' L (1 : P[N]) s :=
    IsLocalization.mk'_eq_mul_mk'_one _ _
  rw [localPartial_fraction, hz (jacksonPolynomial j p), hz p, map_mul (s3d_shiftL j), hu, s3d_shiftL_alg,
    ← sub_mul, ← map_sub ι, ← Masullo.ADII.jacksonPolynomial_difference, map_mul ι, map_mul ι,
    map_mul ι, mul_assoc, mul_assoc, mul_assoc]

private theorem s3d_shift_X (j k : Fin N) :
    jacksonShift j (MvPolynomial.X k : P[N]) =
      if k = j then MvPolynomial.C Polynomial.X * MvPolynomial.X k else MvPolynomial.X k :=
  MvPolynomial.aeval_X _ _

private theorem s3d_shift_adams (hX : ∀ k : Fin N, U.lambda.IsLine (MvPolynomial.X k)) (j : Fin N)
    {n : ℕ} (hn : n ≠ 0) (x : P[N]) :
    jacksonShift j (U.lambda.adams n x) = U.lambda.adams n (jacksonShift j x) := by
  let Ψ := U.special.adamsRingHom hn
  have hΨ (y : P[N]) : Ψ y = U.lambda.adams n y := congrFun (U.special.coe_adamsRingHom hn) y
  have hq : Ψ (MvPolynomial.C Polynomial.X) = (MvPolynomial.C Polynomial.X : P[N]) ^ n :=
    (hΨ _).trans (U.adams_q n hn)
  have hx (k : Fin N) : Ψ (MvPolynomial.X k) = MvPolynomial.X k ^ n :=
    (hΨ _).trans ((hX k).adams_eq_pow hn)
  have he : (jacksonShift j).toRingHom.comp Ψ = Ψ.comp (jacksonShift j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · have hc : ((jacksonShift j).toRingHom.comp Ψ).comp MvPolynomial.C =
          (Ψ.comp (jacksonShift j).toRingHom).comp MvPolynomial.C := by
        apply Polynomial.ringHom_ext
        · intro z
          have hz : Polynomial.C z = (z : S) := map_intCast Polynomial.C z
          rw [hz, map_intCast, map_intCast]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hq,
            map_pow]
          rw [← MvPolynomial.algebraMap_eq, (jacksonShift j).commutes, MvPolynomial.algebraMap_eq,
            hq]
      exact DFunLike.congr_fun hc
    · intro k
      by_cases hk : k = j <;>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hx,
          map_pow, s3d_shift_X, hk, ite_true, ite_false, map_mul, hq, mul_pow]
  rw [← hΨ, ← hΨ]
  exact DFunLike.congr_fun he x

/-- The localization map is a λ-map into the power localization. -/
private def s3d_powerHom : PreLambdaHom U.lambda U.powerLambda where
  toRingHom := algebraMap P[N] L'
  map_lambda' n x := (U.powerLambda_spec.2 n x).symm

private theorem s3d_powerHom_apply (x : P[N]) : s3d_powerHom U x = algebraMap P[N] L' x := rfl

private theorem s3d_powerLocalization_torsionFree : IsAddTorsionFree L' :=
  s3d_sweep_addTorsionFree_of_flat L'

private theorem s3d_shiftL'_adams (hX : ∀ k : Fin N, U.lambda.IsLine (MvPolynomial.X k)) (j : Fin N)
    {n : ℕ} (hn : n ≠ 0) (z : L') :
    U.powerLambda.adams n (s3d_shiftL' j z) = s3d_shiftL' j (U.powerLambda.adams n z) := by
  let Ψ := U.powerLambda_spec.1.adamsRingHom hn
  have hΨ (y : L') : Ψ y = U.powerLambda.adams n y :=
    congrFun (U.powerLambda_spec.1.coe_adamsRingHom hn) y
  have he : Ψ.comp (s3d_shiftL' j) = (s3d_shiftL' j).comp Ψ := by
    apply IsLocalization.ringHom_ext (powerDenoms P[N])
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    rw [s3d_shiftL'_alg, hΨ, hΨ,
      ← s3d_powerHom_apply U (jacksonShift j x), ← (s3d_powerHom U).map_adams, ← s3d_powerHom_apply U x,
      ← (s3d_powerHom U).map_adams, s3d_powerHom_apply, s3d_powerHom_apply, s3d_shiftL'_alg, s3d_shift_adams U hX j hn]
  rw [← hΨ, ← hΨ]
  exact DFunLike.congr_fun he z

private theorem s3d_shiftL'_lambda (hX : ∀ k : Fin N, U.lambda.IsLine (MvPolynomial.X k)) (j : Fin N)
    (m : ℕ) (z : L') :
    U.powerLambda.lambda m (s3d_shiftL' j z) = s3d_shiftL' j (U.powerLambda.lambda m z) := by
  have := s3d_powerLocalization_torsionFree (N := N)
  exact s3d_sweep_lambda_map_of_adams U.powerLambda U.powerLambda (s3d_shiftL' j)
    (fun n hn x ↦ s3d_shiftL'_adams U hX j hn x) m z

private theorem s3d_sweep_qInt_ne_zero (n : ℕ) : qInt (n + 1) ≠ 0 := by
  intro hq
  have he : qInt (n + 1) * h = Polynomial.X ^ (n + 1) - 1 := by
    rw [h, Masullo.ADII.qInt_eq_sum, ← TauCeti.QCrys.qInteger_eq_sum,
      TauCeti.QCrys.qInteger_mul_sub_one]
  rw [hq, zero_mul, eq_comm, sub_eq_zero] at he
  have := congrArg (Polynomial.eval 2) he
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at this
  have h2 : (1 : ℤ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  omega

private theorem s3d_scalarDenoms_le_nonZeroDivisors :
    scalarDenoms P[N] ≤ nonZeroDivisors P[N] := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [MvPolynomial.algebraMap_eq, Ne, MvPolynomial.C_eq_zero]
  exact s3d_sweep_qInt_ne_zero n

private theorem s3d_scalarLocalization_isDomain : IsDomain L :=
  IsLocalization.isDomain_localization (s3d_scalarDenoms_le_nonZeroDivisors (N := N))

private theorem s3d_jackson_factor_ne_zero' (j : Fin N) :
    ι (MvPolynomial.C h * MvPolynomial.X j) ≠ 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hinj := IsLocalization.injective L (s3d_scalarDenoms_le_nonZeroDivisors (N := N))
  rw [Ne, ← map_zero ι, hinj.eq_iff]
  exact mul_ne_zero (fun he ↦ hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
    (MvPolynomial.X_ne_zero j)

private theorem s3d_shift_power (hX : ∀ k : Fin N, U.lambda.IsLine (MvPolynomial.X k)) (j : Fin N)
    (f : P[N]) (n : ℕ) :
    s3d_shiftL j (U.power n (ι f)) = U.power n (ι f) +
      ∑ r ∈ Finset.Icc 1 n, ι ((MvPolynomial.C h * MvPolynomial.X j) ^ r *
        U.lambda.lambda r (jacksonPolynomial j f)) * U.power (n - r) (ι f) := by
  have := s3d_powerLocalization_torsionFree (N := N)
  let u : L' := IsLocalization.mk' L' (1 : P[N]) ⟨hA, h_mem_powerDenoms P[N]⟩
  have hγ (k : ℕ) : toPowerLocalization P[N] (U.power k (ι f)) =
      α hA ^ k * U.powerLambda.lambda k (α f * u) := by
    rw [U.power_spec, Presentation.powerInL', toPowerLocalization_numerator]
  have hhu : α hA * u = 1 := (IsLocalization.mk'_spec' L' (1 : P[N]) _).trans (map_one _)
  have hσh : s3d_shiftL' j (α hA) = α hA := by rw [s3d_shiftL'_alg, (jacksonShift j).commutes]
  have hσu : s3d_shiftL' j u = u := by
    have h2 := congrArg (s3d_shiftL' j) hhu
    rw [map_mul, map_one, hσh] at h2
    exact (IsUnit.of_mul_eq_one _ hhu).mul_left_cancel (h2.trans hhu.symm)
  have hσf : jacksonShift j f = f + hA * (MvPolynomial.X j * jacksonPolynomial j f) := by
    rw [MvPolynomial.algebraMap_eq, ← mul_assoc, Masullo.ADII.jacksonPolynomial_difference,
      add_sub_cancel]
  have hσw : s3d_shiftL' j (α f * u) = α (MvPolynomial.X j * jacksonPolynomial j f) + α f * u := by
    rw [map_mul (s3d_shiftL' j), hσu, s3d_shiftL'_alg, hσf, map_add, map_mul α, map_mul α]
    linear_combination (α (MvPolynomial.X j) * α (jacksonPolynomial j f)) * hhu
  have hline : U.powerLambda.IsLine (α (MvPolynomial.X j)) := (s3d_powerHom U).map_isLine (hX j)
  have hlg (r : ℕ) : U.powerLambda.lambda r (α (MvPolynomial.X j * jacksonPolynomial j f)) =
      α (MvPolynomial.X j ^ r * U.lambda.lambda r (jacksonPolynomial j f)) := by
    rw [map_mul α, s3d_sweep_lambda_line_mul _ U.powerLambda_spec.1 hline, U.powerLambda_spec.2,
      map_mul, map_pow]
  apply U.localization_injective
  calc toPowerLocalization P[N] (s3d_shiftL j (U.power n (ι f)))
      = s3d_shiftL' j (toPowerLocalization P[N] (U.power n (ι f))) :=
        (RingHom.congr_fun (s3d_shiftL'_comp j) _).symm
    _ = α hA ^ n * U.powerLambda.lambda n (s3d_shiftL' j (α f * u)) := by
        rw [hγ, map_mul, map_pow, hσh, s3d_shiftL'_lambda U hX]
    _ = α hA ^ n * (U.powerLambda.lambda n (α f * u) + ∑ r ∈ Finset.Icc 1 n,
          U.powerLambda.lambda r (α (MvPolynomial.X j * jacksonPolynomial j f)) *
            U.powerLambda.lambda (n - r) (α f * u)) := by
        rw [hσw, s3d_sweep_lambda_add_Icc]
    _ = _ := by
        rw [map_add, map_sum, mul_add, hγ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrn := (Finset.mem_Icc.mp hr).2
        have hn : α hA ^ n = α hA ^ r * α hA ^ (n - r) := by
          rw [← pow_add, Nat.add_sub_of_le hrn]
        rw [map_mul (toPowerLocalization P[N]), hγ, toPowerLocalization_numerator, hlg, hn,
          ← MvPolynomial.algebraMap_eq]
        simp only [map_mul, map_pow]
        ring

private theorem s3d_localPartial_power (hX : ∀ k : Fin N, U.lambda.IsLine (MvPolynomial.X k))
    (j : Fin N) (f : P[N]) (n : ℕ) :
    localPartial j (U.power n (ι f)) =
      ∑ r ∈ Finset.Icc 1 n, ι ((MvPolynomial.C h * MvPolynomial.X j) ^ (r - 1) *
        U.lambda.lambda r (jacksonPolynomial j f)) * U.power (n - r) (ι f) := by
  have := s3d_scalarLocalization_isDomain (N := N)
  apply mul_left_cancel₀ (s3d_jackson_factor_ne_zero' j)
  rw [s3d_localPartial_difference, s3d_shift_power U hX, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : (MvPolynomial.C h * MvPolynomial.X j : P[N]) ^ r =
      (MvPolynomial.C h * MvPolynomial.X j) * (MvPolynomial.C h * MvPolynomial.X j) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1]
  rw [hr', mul_assoc, map_mul ι (MvPolynomial.C h * MvPolynomial.X j), mul_assoc]

end Shift

/-- Paper: Complete Proposition A.3.3.8, p. 473. A finite toric polynomial presentation with ordered
equations. Regularity is imposed explicitly on the results that use it. -/
structure PolynomialPresentation (R : Type*) [CommRing R] [Algebra S R] where
  vars : ℕ
  data : Presentation P[vars] R
  toric : ∀ j : Fin vars, data.lambda.IsLine (MvPolynomial.X j)

namespace PolynomialPresentation
variable {R : Type*} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]
local notation "M" => T.data.completedModule

/-- Paper: Complete Proposition A.3.3.8, p. 473. A polynomial enters the envelope through the
all-zero mixed symbol. -/
@[expose] def coeff (p : P) : M := T.data.toCompleted (p • T.data.generator (fun _ ↦ 0))

/-- Paper: Complete (A.3.3.17), p. 474. The ambient derivative on a corrected power of a chosen equation. -/
theorem partial_power (j : Fin T.vars) (i : Fin T.data.arity) (n : ℕ+) :
    let ι := algebraMap P (Localization (scalarDenoms P))
    let f := T.data.equation i
    localPartial j (T.data.power n (ι f)) =
      ∑ r ∈ Finset.Icc 1 (n : ℕ), ι ((MvPolynomial.C h * MvPolynomial.X j) ^ (r-1) *
        T.data.lambda.lambda r (jacksonPolynomial j f)) * T.data.power (n-r) (ι f) := by
  intro ι f
  exact s3d_localPartial_power T.data T.toric j f n

section

private theorem s3d_localPartial_mk' {n : ℕ} (j : Fin n) (p : P[n]) (s : scalarDenoms P[n]) :
    localPartial j (IsLocalization.mk' (Localization (scalarDenoms P[n])) p s) =
      IsLocalization.mk' _ (jacksonPolynomial j p) s :=
  localPartial_fraction j p s

private theorem s3d_localPartial_alg {n : ℕ} (j : Fin n) (p : P[n]) :
    localPartial j (algebraMap P[n] (Localization (scalarDenoms P[n])) p) =
      algebraMap P[n] _ (jacksonPolynomial j p) := by
  have h1 (q : P[n]) : algebraMap P[n] (Localization (scalarDenoms P[n])) q =
      IsLocalization.mk' (Localization (scalarDenoms P[n])) q (1 : scalarDenoms P[n]) :=
    (IsLocalization.mk'_one _ q).symm
  rw [h1, h1, s3d_localPartial_mk']

/-- The twisted Leibniz rule for the localized Jackson derivative. -/
private theorem s3d_localPartial_mul {n : ℕ} (j : Fin n) (y z : Localization (scalarDenoms P[n])) :
    localPartial j (y * z) = localPartial j y * z +
      (y + algebraMap P[n] _ (MvPolynomial.C h * MvPolynomial.X j) * localPartial j y) *
        localPartial j z := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms P[n]) y
  obtain ⟨⟨p', s'⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms P[n]) z
  dsimp only
  rw [← IsLocalization.mk'_mul, s3d_localPartial_mk', s3d_localPartial_mk', s3d_localPartial_mk',
    Masullo.ADII.jacksonPolynomial_mul]
  have hd := Masullo.ADII.jacksonPolynomial_difference j p
  rw [show Masullo.ADII.jacksonShift j p = p + MvPolynomial.C h * MvPolynomial.X j * jacksonPolynomial j p by
    rw [hd]; ring]
  have hm (x : P[n]) (t : scalarDenoms P[n]) : IsLocalization.mk' (Localization (scalarDenoms P[n])) x t =
      algebraMap P[n] _ x * IsLocalization.mk' _ (1 : P[n]) t :=
    IsLocalization.mk'_eq_mul_mk'_one _ _
  have hss : IsLocalization.mk' (Localization (scalarDenoms P[n])) (1 : P[n]) (s * s') =
      IsLocalization.mk' _ (1 : P[n]) s * IsLocalization.mk' _ (1 : P[n]) s' := by
    rw [← IsLocalization.mk'_mul, one_mul]
  rw [hm _ (s * s'), hss, hm (jacksonPolynomial j p) s, hm p' s', hm p s,
    hm (jacksonPolynomial j p') s']
  simp only [map_add, map_mul]
  ring

private theorem s3d_jackson_C {n : ℕ} (j : Fin n) (c : S) :
    jacksonPolynomial j (MvPolynomial.C c : P[n]) = 0 := by
  rw [← MvPolynomial.monomial_zero', show jacksonPolynomial j (MvPolynomial.monomial 0 c : P[n]) =
      qInt ((0 : Fin n →₀ ℕ) j) • MvPolynomial.monomial ((0 : Fin n →₀ ℕ) - Finsupp.single j 1) c from
    Finsupp.lsum_single S (fun d : Fin n →₀ ℕ =>
      qInt (d j) • MvPolynomial.monomial (d - Finsupp.single j 1)) 0 c]
  rw [Finsupp.zero_apply, show qInt 0 = 0 by
    rw [Masullo.ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty], zero_smul]

private theorem s3d_localPartial_scalar {n : ℕ} (j : Fin n) (k : ℕ)
    (y : Localization (scalarDenoms P[n])) :
    localPartial j (algebraMap P[n] _ (MvPolynomial.C h ^ k) * y) =
      algebraMap P[n] _ (MvPolynomial.C h ^ k) * localPartial j y := by
  rw [s3d_localPartial_mul, s3d_localPartial_alg, ← map_pow, s3d_jackson_C]
  simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add]

private theorem s3d_localPartial_poly {n : ℕ} (j : Fin n) (c : P[n])
    (y : Localization (scalarDenoms P[n])) :
    localPartial j (algebraMap P[n] _ c * y) =
      algebraMap P[n] _ (jacksonPolynomial j c) * y +
        algebraMap P[n] _ (c + MvPolynomial.C h * MvPolynomial.X j * jacksonPolynomial j c) *
          localPartial j y := by
  rw [s3d_localPartial_mul, s3d_localPartial_alg]
  simp only [map_add, map_mul]

/-- Weight filtration: `h^k` times a product of corrected powers over `s` has weight
`k + Σ μ`. -/
private def s3d_fil (s : Finset (Fin T.data.arity)) (w : ℕ) :
    Submodule P (Localization (scalarDenoms P)) :=
  Submodule.span P {y | ∃ (k : ℕ) (μ : Fin T.data.arity → ℕ), w ≤ k + ∑ i ∈ s, μ i ∧
    y = algebraMap P _ (MvPolynomial.C h ^ k) *
      ∏ i ∈ s, T.data.power (μ i) (algebraMap P _ (T.data.equation i))}

private theorem s3d_fil_mono (s : Finset (Fin T.data.arity)) {w w' : ℕ} (hw : w ≤ w') :
    s3d_fil T s w' ≤ s3d_fil T s w :=
  Submodule.span_mono fun _ ⟨k, μ, hk, hy⟩ ↦ ⟨k, μ, hw.trans hk, hy⟩

private theorem s3d_gen_mem (s : Finset (Fin T.data.arity)) {w : ℕ} (k : ℕ)
    (μ : Fin T.data.arity → ℕ) (hw : w ≤ k + ∑ i ∈ s, μ i) :
    algebraMap P _ (MvPolynomial.C h ^ k) *
      ∏ i ∈ s, T.data.power (μ i) (algebraMap P _ (T.data.equation i)) ∈ s3d_fil T s w :=
  Submodule.subset_span ⟨k, μ, hw, rfl⟩

private theorem s3d_mul_mem {s : Finset (Fin T.data.arity)} {a : Fin T.data.arity} (ha : a ∉ s)
    (p : P) (k b : ℕ) {w : ℕ} {z : Localization (scalarDenoms P)} (hz : z ∈ s3d_fil T s w) :
    algebraMap P _ p * (algebraMap P _ (MvPolynomial.C h ^ k) *
      T.data.power b (algebraMap P _ (T.data.equation a))) * z ∈
        s3d_fil T (insert a s) (k + b + w) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k', μ, hw, rfl⟩ := hz
    have hprod : ∏ i ∈ insert a s, T.data.power (Function.update μ a b i)
        (algebraMap P _ (T.data.equation i)) = T.data.power b (algebraMap P _ (T.data.equation a)) *
          ∏ i ∈ s, T.data.power (μ i) (algebraMap P _ (T.data.equation i)) := by
      rw [Finset.prod_insert ha, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    have hsum : ∑ i ∈ insert a s, Function.update μ a b i = b + ∑ i ∈ s, μ i := by
      rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    have hmem := s3d_gen_mem T (insert a s) (w := k + b + w) (k + k') (Function.update μ a b)
      (by rw [hsum]; omega)
    have := Submodule.smul_mem _ p hmem
    rw [Algebra.smul_def, hprod, pow_add, map_mul] at this
    convert this using 1
    ring
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private theorem s3d_scalar_mem {s : Finset (Fin T.data.arity)} (k : ℕ) {w : ℕ}
    {z : Localization (scalarDenoms P)} (hz : z ∈ s3d_fil T s w) :
    algebraMap P _ (MvPolynomial.C h ^ k) * z ∈ s3d_fil T s (w + k) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k', μ, hw, rfl⟩ := hz
    rw [← mul_assoc, ← map_mul, ← pow_add]
    exact s3d_gen_mem T s _ μ (by omega)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- Each product of corrected powers loses at most one unit of weight under the derivative. -/
private theorem s3d_partial_prod (j : Fin T.vars) (s : Finset (Fin T.data.arity))
    (μ : Fin T.data.arity → ℕ) :
    localPartial j (∏ i ∈ s, T.data.power (μ i) (algebraMap P _ (T.data.equation i))) ∈
      s3d_fil T s (∑ i ∈ s, μ i - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← map_one (algebraMap P (Localization (scalarDenoms P))),
      s3d_localPartial_alg, ← MvPolynomial.C_1, s3d_jackson_C, map_zero]
    exact zero_mem _
  | insert a s ha ih =>
    set ι := algebraMap P (Localization (scalarDenoms P))
    set Q := ∏ i ∈ s, T.data.power (μ i) (ι (T.data.equation i))
    have hQ : Q ∈ s3d_fil T s (∑ i ∈ s, μ i) := by
      have := s3d_gen_mem T s (w := ∑ i ∈ s, μ i) 0 μ (by omega)
      rwa [pow_zero, map_one, one_mul] at this
    rw [Finset.prod_insert ha, Finset.sum_insert ha, s3d_localPartial_mul]
    rcases Nat.eq_zero_or_pos (μ a) with h0 | hpos
    · have h1 : localPartial j (1 : Localization (scalarDenoms P)) = 0 := by
        rw [← map_one ι, s3d_localPartial_alg, ← MvPolynomial.C_1, s3d_jackson_C, map_zero]
      rw [h0, T.data.power_zero, h1]
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
      have := s3d_mul_mem T ha 1 0 0 ih
      rwa [pow_zero, map_one, one_mul, one_mul, T.data.power_zero, one_mul, zero_add,
        zero_add] at this
    · have hpp := partial_power T j a ⟨μ a, hpos⟩
      simp only [PNat.mk_coe] at hpp
      rw [hpp, add_mul]
      refine add_mem ?_ (add_mem ?_ ?_)
      · rw [Finset.sum_mul]
        refine Submodule.sum_mem _ fun r hr ↦ ?_
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
        have := s3d_mul_mem T ha (MvPolynomial.X j ^ (r-1) *
          T.data.lambda.lambda r (jacksonPolynomial j (T.data.equation a))) (r-1) (μ a - r) hQ
        exact s3d_fil_mono T _
          (show μ a + ∑ i ∈ s, μ i - 1 ≤ (r-1) + (μ a - r) + ∑ i ∈ s, μ i by omega)
          (by convert this using 1; simp only [map_mul, map_pow]; ring)
      · have := s3d_mul_mem T ha 1 0 (μ a) ih
        exact s3d_fil_mono T _
          (show μ a + ∑ i ∈ s, μ i - 1 ≤ 0 + μ a + (∑ i ∈ s, μ i - 1) by omega)
          (by convert this using 1; simp only [map_one, pow_zero]; ring)
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun r hr ↦ ?_
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
        have := s3d_mul_mem T ha (MvPolynomial.X j ^ r *
          T.data.lambda.lambda r (jacksonPolynomial j (T.data.equation a))) r (μ a - r) ih
        have hw := s3d_fil_mono T (insert a s)
          (show μ a + ∑ i ∈ s, μ i - 1 ≤ r + (μ a - r) + (∑ i ∈ s, μ i - 1) by omega) this
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        convert hw using 1
        simp only [map_mul, map_pow, Nat.add_sub_cancel]
        ring

end

section

/-- The derivative lowers the weight filtration of the full mixed span by at most one. -/
private theorem s3d_partial_fil (j : Fin T.vars) {w : ℕ} {x : Localization (scalarDenoms P)}
    (hx : x ∈ s3d_fil T Finset.univ w) : localPartial j x ∈ s3d_fil T Finset.univ (w - 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, μ, hw, rfl⟩ := hx
    rw [s3d_localPartial_scalar]
    exact s3d_fil_mono T _ (by omega) (s3d_scalar_mem T k (s3d_partial_prod T j Finset.univ μ))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x hx' hx =>
    rw [Algebra.smul_def, s3d_localPartial_poly, ← Algebra.smul_def, ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ _ (s3d_fil_mono T _ (Nat.sub_le w 1) hx'))
      (Submodule.smul_mem _ _ hx)

private theorem s3d_mixedSpan_le_fil : T.data.mixedSpan ≤ s3d_fil T Finset.univ 0 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨μ, rfl⟩
  have := s3d_gen_mem T Finset.univ (w := 0) 0 μ (Nat.zero_le _)
  rwa [pow_zero, map_one, one_mul] at this

private theorem s3d_fil_le_mixedSpan (w : ℕ) : s3d_fil T Finset.univ w ≤ T.data.mixedSpan := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, μ, -, rfl⟩
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. The Jackson operator carries the algebraic span into
itself. Its restriction is continuous for the two-precision neighborhoods. -/
theorem partial_mem (j : Fin T.vars) (x : T.data.mixedSpan) :
    localPartial j x.val ∈ T.data.mixedSpan :=
  s3d_fil_le_mixedSpan T _ (s3d_partial_fil T j (s3d_mixedSpan_le_fil T x.2))

section

private def s3d_delta (j : Fin T.vars) : T.data.mixedSpan →ₗ[S] T.data.mixedSpan where
  toFun x := ⟨localPartial j x.val, T.partial_mem j x⟩
  map_add' x y := Subtype.ext (map_add (localPartial j) x.val y.val)
  map_smul' c x := Subtype.ext (LinearMap.map_smul (localPartial j) c x.val)

private theorem s3d_delta_algebraMap_smul (j : Fin T.vars) (c : S) (y : T.data.mixedSpan) :
    s3d_delta T j (algebraMap S P c • y) = algebraMap S P c • s3d_delta T j y := by
  rw [algebraMap_smul, LinearMap.map_smul, algebraMap_smul]

private theorem s3d_qFactorial_dvd {n k : ℕ} (hnk : n ≤ k) : Masullo.ADII.d n ∣ Masullo.ADII.d k := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

private theorem s3d_tail_fil (N : ℕ) {t : T.data.mixedSpan} (ht : t ∈ T.data.tail N) :
    t.val ∈ s3d_fil T Finset.univ N := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨ν, hν, rfl⟩ := ht
    have := s3d_gen_mem T Finset.univ (w := N) 0 ν (by simpa using hν)
    rwa [pow_zero, map_one, one_mul] at this
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

private theorem s3d_fil_split {m N w : ℕ} (hw : m + N ≤ w) {z : T.data.mixedSpan}
    (hz : z.val ∈ s3d_fil T Finset.univ w) :
    z ∈ (algebraMap S P h) ^ m • (⊤ : Submodule P T.data.mixedSpan) ⊔ T.data.tail N := by
  have hle : s3d_fil T Finset.univ w ≤
      ((algebraMap S P h) ^ m • (⊤ : Submodule P T.data.mixedSpan) ⊔ T.data.tail N).map
        T.data.mixedSpan.subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, μ, hk, rfl⟩
    have hgen : algebraMap P (Localization (scalarDenoms P)) (MvPolynomial.C h ^ k) *
        ∏ i, T.data.power (μ i) (algebraMap P _ (T.data.equation i)) =
          T.data.mixedSpan.subtype ((algebraMap S P h) ^ k • T.data.generator μ) := by
      rw [map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rfl
    rw [SetLike.mem_coe, hgen]
    refine Submodule.mem_map_of_mem ?_
    by_cases hmk : m ≤ k
    · refine Submodule.mem_sup_left ?_
      rw [show (algebraMap S P h) ^ k = (algebraMap S P h) ^ m * (algebraMap S P h) ^ (k - m) by
        rw [← pow_add, Nat.add_sub_cancel' hmk], mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, ?_, rfl⟩))
      change N ≤ ∑ i, μ i
      omega
  obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 (hle hz)
  rwa [show y = z from Subtype.ext hyz] at hy

private theorem s3d_delta_level (j : Fin T.vars) (n : ℕ) (x : T.data.mixedSpan)
    (hx : x ∈ T.data.level (2*n+3) (2*n+3)) : s3d_delta T j x ∈ T.data.level (n+1) (n+1) := by
  rw [Presentation.level] at hx ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem ?_ ?_
  · obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
    rw [show (algebraMap S P h) ^ (2*n+3) • y = algebraMap S P (h ^ (2*n+3)) • y by rw [map_pow],
      s3d_delta_algebraMap_smul, map_pow]
    refine Submodule.mem_sup_left ?_
    rw [show (algebraMap S P h) ^ (2*n+3) =
        (algebraMap S P h) ^ (n+1) * (algebraMap S P h) ^ (n+2) by rw [← pow_add]; ring_nf, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hb
    rw [s3d_delta_algebraMap_smul]
    have hdt := s3d_fil_split T (m := n+1) (N := n+1) (w := 2*n+3-1) (z := s3d_delta T j t)
      (by omega) (by exact s3d_partial_fil T j (s3d_tail_fil T _ ht))
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hdt
    have hδ : s3d_delta T j t = u + v := huv.symm
    rw [hδ, smul_add]
    obtain ⟨c, hc⟩ := s3d_qFactorial_dvd (show n+1 ≤ 2*n+3 by omega)
    refine add_mem (Submodule.mem_sup_left (Submodule.smul_of_tower_mem _ _ hu))
      (Submodule.mem_sup_right ?_)
    rw [hc, map_mul, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hv)

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. Coordinate derivative on completed coefficients.
Continuity here is for all factorial and h precisions jointly. -/
theorem exists_partial (j : Fin T.vars) :
    ∃! D : M →ₗ[S] M,
      (∀ x : T.data.mixedSpan, D (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial j x.val, T.partial_mem j x⟩) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (D x).val n = 0 := by
  obtain ⟨F, hF, hFc⟩ := Presentation.s3d_exists_extension T.data (s3d_delta T j) (fun n ↦ 2*n+2)
    (fun _ _ h ↦ by dsimp only; omega) (fun n x hx ↦ s3d_delta_level T j n x hx)
  refine ⟨F, ⟨hF, hFc⟩, fun G ⟨hG, hGc⟩ ↦ ?_⟩
  exact Presentation.s3d_ext_unique T.data G F (fun x ↦ (hG x).trans (hF x).symm) hGc hFc

/-- Paper: Complete Proposition A.3.3.8, p. 473. Extension of the Jackson derivative to both completions. -/
def partialOp (j : Fin T.vars) : M →ₗ[S] M := (T.exists_partial j).exists.choose

/-- Paper: Complete Proposition A.3.3.8, p. 473. The chosen coordinate operator restricts to the localized
Jackson derivative on the algebraic span and is continuous for the two-precision neighbourhoods. -/
theorem partialOp_spec (j : Fin T.vars) :
    (∀ x : T.data.mixedSpan, T.partialOp j (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial j x.val, T.partial_mem j x⟩) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (T.partialOp j x).val n = 0 :=
  (T.exists_partial j).exists.choose_spec

section

private theorem s3d_jackson_commute {n : ℕ} (i j : Fin n) :
    Function.Commute (jacksonPolynomial i : P[n] →ₗ[S] P[n]) (jacksonPolynomial j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  intro a
  have hmon (k : Fin n) (m : Fin n →₀ ℕ) (c : S) :
      jacksonPolynomial k (MvPolynomial.monomial m c) =
        qInt (m k) • MvPolynomial.monomial (m - Finsupp.single k 1) c :=
    Finsupp.lsum_single S (fun d : Fin n →₀ ℕ =>
      qInt (d k) • MvPolynomial.monomial (d - Finsupp.single k 1)) m c
  induction a using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [hmon, LinearMap.map_smul, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero, smul_smul]
    rw [tsub_right_comm, mul_comm]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

private theorem s3d_localPartial_commute {n : ℕ} (i j : Fin n)
    (z : Localization (scalarDenoms P[n])) :
    localPartial i (localPartial j z) = localPartial j (localPartial i z) := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms P[n]) z
  have hf (k : Fin n) (p : P[n]) : localPartial k (IsLocalization.mk'
      (Localization (scalarDenoms P[n])) p s) = IsLocalization.mk' _ (jacksonPolynomial k p) s :=
    localPartial_fraction k p s
  rw [hf, hf, hf, hf, s3d_jackson_commute i j p]

private theorem s3d_partialOp_spec (j : Fin T.vars) :
    (∀ x : T.data.mixedSpan, T.partialOp j (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial j x.val, T.partial_mem j x⟩) ∧
      ∀ n, ∃ k, ∀ x : M, x.val k = 0 → (T.partialOp j x).val n = 0 :=
  (T.exists_partial j).exists.choose_spec

end

/-- Paper: Complete Proposition A.3.3.8, p. 473. Extension preserves commutation of the coordinate operators. -/
theorem partial_commute (i j : Fin T.vars) : Function.Commute (T.partialOp i) (T.partialOp j) := by
  intro x
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨hiD, hiC⟩ := s3d_partialOp_spec T i
  obtain ⟨hjD, hjC⟩ := s3d_partialOp_spec T j
  obtain ⟨k1, hk1⟩ := hiC n
  obtain ⟨k2, hk2⟩ := hjC k1
  obtain ⟨k3, hk3⟩ := hjC n
  obtain ⟨k4, hk4⟩ := hiC k3
  obtain ⟨d, hd⟩ := Presentation.s3d_exists_approx T.data x (max k2 k4)
  have e1 := hk1 _ (hk2 _ (Presentation.s3d_val_eq_zero_of_le T.data _ (le_max_left _ _) hd))
  have e2 := hk3 _ (hk4 _ (Presentation.s3d_val_eq_zero_of_le T.data _ (le_max_right _ _) hd))
  rw [map_sub, map_sub, Presentation.s3d_val_sub, sub_eq_zero] at e1 e2
  rw [e1, e2]
  simp only [hiD, hjD]
  exact congrArg (fun z ↦ (T.data.toCompleted z).val n)
    (Subtype.ext (s3d_localPartial_commute i j d.val))

/-- Paper: Complete Proposition A.3.3.8, p. 473. The completed envelope complex on all ambient exterior symbols. -/
@[expose] def complex := jacksonComplex T.partialOp T.partial_commute

section

open scoped TensorProduct in
/-- For a presentation of `S` itself, evaluation at `q = 1` separates the unit symbol from the
first two-precision neighbourhood. -/
private theorem s3d_unit_not_mem_level {A : Type*} [CommRing A] [Algebra S A]
    (U : Presentation A S) : U.generator (fun _ ↦ 0) ∉ U.level 1 1 := by
  let ev0 : A →+* ℤ := (Polynomial.evalRingHom (1 : ℤ)).comp U.ε.toRingHom
  have hev_h : ev0 (algebraMap S A h) = 0 := by
    change (Polynomial.evalRingHom (1 : ℤ)) (U.ε (algebraMap S A h)) = 0
    rw [AlgHom.commutes]
    change h.eval 1 = 0
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  have hev_eq (i : Fin U.arity) : ev0 (U.equation i) = 0 := by
    have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact (congrArg (Polynomial.evalRingHom (1 : ℤ)) (RingHom.mem_ker.mp hf)).trans (map_zero _)
  let ev := (Int.castRingHom ℚ).comp ev0
  have hker : hIdeal A ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [ev, RingHom.comp_apply, hev_h, map_zero]
  let hg : ∀ b ∈ hIdeal A, ev b = 0 := fun b hb ↦ RingHom.mem_ker.mp (hker hb)
  let g := Ideal.Quotient.lift (hIdeal A) ev hg
  have hg_mk (b : A) : g (Ideal.Quotient.mk (hIdeal A) b) = (ev0 b : ℚ) :=
    Ideal.Quotient.lift_mk (hIdeal A) ev hg
  let e := Algebra.TensorProduct.lift g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _)
  have heval (a : A ⧸ hIdeal A) (b : ℚ) : e (a ⊗ₜ[ℤ] b) = g a * b :=
    Algebra.TensorProduct.lift_tmul g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _) a b
  let ρ : Localization (scalarDenoms A) →+* ℚ :=
    e.toRingHom.comp ((specialize A).comp (algebraMap _ _))
  have hρ (b : A) : ρ (algebraMap A _ b) = (ev0 b : ℚ) := by
    change e (specialize A (algebraMap _ _ (algebraMap A _ b))) = _
    rw [specialize_numerator, heval, hg_mk, mul_one]
  have hgen (ν : Fin U.arity → ℕ) (hν : ν ≠ fun _ ↦ 0) : ρ (U.mixed ν) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      exact hν (funext hz)
    rw [Presentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    change e (specialize A (algebraMap _ _ (U.power (ν i) (algebraMap A _ (U.equation i))))) = 0
    rw [U.specialize_power _ hf, rationalGamma, map_mul, map_pow, heval, hg_mk, hev_eq,
      Int.cast_zero, mul_one, zero_pow hi, zero_mul]
  have hρmul (c : A) (x : Localization (scalarDenoms A)) : ρ (c • x) = (ev0 c : ℚ) * ρ x := by
    rw [Algebra.smul_def, map_mul, hρ]
  have htail : ∀ t ∈ U.tail 1, ρ t.val = 0 := by
    intro t ht
    rw [Presentation.tail] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨ν, hν, rfl⟩ := ht
      refine hgen ν ?_
      rintro rfl
      exact Nat.not_succ_le_zero 0
        (by simpa only [Set.mem_ofPred_eq, Finset.sum_const_zero] using hν)
    | zero => exact map_zero ρ
    | add x y _ _ hx hy => rw [Submodule.coe_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Submodule.coe_smul, hρmul, hx, mul_zero]
  intro hmem
  rw [Presentation.level] at hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  have h1 := congrArg (fun z : U.mixedSpan ↦ ρ z.val) hxy
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, hρmul, htail t ht, pow_one, hev_h,
    Int.cast_zero, zero_mul, mul_zero, add_zero] at h1
  have h2 : ρ (U.generator (fun _ ↦ 0)).val = 1 := by
    change ρ (U.mixed (fun _ ↦ 0)) = 1
    rw [U.mixed_zero, map_one]
  rw [h2] at h1
  exact zero_ne_one h1

private theorem s3d_coeff_one_ne_zero (T' : PolynomialPresentation S) : T'.coeff 1 ≠ 0 := by
  intro hre
  have hh := congrArg (fun x : T'.data.completedModule ↦ x.val 0) hre
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp hh
  rw [one_smul] at hmem
  exact s3d_unit_not_mem_level T'.data hmem

private theorem s3d_partialOp_coeff_X (j : Fin T.vars) :
    T.partialOp j (T.coeff (MvPolynomial.X j)) = T.coeff 1 := by
  have hX : jacksonPolynomial j (MvPolynomial.X j : P[T.vars]) = 1 := by
    have h1 : jacksonPolynomial j
        (MvPolynomial.monomial (Finsupp.single j 1) (1 : S) : P[T.vars]) =
        qInt ((Finsupp.single j 1 : Fin T.vars →₀ ℕ) j) •
          MvPolynomial.monomial ((Finsupp.single j 1 : Fin T.vars →₀ ℕ) - Finsupp.single j 1)
            (1 : S) :=
      Finsupp.lsum_single S (fun d : Fin T.vars →₀ ℕ =>
        qInt (d j) • MvPolynomial.monomial (d - Finsupp.single j 1)) (Finsupp.single j 1) 1
    rw [Finsupp.single_eq_same, tsub_self, Masullo.ADII.qInt_eq_sum, Finset.sum_range_one,
      pow_zero, one_smul, MvPolynomial.monomial_zero', MvPolynomial.C_1] at h1
    exact h1
  have hval : (T.data.generator (fun _ ↦ 0)).val = 1 := T.data.mixed_zero
  rw [coeff, coeff, (s3d_partialOp_spec T j).1]
  refine congrArg T.data.toCompleted (Subtype.ext ?_)
  dsimp only
  rw [Submodule.coe_smul, Submodule.coe_smul, hval, Algebra.smul_def, Algebra.smul_def, mul_one,
    mul_one, s3d_localPartial_alg, hX]

private theorem s3d_d_ne_zero (j : Fin T.vars) (hne : T.coeff 1 ≠ 0) : T.complex.d 0 1 ≠ 0 := by
  intro hd
  have h1 : T.complex.d 0 1 = ModuleCat.ofHom (Masullo.ADII.jacksonDifferential T.partialOp 0) :=
    CochainComplex.of_d
      (fun b => ModuleCat.of S ((Fin b ↪o Fin T.vars) → T.data.completedModule))
      (fun b => ModuleCat.ofHom (Masullo.ADII.jacksonDifferential T.partialOp b)) 0
  rw [h1] at hd
  have h2 : Masullo.ADII.jacksonDifferential T.partialOp 0 = 0 :=
    congrArg ModuleCat.Hom.hom hd
  let I : Fin (0+1) ↪o Fin T.vars := OrderEmbedding.ofStrictMono (fun _ ↦ j)
    (fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by have := a.isLt; have := b.isLt; omega))
  have h3 := congrFun (LinearMap.congr_fun h2 (fun _ ↦ T.coeff (MvPolynomial.X j))) I
  simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.zero_apply, Pi.zero_apply] at h3
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul] at h3
  exact hne ((s3d_partialOp_coeff_X T j).symm.trans h3)

private theorem s3d_line_exists : ∃ T' : PolynomialPresentation S, T'.vars = 1 ∧
    T'.data.RegularEquations ∧ ∃ j, T'.data.ε (MvPolynomial.X j) = 2 := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (0+1))
  obtain ⟨V, _, _⟩ := ADII.empty_setup
  let a : Fin 1 → MvPolynomial (Fin 0) S := fun _ ↦ 2
  let φ : MvPolynomial (Fin 0) S ≃ₐ[S] S := MvPolynomial.isEmptyAlgEquiv S (Fin 0)
  let ε : P[0+1] →ₐ[S] S := φ.toAlgHom.comp (Graph.augment a)
  have hker : RingHom.ker ε.toRingHom = Ideal.span (Set.range (Graph.equation a)) := by
    rw [← Graph.ker_augment a]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact map_eq_zero_iff φ φ.injective
  let U : Presentation P[0+1] S :=
    { lambda := Λ
      special := hs
      adams_q := fun _ hn ↦ hq.adams_eq_pow hn
      flat := inferInstance
      finiteType := inferInstance
      smooth := V.smooth
      ε := ε
      onto := fun s ↦ ⟨algebraMap S _ s, ε.commutes s⟩
      arity := 1
      equation := Graph.equation a
      generates := hker.symm }
  have h0 : Graph.augment a (MvPolynomial.X (Fin.natAdd 0 (0 : Fin 1))) = 2 :=
    (MvPolynomial.aeval_X _ _).trans (Fin.addCases_right _)
  refine ⟨⟨0+1, U, hline⟩, rfl, Graph.regular_equations a, Fin.natAdd 0 (0 : Fin 1), ?_⟩
  change φ (Graph.augment a (MvPolynomial.X (Fin.natAdd 0 (0 : Fin 1)))) = 2
  rw [h0, map_ofNat]

end

/-- Paper: Complete Example A.3.3.6, p. 472. The line with Y↦2 has a nonzero completed coefficient,
a nonconstant Jackson operator and a nonzero degree-zero differential. -/
theorem line_witness : ∃ T : PolynomialPresentation S, T.vars = 1 ∧ T.data.RegularEquations ∧
    (∃ j, T.data.ε (MvPolynomial.X j) = 2 ∧ T.partialOp j (T.coeff (MvPolynomial.X j)) =
      T.coeff 1) ∧ T.coeff 1 ≠ 0 ∧ T.complex.d 0 1 ≠ 0 := by
  obtain ⟨T, hv, hreg, j, hj⟩ := s3d_line_exists
  exact ⟨T, hv, hreg, ⟨j, hj, s3d_partialOp_coeff_X T j⟩, s3d_coeff_one_ne_zero T,
    s3d_d_ne_zero T j (s3d_coeff_one_ne_zero T)⟩

end PolynomialPresentation
end Masullo.ADI
