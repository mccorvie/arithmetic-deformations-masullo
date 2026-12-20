module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import StacksFrontier.RingTheory.Fitting.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Classification of finite modules over a PID by their Fitting ideals

The fraction field detects the free rank. After splitting off the free part,
evaluate the Fitting ideals of the torsion module at each ideal `I` by taking
the sum of `Fitt_j(M) * I ^ j`. The product formula of Stacks 07ZA makes
this invariant multiplicative on direct sums.

At `I = (p)^n` the exponent of `(p)` in the result is the sum of `min n e`
over the `p`-primary elementary divisors of exponents `e`. Taking second
differences recovers all positive exponents with their multiplicities.
This works without a divisibility ordering on the cyclic factors.
-/

public section
noncomputable section
namespace Masullo

open scoped TensorProduct

section
variable {R : Type} [CommRing R]
  {M P : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup P] [Module R P] [Module.Finite R P]

/-- Evaluate the Fitting ideals at I. On R/J this is I + J. -/
private def ble352_eval (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : Ideal R :=
  ⨆ j : ℕ, fittingIdeal (R := R) (M := M) j * I ^ j

private theorem ble352_congr (I : Ideal R) (e : M ≃ₗ[R] P) :
    ble352_eval I M = ble352_eval I P :=
  iSup_congr fun j => congrArg (· * I ^ j) (fittingIdeal_eq_of_linearEquiv e j)

private theorem ble352_prod (I : Ideal R) (M P : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup P] [Module R P] [Module.Finite R P] :
    ble352_eval I (M × P) = ble352_eval I M * ble352_eval I P := by
  have h := ((fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := M)).2.1 P).2
  simp only [ble352_eval, h, Finset.sum_mul]
  rw [Ideal.iSup_mul]
  simp only [Ideal.sum_eq_sup, Ideal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun n => Finset.sup_le fun k hk => ?_
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine le_iSup_of_le k (le_iSup_of_le (n - k) ?_)
    rw [mul_mul_mul_comm (fittingIdeal (R := R) (M := M) k) (I ^ k), ← pow_add,
      Nat.add_sub_of_le hkn]
  · refine iSup_le fun a => iSup_le fun b => le_iSup_of_le (a + b) ?_
    rw [mul_mul_mul_comm, ← pow_add]
    have ha : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    refine le_trans ?_ (Finset.le_sup ha)
    rw [Nat.add_sub_cancel_left]

private theorem ble352_cyclic (I J : Ideal R) : ble352_eval I (R ⧸ J) = J ⊔ I := by
  rw [ble352_eval]
  have hz : fittingIdeal (R := R) (M := R ⧸ J) ((0 : ℕ) : ℤ) = J :=
    (fittingIdeal_quotient_and_prod J J).1
  have ho : fittingIdeal (R := R) (M := R ⧸ J) ((1 : ℕ) : ℤ) = ⊤ := by
    apply (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := R ⧸ J)).1 1
    refine ⟨fun _ => 1, Submodule.eq_top_iff'.mpr ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : (1 : R ⧸ J) ∈ Submodule.span R (Set.range (fun _ : Fin 1 => (1 : R ⧸ J))) :=
      Submodule.subset_span ⟨0, rfl⟩
    simpa only [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq] using
      Submodule.smul_mem _ y h1
  apply le_antisymm
  · refine iSup_le fun j => ?_
    cases j with
    | zero => rw [hz, pow_zero, mul_one]; exact le_sup_left
    | succ j =>
      refine Ideal.mul_le_right.trans (le_trans ?_ le_sup_right)
      simpa only [pow_one] using Ideal.pow_le_pow_right (I := I) (Nat.succ_pos j)
  · refine sup_le (le_iSup_of_le 0 ?_) (le_iSup_of_le 1 ?_)
    · rw [hz, pow_zero, mul_one]
    · rw [ho, pow_one, Ideal.top_mul]

private theorem ble352_pi (I : Ideal R) (ι : Type) [Fintype ι] (J : ι → Ideal R) :
    ble352_eval I (∀ i, R ⧸ J i) = ∏ i, (J i ⊔ I) := by
  revert J
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ J : ι → Ideal R,
    ble352_eval I (∀ i, R ⧸ J i) = ∏ i, (J i ⊔ I)) ?_ ?_ ?_ ι
  · intro α β _ e ih J
    let : Fintype α := .ofEquiv β e.symm
    rw [← ble352_congr I (LinearEquiv.piCongrLeft R (fun i => R ⧸ J i) e), ih]
    exact e.prod_comp (fun i => J i ⊔ I)
  · intro J
    rw [Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top]
    refine top_unique (le_iSup_of_le 0 ?_)
    rw [pow_zero, mul_one]
    exact ge_of_eq ((fittingIdeal_basic_properties.{0,0,0,0}
      (R := R) (M := ∀ i, R ⧸ J i)).1 0 ⟨0, Subsingleton.elim _ _⟩)
  · intro α _ ih J
    rw [ble352_congr I (LinearEquiv.piOptionEquivProd R), ble352_prod,
      ble352_cyclic, ih, Fintype.prod_option]

end

section
open scoped Classical
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Discard the zero factors in the Smith decomposition. -/
private theorem ble352_restrict {ι : Type} (J : ι → Ideal R) (p : ι → Prop)
    (h : ∀ i, ¬p i → J i = ⊤) :
    Nonempty ((∀ i, R ⧸ J i) ≃ₗ[R] (∀ i : Subtype p, R ⧸ J i.val)) := by
  let f : (∀ i, R ⧸ J i) →ₗ[R] (∀ i : Subtype p, R ⧸ J i.val) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y he
    funext i
    by_cases hi : p i
    · exact congrFun he ⟨i, hi⟩
    · have : Subsingleton (R ⧸ J i) := Submodule.Quotient.subsingleton_iff.mpr (h i hi)
      exact Subsingleton.elim _ _
  · intro y
    refine ⟨fun i => if hi : p i then y ⟨i, hi⟩ else 0, ?_⟩
    funext i
    exact dite_eq_left i.property

/-- A prime ideal together with a positive exponent labels a nonzero cyclic factor. -/
private def ble352_good (d : Ideal R × ℕ) : Prop :=
  0 < d.2 ∧ ∃ p : R, Irreducible p ∧ d.1 = Ideal.span {p}

private theorem ble352_decompose {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsTorsion R M) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Ideal R × ℕ), (∀ i, ble352_good (d i)) ∧
      Nonempty (M ≃ₗ[R] (∀ i, R ⧸ ((d i).1 ^ (d i).2))) := by
  obtain ⟨ι, _, p, hp, e, ⟨u⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  let J (i : ι) : Ideal R := Ideal.span {p i} ^ e i
  let v : M ≃ₗ[R] (∀ i, R ⧸ J i) := u ≪≫ₗ DirectSum.linearEquivFunOnFintype R ι _ ≪≫ₗ
    LinearEquiv.piCongrRight (fun i => Submodule.quotEquivOfEq _ (J i)
      ((Ideal.span_singleton_pow (p i) (e i)).symm))
  obtain ⟨w⟩ := ble352_restrict J (fun i => 0 < e i) (fun i hi => by
    dsimp only [J]
    rw [Nat.eq_zero_of_not_pos hi, pow_zero, Ideal.one_eq_top])
  exact ⟨{i // 0 < e i}, inferInstance, fun i => (Ideal.span {p i.val}, e i.val),
    fun i => ⟨i.property, p i.val, hp _, rfl⟩, ⟨v.trans w⟩⟩

/-- Contribution of one elementary divisor to the exponent at the ideal I. -/
private def ble352_weight (I : Ideal R) (n : ℕ) (d : Ideal R × ℕ) :=
  if d.1 = I then min n d.2 else 0

private theorem ble352_power (p : R) (hp : Irreducible p) (n : ℕ)
    (d : Ideal R × ℕ) (hd : ble352_good d) :
    d.1 ^ d.2 ⊔ Ideal.span {p} ^ n = Ideal.span {p} ^ ble352_weight (Ideal.span {p}) n d := by
  rw [ble352_weight]
  split
  next h =>
    rw [h]
    rcases le_total n d.2 with h' | h'
    · rw [min_eq_left h', sup_eq_right.mpr (Ideal.pow_le_pow_right h')]
    · rw [min_eq_right h', sup_eq_left.mpr (Ideal.pow_le_pow_right h')]
  next h =>
    rw [pow_zero, Ideal.one_eq_top]
    apply Ideal.pow_sup_pow_eq_top
    obtain ⟨q, hq, hq'⟩ := hd.2
    rw [hq', Ideal.sup_eq_top_iff_isCoprime]
    exact (hq.isCoprime_or_dvd p).resolve_right fun hdvd =>
      h (hq'.trans (Ideal.span_singleton_eq_span_singleton.mpr (hq.associated_of_dvd hp hdvd)))

private theorem ble352_pow_inj (p : R) (hp : Irreducible p) {a b : ℕ}
    (he : Ideal.span {p} ^ a = Ideal.span {p} ^ b) : a = b := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at he
  exact le_antisymm ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
    (Ideal.span_singleton_le_span_singleton.mp he.ge))
    ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
    (Ideal.span_singleton_le_span_singleton.mp he.le))

private theorem ble352_weights {ι : Type} [Fintype ι] (d : ι → Ideal R × ℕ)
    (hd : ∀ i, ble352_good (d i)) (p : R) (hp : Irreducible p) (n : ℕ) :
    ble352_eval (Ideal.span {p} ^ n) (∀ i, R ⧸ ((d i).1 ^ (d i).2)) =
      Ideal.span {p} ^ (∑ i, ble352_weight (Ideal.span {p}) n (d i)) := by
  rw [ble352_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => ble352_power p hp n (d i) (hd i)

/-- A second difference counts summands with a specified positive exponent. -/
private theorem ble352_count {ι : Type} [Fintype ι] (d : ι → Ideal R × ℕ)
    (I : Ideal R) (k : ℕ) :
    Fintype.card {i // d i = (I, k + 1)} +
      (∑ i, ble352_weight I k (d i)) + (∑ i, ble352_weight I (k + 2) (d i)) =
      (∑ i, ble352_weight I (k + 1) (d i)) + (∑ i, ble352_weight I (k + 1) (d i)) := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (d i).1 = I
  · simp only [ble352_weight, Prod.ext_iff, hi, true_and, ite_true]
    split <;> omega
  · simp only [ble352_weight, Prod.ext_iff, hi, false_and, ite_false, add_zero]

/-- All multiplicities agree, with associates identified by their principal ideal. -/
private theorem ble352_match {ι κ : Type} [Fintype ι] [Fintype κ]
    (d : ι → Ideal R × ℕ) (e : κ → Ideal R × ℕ)
    (hd : ∀ i, ble352_good (d i)) (he : ∀ i, ble352_good (e i))
    (h : ∀ I : Ideal R, ble352_eval I (∀ i, R ⧸ ((d i).1 ^ (d i).2)) =
      ble352_eval I (∀ i, R ⧸ ((e i).1 ^ (e i).2))) (z : Ideal R × ℕ) :
    Fintype.card {i // d i = z} = Fintype.card {i // e i = z} := by
  by_cases hz : ble352_good z
  · rcases z with ⟨I, _ | k⟩
    · exact (lt_irrefl 0 hz.1).elim
    obtain ⟨p, hp, hI⟩ := hz.2
    dsimp only at hI
    subst I
    have H (n : ℕ) : (∑ i, ble352_weight (Ideal.span {p}) n (d i)) =
        ∑ i, ble352_weight (Ideal.span {p}) n (e i) := by
      apply ble352_pow_inj p hp
      rw [← ble352_weights d hd p hp, ← ble352_weights e he p hp, h]
    have a := ble352_count d (Ideal.span {p}) k
    rw [H, H, H] at a
    exact Nat.add_right_cancel (Nat.add_right_cancel (a.trans (ble352_count e _ k).symm))
  · have left : IsEmpty {i // d i = z} := ⟨fun i => hz (i.property ▸ hd i.val)⟩
    have right : IsEmpty {i // e i = z} := ⟨fun i => hz (i.property ▸ he i.val)⟩
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]

/-- Classification of finite torsion modules over a PID by all the Fitting ideals. -/
private theorem ble352_torsion (M P : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup P] [Module R P] [Module.Finite R P]
    (hM : Module.IsTorsion R M) (hP : Module.IsTorsion R P)
    (hfit : ∀ k : ℕ, fittingIdeal (R := R) (M := M) k =
      fittingIdeal (R := R) (M := P) k) : Nonempty (M ≃ₗ[R] P) := by
  obtain ⟨ι, _, d, hd, ⟨u⟩⟩ := ble352_decompose hM
  obtain ⟨κ, _, e, he, ⟨v⟩⟩ := ble352_decompose hP
  have h (I : Ideal R) : ble352_eval I (∀ i, R ⧸ ((d i).1 ^ (d i).2)) =
      ble352_eval I (∀ i, R ⧸ ((e i).1 ^ (e i).2)) := by
    rw [← ble352_congr I u, ← ble352_congr I v]
    exact iSup_congr fun j => congrArg (· * I ^ j) (hfit j)
  let f (z : Ideal R × ℕ) := Fintype.equivOfCardEq (ble352_match d e hd he h z)
  let g : ι ≃ κ := Equiv.ofFiberEquiv (f := d) (g := e) f
  have hg (i : ι) : e (g i) = d i := Equiv.ofFiberEquiv_map f i
  refine ⟨u ≪≫ₗ ?_ ≪≫ₗ (LinearEquiv.piCongrLeft R (fun j => R ⧸ ((e j).1 ^ (e j).2)) g)
    ≪≫ₗ v.symm⟩
  exact LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (by rw [hg i])

end

section
open Submodule
variable {R : Type} [CommRing R] [IsDomain R]
  {M P : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup P] [Module R P] [Module.Finite R P]

/-- Over the fraction field the first full Fitting ideal detects the rank. -/
private theorem ble352_rankTest (R M : Type) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (k : ℕ) :
    Ideal.map (algebraMap R (FractionRing R)) (fittingIdeal (R := R) (M := M) k) = ⊤ ↔
      Module.finrank R M ≤ k := by
  let K := FractionRing R
  let V := K ⊗[R] M
  have he : Module.finrank K V = Module.finrank R M := (TensorProduct.isBaseChange R M K).finrank_eq
  let v := (Module.finBasis K V).equivFun
  rw [← (fittingIdeal_basic_properties.{0,0,0,0} (R := R) (M := M)).2.2.1 K k,
    fittingIdeal_eq_of_linearEquiv v k, fittingIdeal_fin_eq_bot_or_top, he]
  simp only [Int.ofNat_lt, ite_eq_right_iff, bot_ne_top, imp_false, not_lt]

private theorem ble352_split [IsPrincipalIdealRing R]
    (n : ℕ) (hn : Module.finrank R M = n) :
    Nonempty (M ≃ₗ[R] (torsion R M × (Fin n → R))) := by
  let T := torsion R M
  have : Module.Free R (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  have ht : Module.finrank R (M ⧸ T) = n :=
    (finrank_quotient_eq_of_le_torsion (le_refl (torsion R M))).trans hn
  let b := (Module.finBasis R (M ⧸ T)).reindex (finCongr ht)
  refine ⟨(lequivProdOfRightSplitExact T.injective_subtype ?_ hf).symm.trans
    ((LinearEquiv.refl R T).prodCongr b.equivFun)⟩
  rw [range_subtype, ker_mkQ]

/-- Finite modules over a principal ideal domain with equal Fitting ideals
in every nonnegative degree are isomorphic. -/
theorem nonempty_linearEquiv_of_fittingIdeal_eq [IsPrincipalIdealRing R]
    (hfit : ∀ k : ℕ, fittingIdeal (R := R) (M := M) k =
      fittingIdeal (R := R) (M := P) k) : Nonempty (M ≃ₗ[R] P) := by
  have hr (k : ℕ) : Module.finrank R M ≤ k ↔ Module.finrank R P ≤ k := by
    rw [← ble352_rankTest R M, ← ble352_rankTest R P, hfit]
  have he := le_antisymm ((hr _).mpr le_rfl) ((hr _).mp le_rfl)
  let n := Module.finrank R P
  obtain ⟨e⟩ := ble352_split (R := R) (M := M) n he
  obtain ⟨f⟩ := ble352_split (R := R) (M := P) n rfl
  have shift (k : ℕ) : fittingIdeal (R := R) (M := torsion R M) k =
      fittingIdeal (R := R) (M := torsion R P) k := by
    rw [← fittingIdeal_prod_fin_free n,
      ← fittingIdeal_prod_fin_free (M := torsion R P) n,
      ← Nat.cast_add, ← fittingIdeal_eq_of_linearEquiv e, ← fittingIdeal_eq_of_linearEquiv f, hfit]
  obtain ⟨t⟩ := ble352_torsion _ _ torsion_isTorsion torsion_isTorsion shift
  exact ⟨e.trans ((t.prodCongr (LinearEquiv.refl R _)).trans f.symm)⟩

end

end Masullo
