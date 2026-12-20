module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Product
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Cover_Imports

/-! Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
In the generic calculation all other divisors are units. After localizing the
coefficients, the fraction algebra is the power cover of the chart generated
by the variables and the equations with Adams coefficients divided by dₙ.
Descent along this cover commutes with the final base change. -/

noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open CategoryTheory AlgebraicTopology Masullo.ADIV Masullo.ADIV.AllOrders
variable {A : Type} [CommRing A] {G : Prism A}
section

variable (N : Normalized G) (σ : Type) (p : Nat.Primes)
local notation "P" => MvPolynomial σ A
local notation "L" => Localization (Algebra.algebraMapSubmonoid P N.denoms)
local notation "T" => Localization (Algebra.algebraMapSubmonoid P (N.primeDenoms p))

private theorem polyPsi_comp (r s : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) (x : P) :
    polyPsi G σ r hr (polyPsi G σ s hs x) =
      polyPsi G σ (r*s) (mul_ne_zero hr hs) x := by
  have h : (polyPsi G σ r hr).comp (polyPsi G σ s hs) =
      polyPsi G σ (r*s) (mul_ne_zero hr hs) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [← MvPolynomial.algebraMap_eq, RingHom.comp_apply, polyPsi_C, polyPsi_C, polyPsi_C,
        G.psi_apply, G.psi_apply, G.psi_apply, G.special.adams_adams]
    · rw [RingHom.comp_apply, polyPsi_X, map_pow, polyPsi_X, polyPsi_X, pow_mul]
  exact RingHom.congr_fun h x

private def iteratePrime : ℕ → T →+* L
  | 0 => (primeInclude N σ p).toRingHom
  | i+1 => (iteratePrime i).comp (primePhi N σ p)

private theorem iteratePrime_poly (i : ℕ) (x : P) :
    iteratePrime N σ p i (algebraMap P T x) =
      algebraMap P L (polyPsi G σ (p.val ^ i) (pow_ne_zero i p.property.ne_zero) x) := by
  induction i generalizing x with
  | zero =>
    have h : polyPsi G σ 1 one_ne_zero = RingHom.id P := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
      · rw [← MvPolynomial.algebraMap_eq, polyPsi_C, G.psi_apply, TauCeti.PreLambdaStructure.adams_one,
          AddMonoidHom.id_apply, RingHom.id_apply]
      · rw [polyPsi_X, pow_one, RingHom.id_apply]
    simp only [pow_zero, h, RingHom.id_apply, iteratePrime]
    exact (primeInclude N σ p).commutes x
  | succ i ih =>
    rw [iteratePrime, RingHom.comp_apply, primePhi_algebraMap, ih, polyPsi_comp]
    simp only [pow_succ]

private theorem divisor_unit (m : ℕ) (hm : 1 < m) : IsUnit (algebraMap A L (N.d m)) := by
  rw [IsScalarTower.algebraMap_apply A P L]
  exact IsLocalization.map_units L (⟨_, _, Submonoid.subset_closure (Or.inr ⟨m, hm, rfl⟩),
    rfl⟩ : Algebra.algebraMapSubmonoid P N.denoms)

private theorem replace_denominator (U : Subalgebra P L) {a b : A} (hab : a ∈ Ideal.span {b})
    {z u : L} (hu : algebraMap A L a * z = u) (hz : z ∈ U) :
    ∃ w ∈ U, algebraMap A L b * w = u := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hab
  have hc : algebraMap A L c ∈ U := by
    rw [IsScalarTower.algebraMap_apply A P L]
    exact U.algebraMap_mem _
  rw [map_mul, mul_assoc] at hu
  exact ⟨_, U.mul_mem hc hz, hu⟩

private theorem iteratePrime_iff (i : ℕ) (x : P) (U : Subalgebra P L) :
    iteratePrime N σ p i (primeFraction N σ p x) ∈ U ↔
    ∃ w ∈ U, algebraMap A L (N.d (p.val ^ (i+1))) * w =
      algebraMap P L (psiNat G σ (p.val ^ (i+1)) x) := by
  let a := G.psi (p.val ^ i) (pow_ne_zero i p.property.ne_zero) (N.d p.val)
  let b := N.d (p.val ^ (i+1))
  have ht := Nat.one_lt_pow i.succ_ne_zero p.property.one_lt
  have eq : Ideal.span {b} = Ideal.span {a} := by
    rw [N.generates _ ht, G.orbit, ← N.generates p.val p.property.one_lt, Ideal.map_span,
      Set.image_singleton]
    rfl
  have h : algebraMap A L a * iteratePrime N σ p i (primeFraction N σ p x) =
      algebraMap P L (psiNat G σ (p.val ^ (i+1)) x) := by
    have h' := congrArg (iteratePrime N σ p i) (mul_primeFraction N σ p x)
    rw [map_mul, iteratePrime_poly, polyPsi_C, iteratePrime_poly, polyPsi_comp] at h'
    rw [IsScalarTower.algebraMap_apply A P L, psiNat_of_ne G σ (pow_ne_zero _ p.property.ne_zero)]
    simpa only [pow_succ, a] using h'
  constructor
  · exact replace_denominator N σ U (eq.ge (Ideal.mem_span_singleton_self a)) h
  · rintro ⟨w, hw, he⟩
    obtain ⟨v, hv, hve⟩ := replace_denominator N σ U (eq.le (Ideal.mem_span_singleton_self b)) he hw
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (eq.le (Ideal.mem_span_singleton_self b))
    have hu : IsUnit (algebraMap A L b) := divisor_unit N σ _ ht
    rw [hc, map_mul] at hu
    have e := (isUnit_of_mul_isUnit_left hu).mul_left_cancel (h.trans hve.symm)
    rw [e]
    exact hv

private theorem prime_closed (K : Ideal (MvPolynomial σ A))
    {z : T} (hz : z ∈ primeFractions N σ p K) :
    primePhi N σ p z ∈ primeFractions N σ p K := by
  have hd : primeDelta N σ p z ∈ primeFractions N σ p K :=
    Algebra.mem_sInf.mpr fun H h => h.2 z ((show primeFractions N σ p K ≤ H from sInf_le h) hz)
  rw [primePhi_eq]
  exact add_mem (pow_mem hz _) (mul_mem ((primeFractions N σ p K).natCast_mem _) hd)

private theorem iteratePrime_mem (K : Ideal (MvPolynomial σ A))
    (i : ℕ) {z : T} (hz : z ∈ primeFractions N σ p K) :
    iteratePrime N σ p i z ∈ fractions N σ K := by
  induction i generalizing z with
  | zero => exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z, hz, rfl⟩)
  | succ i ih => exact ih (prime_closed N σ p K hz)

private theorem divide_adams (K : Ideal (MvPolynomial σ A)) (k : Choice)
    (m : ℕ) (hm : 1 < m) (hk : k = .all ∨ m.Prime) (x : P) (hx : x ∈ K) :
    ∃ z ∈ adams N σ k K, algebraMap A L (N.d m) * z =
      algebraMap P L (psiNat G σ m x) := by
  by_cases hp : IsPrimePow m
  · obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff m).mp hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
    let r : Nat.Primes := ⟨q, hq⟩
    apply (iteratePrime_iff N σ r i x (adams N σ k K)).mp
    have h : primeFraction N σ r x ∈ primeFractions N σ r K :=
      Algebra.mem_sInf.mpr fun _ h => h.1 x hx
    have hle : fractions N σ K ≤ adams N σ k K := by
      cases k
      · exact le_rfl
      · exact MixedOrders.le_fractions _ _ _ _ _
    exact hle (iteratePrime_mem N σ r K i h)
  · have he := hk.resolve_right (fun hq => hp hq.isPrimePow)
    subst k
    have h : MixedOrders.IsMixed m := ⟨hm, hp⟩
    have u := mixed_isUnit N σ m h
    refine ⟨↑u.unit⁻¹ * algebraMap P L (psiNat G σ m x),
      Algebra.subset_adjoin (Or.inr ⟨m, h, x, hx, rfl⟩), ?_⟩
    rw [← mul_assoc, u.mul_val_inv, one_mul]

private theorem prime_le (K : Ideal (MvPolynomial σ A))
    (U : Subalgebra P L) (hp : ∀ z : L, (p.val : L) * z ∈ U → z ∈ U)
    (h : ∀ m, 1 < m → ∀ x ∈ K, ∃ z ∈ U,
      algebraMap A L (N.d m) * z = algebraMap P L (psiNat G σ m x)) :
    ∀ z ∈ primeFractions N σ p K, primeInclude N σ p z ∈ U := by
  let D : Subalgebra P T :=
    { carrier := {z | ∀ j, iteratePrime N σ p j z ∈ U}
      one_mem' := fun j => by rw [map_one]; exact U.one_mem
      zero_mem' := fun j => by rw [map_zero]; exact U.zero_mem
      add_mem' := fun ha hb j => by rw [map_add]; exact U.add_mem (ha j) (hb j)
      mul_mem' := fun ha hb j => by rw [map_mul]; exact U.mul_mem (ha j) (hb j)
      algebraMap_mem' := fun x j => by rw [iteratePrime_poly]; exact U.algebraMap_mem _ }
  have hd : primeFractions N σ p K ≤ D := by
    apply sInf_le
    constructor
    · exact fun x hx j => (iteratePrime_iff N σ p j x U).mpr
        (h _ (Nat.one_lt_pow j.succ_ne_zero p.property.one_lt) x hx)
    · intro z hz j
      apply hp
      have e := congrArg (iteratePrime N σ p j) (primePhi_eq N σ p z)
      rw [map_add, map_pow, map_mul, map_natCast] at e
      rw [eq_sub_of_add_eq' e.symm]
      exact U.sub_mem (hz (j+1)) (U.pow_mem (hz j) _)
  exact fun z hz => hd hz 0

private theorem fraction_test (K : Ideal (MvPolynomial σ A))
    (U : Subalgebra P L)
    (hp : ∀ (q : Nat.Primes) (z : L), (q.val : L) * z ∈ U → z ∈ U) :
    allFractions N σ K ≤ U ↔ ∀ m, 1 < m → ∀ x ∈ K, ∃ z ∈ U,
      algebraMap A L (N.d m) * z = algebraMap P L (psiNat G σ m x) := by
  constructor
  · intro h m hm x hx
    obtain ⟨z, hz, he⟩ := divide_adams N σ K .all m hm (Or.inl rfl) x hx
    exact ⟨z, h hz, he⟩
  · intro h
    have hF : fractions N σ K ≤ U := by
      apply Algebra.adjoin_le
      intro z hz
      obtain ⟨q, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      exact prime_le N σ q K U (hp q) h y hy
    apply Algebra.adjoin_le
    rintro _ (hz | ⟨m, hm, x, hx, rfl⟩)
    · exact hF hz
    obtain ⟨z, hz, he⟩ := h m hm.1 x hx
    have hu := mixed_isUnit N σ m hm
    have e : ↑hu.unit⁻¹ * algebraMap P L (psiNat G σ m x) = z := by
      apply hu.mul_left_cancel
      rw [← mul_assoc, hu.mul_val_inv, one_mul, he]
    rw [e]; exact hz

-- The order-n fractions suffice once primes and the other denominators are inverted.
private theorem order_test (K : Ideal (MvPolynomial σ A))
    (n : ℕ) (hn : 1 < n) (U : Subalgebra P L)
    (hp : ∀ (q : Nat.Primes) (z : L), (q.val : L) * z ∈ U → z ∈ U)
    (hd : ∀ m, 1 < m → m ≠ n → ∀ z : L, algebraMap A L (N.d m) * z ∈ U → z ∈ U) :
    allFractions N σ K ≤ U ↔ ∀ x ∈ K, ∃ z ∈ U,
      algebraMap A L (N.d n) * z = algebraMap P L (psiNat G σ n x) := by
  rw [fraction_test N σ K U hp]
  refine ⟨fun h => h n hn, fun h m hm x hx => ?_⟩
  by_cases he : m = n
  · subst m; exact h x hx
  have u := divisor_unit N σ m hm
  have e : algebraMap A L (N.d m) * (↑u.unit⁻¹ * algebraMap P L (psiNat G σ m x)) =
      algebraMap P L (psiNat G σ m x) := by rw [← mul_assoc, u.mul_val_inv, one_mul]
  refine ⟨_, hd m hm he _ ?_, e⟩
  rw [e]
  exact U.algebraMap_mem _
end
section
open MvPolynomial Masullo.ADII.Hab.PowerDescent
open scoped TensorProduct
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (N : Normalized G) (σ : Type) (V K : Type) [CommRing V] [CommRing K]
  [Algebra A V] [Algebra A K] [Algebra V K] [IsScalarTower A V K]
local notation "P" => MvPolynomial σ A
local notation "L" => Localization (Algebra.algebraMapSubmonoid P N.denoms)
local notation "Q" => MvPolynomial σ K

-- Work in a localization of the coefficient ring, without any field assumption.
private def realize [IsLocalization N.denoms K] : L ≃ₐ[P] Q := by
  have : IsLocalization (Algebra.algebraMapSubmonoid P N.denoms) Q :=
    MvPolynomial.isLocalization N.denoms K
  exact IsLocalization.algEquiv (Algebra.algebraMapSubmonoid P N.denoms) _ _

private theorem realize_polynomial [IsLocalization N.denoms K] (x : P) :
    realize N σ K (algebraMap P L x) = MvPolynomial.map (algebraMap A K) x :=
  (realize N σ K).commutes x

private theorem realize_scalar [IsLocalization N.denoms K] (x : A) :
    realize N σ K (algebraMap A L x) = C (algebraMap A K x) := by
  rw [IsScalarTower.algebraMap_apply A P L, realize_polynomial, MvPolynomial.algebraMap_eq, map_C]

variable (J : Ideal (MvPolynomial σ A)) (k : Choice)
local notation "F" => adams N σ k J

private def chartMap [IsLocalization N.denoms K] : V ⊗[A] F →ₐ[V] Q :=
  AlgHom.liftEquiv A V _ _ (((realize N σ K).toAlgHom.restrictScalars A).comp
    ((F).val.restrictScalars A))

private theorem chartMap_tmul [IsLocalization N.denoms K] (v : V) (x : F) :
    chartMap N σ V K J k (v ⊗ₜ[A] x) = v • realize N σ K x := by rfl

private theorem chartMap_ring_tmul [IsLocalization N.denoms K] (v : V) (x : F) :
    (chartMap N σ V K J k).toRingHom (v ⊗ₜ[A] x) = v • realize N σ K x :=
  chartMap_tmul N σ V K J k v x

private theorem chartMap_injective [IsLocalization N.denoms K] (S : Submonoid A)
    [IsLocalization S V] : Function.Injective (chartMap N σ V K J k) := by
  let _ : Algebra (F) (V ⊗[A] F) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid (F) S) (V ⊗[A] F) :=
    IsLocalization.tensorRight _ _
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid (F) S) (chartMap N σ V K J k).toRingHom).mpr
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  have h' : chartMap N σ V K J k (1 ⊗ₜ[A] x) = chartMap N σ V K J k (1 ⊗ₜ[A] y) := h
  rw [chartMap_tmul, chartMap_tmul, one_smul, one_smul] at h'
  exact congrArg _ (Subtype.ext ((realize N σ K).injective h'))

private theorem mem_of_has_variables (B : Subalgebra V Q) (hX : ∀ i, X i ∈ B) (x : P) :
    MvPolynomial.map (algebraMap A K) x ∈ B := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A V Q]
    exact B.algebraMap_mem _
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul_X x i hx => rw [map_mul, map_X]; exact B.mul_mem hx (hX i)

private theorem factor_adams (n : ℕ) (hn : 1 < n) (x : P) :
    MvPolynomial.map (algebraMap A K) (psiNat G σ n x) =
      expand n (MvPolynomial.map ((algebraMap A K).comp (G.psi n (Nat.ne_zero_of_lt hn))) x) := by
  rw [psiNat_of_ne G σ (Nat.ne_zero_of_lt hn)]
  simp only [polyPsi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.map_expand, MvPolynomial.map_map]

-- Before substituting Y_i = X_i^n the chart has generators Y_i and f^ψ(Y)/d_n.
private def normalChart (n : ℕ) (hn : 1 < n) : Subalgebra V Q :=
  Algebra.adjoin V (Set.range X ∪ {z : Q | ∃ x ∈ J, C (algebraMap A K (N.d n)) * z =
    MvPolynomial.map ((algebraMap A K).comp (G.psi n (Nat.ne_zero_of_lt hn))) x})

private theorem variable_mem_chart (n : ℕ) (hn : 1 < n) (i : σ) :
    X i ∈ normalChart N σ V K J n hn :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

private theorem cancel_unit [IsLocalization N.denoms K]
    (B : Subalgebra V Q) (a : A) (ha : IsUnit (algebraMap A V a)) (z : L)
    (hz : realize N σ K (algebraMap A L a * z) ∈ B) :
    realize N σ K z ∈ B := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp ha
  rw [map_mul, realize_scalar, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply A V Q] at hz
  have he := B.mul_mem (B.algebraMap_mem b) hz
  rwa [← mul_assoc, ← map_mul, hb, map_one, one_mul] at he

variable [IsLocalization N.denoms K]
private theorem chartMap_range_le (n : ℕ) (hn : 1 < n)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (B : Subalgebra V Q) (hX : ∀ i, X i ∈ B)
    (hJ : ∀ x ∈ J, ∀ z : Q, C (algebraMap A K (N.d n)) * z =
      MvPolynomial.map (algebraMap A K) (psiNat G σ n x) → z ∈ B) :
    (chartMap N σ V K J k).range ≤ B := by
  let f := realize N σ K
  let U : Subalgebra P L :=
    { carrier := {z | f z ∈ B}
      algebraMap_mem' := fun x => by
        rw [Set.mem_ofPred_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_def]
        exact mem_of_has_variables σ V K B hX x
      add_mem' := fun hx hy => by rw [Set.mem_ofPred_eq, map_add]; exact B.add_mem hx hy
      mul_mem' := fun hx hy => by rw [Set.mem_ofPred_eq, map_mul]; exact B.mul_mem hx hy
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact B.zero_mem
      one_mem' := by rw [Set.mem_ofPred_eq, map_one]; exact B.one_mem }
  have hp' (q : Nat.Primes) (z : L) (hz : (q.val : L) * z ∈ U) : z ∈ U := by
    refine cancel_unit N σ V K B (q.val : A) ?_ z ?_
    · rw [map_natCast]; exact hp q
    · rw [map_natCast]; exact hz
  have hF : (F) ≤ U := by
    refine le_trans (b := allFractions N σ J) ?_ ?_
    · cases k
      · exact MixedOrders.le_fractions _ _ _ _ _
      · exact le_rfl
    apply (order_test N σ J n hn U hp' (fun m hm he =>
      cancel_unit N σ V K B _ (hd m hm he))).mpr
    intro x hx
    obtain ⟨z, _, hz⟩ := divide_adams N σ J .all n hn (Or.inl rfl) x hx
    refine ⟨z, hJ x hx (f z) ?_, hz⟩
    have h := congrArg (realize N σ K) hz
    rw [map_mul, realize_scalar, realize_polynomial] at h
    exact h
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | tmul v x =>
    rw [chartMap_ring_tmul]
    have h : realize N σ K x.val ∈ B := hF x.property
    exact B.smul_mem h v

private theorem cover_le_range (n : ℕ) (hn : 1 < n) (hk : k = .all ∨ n.Prime) :
    cover (normalChart N σ V K J n hn) n ≤ (chartMap N σ V K J k).range := by
  let B := (chartMap N σ V K J k).range
  have hx (i : σ) : X i ∈ B := by
    refine ⟨1 ⊗ₜ[A] (algebraMap P (F) (X i)), ?_⟩
    rw [chartMap_ring_tmul, one_smul]
    exact (realize_polynomial N σ K (X i)).trans (map_X _ _)
  let g := (expand (σ := σ) (R := K) n).restrictScalars V
  have he : normalChart N σ V K J n hn ≤ B.comap g := by
    apply Algebra.adjoin_le
    rintro z (⟨i, rfl⟩ | ⟨x, hJ, h⟩)
    · have hi : expand n (X i : Q) ∈ B := by rw [expand_X]; exact B.pow_mem (hx i) n
      exact hi
    · obtain ⟨w, hw, he⟩ := divide_adams N σ J k n hn hk x hJ
      refine ⟨1 ⊗ₜ[A] (⟨w, hw⟩ : (F)), ?_⟩
      rw [chartMap_ring_tmul, one_smul]
      have ht := (divisor_unit N σ n hn).map (realize N σ K)
      apply ht.mul_left_cancel
      have he' := congrArg (realize N σ K) he
      rw [map_mul, realize_polynomial, factor_adams σ K n hn, ← h, map_mul, expand_C,
        ← realize_scalar N σ K] at he'
      exact he'
  apply Algebra.adjoin_le
  rintro _ (⟨z, hz, rfl⟩ | ⟨i, rfl⟩)
  · exact he hz
  · exact hx i

private theorem range_eq_cover (n : ℕ) (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m))) :
    (chartMap N σ V K J k).range = cover (normalChart N σ V K J n hn) n := by
  have hx (i : σ) : X i ∈ cover (normalChart N σ V K J n hn) n :=
    Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  refine le_antisymm (chartMap_range_le N σ V K J k n hn hp hd _ hx ?_)
    (cover_le_range N σ V K J k n hn hk)
  intro x hx z hz
  let t := algebraMap A K (N.d n)
  have ht : IsUnit t :=
    IsLocalization.map_units K (⟨_, Submonoid.subset_closure (Or.inr ⟨n, hn, rfl⟩)⟩ : N.denoms)
  have u := ht.map (C : K →+* Q)
  let y := MvPolynomial.map ((algebraMap A K).comp (G.psi n (Nat.ne_zero_of_lt hn))) x
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u
  have he : C t * (v * y) = y := by rw [← mul_assoc, hv, one_mul]
  have hy : v * y ∈ normalChart N σ V K J n hn :=
    Algebra.subset_adjoin (Or.inr ⟨x, hx, he⟩)
  refine Algebra.subset_adjoin (Or.inl ⟨_, hy, u.mul_left_cancel ?_⟩)
  have h := congrArg (expand n) he
  rw [map_mul, expand_C] at h
  rw [factor_adams σ K n hn] at hz
  exact h.trans hz.symm

private def coverEquiv (n : ℕ) (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V] :
    (V ⊗[A] F) ≃ₐ[V] cover (normalChart N σ V K J n hn) n :=
  (AlgEquiv.ofInjective _ (chartMap_injective N σ V K J k S)).trans
    (Subalgebra.equivOfEq _ _ (range_eq_cover N σ V K J k n hn hk hp hd))

end

section
open MvPolynomial Masullo.ADII.Hab.PowerDescent Masullo.ADII.ToricPresentation
open scoped TensorProduct
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (N : Normalized G) (V K : Type) [CommRing V] [CommRing K]
  [Algebra A V] [Algebra A K] [Algebra V K] [IsScalarTower A V K]
private theorem relabel_chart {σ τ : Type} {J : Ideal (MvPolynomial σ A)}
    {J' : Ideal (MvPolynomial τ A)} (n : ℕ) (hn : 1 < n) (f : σ → τ)
    (hf : J ≤ J'.comap (rename (R := A) f)) (x : MvPolynomial σ K)
    (hx : x ∈ normalChart N σ V K J n hn) :
    rename f x ∈ normalChart N τ V K J' n hn := by
  let g := (rename (R := K) f).restrictScalars V
  have h : normalChart N σ V K J n hn ≤ (normalChart N τ V K J' n hn).comap g := by
    apply Algebra.adjoin_le
    rintro z (⟨i, rfl⟩ | ⟨y, hy, hz⟩)
    · have hi : rename f (X i) ∈ normalChart N τ V K J' n hn := by
        rw [rename_X]
        exact variable_mem_chart N τ V K J' n hn _
      exact hi
    · suffices rename f z ∈ normalChart N τ V K J' n hn from this
      refine Algebra.subset_adjoin (Or.inr ⟨rename f y, hf hy, ?_⟩)
      rw [map_rename, ← hz, map_mul, rename_C]
  exact h hx

private structure BlockIdeals (A : Type) [CommRing A] (r : ℕ) where
  ideal : ∀ i : ℕ, Ideal (MvPolynomial (Fin ((i+1)*r)) A)
  stable : ∀ {i j : ℕ} (f : Fin (i+1) → Fin (j+1)),
    ideal i ≤ (ideal j).comap (rename (R := A) (blockIndex f))

private def blockEquations {R : Type} [CommRing R] {r : ℕ}
    (a : A →+* R) (x : Fin r → R) : BlockIdeals A r where
  ideal i := RingHom.ker (eval₂Hom a (fun z : Fin ((i+1)*r) => x (finProdFinEquiv.symm z).2))
  stable {i j} f := by
    intro y hy
    suffices eval₂Hom a (fun z : Fin ((j+1)*r) => x (finProdFinEquiv.symm z).2)
        (rename (blockIndex f) y) = 0 from this
    rw [eval₂Hom_rename]
    have h : (fun z : Fin ((j+1)*r) => x (finProdFinEquiv.symm z).2) ∘ blockIndex f =
        (fun z : Fin ((i+1)*r) => x (finProdFinEquiv.symm z).2) := by
      funext z
      simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply]
    rw [h]
    exact hy

variable {r : ℕ} (J : BlockIdeals A r) (n : ℕ)

private def chartNerve (hn : 1 < n) : PolynomialNerve V K r where
  ring i := normalChart N _ V K (J.ideal i) n hn
  hasX i := variable_mem_chart N _ V K (J.ideal i) n hn
  relabel f := relabel_chart N V K n hn (blockIndex f) (J.stable f)

variable [IsLocalization N.denoms K]

private theorem realize_rename {σ τ : Type} (f : σ → τ)
    (x : Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)) :
    realize N τ K (N.renameLocalization f x) =
      rename f (realize N σ K x) := by
  refine RingHom.congr_fun
    (f := (realize N τ K).toAlgHom.toRingHom.comp (N.renameLocalization f))
    (g := (rename (R := K) f).toRingHom.comp (realize N σ K).toAlgHom.toRingHom)
    (IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms)
      (RingHom.ext fun y => ?_)) x
  exact (congrArg (realize N τ K) (N.renameLocalization_algebraMap f y)).trans
    (((realize_polynomial N τ K (rename f y)).trans (map_rename _ f y)).trans
      (congrArg (rename f) (realize_polynomial N σ K y).symm))

variable (k : Choice)

private def relabelEquiv {σ τ : Type} {I : Ideal (MvPolynomial σ A)}
    {H : Ideal (MvPolynomial τ A)} (b : σ ≃ τ)
    (h : ∀ x, rename b x ∈ H ↔ x ∈ I) : adams N σ k I ≃ₐ[A] adams N τ k H := by
  have hf : I ≤ H.comap (rename (R := A) b) := fun {x} hx => (h x).mpr hx
  have hg : H ≤ I.comap (rename (R := A) b.symm) := by
    intro y hy
    apply (h _).mp
    rwa [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  refine AlgEquiv.ofAlgHom (N.adamsMap k b hf) (N.adamsMap k b.symm hg) ?_ ?_
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    have he := RingHom.congr_fun (N.renameLocalization_comp b.symm b) x.val
    rw [Equiv.self_comp_symm, N.renameLocalization_id] at he
    exact he.symm
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    have he := RingHom.congr_fun (N.renameLocalization_comp b b.symm) x.val
    rw [Equiv.symm_comp_self, N.renameLocalization_id] at he
    exact he.symm

variable (P : Pair G) (e : P.V.val ≃ Fin r)

private def labels (i : ℕ) : Fin (i+1) × P.V.val ≃ Fin ((i+1)*r) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv

private def equations : BlockIdeals A r :=
  blockEquations ((algebraMap (A ⧸ G.I) P.alg.obj).comp (Ideal.Quotient.mk G.I))
    (fun j => (e.symm j).val)

private theorem eq_rename (i : ℕ) (x : MvPolynomial (Fin (i+1) × P.V.val) A) :
    rename (labels P e i) x ∈ (equations P e).ideal i ↔ x ∈ (presentation P.alg P.V i).K := by
  simp only [equations, blockEquations, RingHom.mem_ker, eval₂Hom_rename, Presentation.K,
    Presentation.eval]
  have he : (fun z : Fin ((i+1)*r) => (e.symm (finProdFinEquiv.symm z).2).val) ∘ labels P e i =
      (presentation P.alg P.V i).gen := by
    funext z
    simp only [Function.comp_apply, labels, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongr_apply, Prod.map_snd, presentation_gen]
  rw [he]

private def downstairs (hn : 1 < n) : PolynomialNerve V K r :=
  chartNerve N V K (equations P e) n hn

local notation "F" => fractionNerve N k P

private def onBlock (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V] (i : ℕ) :
    (V ⊗[A] adams N _ k (presentation P.alg P.V i).K) ≃ₐ[V]
      ((downstairs N V K n P e hn).upstairs n).ring i :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V)
    (relabelEquiv N k (labels P e i) (eq_rename P e i))).trans
      (coverEquiv N _ V K (equations P e |>.ideal i) k n hn hk hp hd S)

private theorem onBlock_val (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    (i : ℕ) (v : V) (x : adams N _ k (presentation P.alg P.V i).K) :
    (onBlock N V K n k P e hn hk hp hd S i (v ⊗ₜ[A] x)).val =
      v • rename (labels P e i) (realize N _ K x.val) := by
  exact congrArg (v • ·) (realize_rename N K (labels P e i) x.val)

private theorem block_natural (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    {a b : SimplexCategory} (f : a ⟶ b) (v : V)
    (x : adams N _ k (presentation P.alg P.V a.len).K) :
    onBlock N V K n k P e hn hk hp hd S b.len
      (v ⊗ₜ[A] N.adamsMap k (Pair.substitute (𝟙 P) f) (Pair.kernel_substitute (𝟙 P) f) x) =
      ((downstairs N V K n P e hn).upstairs n).subst f.toOrderHom
        (onBlock N V K n k P e hn hk hp hd S a.len (v ⊗ₜ[A] x)) := by
  apply Subtype.ext
  rw [PolynomialNerve.subst_val, onBlock_val, onBlock_val, Normalized.adamsMap_val,
    realize_rename, rename_rename]
  have h : (labels P e b.len) ∘ Pair.substitute (𝟙 P) f =
      blockIndex f.toOrderHom ∘ (labels P e a.len) := by
    funext i
    simp only [Function.comp_apply, labels, blockIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [h, ← rename_rename]
  exact (map_smul ((rename (R := K) (blockIndex f.toOrderHom)).restrictScalars V) v _).symm

private def blockIso (hn : 1 < n) (hk : k = .all ∨ n.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V] :
    (underlyingModule A).obj (F) ⋙ ModuleCat.extendScalars (algebraMap A V) ≅
      ((downstairs N V K n P e hn).upstairs n).modules := by
  refine NatIso.ofComponents (fun a =>
    PseudoCoherence.extendScalarsAlgebraMapObjIso ((underlyingModule A).obj (F) |>.obj a) ≪≫
    (onBlock N V K n k P e hn hk hp hd S a.len).toLinearEquiv.toModuleIso) ?_
  intro a b f
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact block_natural N V K n k P e hn hk hp hd S f 1 x

end

section
open MvPolynomial Masullo.ADII.Hab.PowerDescent
open scoped TensorProduct
variable {V K : Type} [CommRing V] [CommRing K] [Algebra V K]
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (P : Pair G)
  {r : ℕ} (e : P.V.val ≃ Fin r) (Z : PolynomialNerve V K r) (t : V) (ψ : A →+* K)
local notation "O" => Functor.obj (forms n M) (Pair.alg P)

/-- Differential expressions on the chart before adjoining roots.
The functions apply Adams only to coefficients. The variables themselves
stay unchanged. -/
private inductive ChartExpression : ∀ i : ℕ, ↥((O).X i) → Z.ring i → Prop where
| function (g : MvPolynomial (Fin 1 × P.V.val) A) (z : Z.ring 0)
    (hz : z.val = MvPolynomial.map ψ (rename (labels P e 0) g)) :
    ChartExpression 0 (functionForm n M P.alg (1 ⊗ₜ[A ⧸ G.I] (presentation P.alg P.V 0).eval g)) z
| differential {i : ℕ} {ω : (O).X i} {x : Z.ring i} (hx : ChartExpression i ω x)
    (y : Z.ring (i+1))
    (hy : t • y = ∑ j : Fin (i+2), (-1 : ℤ)^j.val •
      Z.subst (SimplexCategory.δ j).toOrderHom x) :
    ChartExpression (i+1) ((O).d i (i+1) ω) y
| wedge {i j : ℕ} {ω : (O).X i} {η : (O).X j} {ζ : (O).X (i+j)}
    {x : Z.ring i} {y : Z.ring j} (hx : ChartExpression i ω x) (hy : ChartExpression j η y)
    (hz : IsWedge n M P.alg ω η ζ) :
    ChartExpression (i+j) ζ (Z.subst (front i j).toOrderHom x * Z.subst (back i j).toOrderHom y)

private theorem divided_power {σ : Type} [Fintype σ] [DecidableEq σ]
    (C : Subalgebra V (MvPolynomial σ K)) (hX : ∀ i, X i ∈ C)
    (m : ℕ) [NeZero m] (ht : IsUnit (algebraMap V K t))
    (x : C) (y : cover C m) (h : t • y = power C m x) :
    ∃ z : C, t • z = x ∧ power C m z = y := by
  let z := projection C m hX y
  have hz : t • z = x := by
    rw [show z = _ from rfl, ← map_smul, h, projection_power]
  refine ⟨z, hz, Subtype.ext ?_⟩
  have e : t • power C m z = t • y := by rw [← map_smul, hz, h]
  have hu : IsUnit (algebraMap V (MvPolynomial σ K) t) := by
    rw [IsScalarTower.algebraMap_apply V K (MvPolynomial σ K)]
    exact ht.map _
  apply hu.mul_left_cancel
  rw [← Algebra.smul_def, ← Algebra.smul_def]
  exact congrArg Subtype.val e

end

section
open MvPolynomial Masullo.ADII.Hab.PowerDescent
open scoped TensorProduct Simplicial
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (N : Normalized G) (V K : Type) [CommRing V] [CommRing K] [Algebra A V] [Algebra A K]
  [Algebra V K] [IsScalarTower A V K] [IsLocalization N.denoms K]
  (n : DivisorOrder) (k : Choice) (P : Pair G) {r : ℕ} (e : P.V.val ≃ Fin r)

local notation "F" => fractionNerve N k P
local notation "Z" => downstairs N V K n.val P e n.property
local notation "U" => PolynomialNerve.upstairs (Z) n.val
local notation "t" => algebraMap A V (N.d n.val)
local notation "ψ" => RingHom.comp (algebraMap A K) (G.psi n.val n.ne_zero)

private def upstairsMap (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    (i : ℕ) : (F).obj ⦋i⦌ →ₐ[A] (U).ring i :=
  ((onBlock N V K n.val k P e n.property hk hp hd S i).toAlgHom.restrictScalars A).comp
    Algebra.TensorProduct.includeRight

private theorem upstairsMap_subst (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    {i j : ℕ} (f : ⦋i⦌ ⟶ ⦋j⦌) (x : (F).obj ⦋i⦌) :
    (upstairsMap N V K n k P e hk hp hd S j) (((F).map f).hom x) =
      (U).subst f.toOrderHom ((upstairsMap N V K n k P e hk hp hd S i) x) :=
  block_natural N V K n.val k P e n.property hk hp hd S f 1 x

private theorem upstairsMap_function (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    (g : MvPolynomial (Fin 1 × P.V.val) A) :
    ∃ z : (Z).ring 0, z.val = MvPolynomial.map (ψ) (rename (labels P e 0) g) ∧
      power _ n.val z = (upstairsMap N V K n k P e hk hp hd S 0)
        (algebraMap _ (adams N _ k (presentation P.alg P.V 0).K)
        (polyPsi G _ n.val n.ne_zero g)) := by
  let y := rename (labels P e 0) g
  have h : MvPolynomial.map (ψ) y ∈ (Z).ring 0 := by
    rw [← MvPolynomial.map_map]
    exact mem_of_has_variables _ V K _ ((Z).hasX 0) _
  refine ⟨⟨_, h⟩, rfl, Subtype.ext ?_⟩
  refine Eq.trans ?_ (onBlock_val N V K n.val k P e n.property hk hp hd S 0 1 _).symm
  rw [one_smul, power_val]
  refine Eq.trans ?_ (congrArg (rename (labels P e 0))
    (realize_polynomial N _ K (polyPsi G _ n.val n.ne_zero g)).symm)
  rw [← map_rename, rename_polyPsi]
  have hf := factor_adams (G := G) _ K n.val n.property y
  rw [psiNat_of_ne G _ n.ne_zero] at hf
  exact hf.symm

private theorem upstairsMap_divided (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    [NeZero n.val] (i : ℕ) (x : (Z).ring i)
    (y : (F).obj ⦋i+1⦌) (hx : (F).obj ⦋i⦌) (he : power _ n.val x = (upstairsMap N V K n k P e hk hp hd S i) hx)
    (hy : N.d n.val • y = ∑ j : Fin (i+2), (-1 : ℤ)^j.val •
        ((F).map (SimplexCategory.δ j)).hom hx) :
    ∃ z : (Z).ring (i+1), t • z = ∑ j : Fin (i+2), (-1 : ℤ)^j.val •
       (Z).subst (SimplexCategory.δ j).toOrderHom x ∧
       power _ n.val z = (upstairsMap N V K n k P e hk hp hd S (i+1)) y := by
  have hu : IsUnit (algebraMap V K (t)) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units K
      (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
  apply divided_power (t) _ ((Z).hasX (i+1)) n.val hu
  erw [algebraMap_smul V (N.d n.val), ← map_smul, hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, upstairsMap_subst, ← he, PolynomialNerve.subst_power]
  rfl

private theorem downstairs_expression (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : V))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (algebraMap A V (N.d m)))
    (S : Submonoid A) [IsLocalization S V]
    [NeZero n.val] (M : Submonoid (A ⧸ G.J n.val))
    {i : ℕ} {ω x} (hx : Symbol n M N k P i ω x) :
    ∃ z, ChartExpression n M P e (Z) t (ψ) i ω z ∧
      power _ n.val z = (upstairsMap N V K n k P e hk hp hd S i) (cochainValue (F) i x.val) := by
  induction hx with
  | function g x hx =>
    obtain ⟨z, hz, he⟩ := upstairsMap_function N V K n k P e hk hp hd S g
    rw [hx]
    exact ⟨_, .function g z hz, he⟩
  | @differential i ω x hx y hy ih =>
    obtain ⟨x', hx', he⟩ := ih
    have hv := congrArg (cochainValue (F) (i+1)) hy
    rw [map_smul, cochainValue_step] at hv
    obtain ⟨z, hz, he'⟩ := upstairsMap_divided N V K n k P e hk hp hd S i x' _ _ he hv
    exact ⟨_, .differential hx' z hz, he'⟩
  | @wedge i j ω η ζ x y hx hy hz ih ih' =>
    obtain ⟨x', hx', he⟩ := ih
    obtain ⟨y', hy', he'⟩ := ih'
    refine ⟨_, .wedge hx' hy' hz, ?_⟩
    rw [cycleProduct_value, map_mul, map_mul, upstairsMap_subst, upstairsMap_subst,
      ← he, ← he', PolynomialNerve.subst_power, PolynomialNerve.subst_power]
    rfl

end

section
open Masullo.ADII.Hab.PowerDescent

variable (N : Normalized G) (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Invert only denominators common to the ambient localization and the fibre. -/
private def commonDenoms : Submonoid A :=
  N.denoms ⊓ (IsUnit.submonoid (Coeff n M)).comap (toCoeff n M).toMonoidHom

variable (V K : Type) [CommRing V] [CommRing K] [Algebra A V] [Algebra A K]
  [IsLocalization (commonDenoms N n M) V] [IsLocalization N.denoms K]

private def atDivisor : V →+* Coeff n M :=
  IsLocalization.lift (M := commonDenoms N n M) (g := toCoeff n M) fun s => s.property.2

private theorem atDivisor_comp : (atDivisor N n M V).comp (algebraMap A V) = toCoeff n M :=
  RingHom.ext fun a => IsLocalization.lift_eq (M := commonDenoms N n M) _ a

private def toAmbient : V →+* K :=
  IsLocalization.lift (M := commonDenoms N n M) (g := algebraMap A K)
    fun s => IsLocalization.map_units _ (⟨_, s.property.1⟩ : N.denoms)

private theorem ambient_tower :
    letI := (toAmbient N n M V K).toAlgebra
    IsScalarTower A V K := by
  let := (toAmbient N n M V K).toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  exact (IsLocalization.lift_eq (M := commonDenoms N n M) (S := V) (g := algebraMap A K)
    (fun s => IsLocalization.map_units _ (⟨_, s.property.1⟩ : N.denoms)) a).symm

include N in
private theorem common_prime (q : Nat.Primes) (hq : IsUnit (q.val : Coeff n M)) :
    IsUnit (q.val : V) := by
  have h : (q.val : A) ∈ commonDenoms N n M := by
    refine ⟨N.primeDenoms_le q (Submonoid.subset_closure (Or.inl rfl)), ?_⟩
    change IsUnit (toCoeff n M (q.val : A))
    rwa [map_natCast]
  rw [← map_natCast (algebraMap A V)]
  exact IsLocalization.map_units _ (⟨_, h⟩ : commonDenoms N n M)

private theorem common_other (m : ℕ) (hm : 1 < m)
    (hu : IsUnit (toCoeff n M (N.d m))) : IsUnit (algebraMap A V (N.d m)) :=
  IsLocalization.map_units _ (⟨_, Submonoid.subset_closure (Or.inr ⟨m, hm, rfl⟩), hu⟩ :
    commonDenoms N n M)

variable (P : Pair G)

private def chart :
    letI := (toAmbient N n M V K).toAlgebra
    PolynomialNerve V K (Fintype.card P.V.val) := by
  letI := (toAmbient N n M V K).toAlgebra
  have := ambient_tower N n M V K
  exact downstairs N V K n.val P (Fintype.equivFin _) n.property

private def rationalCohomology (i : ℕ) : ModuleCat.{0} (Coeff n M) :=
  letI := (toAmbient N n M V K).toAlgebra
  let Z := (chart N n M V K P).modules
  let C := (alternatingCofaceMapComplex (ModuleCat V)).obj Z
  (((ModuleCat.extendScalars (atDivisor N n M V)).mapHomologicalComplex (.up ℕ)).obj C).homology i

private def rationalDiagram : CosimplicialObject (ModuleCat.{0} (Coeff n M)) :=
  letI := (toAmbient N n M V K).toAlgebra
  (chart N n M V K P).modules ⋙ ModuleCat.extendScalars (atDivisor N n M V)

private def diagramIso (i : ℕ) :
    rationalCohomology N n M V K P i ≅
      ((alternatingCofaceMapComplex (ModuleCat (Coeff n M))).obj
        (rationalDiagram N n M V K P)).homology i := by
  letI := (toAmbient N n M V K).toAlgebra
  let F := ModuleCat.extendScalars.{0} (atDivisor N n M V)
  have : Limits.PreservesBinaryBiproducts F :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact HomologicalComplex.homologyMapIso (alternatingMap (chart N n M V K P).modules F) i

private def rationalPullback (k : Choice) (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))) (i : ℕ) :
    rationalCohomology N n M V K P i ≅ (cohomology n M i).obj (fractionNerve N k P) := by
  letI := (toAmbient N n M V K).toAlgebra
  have := ambient_tower N n M V K
  letI : NeZero n.val := ⟨n.ne_zero⟩
  let e := blockIso N V K n.val k P (Fintype.equivFin _) n.property hk
    (fun q => common_prime N n M V q (hp q)) (fun m hm he => common_other N n M V m hm (hd m hm he))
    (commonDenoms N n M)
  let g := atDivisor N n M V
  let F := ModuleCat.extendScalars.{0} g
  have : Limits.PreservesBinaryBiproducts F :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact (F.mapHomotopyEquiv ((chart N n M V K P).descent n.val)).toHomologyIso i ≪≫
    (fibreVia (fractionNerve N k P) (toCoeff n M) (algebraMap A V) g
      (atDivisor_comp N n M V) _ e i).symm

open scoped TensorProduct ChangeOfRings Simplicial

private theorem pullback_value (k : Choice) (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))) (i : ℕ)
    {ω x} (hx : Symbol n M N k P i ω x) :
    letI := (toAmbient N n M V K).toAlgebra
    let g := atDivisor N n M V
    let Z := chart N n M V K P
    let Y := (alternatingCofaceMapComplex (ModuleCat (Coeff n M))).obj (rationalDiagram N n M V K P)
    let b := (diagramIso N n M V K P i).symm ≪≫ rationalPullback N n M V K P k hk hp hd i
    ∃ z : Z.ring i, ChartExpression n M P (Fintype.equivFin _) Z (algebraMap A V (N.d n.val))
        ((algebraMap A K).comp (G.psi n.val n.ne_zero)) i ω z ∧
      Represented Y i ((1 : Coeff n M) ⊗ₜ[V,g] z)
        (b.inv (cocycleClass n M N (fractionNerve N k P) i x)) := by
  let := (toAmbient N n M V K).toAlgebra
  have := ambient_tower N n M V K
  have : NeZero n.val := ⟨n.ne_zero⟩
  intro g Z Y b
  let F := ModuleCat.extendScalars.{0} g
  have : Limits.PreservesBinaryBiproducts F :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let B := fractionNerve N k P
  let e := Fintype.equivFin P.V.val
  let hp' := fun q => common_prime N n M V q (hp q)
  let hd' := fun m hm he => common_other N n M V m hm (hd m hm he)
  let a := blockIso N V K n.val k P e n.property hk hp' hd' (commonDenoms N n M)
  obtain ⟨z, hz, he⟩ := downstairs_expression N V K n k P e hk hp' hd' (commonDenoms N n M) M hx
  refine ⟨z, hz, ?_⟩
  have hv := fibreVia_value B (toCoeff n M) (algebraMap A V) g (atDivisor_comp N n M V)
    (Z.upstairs n.val).modules a i x.val _ (represented_cocycle n M N B i x)
  have hw := hv.map (F.mapHomotopyEquiv (Z.descent n.val)).inv
  have hy : (Z.descent n.val).inv.f i (a.hom.app ⦋i⦌
      ((1 : V) ⊗ₜ[A,algebraMap A V] cochainValue B i x.val)) = z := by
    refine (Z.descent_inv (e := n.val) i _).trans ?_
    exact (congrArg (projection (Z.ring i) n.val (Z.hasX i)) he.symm).trans
      (projection_power _ _ _ z)
  have hu : (F.mapHomotopyEquiv (Z.descent n.val)).inv.f i
      ((1 : Coeff n M) ⊗ₜ[V,g] (a.hom.app ⦋i⦌ ((1 : V) ⊗ₜ[A,algebraMap A V]
        cochainValue B i x.val))) = (1 : Coeff n M) ⊗ₜ[V,g] z :=
    congrArg (fun y : Z.ring i => (1 : Coeff n M) ⊗ₜ[V,g] y) hy
  erw [hu] at hw
  have hr := hw.map (alternatingMap Z.modules F).hom
  erw [alternatingMap_apply] at hr
  exact hr

end

section
variable (N : Normalized G) (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (P : Pair G)

/-- Alternating cohomology downstairs, before the substitution of nth powers. -/
public def rationalModel (i : ℕ) : ModuleCat.{0} (Coeff n M) :=
  rationalCohomology N n M (Localization (commonDenoms N n M)) (Localization N.denoms) P i

/-- Paper: Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
Localizing the fraction algebra and descending along the power cover identifies
the fibre cohomology with the cohomology of the single order chart. -/
public def rationalComparison (k : Choice) (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))) (i : ℕ) :
    rationalModel N n M P i ≅ (cohomology n M i).obj (fractionNerve N k P) :=
  rationalPullback N n M (Localization (commonDenoms N n M)) (Localization N.denoms)
    P k hk hp hd i

end

section
open ADII.Hab (decalageCycles mem_decalageCycles_iff)
open MvPolynomial
variable (n : DivisorOrder) (N : Normalized G) (k : Choice) (P : Pair G)
local notation "F" => fractionNerve N k P

private theorem uncompleted_term (i : ℕ) :
    IsSMulRegular ((F).obj (.mk i)) (N.d n.val) := by
  let L := Localization (Algebra.algebraMapSubmonoid (MvPolynomial (Fin (i+1) × P.V.val) A)
    N.denoms)
  have h := Module.Flat.isSMulRegular_of_isRegular (M := L)
    (isLeftRegular_iff_isRegular.mp (N.regular n.val n.property))
  exact fun _ _ hxy => Subtype.ext (h (congrArg Subtype.val hxy))

/-- Regularity of the divisor on normalized cochains before completion. -/
public theorem fraction_regular (i : ℤ) :
    IsSMulRegular (((cochains A).obj (F)).X i) (N.d n.val) := by
  by_cases hi : ∃ a, (a : ℕ) = i
  · obtain ⟨a, rfl⟩ := hi
    exact IsSMulRegular.of_injective (cochainValue (F) a) (cochainValue_injective (F) a)
      (uncompleted_term n N k P a)
  · have : Subsingleton (((cochains A).obj (F)).X i) := ModuleCat.subsingleton_of_isZero
      (((cochainsNat A).obj (F)).isZero_extend_X ComplexShape.embeddingUpNat i
        (fun a ha => hi ⟨a, ha⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem cochainValue_d_zero (B : CosimplicialObject (CommAlgCat.{0} A))
    (x : ((cochains A).obj B).X 0) :
    cochainValue B 1 (((cochains A).obj B).d 0 1 x) =
      (B.map (SimplexCategory.δ (0 : Fin 2))).hom (cochainValue B 0 x) -
      (B.map (SimplexCategory.δ (1 : Fin 2))).hom (cochainValue B 0 x) := by
  let X := (cochainsNat A).obj B
  let e (i : ℕ) := X.extendXIso ComplexShape.embeddingUpNat (i := i) (i' := i) rfl
  have hd : ((cochains A).obj B).d 0 1 ≫ (e 1).hom = (e 0).hom ≫ X.d 0 1 := by
    erw [X.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom hd x)).trans ?_
  refine (Chapter2.normalizedCochains_d (underlyingModule A) B 0 ((e 0).hom x)).trans ?_
  rw [ADIII.cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two,
    LinearMap.smul_apply, LinearMap.smul_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]
  rfl

private theorem adams_face (θ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1)
    (f : MvPolynomial (Fin 1 × P.V.val) A) :
    ((F).map θ).hom (algebraMap _ (adams N _ k (presentation P.alg P.V 0).K)
      (polyPsi G _ n.val n.ne_zero f)) =
    algebraMap _ (adams N _ k (presentation P.alg P.V 1).K)
      (polyPsi G _ n.val n.ne_zero (rename (Pair.substitute (𝟙 P) θ) f)) := by
  rw [← rename_polyPsi]
  exact Subtype.ext (N.renameLocalization_algebraMap (Pair.substitute (𝟙 P) θ) _)

/-- Every Adams polynomial represents a function cycle before completion. -/
public theorem function_cycle (hk : k = .all ∨ n.val.Prime) (f : MvPolynomial (Fin 1 × P.V.val) A) :
    ∃ x : decalageCycles (N.d n.val) ((cochains A).obj (F)) ((0 : ℕ) : ℤ),
      cochainValue (F) 0 x.val = algebraMap _ (adams N _ k (presentation P.alg P.V 0).K)
        (polyPsi G _ n.val n.ne_zero f) := by
  let a := algebraMap _ (adams N _ k (presentation P.alg P.V 0).K)
    (polyPsi G _ n.val n.ne_zero f)
  obtain ⟨x, hx⟩ := exists_cochainValue (F) 0 a
    (mem_norm_zero ((underlyingModule A).obj (F)) a)
  let face (i : Fin 2) := rename (Pair.substitute (𝟙 P) (SimplexCategory.δ i)) f
  have he (i : Fin 2) : (presentation P.alg P.V 1).eval (face i) =
      (presentation P.alg P.V 0).eval f := Pair.eval_substitute (𝟙 P) (SimplexCategory.δ i) f
  have hJ : face 0 - face 1 ∈ (presentation P.alg P.V 1).K :=
    RingHom.mem_ker.mpr (by rw [map_sub, he, he, sub_self])
  obtain ⟨w, hw, hw'⟩ := divide_adams N _ _ k n.val n.property hk _ hJ
  let v : (F).obj (.mk 1) := ⟨w, hw⟩
  let y := ((cochains A).obj (F)).d 0 1 x
  have hy : N.d n.val • v = cochainValue (F) 1 y := by
    dsimp only [y]
    rw [cochainValue_d_zero, hx]
    dsimp only [a]
    rw [adams_face, adams_face]
    rw [psiNat_of_ne G _ n.ne_zero, map_sub, map_sub] at hw'
    apply Subtype.ext
    refine Eq.trans (Algebra.smul_def (N.d n.val) w) ?_
    exact hw'
  have hmem : v ∈ ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj (F)) 1 := by
    have h : cochainValue (F) 1 y ∈
        ADIII.cosimplicialNormSubmodule ((underlyingModule A).obj (F)) 1 :=
      ((((cochainsNat A).obj (F)).extendXIso ComplexShape.embeddingUpNat
        (i := 1) (i' := 1) rfl).hom y).property
    rw [← hy] at h
    apply (mem_norm_succ ((underlyingModule A).obj (F)) 0 v).mpr
    intro j
    have h' : ((F).map (SimplexCategory.σ j)).hom (N.d n.val • v) = 0 :=
      (mem_norm_succ ((underlyingModule A).obj (F)) 0 _).mp h j
    rw [map_smul] at h'
    exact (uncompleted_term n N k P 0).right_eq_zero_of_smul h'
  obtain ⟨z, hz⟩ := exists_cochainValue (F) 1 v hmem
  refine ⟨⟨x, (mem_decalageCycles_iff _ _ _ _).mpr ⟨z, ?_⟩⟩, hx⟩
  exact cochainValue_injective (F) 1
    ((map_smul _ _ _).trans ((congrArg (N.d n.val • ·) hz).trans hy))

end

section
open scoped TensorProduct
open KaehlerDifferential
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (P : Pair G)
local notation "𝓑" => Coeff n M ⊗[A ⧸ G.I] P.alg.obj
local notation "D₀" => Coeff n M

private def dLabel (j : Fin (Fintype.card P.V.val)) : Ω[𝓑⁄D₀] :=
  D D₀ 𝓑 ((1 : D₀) ⊗ₜ[A ⧸ G.I] ((Fintype.equivFin P.V.val).symm j).val)

private theorem generated (a : P.alg.obj) :
    D D₀ 𝓑 ((1 : D₀) ⊗ₜ[A ⧸ G.I] a) ∈ Submodule.span 𝓑 (Set.range (dLabel n M P)) := by
  let ι : P.alg.obj →ₐ[A ⧸ G.I] 𝓑 := Algebra.TensorProduct.includeRight
  change D D₀ 𝓑 (ι a) ∈ _
  have ha : a ∈ Algebra.adjoin (A ⧸ G.I) (P.V.val : Set P.alg.obj) := by
    rw [P.V.property]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    apply Submodule.subset_span
    refine ⟨Fintype.equivFin P.V.val ⟨x, hx⟩, ?_⟩
    rw [dLabel, Equiv.symm_apply_apply]
    rfl
  | algebraMap z =>
    rw [ι.commutes, IsScalarTower.algebraMap_apply (A ⧸ G.I) D₀ 𝓑, Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

private theorem span_dLabel : Submodule.span 𝓑 (Set.range (dLabel n M P)) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation D₀ 𝓑]
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun z => ?_)
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have he : c ⊗ₜ[A ⧸ G.I] a = c • ((1 : D₀) ⊗ₜ[A ⧸ G.I] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, Derivation.map_smul]
    exact Submodule.smul_of_tower_mem _ _ (generated n M P a)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

@[instance_reducible] private def rationalScalars {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : R)) : Algebra ℚ T := by
  have hu (m : ℕ) (hm : m ≠ 0) : IsUnit (m : R) := by
    induction m using Nat.recOnMul with
    | zero => exact absurd rfl hm
    | one => rw [Nat.cast_one]; exact isUnit_one
    | prime p h => exact hp ⟨p, h⟩
    | mul a b ha hb =>
      obtain ⟨ha₀, hb₀⟩ := mul_ne_zero_iff.mp hm
      rw [Nat.cast_mul]
      exact (ha ha₀).mul (hb hb₀)
  refine ((algebraMap R T).comp (IsLocalization.lift (M := nonZeroDivisors ℤ)
    (S := ℚ) (g := algebraMap ℤ R) ?_)).toAlgebra
  rintro ⟨m, hm⟩
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hm
  change IsUnit (algebraMap ℤ R m)
  change IsUnit (m : R)
  cases m with
  | ofNat n =>
    change IsUnit ((n : ℤ) : R)
    rw [Int.cast_natCast]
    exact hu n (fun h => hn (by rw [h]; rfl))
  | negSucc n =>
    rw [Int.cast_negSucc, IsUnit.neg_iff]
    exact hu _ (Nat.succ_ne_zero _)

section
open Masullo.ADII.Hab.PowerDescent MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {V K : Type} [CommRing V] [CommRing K] [Algebra V K]
local notation "v" => dLabel n M P

private def baseLabel (j : Fin 1 × P.V.val) : 𝓑 :=
  (1 : D₀) ⊗ₜ[A ⧸ G.I] j.2.val

local notation "b" => baseLabel n M P
variable (Z : PolynomialNerve V K (Fintype.card P.V.val)) (g : V →+* Coeff n M) (t : V)

private def labelVar (j : Fin 1 × P.V.val) : Z.ring 0 :=
  ⟨X (labels P (Fintype.equivFin _) 0 j), Z.hasX 0 _⟩

variable (L :
    TangentChart (R := Coeff n M) (B := Coeff n M ⊗[A ⧸ G.I] P.alg.obj)
    (Z.modules ⋙ ModuleCat.extendScalars g) (dLabel n M P))
local notation "evalZ[" i "]" => onIntegral Z v g L i

private structure LabelCoordinates : Prop where
  mul : ∀ (i : ℕ) (x y : Z.ring i), evalZ[i] (x*y) = evalZ[i] x * evalZ[i] y
  one : evalZ[0] 1 = 1
  variable_value : ∀ j, evalZ[0] (labelVar P Z j) = algebraMap 𝓑 _ ((b) j)
  edge : ∀ j, ∃ z : Z.ring 1, t • z = chartStep Z 0 (labelVar P Z j) ∧
    evalZ[1] z = ADII.Hab.TangentNerve.coordinate (ADII.Hab.TangentNerve.tangent 𝓑 v)
      (0 : Fin 1) (LinearMap.proj (Fintype.equivFin P.V.val j.2))

private theorem base_eval (a : A →+* V)
    (ha : ∀ x, g (a x) = toCoeff n M (G.psi n.val n.ne_zero x))
    (p : MvPolynomial (Fin 1 × P.V.val) A) :
    MvPolynomial.eval₂Hom ((algebraMap D₀ 𝓑).comp (g.comp a)) (b) p =
      (1 : D₀) ⊗ₜ[A ⧸ G.I] (presentation P.alg P.V 0).eval p := by
  let ι : P.alg.obj →ₐ[A ⧸ G.I] 𝓑 := Algebra.TensorProduct.includeRight
  refine RingHom.congr_fun (f := MvPolynomial.eval₂Hom _ (b))
    (g := ι.toRingHom.comp (presentation P.alg P.V 0).eval)
    (MvPolynomial.ringHom_ext (fun x => ?_) (fun j => ?_)) p
  · rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, ha, RingHom.comp_apply,
      Presentation.eval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, ι.commutes, IsScalarTower.algebraMap_apply (A ⧸ G.I) D₀ 𝓑]
    rfl
  · rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Presentation.eval, MvPolynomial.eval₂Hom_X']
    rfl

private theorem upstairs_eval (a : A →+* V) (p : MvPolynomial (Fin 1 × P.V.val) A) :
    (MvPolynomial.eval₂Hom ((algebraMap V (Z.ring 0)).comp a) (labelVar P Z) p).val =
      MvPolynomial.map ((algebraMap V K).comp a) (rename (labels P (Fintype.equivFin _) 0) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, rename_C, map_C, RingHom.comp_apply]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Subalgebra.coe_add, hx, hy]
  | mul_X x j hx =>
    rw [map_mul, map_mul, map_mul, Subalgebra.coe_mul, hx, MvPolynomial.eval₂Hom_X', rename_X, map_X]
    rfl

private theorem chart_firstOrder
    [Algebra ℚ 𝓑] [Module.Finite 𝓑 Ω[𝓑⁄D₀]] [Module.Projective 𝓑 Ω[𝓑⁄D₀]]
    (hc : LabelCoordinates n M P Z g t L)
    (ht : IsUnit (algebraMap V K t)) (a : A →+* V)
    (ha : ∀ x, g (a x) = toCoeff n M (G.psi n.val n.ne_zero x))
    {i : ℕ} {ω z} (hz : ChartExpression n M P (Fintype.equivFin _) Z t ((algebraMap V K).comp a) i ω z) :
    FirstOrder Z v g t L i ω z := by
  induction hz with
  | function p z hz =>
    have he := FirstOrder.polynomial Z v g t L (span_dLabel n M P) hc.mul hc.one
      a (b) (labelVar P Z)
    have he' := fun h => he h p
    rw [base_eval n M P g a ha, Subtype.ext ((upstairs_eval P Z a p).trans hz.symm)] at he'
    refine he' (fun j => ?_)
    obtain ⟨y, hy, hw⟩ := hc.edge j
    refine FirstOrder.label Z v g t L _ (Fintype.equivFin P.V.val j.2) ?_ (hc.variable_value j) y hy hw
    rw [dLabel, Equiv.symm_apply_apply, baseLabel]
  | differential _ y hy ih =>
    exact FirstOrder.differential Z v g t L ht ih hy
  | wedge _ _ h ih ih' =>
    exact FirstOrder.wedge Z v g t L (span_dLabel n M P) hc.mul ih ih' h

end

variable (N : Normalized G)
local notation "𝓥" => Localization (commonDenoms N n M)
local notation "𝓚" => Localization N.denoms
local notation "𝓩" => rationalDiagram N n M 𝓥 𝓚 P
open scoped ChangeOfRings

section

open Masullo.ADII.Hab.PowerDescent Masullo.ADII.ToricPresentation MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {V K : Type} [CommRing V] [CommRing K] [Algebra A V] [Algebra A K] [Algebra V K]
  [IsScalarTower A V K] [IsLocalization N.denoms K]

include N in
private theorem ambient_injective (S : Submonoid A) [IsLocalization S V] :
    Function.Injective (algebraMap V K) := by
  let := N.torsionFree
  have hr : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ (⟨k,hk,rfl⟩|⟨m,hm,rfl⟩)
    · refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hk).mp
        (by simpa only [zsmul_eq_mul] using hx)
    · exact (isLeftRegular_iff_isRegular.mp (N.regular m hm)).mem_nonZeroDivisors
  apply (IsLocalization.injective_iff_map_algebraMap_eq S (algebraMap V K)).mpr
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
  exact congrArg _ (IsLocalization.injective (S := K) hr h)

private def labelPoint (j : Fin (Fintype.card P.V.val)) : 𝓑 :=
  (1 : D₀) ⊗ₜ[A ⧸ G.I] ((Fintype.equivFin P.V.val).symm j).val

local notation "t" => algebraMap A V (N.d n.val)
local notation "Z" => downstairs N V K n.val P (Fintype.equivFin _) n.property
local notation "a" => RingHom.comp (algebraMap A V) (G.psi n.val n.ne_zero)

private theorem divided_stage (g : V →+* D₀) (hg : g.comp (algebraMap A V) = toCoeff n M)
    (L : ChartLift 𝓑 g t) (x : Fin (Fintype.card P.V.val) → L.U)
    (hx : ∀ j, L.reduce (x j) = labelPoint n M P j) (i : ℕ) :
    DividedChart ((Z).ring i) t (vertexValues L x i) := by
  let e := Fintype.equivFin P.V.val
  let σ := Fin ((i+1)*Fintype.card P.V.val)
  let j : σ → P.alg.obj := fun z => (e.symm (finProdFinEquiv.symm z).2).val
  let ι : P.alg.obj →ₐ[A ⧸ G.I] 𝓑 := Algebra.TensorProduct.includeRight
  let b : A →+* P.alg.obj := (algebraMap (A ⧸ G.I) P.alg.obj).comp (Ideal.Quotient.mk G.I)
  let f : MvPolynomial σ V →+* L.U := (aeval (vertexValues L x i)).toRingHom
  have he : (L.reduce.comp f).comp (MvPolynomial.map (a)) =
      ι.toRingHom.comp (eval₂Hom b j) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change L.reduce (aeval (vertexValues L x i) (MvPolynomial.map (a) (C r))) =
        ι (eval₂Hom b j (C r))
      rw [map_C, aeval_C, L.scalar, RingHom.comp_apply, show g (algebraMap A V _) = _ from RingHom.congr_fun hg _,
        eval₂Hom_C, show b r = algebraMap _ _ (Ideal.Quotient.mk G.I r) from rfl,
        ι.commutes, IsScalarTower.algebraMap_apply (A ⧸ G.I) D₀ 𝓑]
      rfl
    · intro z
      change L.reduce (aeval (vertexValues L x i) (MvPolynomial.map (a) (X z))) =
        ι (eval₂Hom b j (X z))
      rw [map_X, aeval_X, vertexValues, hx, eval₂Hom_X']
      rfl
  refine ⟨(Z).hasX i, ?_⟩
  refine ⟨{z | ∃ y ∈ (equations P e).ideal i, C (algebraMap A K (N.d n.val)) * z =
      MvPolynomial.map ((algebraMap A K).comp (G.psi n.val n.ne_zero)) y}, rfl, ?_⟩
  rintro z ⟨y,hy,hz⟩
  refine ⟨MvPolynomial.map (a) y, ?_, (L.kernel _).mp ?_⟩
  · rw [← IsScalarTower.algebraMap_apply, MvPolynomial.map_map, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq, hz]
  · have hh : eval₂Hom b j y = 0 := hy
    exact (RingHom.congr_fun he y).trans ((congrArg ι hh).trans (map_zero _))

private theorem divided_edge (j : Fin (Fintype.card P.V.val)) :
    ∃ z : (Z).ring 1, t • z = chartStep (Z) 0 (Displacements.variableAt (Z) j) := by
  let e := Fintype.equivFin P.V.val
  let σ := Fin (2 * Fintype.card P.V.val)
  let f : MvPolynomial σ A :=
    X (finProdFinEquiv ((1 : Fin 2),j)) - X (finProdFinEquiv ((0 : Fin 2),j))
  have hf : f ∈ (equations P e).ideal 1 := by
    simp only [equations, blockEquations, RingHom.mem_ker, f, map_sub, eval₂Hom_X',
      Equiv.symm_apply_apply, sub_self]
  have hu : IsUnit (algebraMap A K (N.d n.val)) := IsLocalization.map_units K
    (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
  let w := MvPolynomial.map ((algebraMap A K).comp (G.psi n.val n.ne_zero)) f
  obtain ⟨z,hz⟩ := (show C (algebraMap A K (N.d n.val)) ∣ w from (hu.map C).dvd)
  have hz' : z ∈ (Z).ring 1 := Algebra.subset_adjoin (Or.inr ⟨_,hf,hz.symm⟩)
  refine ⟨⟨z,hz'⟩, Subtype.ext ?_⟩
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply V K, ← IsScalarTower.algebraMap_apply A V K, MvPolynomial.algebraMap_eq]
  refine hz.symm.trans ?_
  rw [chartStep, Fin.sum_univ_two]
  simp only [w, f, map_sub, map_X, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg, Subalgebra.coe_sub,
    PolynomialNerve.subst_val, Displacements.variableAt, rename_X, blockIndex, Equiv.symm_apply_apply]
  rfl

section

-- Localizing at the fibre units allows the coefficient map to factor through D₀.
private theorem localized_residue (g : V →+* D₀) (hg : g.comp (algebraMap A V) = toCoeff n M)
    [IsLocalization (commonDenoms N n M) V]
    (W : Type) [CommRing W] [Algebra V W]
    (hunit : ∀ v, IsUnit (g v) → IsUnit (algebraMap V W v)) :
    ∃ b : D₀ →+* (W ⧸ Ideal.span {algebraMap V W t}),
      ∀ v, b (g v) = algebraMap V _ v := by
  let I : Ideal W := Ideal.span {algebraMap V W t}
  let Q := W ⧸ I
  let c : V →+* Q := algebraMap V Q
  have ht : c t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let f := c.comp (algebraMap A V)
  have hker : G.J n.val ≤ RingHom.ker f := by
    rw [← N.generates _ n.property, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact ht
  let qbase := Ideal.Quotient.lift (G.J n.val) f (fun _ hz => hker hz)
  have hqbase (z : A) : qbase (Ideal.Quotient.mk (G.J n.val) z) = f z := rfl
  have hM (s : M) : IsUnit (qbase s.val) := by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective s.val
    have hz' : IsUnit (g (algebraMap A V z)) := by
      rw [show g (algebraMap A V z) = toCoeff n M z from RingHom.congr_fun hg z,
        toCoeff_apply, hz]
      exact IsLocalization.map_units D₀ s
    rw [← hz, hqbase]
    have hu := (hunit (algebraMap A V z) hz').map (Ideal.Quotient.mk I)
    exact hu
  let b : D₀ →+* Q := IsLocalization.lift hM
  refine ⟨b, fun v => ?_⟩
  suffices b.comp g = c from RingHom.congr_fun this v
  apply IsLocalization.ringHom_ext (commonDenoms N n M)
  rw [RingHom.comp_assoc, hg]
  apply RingHom.ext
  intro z
  change b (toCoeff n M z) = f z
  rw [toCoeff_apply, IsLocalization.lift_eq]
  exact hqbase z

-- Every transformed equation is a multiple of the parameter in the chart,
-- so reduction induces the map from the smooth algebra with the Adams scalars.
private theorem chart_reduction (g : V →+* D₀) (hg : g.comp (algebraMap A V) = toCoeff n M)
    [IsLocalization (commonDenoms N n M) V] (i : ℕ)
    (W : Type) [CommRing W] [Algebra V W] (f : (Z).ring i →ₐ[V] W)
    (hunit : ∀ v, IsUnit (g v) → IsUnit (algebraMap V W v)) :
    ∃ b : 𝓑 →+* (W ⧸ Ideal.span {algebraMap V W t}),
      (∀ v, b (algebraMap D₀ 𝓑 (g v)) = algebraMap V _ v) ∧
      ∀ j : Fin ((i+1)*Fintype.card P.V.val),
        b (labelPoint n M P (finProdFinEquiv.symm j).2) =
          Ideal.Quotient.mk _ (f ⟨X j,(Z).hasX i j⟩) := by
  let I : Ideal W := Ideal.span {algebraMap V W t}
  let Q := W ⧸ I
  let π : W →+* Q := Ideal.Quotient.mk I
  let E := (Z).ring i
  let e := Fintype.equivFin P.V.val
  let σ := Fin ((i+1)*Fintype.card P.V.val)
  let j : σ → P.alg.obj := fun z => (e.symm (finProdFinEquiv.symm z).2).val
  let β := (algebraMap (A ⧸ G.I) P.alg.obj).comp (Ideal.Quotient.mk G.I)
  let q := eval₂Hom β j
  let c := (algebraMap A V).comp (G.psi n.val n.ne_zero)
  let h := eval₂Hom ((algebraMap V E).comp c) (fun j : σ => (⟨X j,(Z).hasX i j⟩ : E))
  let k := (π.comp f.toRingHom).comp h
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨p,rfl⟩ := (presentation P.alg P.V i).eval_surjective z
    refine ⟨rename (labels P e i) p, ?_⟩
    have hw : j ∘ labels P e i = (presentation P.alg P.V i).gen := by
      funext j'
      simp only [Function.comp_apply, labels, j, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.prodCongr_apply, Prod.map_snd, presentation_gen]
    unfold q
    rw [eval₂Hom_rename, hw]
    rfl
  have hmap : E.val.toRingHom.comp h =
      MvPolynomial.map (σ := σ) ((algebraMap A K).comp (G.psi n.val n.ne_zero)) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      change (h (C d)).val = MvPolynomial.map _ (C d)
      unfold h c
      rw [eval₂Hom_C, map_C, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply V K,
        ← IsScalarTower.algebraMap_apply A V K, MvPolynomial.algebraMap_eq]
    · intro j'
      change (h (X j')).val = MvPolynomial.map _ (X j')
      unfold h
      rw [map_X, eval₂Hom_X']
  have hker : RingHom.ker q ≤ RingHom.ker k := by
    intro p hp
    have hu : IsUnit (algebraMap A K (N.d n.val)) := IsLocalization.map_units K
      (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
    let ψ := (algebraMap A K).comp (G.psi n.val n.ne_zero)
    obtain ⟨z,hz⟩ := (show C (algebraMap A K (N.d n.val)) ∣ MvPolynomial.map ψ p from (hu.map C).dvd)
    have hp' : p ∈ (equations P e).ideal i := hp
    have hz' : z ∈ E := Algebra.subset_adjoin (Or.inr ⟨_,hp',hz.symm⟩)
    have he : algebraMap V E t * ⟨z,hz'⟩ = h p := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply V K,
        ← IsScalarTower.algebraMap_apply A V K, MvPolynomial.algebraMap_eq]
      exact hz.symm.trans (RingHom.congr_fun hmap p).symm
    change π (f (h p)) = 0
    rw [← he, map_mul, f.commutes, map_mul, show π (algebraMap V W t) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
  let bR := q.liftOfSurjective hq ⟨k,hker⟩
  have hbR (p : MvPolynomial σ A) : bR (q p) = k p :=
    RingHom.liftOfSurjective_comp_apply q hq ⟨k,hker⟩ p
  obtain ⟨bD,hbD⟩ := localized_residue n M N g hg W hunit
  have hscalar (s : A ⧸ G.I) : bR (algebraMap _ P.alg.obj s) = bD (algebraMap _ D₀ s) := by
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective s
    have hC : q (C d) = algebraMap _ P.alg.obj (Ideal.Quotient.mk G.I d) := eval₂Hom_C _ _ _
    rw [← hC, hbR]
    change π (f (h (C d))) = bD (adamsResidue n M (Ideal.Quotient.mk G.I d))
    unfold h
    rw [eval₂Hom_C, RingHom.comp_apply, f.commutes, adamsResidue_mk,
      ← show g (algebraMap A V (G.psi n.val n.ne_zero d)) =
        toCoeff n M (G.psi n.val n.ne_zero d) from RingHom.congr_fun hg _,
      ← show c d = algebraMap A V (G.psi n.val n.ne_zero d) from rfl, hbD]
    rfl
  let : Algebra D₀ Q := bD.toAlgebra
  let : Algebra (A ⧸ G.I) Q := (bD.comp (algebraMap (A ⧸ G.I) D₀)).toAlgebra
  have : IsScalarTower (A ⧸ G.I) D₀ Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let bR' : P.alg.obj →ₐ[A ⧸ G.I] Q :=
    { bR with commutes' := hscalar }
  let b := Algebra.TensorProduct.lift (Algebra.ofId D₀ Q) bR' (fun _ _ => Commute.all _ _)
  refine ⟨b.toRingHom, fun v => (b.commutes (g v)).trans (hbD v), fun j' => ?_⟩
  change b ((1 : D₀) ⊗ₜ[A ⧸ G.I] j j') = π (f ⟨X j',(Z).hasX i j'⟩)
  unfold b
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change bR (j j') = _
  rw [← show q (X j') = j j' from eval₂Hom_X' _ _ _, hbR]
  change π (f (h (X j'))) = _
  unfold h
  rw [eval₂Hom_X']

end
end

open ADII.Hab.TangentNerve
open scoped Simplicial
local notation "τ" => algebraMap A 𝓥 (N.d n.val)
local notation "g₀" => atDivisor N n M 𝓥
local notation "Z₀" => chart N n M 𝓥 𝓚 P

/-- Paper: Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
In one degree of the divided chart, integral functions vanishing on all
displaced lifts are divisible by the parameter after localizing at the
elements that are units on the chosen fibre. -/
private theorem displacement_detects (hp : ∀ q : Nat.Primes, IsUnit (q.val : D₀))
    (L : ChartLift 𝓑 g₀ τ) (x : Fin (Fintype.card P.V.val) → L.U)
    (hx : ∀ j, L.reduce (x j) = labelPoint n M P j) :
    letI := (toAmbient N n M 𝓥 𝓚).toAlgebra
    ∀ (F : Displacements (Z₀) L x) (i : ℕ) (z : (Z₀).ring i),
      (∀ y, L.reduce (F.eval i y z) = 0) →
      ∃ s, IsUnit (g₀ s) ∧ ∃ w : (Z₀).ring i, s • z = τ • w := by
  let := (toAmbient N n M 𝓥 𝓚).toAlgebra
  have := ambient_tower N n M 𝓥 𝓚
  let : Algebra ℚ 𝓑 := rationalScalars hp
  intro F i z hz
  have ht : IsUnit (algebraMap 𝓥 𝓚 τ) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units 𝓚
      (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
  let e (y : Fin ((i+1)*Fintype.card P.V.val) → L.U) :=
    F.eval i (fun j k => y (finProdFinEquiv (j,k)))
  refine detect_after_localization (F.divided i)
    (ambient_injective N (commonDenoms N n M)) ht ?_ e ?_ z (fun y => hz _)
  · intro W _ _ f hunit
    obtain ⟨b,hb,hlabel⟩ := chart_reduction n M P N g₀ (atDivisor_comp N n M 𝓥)
      i W f hunit
    refine ⟨b,hb,fun j => ?_⟩
    rw [vertexValues, hx, hlabel]
    rfl
  · intro y j
    unfold e
    rw [F.variable_value, Equiv.apply_symm_apply]
    rfl

section
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial


private theorem stage_onto (hp : ∀ q : Nat.Primes, IsUnit (q.val : D₀))
    (L : ChartLift 𝓑 g₀ τ) (x : Fin (Fintype.card P.V.val) → L.U)
    (hx : ∀ j, L.reduce (x j) = labelPoint n M P j) :
    letI := (toAmbient N n M 𝓥 𝓚).toAlgebra
    ∀ (F : Displacements (Z₀) L x) (i : ℕ)
      (a : (ModuleCat.extendScalars g₀).obj ((Z₀).modules.obj ⦋i⦌) →ₗ[D₀]
        SymmetricAlgebra 𝓑 (Module.Dual 𝓑 ((Fin (i+1) → Fin (Fintype.card P.V.val) → 𝓑) ⧸
          diagonal (tangent 𝓑 (dLabel n M P)) i))),
      (∀ (y : Fin (i+1) → Fin (Fintype.card P.V.val) → L.U) (z : (Z₀).ring i),
        value ((diagonal (tangent 𝓑 (dLabel n M P)) i).mkQ (fun j k => L.reduce (y j k)))
          (a ((1 : D₀) ⊗ₜ[𝓥,g₀] z)) = L.reduce (F.eval i y z)) →
      Function.Surjective a := by
  let := (toAmbient N n M 𝓥 𝓚).toAlgebra
  have := ambient_tower N n M 𝓥 𝓚
  let : Algebra ℚ 𝓑 := rationalScalars hp
  have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
  have : Module.Finite 𝓑 Ω[𝓑⁄D₀] := KaehlerDifferential.finite D₀ 𝓑
  intro F i a ha
  let e := Fintype.equivFin P.V.val
  let σ := Fin ((i+1)*Fintype.card P.V.val)
  let b := (algebraMap (A ⧸ G.I) P.alg.obj).comp (Ideal.Quotient.mk G.I)
  let w := fun j => (e.symm j).val
  let q := eval₂Hom b (fun j : σ => w (finProdFinEquiv.symm j).2)
  let Z := Z₀
  let c := (algebraMap A 𝓥).comp (G.psi n.val n.ne_zero)
  let h := eval₂Hom ((algebraMap 𝓥 (Z.ring i)).comp c)
    (fun j : σ => (⟨X j,Z.hasX i j⟩ : Z.ring i))
  refine F.normal_surjective w i (span_dLabel n M P) q ?_ (fun j => eval₂Hom_X' _ _ j)
    ?_ h (fun d => ⟨c d,eval₂Hom_C _ _ d⟩) (fun j => eval₂Hom_X' _ _ j) ?_ ?_ a ha
  · intro z
    obtain ⟨p,rfl⟩ := (presentation P.alg P.V i).eval_surjective z
    refine ⟨rename (labels P e i) p, ?_⟩
    have hw : (fun j : σ => w (finProdFinEquiv.symm j).2) ∘ labels P e i =
        (presentation P.alg P.V i).gen := by
      funext j
      simp only [Function.comp_apply, labels, w, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.prodCongr_apply, Prod.map_snd, presentation_gen]
    unfold q
    rw [eval₂Hom_rename, hw]
    rfl
  · intro s
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨z,eval₂Hom_C _ _ _⟩
  · intro p y
    let ι : P.alg.obj →ₐ[A ⧸ G.I] 𝓑 := Algebra.TensorProduct.includeRight
    suffices (L.reduce.comp (F.eval i y).toRingHom).comp h = ι.toRingHom.comp q from
      RingHom.congr_fun this p
    apply MvPolynomial.ringHom_ext
    · intro s
      change L.reduce (F.eval i y (h (C s))) = ι (q (C s))
      have he : g₀ (algebraMap A 𝓥 (G.psi n.val n.ne_zero s)) =
          toCoeff n M (G.psi n.val n.ne_zero s) := RingHom.congr_fun (atDivisor_comp N n M 𝓥) _
      unfold h q c
      rw [eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, AlgHom.commutes, L.scalar,
        he, eval₂Hom_C, show b s = algebraMap _ _ (Ideal.Quotient.mk G.I s) from rfl,
        ι.commutes, IsScalarTower.algebraMap_apply (A ⧸ G.I) D₀ 𝓑]
      rfl
    · intro j
      change L.reduce (F.eval i y (h (X j))) = ι (q (X j))
      have ht : L.reduce (algebraMap 𝓥 L.U τ) = 0 := (L.kernel _).mpr dvd_rfl
      unfold h q
      rw [eval₂Hom_X', F.variable_value, map_add, map_mul, ht, zero_mul, add_zero, hx, eval₂Hom_X']
      rfl
  · intro p hp
    have hu : IsUnit (algebraMap A 𝓚 (N.d n.val)) := IsLocalization.map_units 𝓚
      (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
    let ψ := (algebraMap A 𝓚).comp (G.psi n.val n.ne_zero)
    obtain ⟨z,hz⟩ := (show C (algebraMap A 𝓚 (N.d n.val)) ∣ MvPolynomial.map ψ p from (hu.map C).dvd)
    have hp' : p ∈ (equations P e).ideal i := hp
    have hz' : z ∈ Z.ring i := Algebra.subset_adjoin (Or.inr ⟨_,hp',hz.symm⟩)
    refine ⟨⟨z,hz'⟩, Subtype.ext ?_⟩
    rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply 𝓥 𝓚, ← IsScalarTower.algebraMap_apply A 𝓥 𝓚, MvPolynomial.algebraMap_eq]
    refine hz.symm.trans ?_
    suffices MvPolynomial.map (σ := σ) ψ = (Z.ring i).val.toRingHom.comp h from
      RingHom.congr_fun this p
    apply MvPolynomial.ringHom_ext
    · intro d
      change MvPolynomial.map ψ (C d) = (h (C d)).val
      unfold h c ψ
      rw [map_C, eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply 𝓥 𝓚,
        ← IsScalarTower.algebraMap_apply A 𝓥 𝓚, MvPolynomial.algebraMap_eq]
    · intro j
      change MvPolynomial.map ψ (X j) = (h (X j)).val
      unfold h
      rw [map_X, eval₂Hom_X']

end

private theorem normal_stage (hp : ∀ q : Nat.Primes, IsUnit (q.val : D₀))
    (L : ChartLift 𝓑 g₀ τ) (x : Fin (Fintype.card P.V.val) → L.U)
    (hx : ∀ j, L.reduce (x j) = labelPoint n M P j) :
    letI := (toAmbient N n M 𝓥 𝓚).toAlgebra
    ∀ (F : Displacements (Z₀) L x) (i : ℕ),
      Nonempty (F.Stage (dLabel n M P) i) := by
  let := (toAmbient N n M 𝓥 𝓚).toAlgebra
  let : Algebra ℚ 𝓑 := rationalScalars hp
  have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
  have : Module.Finite 𝓑 Ω[𝓑⁄D₀] := KaehlerDifferential.finite D₀ 𝓑
  intro F i
  obtain ⟨a,ha⟩ := F.normal_coordinates (dLabel n M P) i
    (fun j => by rw [hx]; rfl) (span_dLabel n M P)
  have ht : g₀ τ = 0 := (RingHom.congr_fun (atDivisor_comp N n M 𝓥) _).trans
    (toCoeff_d n M N)
  have hi := injective_of_detection n M g₀ F (dLabel n M P) i (atDivisor_comp N n M 𝓥) ht
    a ha (displacement_detects n M P N hp L x hx F i)
  exact ⟨⟨LinearEquiv.ofBijective a ⟨hi, stage_onto n M P N hp L x hx F i a ha⟩, ha⟩⟩

private theorem tangent_coordinates (hp : ∀ q : Nat.Primes, IsUnit (q.val : D₀)) :
    letI := (toAmbient N n M 𝓥 𝓚).toAlgebra
    ∃ L : TangentChart (B := 𝓑) 𝓩 (dLabel n M P),
      LabelCoordinates n M P (chart N n M 𝓥 𝓚 P) (atDivisor N n M 𝓥)
        (algebraMap A 𝓥 (N.d n.val)) L := by
  let := (toAmbient N n M 𝓥 𝓚).toAlgebra
  have := ambient_tower N n M 𝓥 𝓚
  let : Algebra ℚ 𝓑 := rationalScalars hp
  have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
  have : Module.Finite 𝓑 Ω[𝓑⁄D₀] := KaehlerDifferential.finite D₀ 𝓑
  let Z := chart N n M 𝓥 𝓚 P
  let g := atDivisor N n M 𝓥
  obtain ⟨L⟩ := exists_chartLift N n M g (atDivisor_comp N n M 𝓥) (commonDenoms N n M) 𝓑
  choose x hx using fun j => L.onto (labelPoint n M P j)
  have hi : Function.Injective (algebraMap 𝓥 𝓚) :=
    ambient_injective N (commonDenoms N n M)
  obtain ⟨F⟩ := displacements_exist Z L x hi
    (divided_stage n M P N g (atDivisor_comp N n M 𝓥) L x hx)
  let a := fun i => (normal_stage n M P N hp L x hx F i).some
  obtain ⟨hm,ho,hv,he⟩ := F.chart_values (dLabel n M P) (span_dLabel n M P) a
  refine ⟨F.chart (dLabel n M P) (span_dLabel n M P) a, hm, ho, ?_, ?_⟩
  · rintro ⟨j,u⟩
    have h := hv (Fintype.equivFin _ u)
    rw [hx, labelPoint, Equiv.symm_apply_apply] at h
    rw [Subsingleton.elim j 0]
    exact h
  · rintro ⟨j,u⟩
    rw [Subsingleton.elim j 0]
    obtain ⟨z,hz⟩ := divided_edge n P N (V := 𝓥) (K := 𝓚) (Fintype.equivFin _ u)
    exact ⟨z,hz,he _ _ hz⟩

private theorem chart_symbols (hp : ∀ q : Nat.Primes, IsUnit (q.val : D₀)) :
    letI := (toAmbient N n M 𝓥 𝓚).toAlgebra
    letI : Algebra ℚ 𝓑 := rationalScalars hp
    letI : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
    letI : Module.Finite 𝓑 Ω[𝓑⁄D₀] := KaehlerDifferential.finite D₀ 𝓑
    let Z := chart N n M 𝓥 𝓚 P
    let g := atDivisor N n M 𝓥
    ∃ L : TangentChart (B := 𝓑) 𝓩 (dLabel n M P), ∀ i ω z,
      ChartExpression n M P (Fintype.equivFin _) Z (algebraMap A 𝓥 (N.d n.val))
        ((algebraMap A 𝓚).comp (G.psi n.val n.ne_zero)) i ω z →
      ADII.Hab.TangentNerve.Represents (span_dLabel n M P) i
        (L.coord i ((1 : D₀) ⊗ₜ[𝓥,g] z)) ω := by
  let := (toAmbient N n M 𝓥 𝓚).toAlgebra
  have := ambient_tower N n M 𝓥 𝓚
  let : Algebra ℚ 𝓑 := rationalScalars hp
  have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
  have : Module.Finite 𝓑 Ω[𝓑⁄D₀] := KaehlerDifferential.finite D₀ 𝓑
  intro Z g
  obtain ⟨L, hL⟩ := tangent_coordinates n M P N hp
  refine ⟨L, fun i ω z hz => ?_⟩
  have ht : IsUnit (algebraMap 𝓥 𝓚 (algebraMap A 𝓥 (N.d n.val))) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units 𝓚
      (⟨_, Submonoid.subset_closure (Or.inr ⟨_, n.property, rfl⟩)⟩ : N.denoms)
  let a := (algebraMap A 𝓥).comp (G.psi n.val n.ne_zero)
  have ha (x : A) : g (a x) = toCoeff n M (G.psi n.val n.ne_zero x) :=
    RingHom.congr_fun (atDivisor_comp N n M 𝓥) _
  rw [IsScalarTower.algebraMap_eq A 𝓥 𝓚] at hz
  exact FirstOrder.represents Z (dLabel n M P) g _ L (span_dLabel n M P)
    (chart_firstOrder n M P Z g _ L hL ht a ha hz)

end

section
open scoped TensorProduct
open KaehlerDifferential
variable (N : Normalized G) (k : Choice) (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (P : Pair G)

/-- Paper: Complete Lemma II.3.1.2.1, pp. 173–174, and Proposition II.3.2.1.1, p. 177.
In one degree of one presentation, identify the forms with alternating cohomology of
the single order chart. On differential expressions the identification is evaluated
by pulling back along the power substitution. -/
public theorem tangent_symbols (hk : k = .all ∨ n.val.Prime)
    (hp : ∀ q : Nat.Primes, IsUnit (q.val : Coeff n M))
    (hd : ∀ m, 1 < m → m ≠ n.val → IsUnit (toCoeff n M (N.d m))) (i : ℕ) :
    ∃ e : ((forms n M).obj P.alg).X i ≅ rationalModel N n M P i,
      ∀ ω x, Symbol n M N k P i ω x →
        (rationalComparison N n M P k hk hp hd i).hom (e.hom ω) =
          cocycleClass n M N (fractionNerve N k P) i x := by
  let B := Coeff n M ⊗[A ⧸ G.I] P.alg.obj
  let : Algebra ℚ B := rationalScalars (T := B) hp
  have : Algebra.Smooth (A ⧸ G.I) P.alg.obj := P.alg.property
  have : Module.Finite B Ω[B⁄Coeff n M] := KaehlerDifferential.finite (Coeff n M) B
  let a := diagramIso N n M (Localization (commonDenoms N n M)) (Localization N.denoms) P i
  let b := a.symm ≪≫ rationalComparison N n M P k hk hp hd i
  let V := Localization (commonDenoms N n M)
  let K := Localization N.denoms
  let := (toAmbient N n M V K).toAlgebra
  obtain ⟨C, hc⟩ := chart_symbols n M P N hp
  obtain ⟨e, he⟩ := C.alternatingIso (span_dLabel n M P) i
  refine ⟨e ≪≫ a.symm, fun ω x hx => ?_⟩
  obtain ⟨z, hz, hv⟩ := pullback_value N n M V K P k hk hp hd i hx
  let Y := (alternatingCofaceMapComplex (ModuleCat (Coeff n M))).obj (rationalDiagram N n M V K P)
  have h : e.hom ω = b.inv (cocycleClass n M N (fractionNerve N k P) i x) :=
    (ModuleCat.mono_iff_injective (Y.homologyι i)).mp inferInstance
      ((he ω _ (hc i ω z hz)).trans hv.symm)
  exact (congrArg b.hom h).trans (ModuleCat.hom_inv_apply b _)

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
