module

public import Masullo.PartI.Chapter1.HFactorialFiltration

/-! The common denominator for the uncompleted tensor product of prime-wise envelopes. -/

public section
noncomputable section
namespace Masullo.ADII

open scoped TensorProduct

local notation "S" => Polynomial ℤ

universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Definition I.1.2.1.1, p. 30, and Proposition I.1.2.4.3, p. 35.
The presentation has a relatively regular list of equations, or is finite polynomial
with a smooth quotient, where regularity is local. -/
inductive FractionalOrderPresentation : Presentation P R → Prop
  | regular (V : Setup P R) : FractionalOrderPresentation V.toPresentation
  | polynomial (U : Presentation P R)
      (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
      FractionalOrderPresentation U

section

private theorem sw332_26_rational_trunc_comp_iff {T T' : CommAlgCat.{u} P}
    (g : T →ₐ[P] T') (n : ℕ) (hg : Function.Bijective (truncMap g n)) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := T') (Algebra.ofId _ _) n).toRingHom) ↔
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := T) (Algebra.ofId _ _) n).toRingHom) := by
  let i := truncMap (T := CommAlgCat.of P P) (T' := T) (Algebra.ofId _ _) n
  let e := AlgEquiv.ofBijective (truncMap g n) hg
  let eℚ := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) (e.restrictScalars ℤ)
  have hcomp : truncMap (T := CommAlgCat.of P P) (T' := T') (Algebra.ofId _ _) n =
      (truncMap g n).comp i := by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg (reduction T' n) (g.commutes a)).symm
  rw [hcomp]
  have he : rationalMap ((truncMap g n).comp i).toRingHom =
      eℚ.toAlgHom.comp (rationalMap i.toRingHom) :=
    Algebra.TensorProduct.map_id_comp («S» := ℚ) (A := ℚ)
      (truncMap g n).toRingHom.toIntAlgHom i.toRingHom.toIntAlgHom
  rw [he, AlgHom.coe_comp]
  refine ⟨fun h => ⟨fun a b hab => h.injective (congrArg eℚ hab), ?_⟩, eℚ.bijective.comp⟩
  intro b
  obtain ⟨a, ha⟩ := h.surjective (eℚ b)
  exact ⟨a, eℚ.injective ha⟩

end

variable {U : Presentation P R}

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The coefficient map to the uncompleted
fractional tensor product induces an isomorphism modulo hʳ after rationalization. -/
theorem fractionalOrder_rationalTrunc (H : FractionalOrderPresentation U) (r : ℕ+) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := U.toAmbient.Bf U.J) (Algebra.ofId _ _) r).toRingHom) := by
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  cases H with
  | regular V =>
      exact (sw332_26_rational_trunc_comp_iff V.fractionComparison _ (fractional_trunc V k)).2
        ((sw332_26_rational_trunc_comp_iff (toCompletion V.B) _ (completion_trunc V k)).1
          (rational_trunc V k))
  | polynomial _ poly =>
      exact (sw332_26_rational_trunc_comp_iff (toCompletion (U.toAmbient.Bf U.J)) _
        (local_completion_trunc U poly k)).1 (local_rational_trunc U poly k)

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The rational projection τᵣ on B is
induced by reduction modulo hʳ and the inverse of the rational coefficient comparison. -/
def fractionalOrderTau (H : FractionalOrderPresentation U) (r : ℕ+) :
    U.toAmbient.Bf U.J →+* U.T r :=
  U.orderProjection (U.toAmbient.Bf U.J) r (fractionalOrder_rationalTrunc H r)

theorem fractionalOrderTau_def (H : FractionalOrderPresentation U) (r : ℕ+) :
    fractionalOrderTau H r =
      U.orderProjection (U.toAmbient.Bf U.J) r (fractionalOrder_rationalTrunc H r) := by rfl

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The rational projection agrees
with the coefficient quotient map on P. -/
theorem fractionalOrderTau_coeff (H : FractionalOrderPresentation U) (r : ℕ+) (a : P) :
    fractionalOrderTau H r (algebraMap P (U.toAmbient.Bf U.J) a) = U.toT r a := by
  let B := U.toAmbient.Bf U.J
  let P' := CommAlgCat.of P P
  let c := truncMap (T := P') (T' := B) (Algebra.ofId _ _) r
  let e := AlgEquiv.ofBijective (rationalMap c.toRingHom) (fractionalOrder_rationalTrunc H r)
  have hc : rationalMap c.toRingHom
      (Algebra.TensorProduct.includeRight (reduction P' r a)) =
      Algebra.TensorProduct.includeRight (reduction B r (algebraMap P B a)) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  let q : trunc P' r →+* P ⧸ U.a ^ (r : ℕ) :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  rw [fractionalOrderTau_def]
  change rationalMap q (e.symm
    (Algebra.TensorProduct.includeRight (reduction B r (algebraMap P B a)))) = _
  rw [← hc, show (rationalMap c.toRingHom) = e.toAlgHom from rfl, AlgEquiv.coe_toAlgHom,
    e.symm_apply_apply]
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- Paper: Complete Equation (I.1.3.1.1), p. 36. The positive rational-order ideal FʳB
is the kernel of τᵣ. -/
def fractionalOrderIdeal (H : FractionalOrderPresentation U) (r : ℕ+) :
    Ideal (U.toAmbient.Bf U.J) :=
  RingHom.ker (fractionalOrderTau H r)

theorem fractionalOrderIdeal_def (H : FractionalOrderPresentation U) (r : ℕ+) :
    fractionalOrderIdeal H r = RingHom.ker (fractionalOrderTau H r) := by rfl

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The special fibre of the uncompleted
fractional tensor product is the ordinary PD envelope as a P-algebra. -/
theorem fractionalOrder_specialFibre (H : FractionalOrderPresentation U) :
    Nonempty (trunc (U.toAmbient.Bf U.J) 1 ≃ₐ[P] U.C) := by
  cases H with
  | regular V =>
      obtain ⟨e⟩ := integral_fiber V
      exact ⟨(AlgEquiv.ofBijective _ (fractional_trunc V 0)).symm.trans e⟩
  | polynomial _ poly => exact local_integral_fiber U poly

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Reduction ρ on B is the quotient
modulo h followed by the integral special-fibre identification with C. -/
def fractionalOrderRho (H : FractionalOrderPresentation U) : U.toAmbient.Bf U.J →+* U.C :=
  (Classical.choice (fractionalOrder_specialFibre H)).toRingHom.comp
    (reduction (U.toAmbient.Bf U.J) 1)

theorem fractionalOrderRho_def (H : FractionalOrderPresentation U) :
    fractionalOrderRho H =
      (Classical.choice (fractionalOrder_specialFibre H)).toRingHom.comp
        (reduction (U.toAmbient.Bf U.J) 1) := by rfl

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Reduction on B agrees with
the structural map to the ordinary PD envelope on P. -/
theorem fractionalOrderRho_coeff (H : FractionalOrderPresentation U) (a : P) :
    fractionalOrderRho H (algebraMap P (U.toAmbient.Bf U.J) a) = algebraMap P U.C a := by
  rw [fractionalOrderRho_def, RingHom.comp_apply]
  exact (Classical.choice (fractionalOrder_specialFibre H)).commutes a

section

/-- Ring maps to a rational algebra killing hʳ are determined by their values on P, when
the coefficient comparison modulo hʳ is rationally surjective. -/
private theorem hfc338_hom_ext {T : CommAlgCat.{u} P} {K : Type*} [CommRing K] [Algebra ℚ K]
    (r : ℕ) (hs : Function.Surjective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := T) (Algebra.ofId _ _) r).toRingHom))
    (f g : T →+* K) (hfg : ∀ a : P, f (algebraMap P T a) = g (algebraMap P T a))
    (hh : f (algebraMap P T (algebraMap S P h)) ^ r = 0) : f = g := by
  have hk (k : T →+* K) (hk : k (algebraMap P T (algebraMap S P h)) ^ r = 0) :
      ∀ x ∈ level (algebraMap P T (algebraMap S P h)) r, k x = 0 := by
    intro x hx
    rw [level, Ideal.span_singleton_pow] at hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, hk, zero_mul]
  let f₁ : trunc T r →+* K := Ideal.Quotient.lift _ f (hk f hh)
  let g₁ : trunc T r →+* K := Ideal.Quotient.lift _ g (hk g (by rw [← hfg, hh]))
  let F : ℚ ⊗[ℤ] trunc T r →ₐ[ℚ] K := f₁.toIntAlgHom.liftEquiv ℤ ℚ _ K
  let G : ℚ ⊗[ℤ] trunc T r →ₐ[ℚ] K := g₁.toIntAlgHom.liftEquiv ℤ ℚ _ K
  have hF (x : T) : F (Algebra.TensorProduct.includeRight (reduction T r x)) = f x :=
    (AlgHom.liftEquiv_tmul f₁.toIntAlgHom (1 : ℚ) (reduction T r x)).trans (one_smul ℚ (f x))
  have hG (x : T) : G (Algebra.TensorProduct.includeRight (reduction T r x)) = g x :=
    (AlgHom.liftEquiv_tmul g₁.toIntAlgHom (1 : ℚ) (reduction T r x)).trans (one_smul ℚ (g x))
  let i := rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T) (Algebra.ofId _ _) r).toRingHom
  have hi (a : P) : i (Algebra.TensorProduct.includeRight (reduction (CommAlgCat.of P P) r a)) =
      Algebra.TensorProduct.includeRight (reduction T r (algebraMap P T a)) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  have hc : F.comp i = G.comp i := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg F (hi a)).trans ((hF _).trans ((hfg a).trans
      ((hG _).symm.trans (congrArg G (hi a)).symm)))
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := hs (Algebra.TensorProduct.includeRight (reduction T r x))
  rw [← hF, ← hG, ← hy]
  exact DFunLike.congr_fun hc y

/-- The order map kills hʳ. -/
private theorem hfc338_toT_h_pow (U : Presentation P R) (r : ℕ) :
    U.toT r (algebraMap S P h) ^ r = 0 := by
  rw [← map_pow]
  have hm : algebraMap S P h ^ r ∈ U.a ^ r :=
    Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) r
  exact (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hm)).trans (map_zero _)

/-- The variable h vanishes in any P-algebra isomorphic to a special fibre. -/
private theorem hfc338_h_zero {T : CommAlgCat.{u} P} {K : Type*} [CommRing K] [Algebra P K]
    (e : trunc T 1 ≃ₐ[P] K) : algebraMap P K (algebraMap S P h) = 0 := by
  have hz : reduction T 1 (algebraMap P T (algebraMap S P h)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
  exact (e.commutes _).symm.trans ((congrArg e hz).trans (map_zero e))

/-- An order ring A over the same presentation, with a P-algebra map to B which is
surjective modulo every positive power of h and compatible with τ and ρ. -/
private theorem hfc338_comparison {U : Presentation P R} (H : FractionalOrderPresentation U) :
    ∃ (A : CommAlgCat.{u} P) (X : OrderRing U A) (g : A →ₐ[P] U.toAmbient.Bf U.J),
      (∀ r : ℕ+, Function.Surjective (truncMap g r)) ∧
      (∀ r : ℕ+, Function.Surjective (rationalMap (truncMap (T := CommAlgCat.of P P)
        (T' := A) (Algebra.ofId _ _) r).toRingHom)) ∧
      (∀ a : P, X.rho (algebraMap P A a) = algebraMap P U.C a) ∧
      ∃ e : U.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1, Function.Injective e := by
  cases H with
  | regular V =>
      refine ⟨V.B, .onB V, V.fractionComparison, ?_, ?_, ?_, ?_⟩
      · rintro ⟨_ | k, hk⟩
        · exact (Nat.lt_irrefl 0 hk).elim
        exact (fractional_trunc V k).surjective
      · rintro ⟨_ | k, hk⟩
        · exact (Nat.lt_irrefl 0 hk).elim
        exact ((sw332_26_rational_trunc_comp_iff (toCompletion V.B) _ (completion_trunc V k)).1
          (rational_trunc V k)).surjective
      · intro a
        obtain ⟨e, he⟩ := V.rho_factors
        exact (congrArg V.rho ((toCompletion V.B).commutes a)).trans
          ((RingHom.congr_fun he _).trans (e.commutes a))
      · obtain ⟨e, he, _⟩ := integral_fiber_embedding V
        exact ⟨e, he⟩
  | polynomial _ poly =>
      refine ⟨U.toAmbient.Bf U.J, .localB U poly, AlgHom.id P _, ?_, ?_, ?_, ?_⟩
      · intro r x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨reduction _ r y, rfl⟩
      · exact fun r => (fractionalOrder_rationalTrunc (.polynomial U poly) r).surjective
      · intro a
        obtain ⟨e, he⟩ := U.localRho_factors poly
        exact (congrArg (U.localRho poly) ((toCompletion (U.toAmbient.Bf U.J)).commutes a)).trans
          ((RingHom.congr_fun he _).trans (e.commutes a))
      · obtain ⟨e, he, _⟩ := local_integral_fiber_embedding U poly
        exact ⟨e, he⟩

/-- The comparison ring computes τ and ρ on B, and reaches every element of B up to an
element killed by both maps. -/
private theorem hfc338_transfer {U : Presentation P R} (H : FractionalOrderPresentation U) :
    ∃ (A : CommAlgCat.{u} P) (X : OrderRing U A) (g : A →ₐ[P] U.toAmbient.Bf U.J),
      (∀ (r : ℕ+) (x : A), fractionalOrderTau H r (g x) = X.tau r x) ∧
      (∀ x : A, fractionalOrderRho H (g x) = X.rho x) ∧
      ∀ (r : ℕ+) (b : U.toAmbient.Bf U.J), ∃ x : A,
        fractionalOrderTau H r (g x) = fractionalOrderTau H r b ∧
        fractionalOrderRho H (g x) = fractionalOrderRho H b := by
  obtain ⟨A, X, g, hg, hs, hρ, e, he⟩ := hfc338_comparison H
  let t := algebraMap S P h
  let B := U.toAmbient.Bf U.J
  have hC : algebraMap P U.C t = 0 := hfc338_h_zero (Classical.choice (fractionalOrder_specialFibre H))
  refine ⟨A, X, g, fun r x => ?_, fun x => ?_, fun r b => ?_⟩
  · refine RingHom.congr_fun (f := (fractionalOrderTau H r).comp g.toRingHom) (g := X.tau r)
      (hfc338_hom_ext r (hs r) _ _ (fun a => ?_) ?_) x
    · exact (congrArg (fractionalOrderTau H r) (g.commutes a)).trans
        ((fractionalOrderTau_coeff H r a).trans (X.tau_coeff r a).symm)
    · have h1 : (fractionalOrderTau H r).comp g.toRingHom (algebraMap P A t) = U.toT r t :=
        (congrArg (fractionalOrderTau H r) (g.commutes t)).trans (fractionalOrderTau_coeff H r t)
      exact (congrArg (· ^ (r : ℕ)) h1).trans (hfc338_toT_h_pow U r)
  · apply he
    refine RingHom.congr_fun (f := e.comp ((fractionalOrderRho H).comp g.toRingHom))
      (g := e.comp X.rho) (hfc338_hom_ext 1 (hs 1) _ _ (fun a => ?_) ?_) x
    · exact congrArg e ((congrArg (fractionalOrderRho H) (g.commutes a)).trans
        ((fractionalOrderRho_coeff H a).trans (hρ a).symm))
    · have h1 : fractionalOrderRho H (g (algebraMap P A t)) = 0 :=
        (congrArg (fractionalOrderRho H) (g.commutes t)).trans ((fractionalOrderRho_coeff H t).trans hC)
      exact (pow_one _).trans ((congrArg e h1).trans (map_zero e))
  · obtain ⟨y, hy⟩ := hg r (reduction B r b)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : g x - b ∈ level (algebraMap P B t) r := Ideal.Quotient.eq.mp hy
    rw [level, Ideal.span_singleton_pow] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
    refine ⟨x, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · rw [← map_sub, hc, map_mul, map_pow, fractionalOrderTau_coeff, hfc338_toT_h_pow, zero_mul]
    · rw [← map_sub, hc, map_mul, map_pow, fractionalOrderRho_coeff, hC, zero_pow r.ne_zero,
        zero_mul]

private theorem hfc338_mem_F {U : Presentation P R} {A : CommAlgCat.{u} P} (X : OrderRing U A)
    (r : ℕ+) (z : A) : z ∈ X.F r ↔ X.tau r z = 0 := by
  obtain ⟨_ | k, hk⟩ := r
  · exact (Nat.lt_irrefl 0 hk).elim
  exact RingHom.mem_ker

end

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Clause c1. Multiplication by Mᵣ clears
all denominators in the image of τᵣ on B. -/
theorem fractionalOrder_denominator_tau (H : FractionalOrderPresentation U) (r : ℕ+) :
    ∀ b : U.toAmbient.Bf U.J, ∃ a : P, U.toT r a = orderDenominator r • fractionalOrderTau H r b := by
  obtain ⟨A, X, g, hτ, _, hb⟩ := hfc338_transfer H
  intro b
  obtain ⟨x, hx, _⟩ := hb r b
  rw [← hx, hτ]
  exact X.denominator_tau r x

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Clause c2. Multiplication by Mᵣ makes
every element of divided order r lift under ρ to rational order r in B. -/
theorem fractionalOrder_denominator_lift (H : FractionalOrderPresentation U) (r : ℕ+) :
    ∀ c ∈ U.barOrder r, ∃ b ∈ fractionalOrderIdeal H r,
      fractionalOrderRho H b = orderDenominator r • c := by
  obtain ⟨A, X, g, hτ, hρ, _⟩ := hfc338_transfer H
  intro c hc
  obtain ⟨z, hz, hzc⟩ := X.denominator_lift r
    ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, hc, (nsmul_eq_mul _ c).symm⟩)
  refine ⟨g z, ?_, (hρ z).trans hzc⟩
  rw [fractionalOrderIdeal_def, RingHom.mem_ker, hτ]
  exact (hfc338_mem_F X r z).mp hz

/-- Paper: Complete Lemma I.1.3.2.1, p. 37. Clause c3. Reduction modulo h carries
rational order r in B into divided order r in C. -/
theorem fractionalOrder_reduce_le (H : FractionalOrderPresentation U) (r : ℕ+) :
    fractionalOrderRho H '' (fractionalOrderIdeal H r : Set (U.toAmbient.Bf U.J)) ⊆
      (U.barOrder r : Set U.C) := by
  obtain ⟨A, X, g, hτ, hρ, hb⟩ := hfc338_transfer H
  rintro _ ⟨b, hbF, rfl⟩
  obtain ⟨x, hx, hxρ⟩ := hb r b
  have hb0 : fractionalOrderTau H r b = 0 := by
    rwa [SetLike.mem_coe, fractionalOrderIdeal_def, RingHom.mem_ker] at hbF
  rw [← hxρ, hρ]
  exact X.reduce_F_le r ((hfc338_mem_F X r x).mpr ((hτ r x).symm.trans (hx.trans hb0)))

/-- Paper: Complete Example I.1.2.4.2, p. 34. In the toric presentation with T sent to −1,
the equation T + 1 has rational order one. Its square times d₂ has rational order at least
two and reduces to a nonzero element of divided order two. -/
theorem fractionalOrder_toric_witness :
    let V := toric_minus_setup.choose
    let U := V.toPresentation
    let H := FractionalOrderPresentation.regular V
    let B := U.toAmbient.Bf U.J
    let x : Polynomial S := Polynomial.X + 1
    let y := Polynomial.C (d 2) * x ^ 2
    algebraMap (Polynomial S) B x ∈ fractionalOrderIdeal H 1 ∧
      algebraMap (Polynomial S) B x ∉ fractionalOrderIdeal H 2 ∧
      algebraMap (Polynomial S) B y ∈ fractionalOrderIdeal H 2 ∧
      fractionalOrderRho H (algebraMap (Polynomial S) B y) ≠ 0 ∧
      fractionalOrderRho H (algebraMap (Polynomial S) B y) ∈ U.barOrder 2 := by
  intro V U H B x y
  obtain ⟨_, _, hx, h₁, h₂, hw⟩ := toric_filtration_witness
  have hY : y ∈ U.a ^ 2 := (U.a ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hx 2)
  have hy : U.toT 2 y = 0 :=
    (congrArg (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ))
      (Ideal.Quotient.eq_zero_iff_mem.mpr hY)).trans (map_zero _)
  obtain ⟨e, he⟩ := V.rho_factors
  have hρ : (OrderRing.onB V).rho (algebraMap (Polynomial S) V.B y) =
      algebraMap (Polynomial S) U.C y := by
    change V.rho (toCompletion V.B (algebraMap (Polynomial S) V.B y)) = _
    have hc : toCompletion V.B (algebraMap (Polynomial S) V.B y) = algebraMap (Polynomial S) V.D y :=
      (toCompletion V.B).commutes y
    rw [hc, he, RingHom.comp_apply]
    exact e.commutes y
  obtain ⟨_, _, hnonzero, hdivided, _, _, _⟩ := hw _ (OrderRing.onB V) 2
  rw [hρ] at hnonzero hdivided
  simp only [fractionalOrderIdeal_def, RingHom.mem_ker]
  have hx₁ := fractionalOrderTau_coeff H 1 x
  have hx₂ := fractionalOrderTau_coeff H 2 x
  have hy₂ := fractionalOrderTau_coeff H 2 y
  have hρy := fractionalOrderRho_coeff H y
  exact ⟨hx₁.trans h₁, fun hz => h₂ (hx₂.symm.trans hz), hy₂.trans hy,
    fun hz => hnonzero (hρy.symm.trans hz), hρy.symm ▸ hdivided⟩

end Masullo.ADII
