module

public import Masullo.PartIV.Chapter1.LocalCompletionCoefficients
import Masullo.PartIV.Chapter1.LocalCompletionComparison_Imports

/-! Complete IV.1.6 (2026-12-13), the three local groups (pp. 391–394).

The proof uses finite quotients in both directions. A bound on the
monodromy of one geometric cover at a time gives a surjection from
the local Galois group. The closed chart supplies the reverse finite
quotients. The Hopfian argument then identifies the groups. For the
generic product we also use the action on constants and detect its
kernel by open and closed pieces. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

section

universe v

private theorem local_hopf (B : Type v) [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B]
    (φ : Gal(AlgebraicClosure B/B) →ₜ* Gal(AlgebraicClosure B/B))
    (hs : Function.Surjective φ) : Function.Injective φ := by
  apply injective_of_finite_galois_quotients B φ
  intro L
  exact ⟨⟨AlgEquiv.restrictNormalHom L,
    InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField⟩,
    (AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := L) (AlgebraicClosure B)).comp hs⟩

private theorem central_product {P G W : Type*} [Group P] [Group G] [Group W]
    [TopologicalSpace P] [TopologicalSpace G] [TopologicalSpace W]
    [IsTopologicalGroup P] [T2Space P] [CompactSpace G] [CompactSpace W]
    (r : P →ₜ* W) (t : W →ₜ* P) (ht : ∀ y, r (t y) = y) (hc : ∀ y x, Commute (t y) x)
    (j : G →ₜ* P) (hi : Function.Injective j) (hj : ∀ x, r (j x) = 1)
    (hs : ∀ x, r x = 1 → ∃ z, j z = x) :
    ∃ e : P ≃ₜ* G × W, ∀ x, (e x).2 = r x := by
  let b : G × W →ₜ* P := {
    toFun := fun z ↦ j z.1 * t z.2
    map_one' := (congrArg₂ (· * ·) (map_one j) (map_one t)).trans (one_mul _)
    map_mul' := fun x y ↦ by
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, mul_assoc,
        ← mul_assoc (j y.1), ← (hc x.2 (j y.1)).eq, mul_assoc]
    continuous_toFun := (j.continuous.comp continuous_fst).mul (t.continuous.comp continuous_snd) }
  have hb (z : G × W) : r (b z) = z.2 := by
    show r (j z.1 * t z.2) = z.2
    rw [map_mul, hj, ht, one_mul]
  have hinj : Function.Injective b := by
    intro x y h
    have hv := (hb x).symm.trans ((congrArg r h).trans (hb y))
    refine Prod.ext (hi (mul_right_cancel (b := t y.2) ?_)) hv
    exact (congrArg (j x.1 * ·) (congrArg t hv.symm)).trans h
  have hsurj : Function.Surjective b := by
    intro x
    obtain ⟨z, hz⟩ := hs (x * (t (r x))⁻¹) (by rw [map_mul, map_inv, ht, mul_inv_cancel])
    exact ⟨(z, r x), (congrArg (· * t (r x)) hz).trans (inv_mul_cancel_right _ _)⟩
  let e := ContinuousMulEquiv.ofBijectiveOfCompact b b.continuous ⟨hinj, hsurj⟩
  have he : ⇑e = ⇑b := ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _
  refine ⟨e.symm, fun x ↦ ?_⟩
  rw [← hb, ← he, e.apply_symm_apply]

end

section Abstract

variable {C P Q E K k : Type*} [Group C] [Group P] [Group Q]
  [Group E] [Group K] [Group k] [TopologicalSpace C] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace K] [TopologicalSpace k]
  [CompactSpace C] [CompactSpace P] [T2Space E] [T2Space K]

-- The image of j covers the kernel of r. Any epimorphism from that kernel
-- onto the Hopfian group E is therefore already an isomorphism.
private theorem product_of_hopf (r : P →ₜ* K) (hr : Function.Surjective r)
    (j : E →ₜ* P) (hj : ∀ x, r x = 1 → ∃ y, j y = x)
    (hHopf : ∀ f : E →ₜ* E, Function.Surjective f → Function.Injective f)
    (a : P →ₜ* E) (ha : ∀ y, ∃ x, r x = 1 ∧ a x = y) :
    ∃ e : P ≃ₜ* E × K, ∀ x, e x = (a x, r x) := by
  have hs : Function.Surjective (a.comp j) := by
    intro z
    obtain ⟨x, hx, rfl⟩ := ha z
    obtain ⟨y, rfl⟩ := hj x hx
    exact ⟨y, rfl⟩
  have hi : Function.Injective (a.prod r) := by
    intro x y he
    have hrxy : r x = r y := congrArg Prod.snd he
    have haxy : a x = a y := congrArg Prod.fst he
    apply mul_inv_eq_one.mp
    obtain ⟨z, hz⟩ := hj (x * y⁻¹) (by rw [map_mul, map_inv, hrxy, mul_inv_cancel])
    have h : (a.comp j) z = (a.comp j) 1 := by
      rw [map_one, ContinuousMonoidHom.coe_comp, Function.comp_apply, hz, map_mul,
        map_inv, haxy, mul_inv_cancel]
    exact hz.symm.trans ((congrArg j (hHopf _ hs h)).trans (map_one _))
  have ho : Function.Surjective (a.prod r) := by
    intro z
    obtain ⟨x, hx⟩ := hr z.2
    obtain ⟨y, hy, he⟩ := ha (z.1 * (a x)⁻¹)
    refine ⟨y * x, Prod.ext ?_ ?_⟩
    · exact (show a (y * x) = z.1 by rw [map_mul, he, inv_mul_cancel_right])
    · exact (show r (y * x) = z.2 by rw [map_mul, hy, one_mul, hx])
  exact ⟨ContinuousMulEquiv.ofBijectiveOfCompact (a.prod r) (a.prod r).continuous ⟨hi, ho⟩,
    fun x ↦ congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x⟩

-- A common first projection need only hit every geometric integral element.
-- The Hopf property makes the two surjections onto E injective.
private theorem comparison_of_surjective_geometric_composite
    (i : C →ₜ* P) (f : P →ₜ* Q)
    (r : P →ₜ* K) (s : Q →ₜ* k) (red : K →ₜ* k)
    (c₀ : C ≃ₜ* E) (k₀ : P ≃ₜ* E × K) (v : Q ≃ₜ* E × k)
    (hk : ∀ x, (k₀ x).2 = r x) (hv : ∀ x, (v x).2 = s x)
    (hf : ∀ x, s (f x) = red (r x)) (hi : ∀ x, r (i x) = 1)
    (hHopf : ∀ f : E →ₜ* E, Function.Surjective f → Function.Injective f)
    (hsurj : Function.Surjective (fun x : C ↦ (v (f (i x))).1)) :
    ∃ (eC : C ≃ₜ* E) (eK : P ≃ₜ* E × K),
      (∀ x, (eK x).2 = r x) ∧
      (∀ x, eK (i x) = (eC x, 1)) ∧
      (∀ x, v (f x) = ((eK x).1, red (eK x).2)) := by
  let a : P →ₜ* E := (ContinuousMonoidHom.fst E k).comp (v.toContinuousMonoidHom.comp f)
  let j := k₀.symm.toContinuousMonoidHom.comp (ContinuousMonoidHom.inl E K)
  have hj (x : P) (hx : r x = 1) : ∃ y, j y = x := by
    refine ⟨(k₀ x).1, ?_⟩
    show k₀.symm ((k₀ x).1, 1) = x
    rw [← hx, ← hk]
    exact k₀.symm_apply_apply x
  have hr : Function.Surjective r :=
    fun z ↦ ⟨k₀.symm (1, z), by rw [← hk, k₀.apply_symm_apply]⟩
  have hsurj' : Function.Surjective (a.comp i) := hsurj
  obtain ⟨eK, hK⟩ := product_of_hopf r hr j hj hHopf a (by
    intro z
    obtain ⟨x, hx⟩ := hsurj' z
    exact ⟨i x, hi x, hx⟩)
  let d : E →ₜ* E := (a.comp i).comp c₀.symm.toContinuousMonoidHom
  have hds : Function.Surjective d := hsurj'.comp c₀.symm.surjective
  have hdi : Function.Injective d :=
    hHopf d hds
  have hci : Function.Injective (a.comp i) := by
    intro x y he
    apply c₀.injective
    apply hdi
    exact (congrArg (a.comp i) (c₀.symm_apply_apply x)).trans
      (he.trans (congrArg (a.comp i) (c₀.symm_apply_apply y)).symm)
  let eC := ContinuousMulEquiv.ofBijectiveOfCompact (a.comp i) (a.comp i).continuous ⟨hci, hsurj'⟩
  have hC (x : C) : eC x = a (i x) :=
    congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x
  refine ⟨eC, eK, fun x ↦ congrArg Prod.snd (hK x), ?_, ?_⟩
  · intro x
    rw [hK, hC, hi]
  · intro x
    rw [hK]
    exact Prod.ext rfl ((hv _).trans (hf x))

end Abstract

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

variable {A : ClosureData D} (p : Points M A)

/-! The norm scalar acts by the cardinality power on every closed test.
Dividing absolute Frobenius by the pullback along this scalar gives a
natural endomorphism of the identity functor of covers. On finite fibres it
is invertible, and central by naturality. -/

section Norm

variable (c D)

/-- Paper: Complete (IV.1.7.2.1) (iv:recallxi), p. 395. Take the
descended Frobenius product of Part III, (III.1.3.1.2). -/
private def xiInteger : 𝓞 F := (normParameter_descends c D.v).choose

/-- Paper: Complete (IV.1.7.2.1), p. 395. The chosen generator descends to this integer. -/
private theorem xiInteger_spec :
    algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) =
      normParameter g D.v ⟨c.pi D.v, c.generates D.v⟩ :=
  (normParameter_descends c D.v).choose_spec.1

/-- Paper: Complete (IV.1.7.2.1), p. 395. The principal ideal downstairs. -/
private theorem xi_ideal :
    Ideal.span {xiInteger c D} = D.v.asIdeal ^ orderOf (g.sigma (primeIdeal D.v)) := (normParameter_descends c D.v).choose_spec.2

/-- The descended product represents a nonzero global scalar. -/
private theorem xi_ne_zero : (xiInteger c D : F) ≠ 0 := by
  intro h
  have hzero : xiInteger c D = 0 := RingOfIntegers.coe_injective h
  have hpow := xi_ideal c D
  rw [hzero, Ideal.span_singleton_zero] at hpow
  exact (pow_ne_zero _ D.v.ne_bot) hpow.symm

/-- Paper: Complete (IV.1.7.2.1), p. 395. ξ_v as an element of D = Fˣ. -/
private def xi : Fˣ := Units.mk0 (xiInteger c D : F) (xi_ne_zero c D)

/-- Paper: Complete (IV.1.7.2.1), p. 395. The same scalar in Eˣ. -/
private def localXi : Eˣ := Units.map (algebraMap F E).toMonoidHom (xi c D)

section

open scoped nonZeroDivisors in
private theorem xi_principalizer :
    idealPrincipalizer c (primeIdeal D.v ^ orderOf (g.sigma (primeIdeal D.v))) =
      algebraMap (𝓞 F) (𝓞 H) (xiInteger c D) := by
  have hprime : idealPrincipalizer c (primeIdeal D.v) = c.pi D.v := by
    have hp := congrArg Prod.fst (primePairProduct_eq c (primeIdeal D.v) [D.v] (by simp))
    simpa only [primePairProduct, List.foldr_cons, List.foldr_nil, map_one, mul_one] using hp.symm
  have hpow (n : ℕ) : idealPrincipalizer c (primeIdeal D.v ^ n) =
      ∏ j ∈ Finset.range n, RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal D.v) ^ j) (c.pi D.v) := by
    induction n with
    | zero =>
        have hp := congrArg Prod.fst (primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil]))
        simpa only [pow_zero, Finset.range_zero, Finset.prod_empty] using
          (show idealPrincipalizer c 1 = 1 from hp.symm)
    | succ n ih =>
        rw [pow_succ, idealPrincipalizer_mul, ih, hprime, Finset.prod_range_succ,
          show g.sigma (primeIdeal D.v ^ n) = g.sigma (primeIdeal D.v) ^ n from
            by simp only [Ground.sigma, map_pow]]
  rw [xiInteger_spec, hpow]
  rfl

private theorem inverse_series_congr {R : Type*} [CommRing R] {f g : PowerSeries R}
    {hf : IsUnit (PowerSeries.coeff 1 f)} {hg : IsUnit (PowerSeries.coeff 1 g)} (h : f = g) :
    f.substInvOfIsUnit hf = g.substInvOfIsUnit hg := by
  subst g
  rfl

end

/-- Paper: Complete IV.1.7.2, p. 396. The reduction of the scalar on
the original formal module is the cardinality power Frobenius. -/
private theorem xi_reduction (M : IntegralModel c) :
    (M.action.act (xiInteger c D)).toPowerSeries.map
      ((IsLocalRing.residue V).comp (algebraMap (𝓞 H) V)) = PowerSeries.X ^ Nat.card k := by
  let n : ℕ+ := ⟨orderOf (g.sigma (primeIdeal D.v)), (isOfFinOrder_of_finite _).orderOf_pos⟩
  have hσ : g.sigma (primeIdeal D.v ^ orderOf (g.sigma (primeIdeal D.v))) = 1 := by
    exact (map_pow (g.artin.toMonoidHom.comp ClassGroup.mk0) _ _).trans (pow_orderOf_eq_one _)
  have hs : (M.action.act (xiInteger c D)).toPowerSeries =
      (M.idealHom (primeIdeal D.v ^ orderOf (g.sigma (primeIdeal D.v)))).toPowerSeries := by
    apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective («K» := H))
    rw [M.action_map, M.idealHom_map, isogenySeries, scalarSeries]
    have hone : (1 : Gal(H/F)).toRingHom = RingHom.id H := rfl
    simp only [xi_principalizer, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H]
    apply congrArg (PowerSeries.subst _)
    apply inverse_series_congr
    rw [hσ, hone, PowerSeries.map_id, id_eq]
  have hcard : D.v.asIdeal.absNorm ^ orderOf (g.sigma (primeIdeal D.v)) = Nat.card k := by
    let := D.loc.liesOver
    let := g.unramified D.w.w
    have : IsGalois F H := g.abelian.toIsGalois
    have hf : IsArithFrobAt (𝓞 F) (g.sigma (primeIdeal D.v)) D.w.w.asIdeal :=
      g.arithmetic D.v D.w.w D.loc.liesOver
    rw [Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt _ hf,
      Ideal.absNorm_pow_inertiaDeg, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (D.w.w.residueFieldEquivAdicCompletionIntegers («K» := H)).toEquiv
  rw [hs, PowerSeries.map_comp, ← hcard]
  exact M.divisionSeries_reduction D.loc n

variable {c D}

private theorem translate_xi_coord (U : X M (special D)) (n : ℕ+) :
    (translate D (localXi c D) U.toIntegralLocalTest).pt.coord n =
      U.pt.coord n ^ Nat.card k := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  let b := algebraMap (𝓞 F) O (xiInteger c D)
  have hb : (b : E) = (localXi c D : E) * (D.w.p : E) ^ 0 := by rw [pow_zero, mul_one]; rfl
  have hsum := translate_spec D (localXi c D) U.toIntegralLocalTest 0 b hb n
  have hi : (⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ : ℕ+) = 1 := Subtype.ext (pow_zero _)
  have hin : n * ⟨D.w.p ^ 0, pow_pos D.w.prime.pos 0⟩ = n :=
    (congrArg (n * ·) hi).trans (mul_one n)
  rw [hin] at hsum
  have hc (i : ℕ) : U.toV (PowerSeries.coeff i (series D M b)) =
      if i = Nat.card k then 1 else 0 := by
    have h := congrArg (PowerSeries.coeff i) (xi_reduction c D M)
    rw [PowerSeries.coeff_map, RingHom.comp_apply, PowerSeries.coeff_X_pow] at h
    let ρ : k →+* U.test.carrier := U.coeff
    have hcomm : U.toV = ρ.comp (IsLocalRing.residue V) := U.comm.symm
    simp only [b, series, (completedAction_spec D M).1, localDiscMap, PowerSeries.coeff_map,
      hcomm]
    exact (congrArg ρ h).trans (by
      by_cases he : i = Nat.card k
      · rw [ite_eq_left he, ite_eq_left he, map_one]
      · rw [ite_eq_right he, ite_eq_right he, map_zero])
  refine hsum.unique ?_
  have h := hasSum_ite_eq (Nat.card k) (U.pt.coord n ^ Nat.card k)
  convert h using 1
  funext i
  rw [hc]
  by_cases hi : i = Nat.card k
  · subst i
    simp only [↓reduceIte, one_mul]
  · simp only [hi, ↓reduceIte, zero_mul]

end Norm

section

private theorem residue_finite : Finite k :=
  Finite.of_equiv _ (@HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers
    (𝓞 H) _ _ H _ _ _ D.w.w).toEquiv

private theorem power_map {B R : Type*} [Field B] [Finite B] [CommRing R] (f : B →+* R) :
    ∃ φ : R →+* R, (∀ x, φ x = x ^ Nat.card B) ∧ φ.comp f = f := by
  let _ := Fintype.ofFinite B
  let _ := f.toAlgebra
  refine ⟨(FiniteField.frobeniusAlgHom B R).toRingHom, ?_, ?_⟩
  · intro x
    rw [Nat.card_eq_fintype_card]
    exact congrFun (FiniteField.coe_frobeniusAlgHom B R) x
  exact RingHom.ext (FiniteField.frobeniusAlgHom B R).commutes

private theorem frob_arrow (U : X M (special D)) :
    ∃ f : Arrow (Zs D) U U, f.a = localXi c D ∧
      ∀ x, f.φ.toRingHom x = x ^ Nat.card k := by
  let _ := residue_finite (D := D)
  obtain ⟨φ, hφ, hc⟩ := power_map (B := k) (U.coeff : k →+* U.test.carrier)
  let ψ : U.test ⟶ U.test := {
    toRingHom := φ
    continuous_toRingHom := (continuous_id.pow _).congr fun x ↦ (hφ x).symm
    map_mem_plus := fun x hx ↦ (hφ x).symm ▸ U.test.plus.pow_mem hx _
    commutes := by
      rw [← U.commutes, ← U.comm, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
      exact congrArg (fun l : (special D).R →+* U.test.carrier ↦
        (l.comp (special D).ι).comp (algebraMap (𝓞 H) V)) hc }
  refine ⟨⟨localXi c D, Subgroup.mem_top _, ψ, hc, ?_⟩, rfl, hφ⟩
  exact PuncturedTowerPoint.ext (funext fun i ↦
    (hφ _).trans (translate_xi_coord U i).symm)

private theorem factor_eval {R S A C : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing C] [Algebra R A] [Algebra S C]
    (r : R →+* S) (p : A →+* C) (q : A →+* C)
    (hc : letI := r.toAlgebra
          ∃ e : (S ⊗[R] A) ≃ₐ[S] C, ∀ x, e (1 ⊗ₜ[R] x) = p x)
    (hq : ∀ b, q (algebraMap R A b) = algebraMap S C (r b)) :
    ∃ l : C →ₐ[S] C, ∀ x, l (p x) = q x := by
  let := r.toAlgebra
  let := ((algebraMap S C).comp r).toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := hc
  let d := AlgHom.liftEquiv R S A C { toRingHom := q, commutes' := hq }
  refine ⟨d.comp e.symm.toAlgHom, fun x ↦ ?_⟩
  rw [← he]
  exact (congrArg d (e.symm_apply_apply _)).trans (one_smul S (q x))

private theorem end_app (U : X M (Zs D).base) (Y : Cover M (Zs D))
    (f : Arrow (Zs D) U U) (hf : ∀ x, f.φ.toRingHom x = x ^ Nat.card k) :
    ∃ h : (Y.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj, ∀ x, h (Y.pull f x) = x ^ Nat.card k := by
  let _ := residue_finite (D := D)
  let R := U.test.carrier
  let B := (Y.alg U).obj
  obtain ⟨φ, hφ, _⟩ := power_map (B := k) ((algebraMap R B).comp (U.coeff : k →+* R))
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  have hc : φ.comp (algebraMap R B) = (algebraMap R B).comp f.φ.toRingHom := by
    ext x
    rw [RingHom.comp_apply, hφ, RingHom.comp_apply, hf, map_pow]
  obtain ⟨h, hh⟩ := factor_eval f.φ.toRingHom (Y.pull f) φ
    (Y.descent.cartesian f) (RingHom.congr_fun hc)
  exact ⟨h, fun x ↦ (hh x).trans (hφ x)⟩

variable {Q : Presentation D}
private theorem cartesian_map {U W : X M Q.base} (Y : Cover M Q)
    (f : Arrow Q U W) (a : U.test.carrier) :
    Y.pull f (algebraMap _ _ a) = algebraMap W.test.carrier (Y.alg W).obj (f.φ.toRingHom a) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  rw [← he]
  calc
    _ = e ((a • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one a)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (f.φ.toRingHom a)

private theorem pull_induction {U W : X M Q.base} (Y : Cover M Q) (f : Arrow Q U W)
    {p : (Y.alg W).obj → Prop}
    (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ (r : W.test.carrier) x, p (r • Y.pull f x)) (z : (Y.alg W).obj) : p z := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul r x =>
    have h := ht r x
    rwa [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h

private theorem frob_end :
    ∃ (a : ∀ U : X M (Zs D).base, Arrow (Zs D) U U)
      (e : 𝟭 (Cover M (Zs D)) ⟶ 𝟭 (Cover M (Zs D))),
      ∀ (Y : Cover M (Zs D)) U x, (e.app Y).app U (Y.pull (a U) x) = x ^ Nat.card k := by
  choose a ha hφ using fun U : X M (Zs D).base ↦ frob_arrow U
  choose b hb using fun (Y : Cover M (Zs D)) U ↦ end_app U Y (a U) (hφ U)
  have sq {U W : X M (Zs D).base} (f : Arrow (Zs D) U W) (Y : Cover M (Zs D))
      (x : (Y.alg U).obj) : Y.pull f (Y.pull (a U) x) = Y.pull (a W) (Y.pull f x) := by
    obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Zs D) U).2 (a U) f
    have hs : j.a = f.a * (a W).a := by rw [hj, ha, ha, mul_comm]
    have ht : j.φ = f.φ ≫ (a W).φ := by
      rw [hj']
      apply UniformTateTest.Hom.ext
      apply RingHom.ext
      intro z
      show f.φ.toRingHom ((a U).φ.toRingHom z) = (a W).φ.toRingHom (f.φ.toRingHom z)
      rw [hφ, hφ, map_pow]
    exact RingHom.congr_fun ((Y.descent.composition _ _ j hj hj').symm.trans
      (Y.descent.composition _ _ j hs ht)) x
  have hn (Y : Cover M (Zs D)) {U W : X M (Zs D).base} (f : Arrow (Zs D) U W)
      (x : (Y.alg U).obj) : b Y W (Y.pull f x) = Y.pull f (b Y U x) := by
    refine pull_induction Y (a U)
      (p := fun z ↦ b Y W (Y.pull f z) = Y.pull f (b Y U z)) ?_ ?_ x
    · intro x y hx hy
      rw [map_add, map_add, map_add, map_add, hx, hy]
    · intro r z
      rw [Algebra.smul_def, map_mul, cartesian_map, map_mul, AlgHom.commutes,
        sq, hb, map_mul, AlgHom.commutes, hb, map_mul, cartesian_map, map_pow]
  refine ⟨a, ⟨fun Y ↦ ⟨b Y, hn Y⟩, ?_⟩, hb⟩
  intro Y Z' f
  apply Cover.Hom.ext
  funext U
  apply AlgHom.ext
  intro x
  show (f.app U) (b Z' U x) = b Y U (f.app U x)
  refine pull_induction Z' (a U) (p := fun z ↦ f.app U (b Z' U z) = b Y U (f.app U z))
    ?_ ?_ x
  · intro v w hv hw
    rw [map_add, map_add, map_add, map_add, hv, hw]
  · intro r z
    rw [map_smul, map_smul, map_smul, map_smul, hb, f.natural, hb, map_pow]

private theorem frob_center (z : Point M (Zs D)) :
    ∃ τ : Aut z.fiber, (∀ γ : Aut z.fiber, Commute τ γ) ∧
      ∀ (T : CommAlgCat.FiniteEtale.{u} k) (Y : Cover M (Zs D))
        (s : Constants (RingHom.id k) T Y) (x : z.fiber.obj Y) (t : T.obj),
        z.value Y (τ.asIso.hom.app Y x) (s.inc z.x t) =
          z.value Y x (s.inc z.x t) ^ Nat.card k := by
  obtain ⟨a, e, he⟩ := frob_end (M := M) (D := D)
  have val (Y : Cover M (Zs D)) (x : z.fiber.obj Y) (b : (Y.alg z.x).obj) :
      z.value Y (z.fiber.map (e.app Y) x) (Y.pull (a z.x) b) = z.value Y x b ^ Nat.card k := by
    let h : (Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
    exact (congrArg h (he Y z.x b)).trans (map_pow h _ _)
  let _ := residue_finite (D := D)
  obtain ⟨φ, hφ, _⟩ := power_map (B := k)
    ((algebraMap z.x.test.carrier z.Ω).comp z.x.coeff)
  have hi (Y : Cover M (Zs D)) : Function.Injective (z.fiber.map (e.app Y)) := by
    intro x y h
    apply AlgHom.ext
    intro b
    apply φ.injective
    exact (hφ (z.value Y x b)).trans ((val Y x b).symm.trans
      ((congrArg (fun t ↦ z.value Y t (Y.pull (a z.x) b)) h).trans
        ((val Y y b).trans (hφ (z.value Y y b)).symm)))
  let d (Y : Cover M (Zs D)) : z.fiber.obj Y ≅ z.fiber.obj Y :=
    FintypeCat.equivEquivIso (Equiv.ofBijective _ ⟨hi Y, Finite.injective_iff_surjective.mp (hi Y)⟩)
  have hn {Y W : Cover M (Zs D)} (f : Y ⟶ W) :
      z.fiber.map f ≫ (d W).hom = (d Y).hom ≫ z.fiber.map f :=
    (z.fiber.map_comp f (e.app W)).symm.trans
      ((congrArg z.fiber.map (e.naturality f)).trans (z.fiber.map_comp _ _))
  let τ : Aut z.fiber := Aut.of (NatIso.ofComponents d hn)
  refine ⟨τ, ?_, ?_⟩
  · intro γ
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    exact (γ.asIso.hom.naturality (e.app Y)).symm
  · intro T Y s x t
    have h := val Y x (s.inc z.x t)
    rw [← RingHom.comp_apply, s.natural] at h
    exact h
end

section

open Algebra.TensorProduct
variable {Q P : Presentation D} {L : Type u} [Field L]
private theorem constants_ext {l : L →+* Q.base.R}
    {T : CommAlgCat.FiniteEtale.{u} L} {Y : Cover M Q}
    (s : Constants l T Y) {U : X M Q.base} {R : Type u} [CommRing R]
    {a b : (Y.alg U).obj →+* R}
    (ha : ∀ r, a (algebraMap U.test.carrier (Y.alg U).obj r) =
      b (algebraMap U.test.carrier (Y.alg U).obj r))
    (ht : ∀ t, a (s.inc U t) = b (s.inc U t)) : a = b := by
  let _ := (U.coeff.comp l).toAlgebra
  obtain ⟨e, he⟩ := s.baseChange U
  ext z
  obtain ⟨z, rfl⟩ := e.surjective z
  induction z using TensorProduct.inductionOn with
  | tmul r t =>
    have h : e (r ⊗ₜ[L] t) = algebraMap U.test.carrier (Y.alg U).obj r * s.inc U t := by
      rw [← he, ← e.commutes r, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self_apply]
    rw [h, map_mul, map_mul, ha, ht]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem constant_fixed (q : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* q.Ω) (r : Aut q.fiber →ₜ* Gal(AlgebraicClosure L/L))
    (hr : OnConstants q l j r) (γ : Aut q.fiber) (hγ : r γ = 1)
    {T : CommAlgCat.FiniteEtale.{u} L} {Y : Cover M Q} (s : Constants l T Y)
    (x : q.fiber.obj Y) : γ.asIso.hom.app Y x = x := by
  let _ := (q.x.coeff.comp l).toAlgebra
  let _ := ((algebraMap q.x.test.carrier q.Ω).comp (q.x.coeff.comp l)).toAlgebra
  let j' : AlgebraicClosure L →ₐ[L] q.Ω :=
    { toRingHom := j
      commutes' := RingHom.congr_fun hr.1 }
  let a : (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := γ.asIso.hom.app Y x
  let b : (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := x
  suffices a.toRingHom = b.toRingHom from AlgHom.ext (RingHom.congr_fun this)
  apply constants_ext s (fun z ↦ (a.commutes z).trans (b.commutes z).symm)
  intro t
  obtain ⟨e, he⟩ := s.baseChange q.x
  let f : T.obj →ₐ[L] q.Ω :=
    { toRingHom := b.toRingHom.comp (s.inc q.x)
      commutes' := by
        intro z
        show b (s.inc q.x (algebraMap L T.obj z)) = _
        rw [← he, Algebra.algebraMap_eq_smul_one z, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
        let r := algebraMap L q.x.test.carrier z
        exact (congrArg b (e.commutes r)).trans (b.commutes r) }
  have hm : f t ∈ j'.fieldRange := by
    have hi : IsIntegral L (f t) := (Algebra.IsIntegral.isIntegral t).map f
    apply hi.mem_intermediateField_of_minpoly_splits
    let i : AlgebraicClosure L ≃ₐ[L] j'.fieldRange := AlgEquiv.ofInjectiveField j'
    have hi' : i.toRingHom.comp (algebraMap L (AlgebraicClosure L)) =
        algebraMap L j'.fieldRange := i.toAlgHom.comp_algebraMap
    rw [← hi', ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map i.toRingHom
  obtain ⟨z, hz⟩ := hm
  have hx : q.value Y x (s.inc q.x t) = j z := hz.symm
  have h := hr.2 T Y s γ x t z hx
  rw [hγ] at h
  exact h.trans hx.symm

private theorem section_fixed (q : Point M Q) (l : L →+* Q.base.R)
    (j : AlgebraicClosure L →+* q.Ω) (r : Aut q.fiber →ₜ* Gal(AlgebraicClosure L/L))
    (hr : OnConstants q l j r) (γ : Aut q.fiber) (hγ : r γ = 1)
    {Y : Cover M Q} (s : Cover.AlgebraicSection l Y) (x : q.fiber.obj Y) :
    q.value Y x (s.val q.x) = q.value Y (γ.asIso.hom.app Y x) (s.val q.x) := by
  by_contra h
  obtain ⟨T, R, ⟨t⟩, m, hm⟩ := q.separating_coefficient l x _ s h
  exact hm ((constant_fixed q l j r hr γ hγ t (q.fiber.map m x)).symm.trans
    (ConcreteCategory.congr_hom (γ.asIso.hom.naturality m) x))

-- A section of a coefficient cover after extension of its coefficients to P.
private def sectionApp (i : Map P Q) (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (s : Constants l T Y)
    (f : T.obj →+* P.base.R) (hf : f.comp (algebraMap L T.obj) = i.coeff.hom.comp l)
    (U : X M P.base) :
    (Y.alg (i.onTest U)).obj →ₐ[(i.onTest U).test.carrier] (i.onTest U).test.carrier := by
  let _ := ((i.onTest U).coeff.comp l).toAlgebra
  let e := (s.baseChange (i.onTest U)).choose
  let a : T.obj →ₐ[L] (i.onTest U).test.carrier :=
    { toRingHom := U.coeff.comp f
      commutes' := fun t ↦ congrArg U.coeff (RingHom.congr_fun hf t) }
  exact (lift (Algebra.ofId (i.onTest U).test.carrier (i.onTest U).test.carrier) a
    (fun _ _ ↦ .all _ _)).comp e.symm.toAlgHom

private theorem sectionApp_inc (i : Map P Q) (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (s : Constants l T Y)
    (f : T.obj →+* P.base.R) (hf) (U : X M P.base) (t : T.obj) :
    sectionApp i l T Y s f hf U (s.inc (i.onTest U) t) = U.coeff (f t) := by
  let _ := ((i.onTest U).coeff.comp l).toAlgebra
  have h := (s.baseChange (i.onTest U)).choose_spec t
  unfold sectionApp
  rw [← h, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    lift_tmul, map_one, one_mul]
  rfl

private theorem sectionApp_natural (i : Map P Q) (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (s : Constants l T Y)
    (f : T.obj →+* P.base.R) (hf) {U W : X M P.base} (a : Arrow P U W)
    (z : (Y.alg (i.onTest U)).obj) :
    sectionApp i l T Y s f hf W (Y.pull (i.onArrow a) z) =
      a.φ.toRingHom (sectionApp i l T Y s f hf U z) := by
  have h : (sectionApp i l T Y s f hf W).toRingHom.comp (Y.pull (i.onArrow a)) =
      a.φ.toRingHom.comp (sectionApp i l T Y s f hf U).toRingHom := by
    apply constants_ext s
    · intro r
      change sectionApp i l T Y s f hf W
        (Y.pull (i.onArrow a) (algebraMap _ _ r)) =
        a.φ.toRingHom (sectionApp i l T Y s f hf U (algebraMap _ _ r))
      rw [cartesian_map, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply]
      rfl
    · intro t
      change sectionApp i l T Y s f hf W (Y.pull (i.onArrow a) (s.inc (i.onTest U) t)) =
        a.φ.toRingHom (sectionApp i l T Y s f hf U (s.inc (i.onTest U) t))
      rw [← RingHom.comp_apply (Y.pull _) (s.inc _), s.natural, sectionApp_inc, sectionApp_inc]
      exact (RingHom.congr_fun a.coeff (f t)).symm
  exact RingHom.congr_fun h z

-- The base algebra is the tensor unit, using only the public cover interface.
private def baseCover (M : IntegralModel c) (Q : Presentation D) : Cover M Q where
  alg U := CommAlgCat.FiniteEtale.of U.test.carrier U.test.carrier
  pull f := f.φ.toRingHom
  descent := {
    cartesian := by
      intro U W f
      let _ := f.φ.toRingHom.toAlgebra
      refine ⟨Algebra.TensorProduct.rid U.test.carrier W.test.carrier W.test.carrier, ?_⟩
      intro x
      rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
      rfl
    identity := by
      intro U f _ h
      exact congrArg UniformTateTest.Hom.toRingHom h
    composition := by
      intro U W Z f h j _ hj
      exact congrArg UniformTateTest.Hom.toRingHom hj
    continuous := by
      intro U S x
      exact (show @Continuous _ _ _ (moduleTopology U.test.carrier U.test.carrier)
        (fun a ↦ (S.act a).φ.toRingHom x) from
        (eq_moduleTopology U.test.carrier U.test.carrier) ▸ S.continuous x) }

private def constantSection (i : Map P Q) (l : L →+* Q.base.R)
    (T : CommAlgCat.FiniteEtale.{u} L) (Y : Cover M Q) (s : Constants l T Y)
    (f : T.obj →+* P.base.R) (hf : f.comp (algebraMap L T.obj) = i.coeff.hom.comp l) :
    baseCover M P ⟶ (i.restrict M).obj Y where
  app := sectionApp i l T Y s f hf
  natural a z := sectionApp_natural i l T Y s f hf a z

private theorem base_sheet_unique (p : Point M P) :
    Subsingleton (p.fiber.obj (baseCover M P)) := by
  constructor
  intro x y
  exact AlgHom.ext fun a ↦
    (AlgHom.commutes x a).trans (AlgHom.commutes y a).symm

private theorem restricted_constant_value (i : Map P Q) (p : Point M P)
    (l : L →+* Q.base.R) (T : CommAlgCat.FiniteEtale.{u} L)
    (Y : Cover M Q) (s : Constants l T Y) (f : T.obj →+* P.base.R)
    (hf : f.comp (algebraMap L T.obj) = i.coeff.hom.comp l) (t : T.obj)
    (γ : Aut p.fiber) :
    ∃ x : ((i.restrict M) ⋙ p.fiber).obj Y,
      (p.over i).value Y x (s.inc (p.over i).x t) =
        algebraMap p.x.test.carrier p.Ω (p.x.coeff (f t)) ∧
      (induced (i.restrict M) (Iso.refl ((i.restrict M) ⋙ p.fiber)) γ).asIso.hom.app Y x = x := by
  let u : p.fiber.obj (baseCover M P) := Algebra.ofId _ _
  let j := constantSection i l T Y s f hf
  let x : ((i.restrict M) ⋙ p.fiber).obj Y := p.fiber.map j u
  refine ⟨x, ?_, ?_⟩
  · have he : (p.over i).value Y x (s.inc (p.over i).x t) =
        algebraMap p.x.test.carrier p.Ω (j.app p.x (s.inc (i.onTest p.x) t)) := rfl
    rw [he]
    exact congrArg (algebraMap p.x.test.carrier p.Ω) (sectionApp_inc i l T Y s f hf p.x t)
  · rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality j) u
    have hu := @Subsingleton.elim _ (base_sheet_unique p) (γ.asIso.hom.app _ u) u
    exact hn.trans (congrArg (p.fiber.map j) hu)

end

section

private theorem special_constant_sheet (γ : Aut p.pb.fiber) (b : AlgebraicClosure k) :
    ∃ (T : CommAlgCat.FiniteEtale.{u} k) (Y : Cover M (Zs D))
      (s : Constants (RingHom.id k) T Y) (x : p.s.obj Y) (t : T.obj),
      (p.pb.over (barToS D)).value Y x (s.inc (p.pb.over (barToS D)).x t) =
        p.specialEmbedding b ∧ (p.fromBar γ).asIso.hom.app Y x = x := by
  let _ := residue_finite (D := D)
  let B := FiniteGaloisIntermediateField.adjoin k ({b} : Set (AlgebraicClosure k))
  let _ : Algebra.Etale k B :=
    ⟨Algebra.FormallyEtale.of_isSeparable k B, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of k B
  let t : B := ⟨b, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
  obtain ⟨Y, ⟨s⟩⟩ := constants_exist M (Q := Zs D) (RingHom.id k) T
  let f : T.obj →+* AlgebraicClosure k := B.toIntermediateField.val.toRingHom
  have hf : f.comp (algebraMap k T.obj) = (barToS D).coeff.hom.comp (RingHom.id k) :=
    B.toIntermediateField.val.comp_algebraMap
  obtain ⟨x, hx, hfix⟩ := restricted_constant_value (barToS D) p.pb
    (RingHom.id k) T Y s f hf t γ
  exact ⟨T, Y, s, x, t, hx, hfix⟩

/-- Paper: Complete IV.1.6.3, p. 393. The central automorphism acts by
arithmetic Frobenius on every finite residue extension. -/
private theorem special_frobenius :
    ∃ τ : Aut p.s, (∀ γ : Aut p.s, Commute τ γ) ∧
      ∀ b : AlgebraicClosure k, p.specialProjection τ b = b ^ Nat.card k := by
  obtain ⟨τ, hc, hτ⟩ := frob_center (p.pb.over (barToS D))
  refine ⟨τ, hc, ?_⟩
  intro b
  obtain ⟨T, Y, s, x, t, hx', _⟩ := special_constant_sheet p 1 b
  have he := p.specialProjection_spec.2 T Y s τ x t b hx'
  apply p.specialEmbedding.injective
  rw [map_pow]
  refine he.symm.trans ?_
  exact (hτ T Y s x t).trans (congrArg (· ^ Nat.card k) hx')

open ProfiniteGrp.ProfiniteCompletion
private theorem central_section {P W : Type*} [Group P] [Group W] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
    [TopologicalSpace W] [T2Space W]
    (r : P →ₜ* W) (τ : P) (hc : ∀ g, Commute τ g)
    (e : completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* W)
    (he : e (etaFn (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))) = r τ) :
    ∃ t : W →ₜ* P, (∀ x, r (t x) = x) ∧ ∀ x g, Commute (t x) g := by
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (Multiplicative ℤ) P).symm
    (zpowersHom P τ)
  have hf (z : Multiplicative ℤ) : f (etaFn (GrpCat.of (Multiplicative ℤ)) z) = τ ^ z.toAdd :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ z).trans
      (zpowersHom_apply P τ z)
  have hr : r.comp f = e.toContinuousMonoidHom := by
    apply TauCeti.ProfiniteCompletion.continuousMonoidHom_ext
    intro z
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, hf, map_zpow,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, ← he, ← map_zpow]
    refine congrArg e ((map_zpow (eta (GrpCat.of (Multiplicative ℤ))).hom
      (Multiplicative.ofAdd (1 : ℤ)) z.toAdd).symm.trans ?_)
    exact congrArg (etaFn (GrpCat.of (Multiplicative ℤ)))
      (Multiplicative.toAdd.injective (by rw [toAdd_zpow,
        toAdd_ofAdd, Int.zsmul_eq_mul, mul_one]))
  refine ⟨f.comp e.symm.toContinuousMonoidHom, fun x ↦
    (DFunLike.congr_fun hr (e.symm x)).trans (e.apply_symm_apply x), fun x g ↦ ?_⟩
  have h : (fun z ↦ f z * g) = (fun z ↦ g * f z) := by
    apply (denseRange (G := GrpCat.of (Multiplicative ℤ))).equalizer
      (f.continuous.mul continuous_const) (continuous_const.mul f.continuous)
    funext z
    show f (etaFn (GrpCat.of (Multiplicative ℤ)) z) * g =
      g * f (etaFn (GrpCat.of (Multiplicative ℤ)) z)
    rw [hf]
    exact (hc g).zpow_left z.toAdd
  exact congrFun h (e.symm x)

private theorem frob_section :
    ∃ t : Gk →ₜ* Aut p.s, (∀ x, p.specialProjection (t x) = x) ∧
      ∀ x g, Commute (t x) g := by
  let _ : T2Space Gk := krullTopology_t2
  obtain ⟨τ, hc, hτ⟩ := special_frobenius p
  obtain ⟨e, he⟩ := residue_procyclic D
  exact central_section p.specialProjection τ hc e
    (AlgEquiv.ext fun x ↦ (he x).trans (hτ x).symm)

end

/-! Products let us impose any two prescribed sheet images at once. The
closed sets of possible lifts are then directed under reverse inclusion. -/

section Products

open Algebra.TensorProduct

variable {Q : Presentation D}

private theorem pull_commutes (Y : Cover M Q) {U W : X M Q.base} (f : Arrow Q U W) :
    (Y.pull f).comp (algebraMap U.test.carrier (Y.alg U).obj) =
      (algebraMap W.test.carrier (Y.alg W).obj).comp f.φ.toRingHom :=
  RingHom.ext (cartesian_map Y f)

variable (Y Z' : Cover M Q)

@[reducible] private def pairFamily : Family M Q where
  alg U :=
    let _ : Algebra.Etale U.test.carrier ((Y.alg U).obj ⊗[U.test.carrier] (Z'.alg U).obj) :=
      Algebra.Etale.comp _ (Y.alg U).obj _
    CommAlgCat.FiniteEtale.of U.test.carrier
      ((Y.alg U).obj ⊗[U.test.carrier] (Z'.alg U).obj)
  pull f := mapRingHom f.φ.toRingHom (Y.pull f) (Z'.pull f) (pull_commutes Y f)
    (pull_commutes Z' f)

private theorem pair_tmul {U W : X M Q.base} (f : Arrow Q U W)
    (x : (Y.alg U).obj) (y : (Z'.alg U).obj) :
    (pairFamily Y Z').pull f (x ⊗ₜ[U.test.carrier] y) =
      Y.pull f x ⊗ₜ[W.test.carrier] Z'.pull f y :=
  mapRingHom_tmul _ _ _ (pull_commutes Y f) (pull_commutes Z' f) x y

private theorem pair_cartesian {U W : X M Q.base} (f : Arrow Q U W) :
    Cartesian (R := (pairFamily Y Z').alg U) (S := (pairFamily Y Z').alg W)
      f ((pairFamily Y Z').pull f) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian f
  obtain ⟨d, hd⟩ := Z'.descent.cartesian f
  refine ⟨(Algebra.TensorProduct.assoc U.test.carrier U.test.carrier W.test.carrier
    W.test.carrier (Y.alg U).obj (Z'.alg U).obj).symm.trans
      ((cancelBaseChange U.test.carrier W.test.carrier W.test.carrier
        (W.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) (Z'.alg U).obj).symm.trans
          (Algebra.TensorProduct.congr e d)), ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [AlgEquiv.trans_apply, assoc_symm_tmul, AlgEquiv.trans_apply,
      cancelBaseChange_symm_tmul, congr_apply, map_tmul, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_toAlgHom, he, hd, pair_tmul]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

private theorem pair_continuous : (pairFamily Y Z').ContinuousAction := by
  intro U S z
  let _ := moduleTopology U.test.carrier (Y.alg U).obj
  let _ := moduleTopology U.test.carrier (Z'.alg U).obj
  let _ := moduleTopology U.test.carrier ((Y.alg U).obj ⊗[U.test.carrier] (Z'.alg U).obj)
  let _ := ModuleTopology.continuousAdd U.test.carrier
      ((Y.alg U).obj ⊗[U.test.carrier] (Z'.alg U).obj)
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have h := IsModuleTopology.continuous_bilinear_of_finite_left
      (TensorProduct.mk U.test.carrier (Y.alg U).obj (Z'.alg U).obj)
    exact (h.comp ((Y.descent.continuous U S x).prodMk (Z'.descent.continuous U S y))).congr
      fun a ↦ (pair_tmul Y Z' (S.act a) x y).symm
  | add x y hx hy =>
    exact (hx.add hy).congr fun a ↦ (map_add ((pairFamily Y Z').pull (S.act a)) x y).symm

@[reducible] private def pairCover : Cover M Q where
  toFamily := pairFamily Y Z'
  descent := {
    cartesian := pair_cartesian Y Z'
    identity := by
      intro U f ha hφ
      apply RingHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y => rw [pair_tmul, Y.descent.identity f ha hφ, Z'.descent.identity f ha hφ]; rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    composition := by
      intro U W T f h j ha hφ
      apply RingHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [RingHom.comp_apply, pair_tmul, pair_tmul, pair_tmul,
          Y.descent.composition f h j ha hφ, Z'.descent.composition f h j ha hφ]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    continuous := pair_continuous Y Z' }

private def pairFst : pairCover Y Z' ⟶ Y where
  app _ := includeLeft
  natural := by
    intro U W f x
    exact ((pair_tmul Y Z' f x 1).trans (congrArg (Y.pull f x ⊗ₜ[W.test.carrier] ·)
      (map_one (Z'.pull f)))).symm

private def pairSnd : pairCover Y Z' ⟶ Z' where
  app _ := includeRight
  natural := by
    intro U W f y
    exact ((pair_tmul Y Z' f 1 y).trans (congrArg (· ⊗ₜ[W.test.carrier] Z'.pull f y)
      (map_one (Y.pull f)))).symm

private theorem pair_sheet (q : Point M Q) (x : q.fiber.obj Y) (y : q.fiber.obj Z') :
    ∃ z : q.fiber.obj (pairCover Y Z'), q.fiber.map (pairFst Y Z') z = x ∧
      q.fiber.map (pairSnd Y Z') z = y := by
  let a : (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := x
  let b : (Z'.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := y
  let z := Algebra.TensorProduct.lift a b (fun _ _ ↦ .all _ _)
  refine ⟨z, AlgHom.ext fun r ↦ ?_, AlgHom.ext fun r ↦ ?_⟩
  · exact (lift_tmul a b (fun _ _ ↦ .all _ _) r 1).trans (by rw [map_one, mul_one]; rfl)
  · exact (lift_tmul a b (fun _ _ ↦ .all _ _) 1 r).trans (by rw [map_one, one_mul]; rfl)

end Products

section
open scoped CategoryTheory.PreGaloisCategory
variable {Q : Presentation D}

private theorem agree_on_image {J : Type (u + 1)} [Category.{u+1} J]
    {Φ : J ⥤ FintypeCat.{u}} {σ τ : Aut Φ} {Y Z' : J} (f : Y ⟶ Z') (x : Φ.obj Y)
    (h : σ.asIso.hom.app Y x = τ.asIso.hom.app Y x) :
    σ.asIso.hom.app Z' (Φ.map f x) = τ.asIso.hom.app Z' (Φ.map f x) :=
  (ConcreteCategory.congr_hom (σ.asIso.hom.naturality f) x).trans
    ((congrArg (Φ.map f) h).trans (ConcreteCategory.congr_hom (τ.asIso.hom.naturality f) x).symm)

private theorem orbit_of_pieces (q : Point M Q) {Y : Cover M Q} (x y : q.fiber.obj Y)
    (h : ∀ d : Y.Piece, q.value Y x (d.e q.x) = 1 ↔ q.value Y y (d.e q.x) = 1) :
    ∃ γ : Aut q.fiber, γ.asIso.hom.app Y x = y := by
  refine q.exists_aut_of_pieces ?_ x y h
  intro Y Z' a b
  obtain ⟨w, hw, hw'⟩ := pair_sheet Y Z' q a b
  exact ⟨pairCover Y Z', w, pairFst Y Z', pairSnd Y Z', hw, hw'⟩

private theorem restricted_action {P : Presentation D} (i : Map P Q) (q : Point M P)
    (γ : Aut q.fiber) (Y : Cover M Q) :
    (induced (i.restrict M) (Iso.refl (i.restrict M ⋙ q.fiber)) γ).asIso.hom.app Y =
      γ.asIso.hom.app ((i.restrict M).obj Y) := by
  rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rfl

private theorem same_on_trivial (q : Point M Q) {Y : Cover M Q} (x y : q.fiber.obj Y)
    {z : (Y.alg q.x).obj} (hz : z = 0 ∨ z = 1) :
    q.value Y x z = 1 ↔ q.value Y y z = 1 := by
  let a : (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := x
  let b : (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω := y
  show a z = 1 ↔ b z = 1
  rcases hz with rfl|rfl
  · rw [map_zero, map_zero]
  · rw [map_one, map_one]

private def sheetAction {J : Type (u + 1)} [Category.{u+1} J] (Φ : J ⥤ FintypeCat.{u})
    (Y : J) : Aut Φ →* Aut (Φ.obj Y) :=
  MonoidHom.mk' (fun σ ↦ PreGaloisCategory.autEmbedding Φ σ Y) (fun _ _ ↦ rfl)

private theorem sheet_kernel (q : Point M Q) (N : OpenNormalSubgroup (Aut q.fiber)) :
    ∃ Y : Cover M Q, (sheetAction q.fiber Y).ker ≤ N.toSubgroup := by
  let I := Σ Y : Cover M Q, q.fiber.obj Y
  let _ : Nonempty I := ⟨⟨baseCover M Q, Algebra.ofId _ _⟩⟩
  let s : I → Subgroup (Aut q.fiber) := fun i ↦ MulAction.stabilizer (Aut q.fiber) i.2
  have hc (i : I) : IsClosed (s i : Set (Aut q.fiber)) :=
    isClosed_eq (continuous_id.smul (continuous_const (y := i.2))) continuous_const
  have hd : Directed (· ≥ ·) s := by
    rintro ⟨Y, x⟩ ⟨Z', y⟩
    obtain ⟨z, hz, hz'⟩ := pair_sheet Y Z' q x y
    refine ⟨⟨pairCover Y Z', z⟩, ?_, ?_⟩
    · intro g hg
      subst x
      exact agree_on_image (Φ := q.fiber) (σ := g) (τ := 1) (pairFst Y Z') z hg
    · intro g hg
      subst y
      exact agree_on_image (Φ := q.fiber) (σ := g) (τ := 1) (pairSnd Y Z') z hg
  have hi : ⨅ i, s i ≤ N.toSubgroup := by
    intro σ hσ
    have he : σ = 1 := by
      apply Aut.ext
      apply Iso.ext
      apply NatTrans.ext
      funext Y
      exact ConcreteCategory.hom_ext _ _ fun y ↦ (Subgroup.mem_iInf.mp hσ ⟨Y, y⟩)
    exact he.symm ▸ N.toSubgroup.one_mem
  obtain ⟨⟨Y, x⟩, h⟩ := Subgroup.exists_le_of_iInf_le_of_directed hc hd N.toOpenSubgroup.isOpen hi
  refine ⟨Y, fun σ hσ ↦ h ?_⟩
  exact ConcreteCategory.congr_hom (congrArg (fun a : Aut (q.fiber.obj Y) ↦ a.asIso.hom)
    (MonoidHom.mem_ker.mp hσ)) x

private theorem factor_surjective {P G W : Type*} [Group P] [Group G] [Group W]
    (f : P →* G) (q : P →* W) (hq : Function.Surjective q) (h : f.ker ≤ q.ker) :
    ∃ g : f.range →* W, Function.Surjective g := by
  have he : f.rangeRestrict.ker ≤ q.ker := by rw [f.ker_rangeRestrict]; exact h
  let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨q, he⟩
  refine ⟨g, fun w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hq w
  exact ⟨f.rangeRestrict x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩

/-- Paper: Complete, proof of (IV.1.6.3.1), p. 392. The finite monodromy
group on one geometric generic cover is realized over E. This part of
Weinstein's computation requires neither a compatible choice as the cover
varies nor realization of all finite extensions by covers. -/
private theorem geometric_monodromy (Y : Cover M (ZC A)) :
    ∃ L : FiniteGaloisIntermediateField E (AlgebraicClosure E),
      ∃ a : Gal(L/E) →* (sheetAction p.pc.fiber Y).range, Function.Surjective a := by
  sorry

private theorem geometric_upper :
    ∃ f : GE →ₜ* Aut p.pc.fiber, Function.Surjective f := by
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  apply local_surjection_of_finite_quotients E
  intro N
  obtain ⟨Y, hY⟩ := sheet_kernel p.pc N
  obtain ⟨L, a, ha⟩ := geometric_monodromy p Y
  obtain ⟨g, hg⟩ := factor_surjective (sheetAction p.pc.fiber Y) (QuotientGroup.mk' N.toSubgroup)
    (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk']; exact hY)
  let r : GE →* Gal(L/E) := AlgEquiv.restrictNormalHom L
  refine ⟨(g.comp a).comp r, hg.comp (ha.comp (AlgEquiv.restrictNormalHom_surjective _)), ?_⟩
  have ho : IsOpen (r.ker : Set GE) := by
    rw [show r.ker = L.toIntermediateField.fixingSubgroup from
      L.toIntermediateField.restrictNormalHom_ker]
    exact L.toIntermediateField.fixingSubgroup_isOpen
  exact Subgroup.isOpen_mono (fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]) ho

private theorem lift_of_sheet_orbits (q : Point M Q)
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (r : G →ₜ* Aut q.fiber)
    (σ : Aut q.fiber)
    (ho : ∀ (Y : Cover M Q) (y : q.fiber.obj Y),
      ∃ g, (r g).asIso.hom.app Y y = σ.asIso.hom.app Y y) :
    ∃ g, r g = σ := by
  let I := Σ Y : Cover M Q, q.fiber.obj Y
  let t : I → Set G := fun i ↦ {g | (r g).asIso.hom.app i.1 i.2 = σ.asIso.hom.app i.1 i.2}
  have hc (i : I) : IsClosed (t i) := by
    let ev : Aut (q.fiber.obj i.1) → q.fiber.obj i.1 := fun τ ↦ τ.asIso.hom i.2
    have he : Continuous ev := continuous_of_discreteTopology
    have h : Continuous (PreGaloisCategory.autEmbedding q.fiber) := continuous_induced_dom
    exact isClosed_eq (he.comp ((continuous_apply i.1).comp (h.comp r.continuous))) continuous_const
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨Y, x⟩ ⟨Z', y⟩
    obtain ⟨z, hz, hz'⟩ := pair_sheet Y Z' q x y
    refine ⟨⟨pairCover Y Z', z⟩, ?_, ?_⟩
    · intro g hg
      subst x
      exact agree_on_image (Φ := q.fiber) (σ := r g) (τ := σ) (pairFst Y Z') z hg
    · intro g hg
      subst y
      exact agree_on_image (Φ := q.fiber) (σ := r g) (τ := σ) (pairSnd Y Z') z hg
  have hn : (⋂ i, t i).Nonempty := by
    rcases isEmpty_or_nonempty I with he | he
    · exact ⟨1, Set.mem_iInter.mpr (fun i ↦ (he.false i).elim)⟩
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
      (fun i ↦ ho i.1 i.2) (fun i ↦ (hc i).isCompact) hc
  obtain ⟨g, hg⟩ := hn
  refine ⟨g, Aut.ext (Iso.ext (NatTrans.ext ?_))⟩
  funext Y
  exact ConcreteCategory.hom_ext _ _ (fun y ↦ Set.mem_iInter.mp hg ⟨Y, y⟩)

private theorem lift_integral (σ : Aut p.integralFiber)
    (h : ∀ (Y : Cover M (Z D)) (y : p.integralFiber.obj Y),
      ∃ γ : Aut p.pc.fiber,
        γ.asIso.hom.app (((cToη A).restrict M).obj (((ηToV D).restrict M).obj Y))
          (p.integralPath.hom.app Y y) = p.integralPath.hom.app Y (σ.asIso.hom.app Y y)) :
    ∃ γ, p.fromη (p.fromC γ) = σ := by
  apply lift_of_sheet_orbits ((p.pb.over (barToS D)).over (sToV D)) (p.fromη.comp p.fromC) σ
  intro Y y
  obtain ⟨γ, hγ⟩ := h Y y
  refine ⟨γ, ?_⟩
  show (p.fromη (p.fromC γ)).asIso.hom.app Y y = σ.asIso.hom.app Y y
  rw [Points.fromη, induced_apply, Points.fromC,
    induced_apply ((cToη A).restrict M) (Ψ := p.pc.fiber) (Iso.refl p.η) γ]
  exact (congrArg (p.integralPath.inv.app Y) hγ).trans
    (ConcreteCategory.congr_hom (p.integralPath.hom_inv_id_app Y) (σ.asIso.hom.app Y y))
end

section

/-- Paper: Complete IV.1.6.3, p. 392. A pair separated after base
change to C can be distinguished by one compatible function on the
original cover satisfying a separable equation over K. -/
private theorem generic_piece_separation (Y : Cover M (Zη D)) (x y : p.η.obj Y)
    (d : (((cToη A).restrict M).obj Y).Piece)
    (hd : ¬ (p.pc.value (((cToη A).restrict M).obj Y) x (d.e p.pc.x) = 1 ↔
      p.pc.value (((cToη A).restrict M).obj Y) y (d.e p.pc.x) = 1)) :
    let q := p.pc.over (cToη A)
    ∃ s : Cover.AlgebraicSection (RingHom.id K) Y, q.value Y x (s.val q.x) ≠
      q.value Y y (s.val q.x) := by
  obtain ⟨s, hs, hi, hxy⟩ := GenericDescent.separating_family Y d p.pc x y
    (fun h ↦ hd (by rw [h]))
  obtain ⟨t, ht⟩ := GenericDescent.uniform_section Y (p.pc.over (cToη A)) s hs hi
  refine ⟨t, ?_⟩
  rw [ht]
  exact hxy

private theorem generic_kernel (σ : Aut p.η) (hσ : p.genericProjection σ = 1) :
    ∃ γ, p.fromC γ = σ := by
  apply lift_of_sheet_orbits (p.pc.over (cToη A)) p.fromC σ
  intro Y y
  have h : ∀ d : (((cToη A).restrict M).obj Y).Piece,
      p.pc.value (((cToη A).restrict M).obj Y) y (d.e p.pc.x) = 1 ↔
      p.pc.value (((cToη A).restrict M).obj Y) (σ.asIso.hom.app Y y) (d.e p.pc.x) = 1 := by
    intro d
    by_contra hd
    obtain ⟨s, hs⟩ := generic_piece_separation p Y y _ d hd
    exact hs (section_fixed _ _ _ _ p.genericProjection_spec σ hσ s y)
  obtain ⟨γ, hγ⟩ := orbit_of_pieces (Y := ((cToη A).restrict M).obj Y) p.pc
    y (σ.asIso.hom.app Y y) h
  refine ⟨γ, ?_⟩
  exact (ConcreteCategory.congr_hom (restricted_action (cToη A) p.pc γ Y) y).trans hγ

private theorem arithmetic_chart :
    ∃ U : X M (Zs D).base,
      (∀ (W : X M (Zs D).base) (a : Eˣ), ∃ f : Arrow (Zs D) U W, f.a = a) ∧
      ∀ (W : X M (Zs D).base) (f h : Arrow (Zs D) U W), f.a = h.a → f.φ = h.φ := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨b, -, -⟩ := Bands.joint (D := D) T
  obtain ⟨U, hU⟩ := (special_iff (D := D) b.S).mpr b.zero
  have hu (W : IntegralLocalTest M D.w.w) (hz : W.toV D.w.π = 0) :
      ∃! _ : IntegralLocalTest.Hom U.toIntegralLocalTest W, True := by
    rw [hU]
    exact b.universal W hz
  have hz (W : X M (Zs D).base) := (special_iff (D := D) W.toIntegralLocalTest).mp ⟨W, rfl⟩
  refine ⟨U, ?_, ?_⟩
  · intro W a
    obtain ⟨φ, -, -⟩ := hu (translate D a W.toIntegralLocalTest) (hz W)
    refine ⟨⟨a, Subgroup.mem_top _, φ.hom, ?_, φ.map_pt⟩, rfl⟩
    apply RingHom.ext
    intro z
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective z
    exact (congrArg φ.hom.toRingHom (RingHom.congr_fun U.comm t)).trans
      ((RingHom.congr_fun φ.comm_toV t).trans (RingHom.congr_fun W.comm t).symm)
  · intro W f h he
    have comm (a : Arrow (Zs D) U W) : a.φ.toRingHom.comp U.toV = W.toV := by
      rw [← U.comm, ← RingHom.comp_assoc]
      exact (congrArg (fun t ↦ t.comp (special D).ι) a.coeff).trans W.comm
    have hf := f.point
    rw [he] at hf
    let Z := translate D h.a W.toIntegralLocalTest
    let u : IntegralLocalTest.Hom U.toIntegralLocalTest Z := ⟨⟨f.φ, hf⟩, comm f⟩
    let v : IntegralLocalTest.Hom U.toIntegralLocalTest Z := ⟨⟨h.φ, h.point⟩, comm h⟩
    have huv : u = v := (hu Z (hz W)).unique trivial trivial
    exact congrArg (fun a ↦ a.hom) huv

/-- Paper: Complete IV.1.6.3, pp. 392–393. If a geometric generic piece
separates two transported sheets, a scalar-invariant element of the
special algebra on the arithmetic universal test separates those sheets.
No polynomial equation or extension to other tests is required here. -/
private theorem integral_piece_separation (Y : Cover M (Z D)) (x y : p.integralFiber.obj Y)
    (d : (((cToη A).restrict M).obj (((ηToV D).restrict M).obj Y)).Piece)
    (hd : ¬ (p.pc.value _ (p.integralPath.hom.app Y x) (d.e p.pc.x) = 1 ↔
      p.pc.value _ (p.integralPath.hom.app Y y) (d.e p.pc.x) = 1))
    (U : X M (Zs D).base)
    (reach : ∀ (W : X M (Zs D).base) (a : Eˣ), ∃ f : Arrow (Zs D) U W, f.a = a)
    (unique : ∀ (W : X M (Zs D).base) (f h : Arrow (Zs D) U W), f.a = h.a → f.φ = h.φ)
    (f : Arrow (Zs D) U (p.pb.over (barToS D)).x) :
    let B := ((sToV D).restrict M).obj Y
    let q := p.pb.over (barToS D)
    ∃ z : (B.alg U).obj, (∀ a : Arrow (Zs D) U U, B.pull a z = z) ∧
      q.value B x (B.pull f z) ≠ q.value B y (B.pull f z) := by
  sorry

/-- Paper: Complete Theorem IV.1.6.3.1, pp. 392–393. On a single integral
cover, the transported image of a sheet under an automorphism fixing the
residue constants belongs to its geometric generic orbit. -/
private theorem integral_sheet_orbit (σ : Aut p.integralFiber) (hσ : p.integralProjection σ = 1)
    (Y : Cover M (Z D)) (y : p.integralFiber.obj Y) :
    ∃ γ : Aut p.pc.fiber,
      γ.asIso.hom.app (((cToη A).restrict M).obj (((ηToV D).restrict M).obj Y))
        (p.integralPath.hom.app Y y) = p.integralPath.hom.app Y (σ.asIso.hom.app Y y) := by
  apply orbit_of_pieces p.pc
  intro d
  by_contra hd
  obtain ⟨U, reach, unique⟩ := arithmetic_chart (M := M) (D := D)
  let q := p.pb.over (barToS D)
  let B := ((sToV D).restrict M).obj Y
  obtain ⟨f, -⟩ := reach q.x 1
  obtain ⟨z, hz, hne⟩ := integral_piece_separation p Y y _ d hd U reach unique f
  obtain ⟨a, -, ha⟩ := frob_arrow U
  obtain ⟨h, hh⟩ := end_app U B a ha
  let _ := residue_finite (D := D)
  let l := (algebraMap U.test.carrier (B.alg U).obj).comp (U.coeff.comp (RingHom.id k))
  obtain ⟨P, hm, hs, hp⟩ := invariant_equation l (B.pull a) h hh z (hz a)
  obtain ⟨s, he⟩ := Cover.algebraicSection_of_chart (RingHom.id k) B reach unique z hz P hm hs hp
  let τ := p.specialIso.symm σ
  have hτ : p.fromS τ = σ := by
    rw [← ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective]
    exact p.specialIso.apply_symm_apply σ
  have hy : σ.asIso.hom.app Y y =
      τ.asIso.hom.app (((sToV D).restrict M).obj Y) y := by
    rw [← hτ]
    exact ConcreteCategory.congr_hom (restricted_action (sToV D) (p.pb.over (barToS D)) τ Y) y
  apply hne
  rw [hy, ← he f]
  exact section_fixed q _ _ _ p.specialProjection_spec τ hσ s y

private theorem geometric_lift (σ : Aut p.integralFiber) (hσ : p.integralProjection σ = 1) :
    ∃ γ, p.fromη (p.fromC γ) = σ :=
  lift_integral p σ (integral_sheet_orbit p σ hσ)

private theorem closed_lift (σ : Aut p.s) (hσ : p.specialProjection σ = 1) :
    ∃ γ, p.specialIso.symm (p.fromη (p.fromC γ)) = σ := by
  have he : p.integralProjection (p.specialIso σ) = 1 := by
    rw [Points.integralProjection, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMulEquiv.coe_toContinuousMonoidHom, p.specialIso.symm_apply_apply, hσ]
  obtain ⟨γ, hγ⟩ := geometric_lift p _ he
  exact ⟨γ, (congrArg p.specialIso.symm hγ).trans (p.specialIso.symm_apply_apply σ)⟩

end

section Chart

open Algebra.TensorProduct
variable {Q : Presentation D} {U W : X M Q.base} {Y Z' : Cover M Q}

private theorem transport (f : Arrow Q U W)
    (q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj) :
    ∃ t : (Z'.alg W).obj →ₐ[W.test.carrier] (Y.alg W).obj, ∀ x,
      t (Z'.pull f x) = Y.pull f (q x) := by
  let _ := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Z'.descent.cartesian f
  obtain ⟨d, hd⟩ := Y.descent.cartesian f
  let r := Algebra.TensorProduct.map (AlgHom.id W.test.carrier W.test.carrier) q
  refine ⟨d.toAlgHom.comp (r.comp e.symm.toAlgHom), fun x ↦ ?_⟩
  rw [← he, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact hd (q x)

private theorem extend_chart_map (q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (hs : Function.Surjective q)
    (hq : ∀ (f : Arrow Q U U) x, q (Z'.pull f x) = Y.pull f (q x))
    (reach : ∀ (W : X M Q.base) (a : Eˣ), ∃ f : Arrow Q U W, f.a = a)
    (unique : ∀ (W : X M Q.base) (f h : Arrow Q U W), f.a = h.a → f.φ = h.φ) :
    ∃ m : Y ⟶ Z', m.app U = q ∧ ∀ W, Function.Surjective (m.app W) := by
  choose a ha using fun W ↦ reach W 1
  choose t ht using fun W ↦ transport (Y := Y) (Z' := Z') (a W) q
  have square (W T : X M Q.base) (f : Arrow Q W T) (x : (Z'.alg U).obj) :
      t T (Z'.pull f (Z'.pull (a W) x)) = Y.pull f (t W (Z'.pull (a W) x)) := by
    obtain ⟨e, he⟩ := reach U f.a
    obtain ⟨j, hj, hj'⟩ := (arrow_laws (Q := Q) U).2 (a W) f
    obtain ⟨l, hl, hl'⟩ := (arrow_laws (Q := Q) U).2 e (a T)
    have hjl : j.a = l.a := by rw [hj, hl, he, ha, ha, one_mul, mul_one]
    have hjt : j.a = e.a * (a T).a := hjl.trans hl
    have hjt' := (unique T j l hjl).trans hl'
    have pull (C : Cover M Q) (z : (C.alg U).obj) :
        C.pull f (C.pull (a W) z) = C.pull (a T) (C.pull e z) :=
      RingHom.congr_fun ((C.descent.composition _ _ j hj hj').symm.trans
        (C.descent.composition _ _ j hjt hjt')) z
    rw [pull, ht, ht, hq, pull]
  refine ⟨⟨t, ?_⟩, ?_, ?_⟩
  · intro W T f z
    refine pull_induction Z' (a W)
      (p := fun w ↦ t T (Z'.pull f w) = Y.pull f (t W w)) ?_ ?_ z
    · intro x y hx hy
      rw [map_add, map_add, map_add, map_add, hx, hy]
    · intro r y
      rw [Algebra.smul_def, map_mul, cartesian_map, map_mul, AlgHom.commutes,
        square, map_mul, AlgHom.commutes, map_mul, cartesian_map]
  · obtain ⟨e, he, he'⟩ := (arrow_laws (Q := Q) U).1
    have hφ := (unique U (a U) e ((ha U).trans he.symm)).trans he'
    apply AlgHom.ext
    intro x
    have h := ht U x
    rw [Z'.descent.identity _ (ha U) hφ, Y.descent.identity _ (ha U) hφ] at h
    exact h
  · intro W z
    refine pull_induction Y (a W) (p := fun w ↦ ∃ v, t W v = w) ?_ ?_ z
    · rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨v + w, map_add _ _ _⟩
    · intro r y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨r • Z'.pull (a W) x, (map_smul (t W) r _).trans (congrArg (r • ·) (ht W x))⟩

private theorem extend_quotient (q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj)
    (hs : Function.Surjective q)
    (hq : ∀ (f : Arrow Q U U) x, q (Z'.pull f x) = Y.pull f (q x))
    (reach : ∀ (W : X M Q.base) (a : Eˣ), ∃ f : Arrow Q U W, f.a = a)
    (unique : ∀ (W : X M Q.base) (f h : Arrow Q U W), f.a = h.a → f.φ = h.φ) :
    ∃ m : Y ⟶ Z', ∀ W, Function.Surjective (m.app W) := by
  obtain ⟨m, -, hm⟩ := extend_chart_map (Y := Y) (Z' := Z') q hs hq reach unique
  exact ⟨m, hm⟩

end Chart

namespace Points

section

private theorem induced_bijective_of_isEquivalence {J L : Type (u + 1)}
    [Category.{u+1} J] [Category.{u+1} L]
    (T : J ⥤ L) [T.IsEquivalence] (Φ : L ⥤ FintypeCat.{u}) :
    Function.Bijective (induced T (Iso.refl (T ⋙ Φ))) := by
  let W := (Functor.whiskeringLeft J L FintypeCat).obj T
  let e : Aut Φ ≃* Aut (T ⋙ Φ) :=
    (Functor.FullyFaithful.ofFullyFaithful W).autMulEquivOfFullyFaithful Φ
  have h (γ : Aut Φ) : induced T (Iso.refl (T ⋙ Φ)) γ = e γ := by
    rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    rfl
  rw [funext h]
  exact e.bijective

end

/-- Paper: Complete IV.1.6.4, p. 394. Geometric restriction to the
closed fibre induces an isomorphism, by contraction over 𝓞_C. -/
theorem barToIntegral_bijective : Function.Bijective p.barToIntegral := by
  exact @induced_bijective_of_isEquivalence _ _ _ _ ((barToOC A).restrict M)
    (geometric_germs A M) p.pb.fiber

/-- The geometric counterpart of the isomorphism from the closed fibre over V. -/
@[expose] def barIso : Aut p.pb.fiber ≃ₜ* Aut p.oc :=
  ContinuousMulEquiv.ofBijectiveOfCompact p.barToIntegral p.barToIntegral.continuous
    p.barToIntegral_bijective

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. Extend closed-fibre
covers to the integral quotient, then restrict to the generic open. -/
@[expose] def specialize : Aut p.η →ₜ* Aut p.s :=
  p.specialIso.symm.toContinuousMonoidHom.comp p.fromη

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. The geometric
specialization is defined by the same two operations over 𝓞_C. -/
@[expose] def geometricSpecialize : Aut p.pc.fiber →ₜ* Aut p.pb.fiber :=
  p.barIso.symm.toContinuousMonoidHom.comp p.cToIntegral

/-- Composing specialization with the special immersion recovers the generic immersion. -/
theorem specialize_spec (γ : Aut p.η) : p.fromS (p.specialize γ) = p.fromη γ := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  rw [← h]
  simpa only [specialize, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom] using p.specialIso.apply_symm_apply (p.fromη γ)

/-- The analogous identity over the integers of C. -/
theorem geometricSpecialize_spec (γ : Aut p.pc.fiber) :
    p.barToIntegral (p.geometricSpecialize γ) = p.cToIntegral γ := by
  have h : ⇑p.barIso = ⇑p.barToIntegral :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.barToIntegral p.barToIntegral.continuous
      p.barToIntegral_bijective
  rw [← h]
  simpa only [geometricSpecialize, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom] using p.barIso.apply_symm_apply (p.cToIntegral γ)

section

open Functor

private theorem whisker_conjugate {J L : Type (u + 1)}
    [Category.{u+1} J] [Category.{u+1} L] {U W : J ⥤ L}
    (q : U ≅ W) {Φ : L ⥤ FintypeCat.{u}} (σ : Φ ≅ Φ) :
    isoWhiskerRight q Φ ≪≫ isoWhiskerLeft W σ ≪≫ (isoWhiskerRight q Φ).symm =
      isoWhiskerLeft U σ := by
  rw [← Iso.trans_assoc, ← isoWhiskerLeft_trans_isoWhiskerRight,
    Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem induced_specialization_square
    {J O' S N B C : Type (u + 1)} [Category.{u+1} J] [Category.{u+1} O']
    [Category.{u+1} S] [Category.{u+1} N] [Category.{u+1} B] [Category.{u+1} C]
    (iη : J ⥤ N) (jη : N ⥤ C) (is : J ⥤ S) (js : S ⥤ B)
    (i : J ⥤ O') (jc : O' ⥤ C) (jb : O' ⥤ B)
    {Ψ : C ⥤ FintypeCat.{u}} {Φ : B ⥤ FintypeCat.{u}}
    (qη : iη ⋙ jη ≅ i ⋙ jc) (qs : is ⋙ js ≅ i ⋙ jb)
    (α : jb ⋙ Φ ≅ jc ⋙ Ψ) (σ : Aut Ψ) (τ : Aut Φ)
    (h : induced jb (Iso.refl (jb ⋙ Φ)) τ = induced jc α σ) :
    induced iη (Ψ := jη ⋙ Ψ) (isoWhiskerRight qs Φ ≪≫ isoWhiskerLeft i α ≪≫
      isoWhiskerRight qη.symm Ψ) (induced jη (Iso.refl (jη ⋙ Ψ)) σ) =
      induced is (Iso.refl (is ⋙ (js ⋙ Φ))) (induced js (Iso.refl (js ⋙ Φ)) τ) := by
  simp only [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] at h ⊢
  apply Aut.ext
  let s := isoWhiskerRight qs Φ
  let g := isoWhiskerRight qη.symm Ψ
  let a := isoWhiskerLeft i α
  have hη : g ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫ g.symm =
      isoWhiskerLeft i (isoWhiskerLeft jc σ.asIso) :=
    whisker_conjugate qη.symm σ.asIso
  have hs : s ≪≫ isoWhiskerLeft i (isoWhiskerLeft jb τ.asIso) ≪≫ s.symm =
      isoWhiskerLeft is (isoWhiskerLeft js τ.asIso) :=
    whisker_conjugate qs τ.asIso
  have hα : isoWhiskerLeft jb τ.asIso = α ≪≫ isoWhiskerLeft jc σ.asIso ≪≫ α.symm :=
    congrArg Aut.asIso h
  have hi : isoWhiskerLeft i (isoWhiskerLeft jb τ.asIso) =
      a ≪≫ isoWhiskerLeft i (isoWhiskerLeft jc σ.asIso) ≪≫ a.symm := by
    rw [hα, isoWhiskerLeft_trans, isoWhiskerLeft_trans, ← isoWhiskerLeft_symm]
  calc
    (s ≪≫ a ≪≫ g) ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫
        (s ≪≫ a ≪≫ g).symm =
      s ≪≫ (a ≪≫ (g ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫
        g.symm) ≪≫ a.symm) ≪≫ s.symm := by
          simp only [Iso.trans_symm, Iso.trans_assoc]
    _ = isoWhiskerLeft is (isoWhiskerLeft js τ.asIso) := by rw [hη, ← hi, hs]

end

/-- Paper: Complete Corollary IV.1.6.4.1, (IV.1.6.4.1) (iv:specdiag), p. 393.
The square of continuous homomorphisms commutes before passing to coordinates. -/
theorem specialization_square :
    p.specialize.comp p.fromC = p.fromBar.comp p.geometricSpecialize := by
  apply ContinuousMonoidHom.ext
  intro γ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  apply p.fromS_bijective.injective
  rw [p.specialize_spec]
  exact induced_specialization_square ((ηToV D).restrict M) ((cToη A).restrict M)
    ((sToV D).restrict M) ((barToS D).restrict M) ((ocToV A).restrict M)
    ((cToOC A).restrict M) ((barToOC A).restrict M)
    (eqToIso (generic_square A M)) (eqToIso (special_square A M)) p.path γ
    (p.geometricSpecialize γ) (p.geometricSpecialize_spec γ)

private theorem special_geometric_coefficients (γ : Aut p.pb.fiber) :
    p.specialProjection (p.fromBar γ) = 1 := by
  apply AlgEquiv.ext
  intro b
  obtain ⟨T, Y, s, x, t, hx', hfix'⟩ := special_constant_sheet p γ b
  have he := p.specialProjection_spec.2 T Y s (p.fromBar γ) x t b hx'
  exact p.specialEmbedding.injective (he.symm.trans ((congrArg ((p.pb.over (barToS D)).value Y ·
    (s.inc (p.pb.over (barToS D)).x t)) hfix').trans hx'))

end Points

section
variable {T : TowerParameter D.w M} {U : X M (geometricSpecial D)}

private theorem special_reach (hU : GeometricBand.Represents T 2 U)
    (W : X M (geometricSpecial D)) (a : Eˣ) : ∃ f : Arrow (Zbar D) U W, f.a = a := by
  have hπ := (special_iff (D := D) W.toIntegralLocalTest).mp ⟨(barToS D).onTest W, rfl⟩
  have h : Band T 2 (translate D a W.toIntegralLocalTest) := by
    refine ⟨by decide, 0, W.test.plus.zero_mem, ?_⟩
    rw [mul_zero]
    exact hπ
  obtain ⟨φ, hφ⟩ := hU.reach (translate D a W.toIntegralLocalTest) W.coeff
    (fun b ↦ W.bounded b trivial) W.comm h
  exact ⟨⟨a, Subgroup.mem_top _, φ.hom, hφ, φ.map_pt⟩, rfl⟩

private theorem special_unique (hU : GeometricBand.Represents T 2 U)
    (W : X M (geometricSpecial D)) (f h : Arrow (Zbar D) U W) (he : f.a = h.a) :
    f.φ = h.φ := by
  have comm (a : Arrow (Zbar D) U W) : a.φ.toRingHom.comp U.toV = W.toV := by
    have ha : a.φ.toRingHom.comp U.coeff = W.coeff := a.coeff
    rw [← U.comm, ← RingHom.comp_assoc, ha, W.comm]
  have hf := f.point
  rw [he] at hf
  let b : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨f.φ, hf⟩, comm f⟩
  let d : IntegralLocalTest.Hom U.toIntegralLocalTest (translate D h.a W.toIntegralLocalTest) :=
    ⟨⟨h.φ, h.point⟩, comm h⟩
  exact hU.unique _ b d (f.coeff.trans h.coeff.symm)

end

section

section

open scoped CategoryTheory.PreGaloisCategory

private theorem deck_quotient {J : Type (u + 1)} [Category.{u+1} J] (Φ : J ⥤ FintypeCat.{u})
    {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] (N : Subgroup (Aut Φ))
    (Y : J) (e : G ≃ Φ.obj Y)
    (act : ∀ (σ : N) (b : G), σ.val.asIso.hom.app Y (e b) =
      e (e.symm (σ.val.asIso.hom.app Y (e 1)) * b))
    (ht : ∀ b, ∃ γ : N, γ.val.asIso.hom.app Y (e 1) = e b) :
    ∃ a : N →ₜ* G, Function.Surjective a := by
  let a : N → G := fun σ ↦ e.symm (σ.val.asIso.hom.app Y (e 1))
  have mul (σ τ : N) : a (σ * τ) = a σ * a τ := by
    apply e.injective
    refine (e.apply_symm_apply _).trans ?_
    show σ.val.asIso.hom.app Y (τ.val.asIso.hom.app Y (e 1)) = _
    exact (congrArg (σ.val.asIso.hom.app Y) (e.apply_symm_apply _).symm).trans (act σ (a τ))
  have hc : Continuous a := by
    let ev : Aut (Φ.obj Y) → G := fun g ↦ e.symm (g.asIso.hom (e 1))
    have he : Continuous ev := continuous_of_discreteTopology
    have he' : Continuous (PreGaloisCategory.autEmbedding Φ) := continuous_induced_dom
    exact he.comp ((continuous_apply Y).comp (he'.comp continuous_subtypeVal))
  refine ⟨⟨MonoidHom.mk' a mul, hc⟩, fun b ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := ht b
  exact ⟨γ, (congrArg e.symm hγ).trans (e.symm_apply_apply b)⟩

end

/-- Paper: Complete IV.1.6.3, p. 393. Realize one finite extension of E
on the geometric special chart of an arithmetic cover. The chart algebra
has the given rank and a faithful Galois action commuting with scalars,
and has no nontrivial scalar-invariant idempotents. -/
private theorem closed_torsor (L : FiniteGaloisIntermediateField E (AlgebraicClosure E))
    {T : TowerParameter D.w M} {U : X M (Zbar D).base} (hU : GeometricBand.Represents T 2 U) :
    ∃ Y : Cover M (Zs D),
      let B := ((barToS D).restrict M).obj Y
      let R := (B.alg U).obj
      (∀ t : PrimeSpectrum U.test.carrier, Module.rankAtStalk R t = Nat.card Gal(L/E)) ∧
      (∃ r : Gal(L/E) →* (R ≃ₐ[U.test.carrier] R), Function.Injective r ∧
        ∀ g (f : Arrow (Zbar D) U U) x, r g (B.pull f x) = B.pull f (r g x)) ∧
      ∀ z : R, IsIdempotentElem z →
        (∀ f : Arrow (Zbar D) U U, B.pull f z = z) → z = 0 ∨ z = 1 := by
  sorry

private theorem closed_geometric_action {Y : Cover M (Zs D)} {G : Type u} [Group G]
    (e : G ≃ p.s.obj Y)
    (m : G → (((barToS D).restrict M).obj Y ⟶ ((barToS D).restrict M).obj Y))
    (hm : ∀ b a, p.pb.fiber.map (m b) (e a) = e (a * b))
    (σ : p.specialProjection.toMonoidHom.ker) (b : G) :
    σ.val.asIso.hom.app Y (e b) = e (e.symm (σ.val.asIso.hom.app Y (e 1)) * b) := by
  obtain ⟨γ, hγ⟩ := closed_lift p σ.val σ.property
  let τ := p.geometricSpecialize γ
  have hs : p.fromBar τ = σ.val :=
    (DFunLike.congr_fun p.specialization_square γ).symm.trans hγ
  have h : σ.val.asIso.hom.app Y =
      τ.asIso.hom.app (((barToS D).restrict M).obj Y) := by
    rw [← hs]
    exact restricted_action (barToS D) p.pb τ Y
  rw [h]
  have h₁ : p.pb.fiber.map (m b) (e 1) = e b := by rw [hm, one_mul]
  rw [← h₁, ← hm, e.apply_symm_apply]
  exact ConcreteCategory.congr_hom (τ.asIso.hom.naturality (m b)) (e 1)

/-- Paper: Complete IV.1.6.3, p. 393. For a single finite Galois extension
of E, the subgroup fixing the residue constants on the closed fibre has
the given Galois group as a continuous quotient. There is no requirement
of compatibility as the extension varies. -/
private theorem closed_finite_quotient (L : FiniteGaloisIntermediateField E (AlgebraicClosure E)) :
    ∃ a : p.specialProjection.toMonoidHom.ker →ₜ* Gal(L/E), Function.Surjective a := by
  let _ : T2Space Gal(L/E) := krullTopology_t2
  let _ : DiscreteTopology Gal(L/E) := inferInstance
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨b⟩ := GeometricBand.atlas_exists A T
  obtain ⟨Y, hr, ⟨r, hi, hcomm⟩, hid⟩ := closed_torsor L b.special
  let B := ((barToS D).restrict M).obj Y
  have hc (d : B.Piece) : d.e b.S = 0 ∨ d.e b.S = 1 :=
    hid _ (d.idem _) (fun g ↦ d.natural g)
  choose m hm _ using fun g ↦ extend_chart_map (U := b.S) (Y := B) (Z' := B)
    (r g).toAlgHom (r g).surjective (hcomm g) (special_reach b.special) (special_unique b.special)
  obtain ⟨f, -⟩ := special_reach b.special p.pb.x 1
  obtain ⟨e, he⟩ := p.pb.chart_labels f B r hi hr hc m hm
  apply deck_quotient p.s _ Y e (closed_geometric_action p (Y := Y) e m he)
  intro a
  obtain ⟨γ, hγ⟩ := orbit_of_pieces (Y := B) p.pb (e 1) (e a) (by
    intro d
    rw [← d.natural f]
    apply same_on_trivial
    rcases hc d with hz|hz
    · exact Or.inl ((congrArg (B.pull f) hz).trans (map_zero _))
    · exact Or.inr ((congrArg (B.pull f) hz).trans (map_one _)))
  exact ⟨⟨p.fromBar γ, p.special_geometric_coefficients γ⟩,
    (ConcreteCategory.congr_hom (restricted_action (barToS D) p.pb γ Y) (e 1)).trans hγ⟩

private theorem closed_constants (γ : Aut p.pc.fiber) :
    p.specialProjection (p.specialIso.symm (p.fromη (p.fromC γ))) = 1 := by
  show p.integralProjection (p.fromη (p.fromC γ)) = 1
  rw [p.coefficient_residue, p.geometric_coefficients, map_one]

private theorem geometric_faithful (f : GE →ₜ* Aut p.pc.fiber) (hf : Function.Surjective f) :
    Function.Injective (fun x ↦ p.specialIso.symm (p.fromη (p.fromC (f x)))) := by
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  let j := p.specialIso.symm.toContinuousMonoidHom.comp (p.fromη.comp p.fromC)
  let u : Aut p.pc.fiber →ₜ* p.specialProjection.toMonoidHom.ker :=
    ⟨j.toMonoidHom.codRestrict _ (closed_constants p), j.continuous.subtype_mk _⟩
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨γ, hγ⟩ := closed_lift p x.val x.property
    exact ⟨γ, Subtype.ext hγ⟩
  have hi : Function.Injective (u.comp f) := by
    apply injective_of_finite_galois_quotients E
    intro L
    obtain ⟨a, ha⟩ := closed_finite_quotient p L
    exact ⟨a, ha.comp (hu.comp hf)⟩
  exact fun _ _ h ↦ hi (Subtype.ext h)

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.1) (iv:C), p. 391.
The geometric generic calculation. The proof on p. 392 uses [W, Theorems
3.5.6 and 4.4.1] after height-one descent [WeiLT, §§2.1, 2.3] and
[Dia, Proposition 10.11 and Lemma 15.6]. -/
theorem localC : Nonempty (Aut p.pc.fiber ≃ₜ* GE) := by
  obtain ⟨f, hf⟩ := geometric_upper p
  have hi : Function.Injective f := fun _ _ h ↦ geometric_faithful p f hf
    (congrArg (fun γ ↦ p.specialIso.symm (p.fromη (p.fromC γ))) h)
  exact ⟨(ContinuousMulEquiv.ofBijectiveOfCompact f f.continuous ⟨hi, hf⟩).symm⟩

private theorem closed_injective :
    Function.Injective (fun γ ↦ p.specialIso.symm (p.fromη (p.fromC γ))) := by
  obtain ⟨f, hf⟩ := geometric_upper p
  intro x y h
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  exact congrArg f (geometric_faithful p f hf h)

end

/-- Paper: Complete IV.1.6.3, p. 393. The closed fibre calculation uses
the canonical Frobenius lift [W′, Lemma 4.0.9] and the action on constants
for its second coordinate. -/
theorem closed_product :
    ∃ e : Aut p.s ≃ₜ* GE × Gk, ∀ γ, (e γ).2 = p.specialProjection γ := by
  obtain ⟨c₀⟩ := localC p
  obtain ⟨t, ht, hc⟩ := frob_section p
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  let j := p.specialIso.symm.toContinuousMonoidHom.comp (p.fromη.comp p.fromC)
  refine central_product p.specialProjection t ht hc (j.comp c₀.symm.toContinuousMonoidHom)
    ((closed_injective p).comp c₀.symm.injective) (fun x ↦ closed_constants p _) ?_
  intro x hx
  obtain ⟨γ, hγ⟩ := closed_lift p x hx
  exact ⟨c₀ γ, (congrArg j (c₀.symm_apply_apply γ)).trans hγ⟩

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.3) (iv:V), p. 391.
The integral product, by restriction to the closed fibre (iv:germs). -/
theorem localV :
    ∃ e : Aut p.integralFiber ≃ₜ* GE × Gk, ∀ γ, (e γ).2 = p.integralProjection γ := by
  obtain ⟨e, he⟩ := closed_product p
  refine ⟨p.specialIso.symm.trans e, ?_⟩
  intro γ
  exact he (p.specialIso.symm γ)

private theorem generic_conjugate (σ : GK) (b : AlgebraicClosure K) :
    ∃ γ, p.genericProjection γ b = σ b := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  let L := FiniteGaloisIntermediateField.adjoin K ({b} : Set (AlgebraicClosure K))
  let _ : Algebra.Etale K L :=
    ⟨Algebra.FormallyEtale.of_isSeparable K L, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  let T := CommAlgCat.FiniteEtale.of K L
  let t : L := ⟨b, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
  obtain ⟨Y, ⟨s⟩⟩ := constants_exist M (Q := Zη D) (RingHom.id K) T
  let q := p.pc.over (cToη A)
  have sheet (τ : GK) : ∃ x : q.fiber.obj Y, q.value Y x (s.inc q.x t) =
      p.genericEmbedding (τ b) := by
    let i := τ.toAlgHom.comp L.toIntermediateField.val
    let f := A.emb.comp i.toRingHom
    have hf : f.comp (algebraMap K T.obj) = (cToη A).coeff.hom.comp (RingHom.id K) :=
      (congrArg A.emb.comp i.comp_algebraMap).trans A.extendsK
    obtain ⟨x, hx, -⟩ := restricted_constant_value (cToη A) p.pc
      (RingHom.id K) T Y s f hf t 1
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := sheet 1
  obtain ⟨y, hy⟩ := sheet σ
  obtain ⟨W, ⟨a⟩, hc⟩ := connected_generic_chart L.toIntermediateField q.x
  obtain ⟨γ, hγ⟩ := orbit_of_pieces q x y (by
    intro d
    apply same_on_trivial
    let _ := (W.coeff.comp (RingHom.id K)).toAlgebra
    obtain ⟨e, -⟩ := s.baseChange W
    have h : d.e W = 0 ∨ d.e W = 1 := by
      rcases hc _ ((d.idem W).map e.symm) with h|h
      · exact Or.inl (e.symm.injective (h.trans (map_zero _).symm))
      · exact Or.inr (e.symm.injective (h.trans (map_one _).symm))
    rw [← d.natural a]
    rcases h with h|h
    · exact Or.inl ((congrArg (Y.pull a) h).trans (map_zero _))
    · exact Or.inr ((congrArg (Y.pull a) h).trans (map_one _)))
  have he := p.genericProjection_spec.2 T Y s γ x t b hx
  exact ⟨γ, p.genericEmbedding.injective (he.symm.trans
    ((congrArg (fun z ↦ q.value Y z (s.inc q.x t)) hγ).trans hy))⟩

private theorem generic_surjective : Function.Surjective p.genericProjection := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap H K).injective
  let _ : T2Space GK := krullTopology_t2
  let N : ClosedSubgroup GK := ⟨p.genericProjection.toMonoidHom.range,
    (isCompact_range p.genericProjection.continuous).isClosed⟩
  intro σ
  show σ ∈ N.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField N]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro b hb
  obtain ⟨γ, hγ⟩ := generic_conjugate p σ b
  exact hγ.symm.trans ((IntermediateField.mem_fixedField_iff _ _).mp hb _ ⟨γ, rfl⟩)

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.2) (iv:K), p. 391.
The generic product with the actual coefficient projection. The paper
applies analytic Drinfeld on p. 392 to the partial Frobenius quotient
of the two factors in (IV.1.6.3.4) after dividing by Γ. See [KedSC, Theorem
10.6] and [CKZ, Definition 3.23 and Theorem 3.25]. Here we use the
coefficient kernel and the already constructed integral product. -/
theorem localK : ∃ e : Aut p.η ≃ₜ* GE × GK, ∀ γ, (e γ).2 = p.genericProjection γ := by
  obtain ⟨v, hv⟩ := localV p
  obtain ⟨c₀⟩ := localC p
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  let _ : T2Space GE := krullTopology_t2
  let _ : T2Space GK := krullTopology_t2
  let a := (ContinuousMonoidHom.fst GE Gk).comp (v.toContinuousMonoidHom.comp p.fromη)
  obtain ⟨e, he⟩ := product_of_hopf p.genericProjection (generic_surjective p)
    (p.fromC.comp c₀.symm.toContinuousMonoidHom) (by
      intro x hx
      obtain ⟨γ, rfl⟩ := generic_kernel p x hx
      exact ⟨c₀ γ, congrArg p.fromC (c₀.symm_apply_apply γ)⟩)
    (local_hopf E) a (by
      intro y
      have hy : p.integralProjection (v.symm (y, 1)) = 1 := by rw [← hv, v.apply_symm_apply]
      obtain ⟨γ, hγ⟩ := geometric_lift p _ hy
      exact ⟨p.fromC γ, p.geometric_coefficients γ,
        (congrArg (fun b ↦ (v b).1) hγ).trans (congrArg Prod.fst (v.apply_symm_apply (y, 1)))⟩)
  exact ⟨e, fun γ ↦ congrArg Prod.snd (he γ)⟩

/-- Paper: Complete Theorem IV.1.6.3.1, pp. 391–392. Compatible coordinates
for the three groups. The projection of the division tower is shared, the
other projections are tested on coefficient covers. All maps on the left
are induced by the actual restriction functors. -/
structure Coordinates where
  overC : Aut p.pc.fiber ≃ₜ* GE
  overK : Aut p.η ≃ₜ* GE × GK
  overV : Aut p.integralFiber ≃ₜ* GE × Gk
  coefficientsK : ∀ γ, (overK γ).2 = p.genericProjection γ
  coefficientsV : ∀ γ, (overV γ).2 = p.integralProjection γ
  toGeneric : ∀ γ, overK (p.fromC γ) = (overC γ, 1)
  toIntegral : ∀ γ, overV (p.fromη γ) = ((overK γ).1, res A (overK γ).2)

/-- Paper: Complete Theorem IV.1.6.3.1 (iv:localth), pp. 391–392.
The three topological isomorphisms can be chosen simultaneously with the
two indicated maps and the specified actions on constants. -/
theorem localComparison : Nonempty (Coordinates p) := by
  obtain ⟨c₀⟩ := localC p
  obtain ⟨k₀, hk⟩ := localK p
  obtain ⟨v, hv⟩ := localV p
  let _ : CharZero E := charZero_of_injective_ringHom (algebraMap F E).injective
  let _ : T2Space GE := krullTopology_t2
  let _ : T2Space GK := krullTopology_t2
  have hsurj : Function.Surjective (fun x : Aut p.pc.fiber ↦ (v (p.fromη (p.fromC x))).1) := by
    intro x
    have hx : p.integralProjection (v.symm (x, 1)) = 1 := by rw [← hv, v.apply_symm_apply]
    obtain ⟨a, ha⟩ := geometric_lift p _ hx
    refine ⟨a, ?_⟩
    exact (congrArg (fun b ↦ (v b).1) ha).trans (congrArg Prod.fst (v.apply_symm_apply (x, 1)))
  obtain ⟨eC, eK, hK, hi, hj⟩ := comparison_of_surjective_geometric_composite p.fromC p.fromη
    p.genericProjection p.integralProjection (res A) c₀ k₀ v hk hv
    p.coefficient_residue p.geometric_coefficients (local_hopf E) hsurj
  exact ⟨⟨eC, eK, v, hK, hv, hi, hj⟩⟩

namespace Points

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The right arrow is onto. -/
theorem specialize_surjective : Function.Surjective p.specialize := by
  obtain ⟨e⟩ := localComparison p
  intro x
  obtain ⟨δ, hδ⟩ := res_surjective A (e.overV (p.fromS x)).2
  refine ⟨e.overK.symm ((e.overV (p.fromS x)).1, δ), ?_⟩
  apply p.fromS_bijective.injective
  apply e.overV.injective
  rw [p.specialize_spec, e.toIntegral, e.overK.apply_symm_apply]
  exact Prod.ext rfl hδ

/-! On a geometric special chart it suffices to separate one pair
of points over the generic point. Tensoring the resulting arithmetic
covers separates all the points at once. -/

section

section

open Algebra.TensorProduct

variable {U : X M (Zbar D).base} {Y : Cover M (Zbar D)}
  {Ω : Type u} [Field Ω] [Algebra U.test.carrier Ω]

private structure ChartMap (U : X M (Zbar D).base) (Y : Cover M (Zbar D)) where
  X : Cover M (Zs D)
  q : ((((barToS D).restrict M).obj X).alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj
  equiv : ∀ (f : Arrow (Zbar D) U U) x,
    q (X.pull ((barToS D).onArrow f) x) = Y.pull f (q x)

private def chartUnit (U : X M (Zbar D).base) (Y : Cover M (Zbar D)) : ChartMap U Y where
  X := baseCover M (Zs D)
  q := Algebra.ofId U.test.carrier (Y.alg U).obj
  equiv := fun f x ↦ (cartesian_map Y f x).symm

private def chartPair (a b : ChartMap U Y) : ChartMap U Y where
  X := pairCover a.X b.X
  q := by
    let r := lift a.q b.q (fun _ _ ↦ .all _ _)
    exact r
  equiv := by
    intro f
    let X := ((barToS D).restrict M).obj a.X
    let Z := ((barToS D).restrict M).obj b.X
    let h := (barToS D).onArrow f
    let r := lift a.q b.q (fun _ _ ↦ .all _ _)
    let φ : (X.alg U).obj ⊗[U.test.carrier] (Z.alg U).obj →+*
        (X.alg U).obj ⊗[U.test.carrier] (Z.alg U).obj := (pairFamily a.X b.X).pull h
    have hp (x : (X.alg U).obj) (y : (Z.alg U).obj) :
        φ (x ⊗ₜ[U.test.carrier] y) = X.pull f x ⊗ₜ[U.test.carrier] Z.pull f y :=
      pair_tmul a.X b.X h x y
    change ∀ x, r (φ x) = Y.pull f (r x)
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      have ha : a.q (X.pull f x) = Y.pull f (a.q x) := a.equiv f x
      have hb : b.q (Z.pull f y) = Y.pull f (b.q y) := b.equiv f y
      rw [hp]
      dsimp only [r]
      rw [lift_tmul, lift_tmul, ha, hb, map_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem chartPair_ext (a b : ChartMap U Y)
    (x y : (Y.alg U).obj →ₐ[U.test.carrier] Ω)
    (h : x.comp (chartPair a b).q = y.comp (chartPair a b).q) :
    x.comp a.q = y.comp a.q ∧ x.comp b.q = y.comp b.q := by
  have ht (s : ((((barToS D).restrict M).obj a.X).alg U).obj)
      (t : ((((barToS D).restrict M).obj b.X).alg U).obj) :
      x (a.q s * b.q t) = y (a.q s * b.q t) := by
    rw [← lift_tmul a.q b.q (fun _ _ ↦ .all _ _) s t]
    let u := s ⊗ₜ[U.test.carrier] t
    exact AlgHom.congr_fun h u
  exact ⟨AlgHom.ext fun s ↦ by simpa only [AlgHom.comp_apply, map_one, mul_one] using ht s 1,
    AlgHom.ext fun t ↦ by simpa only [AlgHom.comp_apply, map_one, one_mul] using ht 1 t⟩

private theorem chart_finite (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra U.test.carrier Ω]
    (h : ∀ x y : (Y.alg U).obj →ₐ[U.test.carrier] Ω, x ≠ y →
      ∃ a : ChartMap U Y, x.comp a.q ≠ y.comp a.q) :
    ∃ a : ChartMap U Y, Function.Injective
      (fun x : (Y.alg U).obj →ₐ[U.test.carrier] Ω ↦ x.comp a.q) := by
  classical
  let S := (Y.alg U).obj →ₐ[U.test.carrier] Ω
  let _ : Fintype S := Fintype.ofFinite _
  have aux (t : Finset (S × S)) : ∃ a : ChartMap U Y,
      ∀ i ∈ t, i.1.comp a.q = i.2.comp a.q → i.1 = i.2 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨chartUnit _ _, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    | @insert i t _ ih =>
      obtain ⟨a, ha⟩ := ih
      by_cases hi : i.1 = i.2
      · refine ⟨a, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact fun _ ↦ hi
        exact ha j hj
      obtain ⟨b, hb⟩ := h _ _ hi
      refine ⟨chartPair a b, fun j hj he ↦ ?_⟩
      obtain ⟨h₁, h₂⟩ := chartPair_ext a b j.1 j.2 he
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hb h₂).elim
      exact ha j hj h₁
  obtain ⟨a, ha⟩ := aux Finset.univ
  exact ⟨a, fun x y ↦ ha (x, y) (Finset.mem_univ _)⟩

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. On the universal
geometric special chart, distinguish two given geometric generic points
of a finite cover by a single map from an arithmetic algebra commuting
with scalar pullback. Its image may be a proper subalgebra. -/
private theorem special_pair_separation {T : TowerParameter D.w M}
    (hU : GeometricBand.Represents T 2 U) (Y : Cover M (Zbar D)) :
    letI := hU.domain
    let Ω := AlgebraicClosure (FractionRing U.test.carrier)
    ∀ x y : (Y.alg U).obj →ₐ[U.test.carrier] Ω, x ≠ y →
      ∃ a : ChartMap U Y, x.comp a.q ≠ y.comp a.q := by
  sorry

end

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. On the universal
geometric special test, the algebra with scalar action is a quotient of one
coming from the arithmetic special fibre. The proposed construction descends
to finite residue coefficients and takes finite étale direct image. -/
private theorem special_chart_quotient {T : TowerParameter D.w M} {U : X M (Zbar D).base}
    (hU : GeometricBand.Represents T 2 U) (Y : Cover M (Zbar D)) :
    ∃ X : Cover M (Zs D),
      let Z' := ((barToS D).restrict M).obj X
      ∃ q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj, Function.Surjective q ∧
        ∀ (f : Arrow (Zbar D) U U) x, q (Z'.pull f x) = Y.pull f (q x) := by
  let _ := hU.domain
  let Ω := AlgebraicClosure (FractionRing U.test.carrier)
  obtain ⟨a, ha⟩ := chart_finite Ω (special_pair_separation hU Y)
  exact ⟨a.X, a.q, surjective_of_fibre_separation Ω a.q ha, a.equiv⟩

private theorem fromBar_injective_of_chart {T : TowerParameter D.w M} {U : X M (Zbar D).base}
    (hU : GeometricBand.Represents T 2 U)
    (hd : ∀ Y : Cover M (Zbar D), ∃ X : Cover M (Zs D),
      let Z' := ((barToS D).restrict M).obj X
      ∃ q : (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj, Function.Surjective q ∧
        ∀ (f : Arrow (Zbar D) U U) x, q (Z'.pull f x) = Y.pull f (q x)) :
    Function.Injective p.fromBar := by
  intro σ τ he
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  obtain ⟨X, q, hs, hq⟩ := hd Y
  obtain ⟨m, hm⟩ := extend_quotient (Y := Y) (Z' := ((barToS D).restrict M).obj X)
    q hs hq (special_reach hU) (special_unique hU)
  have hi : Function.Injective (p.pb.fiber.map m) := by
    intro x y hh
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := hm p.pb.x b
    exact AlgHom.congr_fun hh a
  apply ConcreteCategory.hom_ext
  intro x
  apply hi
  have hcomp (γ : Aut p.pb.fiber) : (p.fromBar γ).asIso.hom.app X =
      γ.asIso.hom.app (((barToS D).restrict M).obj X) := by
    show (induced ((barToS D).restrict M)
      (Iso.refl (((barToS D).restrict M) ⋙ p.pb.fiber)) γ).asIso.hom.app X = _
    rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    rfl
  have hX := congrArg (fun z : Aut p.s ↦ z.asIso.hom.app X) he
  rw [hcomp, hcomp] at hX
  exact (ConcreteCategory.congr_hom (σ.asIso.hom.naturality m) x).symm.trans
    ((ConcreteCategory.congr_hom hX _).trans
      (ConcreteCategory.congr_hom (τ.asIso.hom.naturality m) x))

end

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The left arrow is bijective. -/
theorem geometricSpecialize_bijective : Function.Bijective p.geometricSpecialize := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨b⟩ := GeometricBand.atlas_exists A T
  have hb := fromBar_injective_of_chart p b.special (special_chart_quotient b.special)
  have hs (γ : Aut p.pc.fiber) :
      p.specialIso.symm (p.fromη (p.fromC γ)) = p.fromBar (p.geometricSpecialize γ) :=
    DFunLike.congr_fun p.specialization_square γ
  refine ⟨fun x y h ↦ closed_injective p
    ((hs x).trans ((congrArg p.fromBar h).trans (hs y).symm)), fun x ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := closed_lift p _ (special_geometric_coefficients p x)
  exact ⟨γ, hb ((hs γ).symm.trans hγ)⟩

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The left vertical
topological isomorphism induced by specialization. -/
@[expose] def geometricSpecializationIso : Aut p.pc.fiber ≃ₜ* Aut p.pb.fiber :=
  ContinuousMulEquiv.ofBijectiveOfCompact p.geometricSpecialize p.geometricSpecialize.continuous
    p.geometricSpecialize_bijective

end Points

namespace Coordinates

variable {p} (e : Coordinates p)

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. Coordinates on the
arithmetic special fibre via the actual closed immersion. -/
@[expose] def overSpecial : Aut p.s ≃ₜ* GE × Gk := p.specialIso.trans e.overV

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. Coordinates on the
geometric special fibre transported by geometric specialization. -/
@[expose] def overBar : Aut p.pb.fiber ≃ₜ* GE := p.geometricSpecializationIso.symm.trans e.overC

/-- Paper: Complete (IV.1.6.4.1), p. 393. Left vertical in coordinates. -/
theorem left (γ : Aut p.pc.fiber) :
    e.overBar (p.geometricSpecialize γ) = e.overC γ := by
  have h : ⇑p.geometricSpecializationIso = ⇑p.geometricSpecialize :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.geometricSpecialize
      p.geometricSpecialize.continuous p.geometricSpecialize_bijective
  rw [overBar, ContinuousMulEquiv.trans_apply, ← h,
    p.geometricSpecializationIso.symm_apply_apply]

/-- Paper: Complete (IV.1.6.4.1), p. 393. Right vertical in coordinates. -/
theorem right (γ : Aut p.η) :
    e.overSpecial (p.specialize γ) = ((e.overK γ).1, res A (e.overK γ).2) := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  rw [overSpecial, ContinuousMulEquiv.trans_apply, h, p.specialize_spec]
  exact e.toIntegral γ

/-- Paper: Complete Corollary IV.1.6.4.1 (iv:spcor), p. 393. The bottom
horizontal identifies the geometric group with the first factor. -/
theorem horizontal (γ : Aut p.pb.fiber) :
    e.overSpecial (p.fromBar γ) = (e.overBar γ, 1) := by
  obtain ⟨δ, rfl⟩ := p.geometricSpecialize_bijective.surjective γ
  have h := DFunLike.congr_fun p.specialization_square δ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h
  simp only [← h, e.right, e.toGeneric, e.left, map_one]

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The kernel of the
actual specialization homomorphism in the generic coordinates is {1} × I_K. -/
theorem specialization_kernel :
    p.specialize.toMonoidHom.ker.map e.overK.toMulEquiv.toMonoidHom =
      (⊥ : Subgroup GE).prod (inertia A) := by
  ext x
  obtain ⟨γ, rfl⟩ := e.overK.surjective x
  have h : e.overK.toMulEquiv.symm (e.overK γ) = γ := e.overK.symm_apply_apply γ
  rw [Subgroup.mem_map_equiv, h, Subgroup.mem_prod, Subgroup.mem_bot, inertia]
  simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom]
  calc
    p.specialize γ = 1 ↔ e.overSpecial (p.specialize γ) = e.overSpecial 1 :=
      e.overSpecial.injective.eq_iff.symm
    _ ↔ _ := by
      rw [e.right, map_one]
      exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

end Coordinates

end Masullo.PartIV.Chapter1.LocalCompletion
