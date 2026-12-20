module

public import Masullo.PartI.Chapter1.TaylorModel.NormalCone.Integral
import Masullo.PartI.Chapter2.Globalisation.Topologies_Power_Imports

/-! # The integral power cover of a fractional stage

Complete I.2.3.3.1, p. 65. The argument of PowerDescent.Orbit and Local
applies to the factor at p. For the other primes we use the quotient rule
of AdamsEnlargements to clear only the orbit of the corresponding q-integer.
In particular the construction retains all residue characteristics other than p.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.Power

open TauCeti CategoryTheory Masullo.ADII Masullo.ADII.Hab PowerDescent PowerDescent.NormalCone
open Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "T[" r "]" => MvPolynomial (Fin r) K
local notation "Q[" r "]" => Localization (commonDenominators r)
local notation "V[" p "," m "]" => completeBase p m

section Orbit

private theorem delta_iterates {A B : Type} [CommRing A] [CommRing B]
    (p : ℕ) [Fact p.Prime] [DeltaRing p A] (f : A →+* B) (E : Subring B)
    (hdiv : ∀ z, (p : B) * z ∈ E → z ∈ E) (x : A)
    (horbit : ∀ i : ℕ, f ((DeltaRing.frobenius p A)^[i] x) ∈ E) (n : ℕ) :
    f ((DeltaRing.delta p)^[n] x) ∈ E := by
  let F := DeltaRing.frobenius p A
  have he (z : A) (i : ℕ) :
      F^[i+1] z = (F^[i] z)^p + p * F^[i] (DeltaRing.delta p z) := by
    induction i with
    | zero => exact DeltaRing.frobenius_apply z
    | succ i ih =>
      rw [Function.iterate_succ_apply' F (i+1)]
      conv_lhs => rw [ih, map_add, map_pow, map_mul, map_natCast]
      rw [Function.iterate_succ_apply' F i z, Function.iterate_succ_apply' F i]
  suffices ∀ i : ℕ, f (F^[i] ((DeltaRing.delta p)^[n] x)) ∈ E from this 0
  induction n with
  | zero => exact horbit
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    apply hdiv
    have h := ih (i+1)
    rw [he, map_add, map_mul, map_natCast, map_pow] at h
    have hd := E.sub_mem h (E.pow_mem (ih i) p)
    rwa [add_sub_cancel_left] at hd

private theorem orbit_qInt {P : Type} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) (j : ℕ) :
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)) =
      algebraMap S P (cycl (p.val ^ (j + 1))) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : φ (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ p.val :=
    (congrFun hφ _).trans (L.adams_q _ p.property.ne_zero)
  rw [← hφ, cycl, Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum]
  simp only [map_pow]
  induction j with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, pow_one, qInt_eq_sum, map_sum, map_pow]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow φ, map_pow φ, hq, pow_succ', pow_mul]

private theorem orbit_mk {P : Type} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) [Fact p.val.Prime] (x : P) (j : ℕ) :
    letI := L.localizationDelta p
    (DeltaRing.frobenius p.val (Localization (L.denoms p)))^[j] (L.fraction p x) =
      Localization.mk ((L.lambda.adams p.val)^[j+1] x)
        ⟨(L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
            (Submonoid.subset_closure ⟨j, rfl⟩)⟩ := by
  let := L.deltaRing p
  let := L.localizationDelta p
  have hf (a : P) : DeltaRing.frobenius p.val P a = L.lambda.adams p.val a :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) a).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    refine (L.frobenius_localizationDelta_mk p _ _).trans ?_
    congr 1
    · exact (hf _).trans (Function.iterate_succ_apply' _ _ _).symm
    · exact Subtype.ext ((hf _).trans (Function.iterate_succ_apply' _ _ _).symm)

end Orbit

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

private theorem factor_orbit (p : Nat.Primes) [Fact p.val.Prime] (x : P[r]) (j : ℕ) :
    letI := U.toAmbient.localizationDelta p
    U.factorToCommon p ((DeltaRing.frobenius p.val _)^[j] (U.toAmbient.fraction p x)) =
      frac (U.toAmbient.lambda.adams (p.val ^ (j+1)) x)
        (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt) := by
  let := U.toAmbient.localizationDelta p
  let L := U.toAmbient
  have hn : (L.lambda.adams p.val)^[j+1] x = L.lambda.adams (p.val ^ (j+1)) x := by
    induction j with
    | zero => rw [zero_add, pow_one, Function.iterate_one]
    | succ j ih => rw [Function.iterate_succ_apply', ih, L.special.adams_adams, ← pow_succ']
  have hmk (a : P[r]) (s : L.denoms p) :
      U.factorToCommon p (Localization.mk a s) =
        Localization.mk a ⟨s, U.denoms_le_common p s.property⟩ := by
    rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply]
    exact IsLocalization.map_mk' (M := L.denoms p) (T := commonDenominators r)
      («S» := Localization (L.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
      (fun {_} hx => U.denoms_le_common p hx) a s
  erw [orbit_mk, hmk, frac]
  exact congrArg₂ Localization.mk hn (Subtype.ext (orbit_qInt L p j))

section Clearing

private theorem delta_clear {P A : Type*} [CommRing P] [CommRing A]
    {p : ℕ} [Fact p.Prime] [DeltaRing p P] [DeltaRing p A] {f : P →+* A}
    (hf : DeltaRing.IsDeltaMap p f) {s a : P} {x : A} (h : f s * x = f a) :
    f (s ^ p * DeltaRing.frobenius p P s) * DeltaRing.delta p x =
      f (s ^ p * DeltaRing.delta p a - a ^ p * DeltaRing.delta p s) := by
  rw [map_mul, hf.map_frobenius, map_sub, map_mul, map_mul, hf.map_delta, hf.map_delta,
    map_pow, map_pow, ← h, DeltaRing.frobenius_apply, DeltaRing.delta_mul, mul_pow]
  ring

variable {P : Type*} [CommRing P] [Algebra S P]

/-- The denominators from the Frobenius orbit alone, before rationalization. -/
private def orbit (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem orbit_stable (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] :
    letI := L.deltaRing p
    orbit L p ≤ (orbit L p).comap (DeltaRing.frobenius p.val P) := by
  let := L.deltaRing p
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submonoid.mem_comap.mpr
  apply Submonoid.subset_closure
  refine ⟨j + 1, ?_⟩
  have hfrob (x : P) : DeltaRing.frobenius p.val P x = L.lambda.adams p.val x :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) x).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
  exact (Function.iterate_succ_apply' _ _ _).trans (hfrob _).symm


private theorem clear_iterate (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] (y : P) (j : ℕ) :
    ∃ s ∈ orbit L p, ∃ a : P, algebraMap P (Localization (L.denoms p)) s *
      L.fractionIterate p y j = algebraMap P _ a := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let M := orbit L p
  let A := Localization (L.denoms p)
  induction j with
  | zero =>
    let d : L.denoms p := ⟨algebraMap S P (qInt p.val),
      (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
        (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    refine ⟨d.val, Submonoid.subset_closure ⟨0, rfl⟩, L.lambda.adams p.val y, ?_⟩
    exact (congrArg (algebraMap P A d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val y) d)).trans (IsLocalization.mk'_spec' A _ d)
  | succ j ih =>
    obtain ⟨s, hs, a, ha⟩ := ih
    refine ⟨_, M.mul_mem (M.pow_mem hs p.val) (orbit_stable L p hs),
      s ^ p.val * DeltaRing.delta p.val a - a ^ p.val * DeltaRing.delta p.val s, ?_⟩
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    exact delta_clear (L.localizationCoeff_isDeltaMap p) ha

end Clearing

-- A single prime may require division by that prime. At every other
-- prime, cancellation of the other cyclotomics suffices.
private theorem factor_mem (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hψ : ∀ (x : P[r]), x ∈ U.J → ∀ j, ∀ hj : IsPrimePow j,
      frac (U.toAmbient.lambda.adams j x) hj.one_lt ∈ E)
    (p : Nat.Primes)
    (hd : (∀ z, (p.val : Q[r]) * z ∈ E → z ∈ E) ∨
      (∀ j z, algebraMap P[r] Q[r] (algebraMap S P[r] (cycl (p.val ^ (j+1)))) * z ∈ E → z ∈ E))
    (x : U.toAmbient.Ef U.J p) :
    U.factorToCommon p x ∈ E := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := U.toAmbient.localizationDelta p
  let f := U.factorToCommon p
  have he (a : P[r]) : f (algebraMap P[r] _ a) = algebraMap P[r] Q[r] a :=
    IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := commonDenominators r)
      («S» := Localization (U.toAmbient.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
      (fun {_} hx => U.denoms_le_common p hx) a
  refine Algebra.adjoin_induction (p := fun z _ => f z ∈ E) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨y, hy, j, rfl⟩
    rcases hd with hdiv | hcy
    · refine delta_iterates p.val f E hdiv _ ?_ j
      intro k
      rw [show f = U.factorToCommon p from rfl, factor_orbit]
      exact hψ y hy _ (p.property.isPrimePow.pow (Nat.succ_ne_zero k))
    have clear (s) (hs : s ∈ orbit U.toAmbient p) (z) (hz : algebraMap P[r] Q[r] s * z ∈ E) :
        z ∈ E := by
      induction hs using Submonoid.closure_induction generalizing z with
      | mem a h =>
        obtain ⟨k, rfl⟩ := h
        dsimp only at hz
        rw [orbit_qInt] at hz
        exact hcy k z hz
      | one => rwa [map_one, one_mul] at hz
      | mul a b _ _ ha hb =>
        rw [map_mul, mul_assoc] at hz
        exact hb z (ha _ hz)
    obtain ⟨s, hs, a, ha⟩ := clear_iterate U.toAmbient p y j
    apply clear s hs
    rw [← he, ← map_mul, ha, he]
    exact hP a
  · intro a
    rw [he]
    exact hP a
  · intro a b _ _ ha hb
    rw [map_add]
    exact E.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact E.mul_mem ha hb

private theorem from_factors (D : Subalgebra P[r] (U.toAmbient.Bf U.J))
    (hD : ∀ p (x : U.toAmbient.Ef U.J p), U.toAmbient.includeFraction U.J p x ∈ D)
    (b : U.toAmbient.Bf U.J) : b ∈ D := by
  let L := U.toAmbient
  let J := U.J
  let ψ := fun p : Nat.Primes => (L.includeFraction J p).codRestrict D (hD p)
  let Φ : L.Bf J ⟶ CommAlgCat.of P[r] D := Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  have he : ∀ p, Limits.Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P[r] (L.Ef J l)) p ≫ Φ =
      CommAlgCat.ofHom (ψ p) := fun p => Limits.Sigma.ι_comp_desc _ p
  have hid : Φ ≫ CommAlgCat.ofHom D.val = 𝟙 (L.Bf J) :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      congrArg D.val (congrArg (fun f => f.hom x) (he p)))
  have hb : D.val (Φ.hom b) = b := congrArg (fun f => f.hom b) hid
  rw [← hb]
  exact (Φ.hom b).property

private theorem primewise (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hall : ∀ p (x : U.toAmbient.Ef U.J p), U.factorToCommon p x ∈ E)
    (b : U.toAmbient.Bf U.J) : U.toCommon b ∈ E := by
  let L := U.toAmbient
  let J := U.J
  let D : Subalgebra P[r] (L.Bf J) :=
    { (E.comap U.toCommon.toRingHom).toSubsemiring with
      algebraMap_mem' := fun x => by
        change U.toCommon (algebraMap P[r] _ x) ∈ E
        rw [U.toCommon.commutes]
        exact hP x }
  have hD (p : Nat.Primes) (x : L.Ef J p) : L.includeFraction J p x ∈ D := by
    change U.toCommon _ ∈ E
    rw [U.toCommon_includeFraction]
    exact hall p x
  exact from_factors U D hD b

open MvPolynomial
variable {p m : ℕ} [Fact p.Prime] [NeZero m]

private theorem unit_cycl (j : ℕ) : IsUnit (algebraMap S K (cycl j)) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr
    (Polynomial.cyclotomic_ne_zero j ℤ))
private theorem cancel_unit (B : Subalgebra V[p,m] T[r]) {x : S} (hx : x ∈ completeDenominators p m)
    (z : T[r]) (hz : C (algebraMap S K x) * z ∈ B) : z ∈ B := by
  have := completeBase_localization p m
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp (IsLocalization.map_units V[p,m]
    (⟨_, hx⟩ : completeDenominators p m))
  have h : C (algebraMap S K x) = algebraMap V[p,m] T[r] (algebraMap S V[p,m] x) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S K T[r],
      MvPolynomial.algebraMap_eq]
  have he := B.mul_mem (B.algebraMap_mem y) hz
  rwa [h, ← mul_assoc, ← map_mul, hy, map_one, one_mul] at he

private theorem polynomial_mem (B : Subalgebra V[p,m] T[r]) (hX : ∀ i, X i ∈ B) (x : P[r]) :
    MvPolynomial.map (algebraMap S K) x ∈ B := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S V[p,m] T[r]]
    exact B.algebraMap_mem _
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul_X x i hx => rw [map_mul, map_X]; exact B.mul_mem hx (hX i)


private theorem integral_mem (B : Subalgebra V[p,m] T[r]) (hX : ∀ i, X i ∈ B)
    (hpm : ∃ a : ℕ, p^a = m)
    (hJ : ∀ x ∈ U.J, ∀ j, ∀ hj : IsPrimePow j,
      realize r (frac (U.toAmbient.lambda.adams j x) hj.one_lt) ∈ B)
    (b : U.toAmbient.Bf U.J) : realize r (U.toCommon b) ∈ B := by
  let E := B.toSubring.comap (realize r)
  have hP (x : P[r]) : algebraMap P[r] Q[r] x ∈ E := by
    change realize r (algebraMap P[r] Q[r] x) ∈ B
    rw [realize_poly]
    exact polynomial_mem B hX x
  apply primewise U E hP _ b
  intro l y
  refine factor_mem U E hP hJ l ?_ y
  by_cases h : l.val = p
  · left
    intro z hz
    apply cancel_unit B (x := (p : S)) (Submonoid.subset_closure (Or.inl rfl))
    change realize r (_ * z) ∈ B at hz
    rw [map_mul, map_natCast, h] at hz
    rw [map_natCast, map_natCast]
    exact hz
  · right
    intro j z hz
    have hn : l.val ^ (j+1) ≠ m := by
      obtain ⟨a, rfl⟩ := hpm
      intro he
      have hd : l.val ∣ p^a := he ▸ dvd_pow_self l.val (Nat.succ_ne_zero j)
      exact h ((Nat.prime_dvd_prime_iff_eq l.property (Fact.out : p.Prime)).mp
        (l.property.dvd_of_dvd_pow hd))
    have hm : cycl (l.val ^ (j+1)) ∈ completeDenominators p m := Submonoid.subset_closure
      (Or.inr ⟨_, l.property.isPrimePow.pow (Nat.succ_ne_zero j), hn, rfl⟩)
    change realize r (_ * z) ∈ B at hz
    rw [map_mul, realize_poly, MvPolynomial.algebraMap_eq, map_C] at hz
    exact cancel_unit B hm _ hz

section Tensor

local instance baseAlg : Algebra S (U.toAmbient.Bf U.J) :=
  ((algebraMap P[r] (U.toAmbient.Bf U.J)).comp (algebraMap S P[r])).toAlgebra

local notation "Bf" => (U.toAmbient.Bf U.J)

private def embed : Bf →ₐ[S] T[r] where
  toRingHom := (realize r).comp U.toCommon.toRingHom
  commutes' s := by
    change realize r (U.toCommon (algebraMap P[r] _ (algebraMap S P[r] s))) = _
    rw [U.toCommon.commutes, realize_poly, MvPolynomial.algebraMap_eq,
      map_C, IsScalarTower.algebraMap_apply S K T[r], MvPolynomial.algebraMap_eq]

private def toPower (p m : ℕ) [Fact p.Prime] [NeZero m] : V[p,m] ⊗[S] Bf →ₐ[V[p,m]] T[r] :=
  AlgHom.liftEquiv S V[p,m] _ _ (embed U)

private theorem toPower_tmul (v : V[p,m]) (x : Bf) :
    toPower U p m (v ⊗ₜ[S] x) = v • realize r (U.toCommon x) := by rfl

private theorem toPower_injective (p m : ℕ) [Fact p.Prime] [NeZero m] :
    Function.Injective (toPower U p m) := by
  let _ : Algebra Bf (V[p,m] ⊗[S] Bf) := Algebra.TensorProduct.rightAlgebra
  let M := completeDenominators p m
  have := completeBase_localization p m
  have : IsLocalization (Algebra.algebraMapSubmonoid Bf M)
      (V[p,m] ⊗[S] Bf) := IsLocalization.tensorRight _ _
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid Bf M) (toPower U p m).toRingHom).mpr
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  change toPower U p m (1 ⊗ₜ[S] x) = toPower U p m (1 ⊗ₜ[S] y) at h
  rw [toPower_tmul, toPower_tmul, one_smul, one_smul] at h
  exact congrArg _ (U.toCommon_injective (realize_injective r h))

private theorem toPower_X (p m : ℕ) [Fact p.Prime] [NeZero m] (i : Fin r) :
    toPower U p m (1 ⊗ₜ[S] algebraMap P[r] Bf (X i)) = X i := by
  rw [toPower_tmul, one_smul, U.toCommon.commutes, realize_poly, map_X]


private theorem span_mem (hm : 1 < m)
    (B : Subalgebra V[p,m] T[r]) (hX : ∀ i, X i ∈ B)
    (s : Set P[r]) (hs : U.J = Ideal.span s)
    (hJ : ∀ x ∈ s, realize r (frac (U.toAmbient.lambda.adams m x) hm) ∈ B)
    (x : P[r]) (hx : x ∈ U.J) (j) (hj : IsPrimePow j) :
    realize r (frac (U.toAmbient.lambda.adams j x) hj.one_lt) ∈ B := by
  by_cases h : j = m
  swap
  · apply cancel_unit B (x := cycl j) (Submonoid.subset_closure (Or.inr ⟨j, hj, h, rfl⟩))
    rw [realize_frac, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (unit_cycl j).ne_zero, map_one, one_mul]
    exact polynomial_mem B hX _
  subst j
  have he₀ : m ≠ 0 := NeZero.ne _
  rw [hs] at hx
  let F := (MvPolynomial.map (algebraMap S K)).comp (U.toAmbient.special.adamsRingHom he₀)
  have hf (y : P[r]) :
      realize r (frac (U.toAmbient.lambda.adams m y) hm) =
        C (algebraMap S K (cycl m))⁻¹ * F y := by
    rw [realize_frac, RingHom.comp_apply, U.toAmbient.special.coe_adamsRingHom]
  rw [hf]
  induction hx using Submodule.span_induction with
  | mem y hy => rw [← hf]; exact hJ y hy
  | zero => rw [map_zero, mul_zero]; exact B.zero_mem
  | add a b _ _ ha hb => rw [map_add, mul_add]; exact B.add_mem ha hb
  | smul c y _ hy =>
    rw [smul_eq_mul, map_mul, mul_left_comm]
    exact B.mul_mem (polynomial_mem B hX _) hy

private theorem range_le (hm : 1 < m) (hpm : ∃ a : ℕ, p ^ a = m)
    (B : Subalgebra V[p,m] T[r]) (hX : ∀ i, X i ∈ B)
    (s : Set P[r]) (hs : U.J = Ideal.span s)
    (hJ : ∀ x ∈ s, realize r (frac (U.toAmbient.lambda.adams m x) hm) ∈ B) :
    (toPower U p m).range ≤ B := by
  rintro _ ⟨w, rfl⟩
  change toPower U p m w ∈ B
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add (toPower U p m)]; exact B.add_mem hx hy
  | tmul v x =>
    rw [toPower_tmul]
    exact B.smul_mem (integral_mem U B hX hpm (span_mem U hm B hX s hs hJ) x) v

local notation "SmoothZ" => _root_.Masullo.ADII.Affine.smoothRings.FullSubcategory
local notation "U[" A "," W "," n "]" => (ToricPresentation.blocks (Affine.stage A W) n)
local notation "D[" A "," W "," p "," m "]" => (chart V[p,m] A W (algebraMap S K (cycl m)))
variable (A : SmoothZ) (W : generatingSets A.obj)

private theorem toPower_range (hm : 1 < m) (hpm : ∃ a : ℕ, p ^ a = m) (n : ℕ) :
    (toPower U[A,W,n] p m).range = (D[A,W,p,m].upstairs m).ring n := by
  have he₀ : m ≠ 0 := NeZero.ne _
  rw [upstairs_ring]
  apply le_antisymm
  · refine range_le _ hm hpm _ (fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
      _ (blocks_J A W n) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [integral_frac _ hm he₀]
    exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  · apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, toPower_X U[A,W,n] p m i⟩
    have hx' : MvPolynomial.map (algebraMap ℤ S) x ∈ U[A,W,n].J := by
      rw [blocks_J]
      exact Ideal.subset_span ⟨x, hx, rfl⟩
    have hpow : IsPrimePow m := by
      obtain ⟨a, rfl⟩ := hpm
      exact (Fact.out : p.Prime).isPrimePow.pow (fun h => by simp only [h, pow_zero, lt_self_iff_false] at hm)
    obtain ⟨z, hz⟩ := U[A,W,n].adams_frac_mem_range hx' hpow
    refine ⟨1 ⊗ₜ[S] z, ?_⟩
    change toPower U[A,W,n] p m (1 ⊗ₜ[S] z) = _
    rw [toPower_tmul, one_smul, hz]
    exact integral_frac _ hm he₀ x

private theorem equiv_of_range {V B T : Type} [CommRing V] [CommRing B] [CommRing T]
    [Algebra V B] [Algebra V T] (f : B →ₐ[V] T) (hf : Function.Injective f)
    (D : Subalgebra V T) (he : f.range = D) :
    ∃ e : B ≃ₗ[V] D, ∀ x, (e x).val = f x := by
  exact ⟨((AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ he)).toLinearEquiv,
    fun _ => rfl⟩

/-- Paper: Complete Theorem I.2.3.3.1, p. 65, using the integral base of I.1.6.3.1.
The actual fractional algebra over S' is the power cover of the normal chart.
The embedding is the original map of fractions on all pure tensors. -/
public theorem power_equiv (hm : 1 < m) (hpm : ∃ a : ℕ, p ^ a = m) (n : ℕ) :
    letI : Algebra S (U[A,W,n].Bf U[A,W,n].J) :=
      ((algebraMap _ (U[A,W,n].Bf U[A,W,n].J)).comp (algebraMap S P[(n+1)*W.val.card])).toAlgebra
    ∃ e : (V[p,m] ⊗[S] (U[A,W,n].Bf U[A,W,n].J)) ≃ₗ[V[p,m]] (D[A,W,p,m].upstairs m).ring n,
      ∀ v x, (e (v ⊗ₜ[S] x)).val = v • realize _ (U[A,W,n].toCommon x) := by
  obtain ⟨e, he⟩ := equiv_of_range _ (toPower_injective U[A,W,n] p m) _ (toPower_range A W hm hpm n)
  exact ⟨e, fun _ _ => he _⟩

end Tensor

section Naturality
open ToricPresentation
variable {l : ℕ} {T : Type} [CommRing T] [Algebra S T]

private theorem realize_factor (p : Nat.Primes) (x : P[r]) :
    realize r (U.factorToCommon p (algebraMap P[r] _ x)) =
      MvPolynomial.map (algebraMap S K) x := by
  rw [factorToCommon, IsLocalization.map_eq, RingHom.id_apply, realize_poly]

/-- The polynomial embedding intertwines every relabelling of variables,
including identifications of labels and coface insertions. -/
public theorem realize_subst {D : ToricPresentation r R} {E : ToricPresentation l T}
    (g : PresentationMap D.toAmbient D.J E.toAmbient E.J) (w : Fin r → Fin l)
    (hg : g.toRingHom = (rename w (R := S)).toRingHom) (x : D.toAmbient.Bf D.J) :
    rename w (realize r (D.toCommon x)) = realize l (E.toCommon (fractionalMap g x)) := by
  let a := (rename w).toRingHom.comp (realize r)
  let b := (realize l).comp E.toCommon.toRingHom
  let f := a.comp D.toCommon.toRingHom
  let h := b.comp (fractionalMap g)
  have hi (p : Nat.Primes) (y : D.toAmbient.Ef D.J p) :
      D.toAmbient.includeFraction D.J p y ∈ RingHom.eqLocus f h := by
    have he : a.comp (D.factorToCommon p) = ((realize l).comp (E.factorToCommon p)).comp
        (g.localized p) := by
      apply IsLocalization.ringHom_ext (D.toAmbient.denoms p)
      apply RingHom.ext
      intro z
      have hz : g.localized p (algebraMap P[r] _ z) = algebraMap P[l] _ (g.toRingHom z) :=
        IsLocalization.map_eq (g.maps_denoms p) z
      change rename w (realize r (D.factorToCommon p (algebraMap P[r] _ z))) =
        realize l (E.factorToCommon p (g.localized p (algebraMap P[r] _ z)))
      rw [realize_factor, hz, realize_factor, hg]
      exact (map_rename (algebraMap S K) w z).symm
    change a (D.toCommon _) = realize l (E.toCommon (fractionalMap g _))
    rw [D.toCommon_includeFraction, fractionalMap_includeFraction, E.toCommon_includeFraction]
    exact RingHom.congr_fun he y
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let Z : Subalgebra P[r] (D.toAmbient.Bf D.J) :=
    { (RingHom.eqLocus f h).toSubsemiring with
      algebraMap_mem' := fun z => by
        rw [← (D.toAmbient.includeFraction D.J p₂).commutes z]
        exact hi p₂ _ }
  exact from_factors D Z hi x

end Naturality
end Masullo.Complete.Globalisation.Power
