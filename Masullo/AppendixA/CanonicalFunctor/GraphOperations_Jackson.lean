module

public import Masullo.AppendixA.CanonicalFunctor.GraphOperations_Regular

/-! Complete, proof of Lemma A.7.2.3, p. 574.
Check the Jackson identity on monomials, then clear scalar denominators and
pass to the diagonal limit. This avoids cancelling a variable in the completion. -/

noncomputable section
namespace Masullo.ADI.Scholze.GraphJackson

open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open GraphRegularity
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "E[" p "," P "]" => envelopeComplete p (ZPres.idealAt p P)

section Polynomials
variable (p : Nat.Primes) {e : ℕ}
local notation "Pₚ[" n "]" => MvPolynomial (Fin n) (Sp p)

private theorem polyJackson_toSp (i : Fin e) (b : P[e]) :
    polyJackson p i (toSp p e b) = toSp p e (ADII.jacksonPolynomial i b) := by
  have hden : primeToDenoms p ≤ nonZeroDivisors S := by
    rw [primeToDenoms, Submonoid.map_le_iff_le_comap, Submonoid.closure_le]
    intro n hn
    refine mem_nonZeroDivisors_of_ne_zero ?_
    simp only [Int.coe_castRingHom, ne_eq, Int.cast_eq_zero]
    rintro rfl
    exact hn (dvd_zero _)
  have : IsDomain (Sp p) := IsLocalization.isDomain_of_le_nonZeroDivisors (Sp p) hden
  have hne : algebraMap S Pₚ[e] h * MvPolynomial.X i ≠ 0 := by
    refine mul_ne_zero ?_ (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.algebraMap_apply, ne_eq, MvPolynomial.C_eq_zero,
      map_eq_zero_iff _ (IsLocalization.injective (Sp p) hden)]
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hX (j : Fin e) : toSp p e (MvPolynomial.X j) = MvPolynomial.X j := by
    rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X]
  have hC (s : S) : toSp p e (MvPolynomial.C s) = algebraMap S Pₚ[e] s :=
    (toSp p e).commutes s
  have hs : ((scaling p i).restrictScalars S).comp (toSp p e) =
      (toSp p e).comp (ADII.jacksonShift i) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hX,
      scaling, ADII.jacksonShift, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs
    · rw [map_mul, hC, hX]
    · rw [hX]
  have hb := AlgHom.congr_fun hs b
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.comp_apply] at hb
  apply mul_left_cancel₀ hne
  rw [polyJackson_spec, hb, ← map_sub, ← ADII.jacksonPolynomial_difference, map_mul, map_mul, hC, hX]

variable (P : ZPres)

private def mono (m : Fin P.n →₀ ℕ) : E[p,P] :=
  polynomial p P (MvPolynomial.monomial m 1)

private theorem mono_fixed (σ : E[p,P] ≃+* E[p,P])
    (hx : ∀ j, σ (polynomial p P (MvPolynomial.X j)) = polynomial p P (MvPolynomial.X j))
    (m : Fin P.n →₀ ℕ) : σ (mono p P m) = mono p P m := by
  simp only [mono, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod,
    map_pow, hx]

private theorem mono_map (m : Fin P.n →₀ ℕ) :
    toSp p P.n (MvPolynomial.monomial m 1) = MvPolynomial.monomial m 1 := by
  rw [toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial, map_one]

private theorem derivative (i : Fin P.n) (m : Fin P.n →₀ ℕ) :
    jacksonComplete p (P.idealAt p) i (mono p P m) =
      algebraMap S E[p,P] (qInt (m i)) * mono p P (m - Finsupp.single i 1) := by
  let I := P.idealAt p
  let x := MvPolynomial.monomial m (1 : Sp p)
  have he : jacksonComplete p I i (mono p P m) = polynomial p P (polyJackson p i x) := by
    refine Subtype.ext (funext fun n => ?_)
    have hn := jacksonComplete_spec p I i (mono p P m) n (algebraMap _ (envelopeAlg p I) x) rfl
    rw [jackson_algebraMap] at hn
    exact hn
  have hd : ADII.jacksonPolynomial i (MvPolynomial.monomial m 1) =
      qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) 1 :=
    Finsupp.lsum_single S (fun d : Fin P.n →₀ ℕ =>
      qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m 1
  rw [he, show x = toSp p P.n (MvPolynomial.monomial m 1) from (mono_map p P m).symm,
    polyJackson_toSp, hd, map_smul, mono_map, Algebra.smul_def, map_mul]
  rfl

private theorem scaling_mono (i : Fin P.n) (m : Fin P.n →₀ ℕ) :
    mono p P m + (algebraMap S E[p,P] h * polynomial p P (MvPolynomial.X i)) *
      jacksonComplete p (P.idealAt p) i (mono p P m) =
      algebraMap S E[p,P] (Polynomial.X ^ (m i)) * mono p P m := by
  rw [derivative]
  by_cases hz : m i = 0
  · simp only [hz, Masullo.ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul,
      mul_zero, add_zero, pow_zero, map_one, one_mul]
  have hm : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz)
  have hm' : polynomial p P (MvPolynomial.X i) * mono p P (m - Finsupp.single i 1) = mono p P m := by
    rw [mono, mono, ← map_mul, mul_comm, ← pow_one (MvPolynomial.X i : Pₚ[P.n]),
      ← MvPolynomial.monomial_add_single, tsub_add_cancel_of_le hm]
  have hq : h * qInt (m i) = Polynomial.X ^ (m i) - 1 := by
    rw [ADII.h, ADII.qInt_eq_sum, mul_geom_sum]
  rw [mul_mul_mul_comm, hm', ← map_mul, hq, map_sub, map_one, sub_mul, one_mul, add_sub_cancel]

end Polynomials

section Operators

variable (p : Nat.Primes) (P : ZPres)
local notation "D" => jacksonComplete p (ZPres.idealAt p P)
local notation "A" => algebraMap S E[p,P]

private theorem linear_ext (F G : Module.End S E[p,P])
    (hm : ∀ m, F (mono p P m) = G (mono p P m)) : F = G := by
  have he (T : Module.End S E[p,P]) (s : S) (x : E[p,P]) : T (A s * x) = A s * T x := by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  have hfg := semilinear_ext p P P F.toAddMonoidHom G.toAddMonoidHom
    (RingEquiv.refl _) (dvd_refl _) (he F) (he G) hm
  exact LinearMap.ext fun x => DFunLike.congr_fun hfg x

private theorem eigen (Q : Module.End S E[p,P]) (i : Fin P.n)
    (hQ : ∀ x, Q x = A Polynomial.X * (x + (A h * polynomial p P (MvPolynomial.X i)) * D i x))
    (m : Fin P.n →₀ ℕ) : Q (mono p P m) =
      A (Polynomial.X ^ (m i + 1)) * mono p P m := by
  rw [hQ, scaling_mono, pow_succ', map_mul, mul_assoc]

private theorem linear_scalar (T : Module.End S E[p,P]) (s : S) (x : E[p,P]) :
    T (A s * x) = A s * T x := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

private theorem commute (Q : Fin P.n → Module.End S E[p,P])
    (hQ : ∀ i x, Q i x = A Polynomial.X * (x + (A h * polynomial p P (MvPolynomial.X i)) * D i x)) :
    (∀ i j, Commute (Q i) (Q j)) ∧ (∀ i j, i ≠ j → Commute (D i) (Q j)) := by
  have he (i : Fin P.n) := eigen p P (Q i) i (hQ i)
  constructor
  · intro i j
    apply linear_ext p P
    intro m
    rw [mul_apply_eq_comp, mul_apply_eq_comp, he, he, linear_scalar, linear_scalar, he, he, mul_left_comm]
  · intro i j hij
    apply linear_ext p P
    intro m
    rw [mul_apply_eq_comp, mul_apply_eq_comp, he, derivative, linear_scalar, linear_scalar, derivative, he,
      Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij.symm, tsub_zero, mul_left_comm]

-- Every S-linear map commutes with multiplication by the substituted
-- scalars, including negative powers of q.
private theorem substituted_scalar (σ : E[p,P] ≃+* E[p,P]) (q : E[p,P]ˣ) (a : ℤ)
    (hq : q.val = A Polynomial.X) (hσ : σ (A Polynomial.X) = (q ^ a).val)
    (T : Module.End S E[p,P]) (s : S) (x : E[p,P]) :
    T (σ (A s) * x) = σ (A s) * T x := by
  let L : E[p,P] →+* Module.End S E[p,P] := (Algebra.lmul S E[p,P]).toRingHom
  have hs (t : S) : Commute T (L (A t)) := LinearMap.ext (linear_scalar p P T t)
  have hqu : Commute T ((Units.map L.toMonoidHom q : _ˣ).val) := by
    change Commute T (L q.val)
    rw [hq]
    exact hs Polynomial.X
  have hqa : Commute T (L (q ^ a : E[p,P]ˣ).val) := by
    have he := hqu.units_zpow_right a
    rw [← map_zpow (Units.map L.toMonoidHom)] at he
    exact he
  have hcomm : Commute T (L (σ (A s))) := by
    induction s using Polynomial.induction_on' with
    | add s t hs ht => rw [map_add, σ.map_add, L.map_add]; exact hs.add_right ht
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, σ.map_mul, L.map_mul,
        map_pow, σ.map_pow, L.map_pow, eq_intCast Polynomial.C, map_intCast, map_intCast, hσ]
      have hc : L (c : E[p,P]) = L (A (c : S)) := by rw [map_intCast (algebraMap S E[p,P])]
      rw [hc]
      exact (hs (c : S)).mul_right (hqa.pow_right n)
  exact LinearMap.congr_fun hcomm.eq x

private theorem chain_rule (σ : E[p,P] ≃+* E[p,P]) (q : E[p,P]ˣ) (a : ℤ)
    (hq : q.val = A Polynomial.X) (hσ : σ (A Polynomial.X) = (q ^ a).val)
    (hh : A h ∣ σ (A h))
    (hx : ∀ j, σ (polynomial p P (MvPolynomial.X j)) = polynomial p P (MvPolynomial.X j))
    (i : Fin P.n) (Q T : Module.End S E[p,P])
    (hQ : ∀ x, Q x = A Polynomial.X * (x + (A h * polynomial p P (MvPolynomial.X i)) * D i x))
    (hT : ∀ (k : ℕ) x, Q x = A (Polynomial.X ^ k) * x →
      A (qInt k) * x = T (σ (A (qInt k)) * x)) :
    ∀ x, D i (σ x) = T (σ (D i x)) := by
  let F := (D i).toAddMonoidHom.comp σ.toRingHom.toAddMonoidHom
  let G := T.toAddMonoidHom.comp (σ.toRingHom.toAddMonoidHom.comp (D i).toAddMonoidHom)
  have hc := substituted_scalar p P σ q a hq hσ
  have he : F = G := by
    apply semilinear_ext p P P F G σ hh
    · intro s x
      change D i (σ (A s * x)) = σ (A s) * D i (σ x)
      rw [σ.map_mul, hc]
    · intro s x
      change T (σ (D i (A s * x))) = σ (A s) * T (σ (D i x))
      rw [linear_scalar, σ.map_mul, hc]
    · intro m
      change D i (σ (mono p P m)) = T (σ (D i (mono p P m)))
      rw [mono_fixed p P σ hx, derivative]
      by_cases hz : m i = 0
      · simp only [hz, ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul]
      rw [σ.map_mul, mono_fixed p P σ hx]
      apply hT
      rw [eigen p P Q i hQ, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
  exact fun x => DFunLike.congr_fun he x

end Operators

section CochainReduction

private theorem jd_apply {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D : Fin k → A →ₗ[S] A) (r : ℕ) (ω : (Fin r ↪o Fin k) → A) (I : Fin (r + 1) ↪o Fin k) :
    Masullo.ADII.jacksonDifferential D r ω I =
      ∑ j : Fin (r + 1), ((-1 : ℤ) ^ j.val) • D (I j) (ω (j.succAboveOrderEmb.trans I)) := by
  simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem weight_split {M : Type*} [Monoid M] {r : ℕ}
    (T : Fin (r + 1) → M) (hT : ∀ i j, Commute (T i) (T j)) (i : Fin (r + 1)) :
    (List.ofFn T).prod = (List.ofFn (T ∘ i.succAbove)).prod * T i := by
  let σ : Equiv.Perm (Fin (r + 1)) := (finSuccEquiv' 0).trans (finSuccEquiv' i).symm
  have hperm := (σ.ofFn_comp_perm T).symm
  have hprod := hperm.prod_eq' (List.pairwise_ofFn.mpr fun a b _ ↦ hT a b)
  have h0 : σ 0 = i := by
    simp only [σ, Equiv.trans_apply, finSuccEquiv'_at, finSuccEquiv'_symm_none]
  have hs (j : Fin r) : σ j.succ = i.succAbove j := by
    simp only [σ, Equiv.trans_apply, ← Fin.succAbove_zero, finSuccEquiv'_succAbove,
      finSuccEquiv'_symm_some]
  rw [hprod, List.ofFn_succ, List.prod_cons, Function.comp_apply, h0]
  have heq : (fun j : Fin r ↦ (T ∘ σ) j.succ) = T ∘ i.succAbove :=
    funext fun j ↦ congrArg T (hs j)
  rw [heq]
  exact (Commute.list_prod_right _ _ (fun b hb ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb; exact hT i (i.succAbove j))).eq

/-- The exterior-symbol step follows from the one-variable parameter identity and cross-direction operator commutations. -/
private theorem cochain_reduce {k : ℕ} {A : Type*} [AddCommGroup A] [Module S A]
    (D T : Fin k → Module.End S A) (σ : A →+ A)
    (hT : ∀ i j, Commute (T i) (T j))
    (hDT : ∀ i j, i ≠ j → Commute (D i) (T j))
    (hσ : ∀ i x, D i (σ x) = T i (σ (D i x)))
    (r : ℕ) (ω : (Fin r ↪o Fin k) → A) :
    let op := fun (r : ℕ) (ω : (Fin r ↪o Fin k) → A) (J : Fin r ↪o Fin k) ↦
      (List.ofFn fun i ↦ T (J i)).prod (σ (ω J))
    Masullo.ADII.jacksonDifferential D r (op r ω) =
      op (r + 1) (Masullo.ADII.jacksonDifferential D r ω) := by
  intro op
  funext I
  rw [jd_apply]
  dsimp only [op]
  rw [jd_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_zsmul]
  congr 1
  let U : Module.End S A := (List.ofFn fun i ↦ T (I (j.succAbove i))).prod
  have hcomm : Commute (D (I j)) U := by
    apply Commute.list_prod_right
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact hDT _ _ (fun he ↦ Fin.succAbove_ne j i (I.injective he).symm)
  have hsplit : (List.ofFn fun i ↦ T (I i)).prod = U * T (I j) :=
    weight_split (fun i ↦ T (I i)) (fun i l ↦ hT (I i) (I l)) j
  change D (I j) (U (σ (ω (j.succAboveOrderEmb.trans I)))) = _
  rw [hsplit, mul_apply_eq_comp, ← mul_apply_eq_comp (D (I j)) U, hcomm.eq,
    mul_apply_eq_comp, hσ]

end CochainReduction

section Exterior

variable (p : Nat.Primes) (P : ZPres)
local notation "D" => jacksonComplete p (ZPres.idealAt p P)
local notation "A" => algebraMap S E[p,P]

/-- Paper: Complete Lemma A.7.2.3, p. 574. A weight commuting with all operators
commuting with the scaling, and giving the chain rule on its eigenvectors,
gives the cochain identity on the completed complex. -/
public theorem cochain (σ : E[p,P] ≃+* E[p,P]) (q : E[p,P]ˣ) (a : ℤ)
    (hq : q.val = A Polynomial.X) (hσ : σ (A Polynomial.X) = (q ^ a).val)
    (hh : A h ∣ σ (A h))
    (hx : ∀ j, σ (polynomial p P (MvPolynomial.X j)) = polynomial p P (MvPolynomial.X j))
    (Q T : Fin P.n → Module.End S E[p,P])
    (hQ : ∀ i x, Q i x = A Polynomial.X * (x + (A h * polynomial p P (MvPolynomial.X i)) * D i x))
    (hc : ∀ i C, Commute C (Q i) → Commute C (T i))
    (ht : ∀ i (k : ℕ) x, Q i x = A (Polynomial.X ^ k) * x →
      A (qInt k) * x = T i (σ (A (qInt k)) * x))
    (r : ℕ) (ω : (Fin r ↪o Fin P.n) → E[p,P]) :
    let op := fun (r : ℕ) (ω : (Fin r ↪o Fin P.n) → E[p,P]) (J : Fin r ↪o Fin P.n) ↦
      (List.ofFn fun i ↦ T (J i)).prod (σ (ω J))
    ADII.jacksonDifferential D r (op r ω) = op (r + 1) (ADII.jacksonDifferential D r ω) := by
  obtain ⟨hQQ, hDQ⟩ := commute p P Q hQ
  exact cochain_reduce D T σ.toAddMonoidHom (fun i j => hc j _ (hc i _ (hQQ j i)).symm)
    (fun i j hij => hc j _ (hDQ i j hij))
    (fun i => chain_rule p P σ q a hq hσ hh hx i (Q i) (T i) (hQ i) (ht i)) r ω

end Exterior
end Masullo.ADI.Scholze.GraphJackson
