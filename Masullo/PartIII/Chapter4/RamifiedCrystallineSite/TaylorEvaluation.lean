module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.RingTheory.PowerSeries.Substitution

/-! Complete III.4.2.3.5, pp. 319–320. Taylor transport of scalars
between two lifts agreeing modulo a bounded ramified divided power ideal. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField

section TaylorEvaluation

private theorem nil_eval {R T : Type} [CommRing R] [CommRing T]
    (p : R →+* T) (z : T) (n : ℕ) (hz : z ^ (n+1) = 0) :
    ∃ E : PowerSeries R →+* T, (∀ a, E (PowerSeries.C a) = p a) ∧
      E PowerSeries.X = z ∧
      ∀ φ, E φ = ∑ i ∈ Finset.range (n+1), p (PowerSeries.coeff i φ) * z ^ i := by
  let : Algebra R T := p.toAlgebra
  have h : PowerSeries.HasSubst (PowerSeries.C z) := ⟨n+1, hz⟩
  let E : PowerSeries R →+* T :=
    PowerSeries.constantCoeff.comp (PowerSeries.substAlgHom h).toRingHom
  have he (φ) : E φ = PowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.C z) φ) := by
    rw [← PowerSeries.coe_substAlgHom h]
    rfl
  refine ⟨E, fun a ↦ ?_, ?_, fun φ ↦ ?_⟩
  · rw [he, PowerSeries.subst_C_eq_C_aeval_trunc hz, PowerSeries.constantCoeff_C]
    rw [PowerSeries.trunc_C, Polynomial.aeval_C]
    rfl
  · rw [he, PowerSeries.subst_X h, PowerSeries.constantCoeff_C]
  · rw [he, PowerSeries.subst_C_eq_C_aeval_trunc hz, PowerSeries.constantCoeff_C,
      Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
    rfl

private theorem etale_ext_nil {A R T : Type} [CommRing A] [CommRing R] [CommRing T]
    (f : A →+* R) (hf : f.Etale) (p q : R →+* T) (hc : p.comp f = q.comp f)
    (hn : ∀ x, IsNilpotent (p x - q x)) : p = q := by
  let : Algebra A R := f.toAlgebra
  let : Algebra A T := (p.comp f).toAlgebra
  have : Algebra.Etale A R := hf
  let u : R →ₐ[A] T := { toRingHom := p, commutes' := fun _ ↦ rfl }
  let v : R →ₐ[A] T :=
    { toRingHom := q, commutes' := fun x ↦ (RingHom.congr_fun hc x).symm }
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A R).out
  let d := fun x ↦ p x - q x
  let J := Ideal.span (d '' (s : Set R))
  have hfg : J.FG := Submodule.fg_span ((Finset.finite_toSet s).image d)
  have hnil : IsNilpotent J := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).mpr
    (Ideal.span_le.mpr (Set.image_subset_iff.mpr fun x _ ↦ hn x))
  have h : (Ideal.Quotient.mkₐ A J).comp u = (Ideal.Quotient.mkₐ A J).comp v := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro x hx
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_image_of_mem d hx))
  have huv : u = v := Algebra.FormallyUnramified.ext J hnil (DFunLike.congr_fun h)
  exact congrArg AlgHom.toRingHom huv

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {R T : Type} [CommRing R] [CommRing T] [Algebra (𝓞 H) R] [Algebra (𝓞 H) T]
variable {l : ℕ} {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)

private theorem taylor_step (p : R →ₐ[𝓞 H] T) (i : Fin l) (z : T) (n : ℕ) (hz : z ^ (n+1) = 0) :
    ∃ q : R →ₐ[𝓞 H] T,
      (∀ j, q (f (MvPolynomial.X j)) = p (f (MvPolynomial.X j)) + if i = j then z else 0) ∧
      ∀ x, q x = ∑ k ∈ Finset.range (n+1), p (frameTaylorDir t.ofFrameTaylor i k x) * z ^ k := by
  obtain ⟨E, hc, hx, he⟩ := nil_eval p.toRingHom z n hz
  let q : R →ₐ[𝓞 H] T :=
    { toRingHom := E.comp (t.lift i).toRingHom
      commutes' := by
        intro b
        change E (t.lift i (algebraMap (𝓞 H) R b)) = _
        rw [(t.lift i).commutes, PowerSeries.algebraMap_apply]
        exact (hc (algebraMap (𝓞 H) R b)).trans (p.commutes b) }
  refine ⟨q, fun j ↦ ?_, fun x ↦ he (t.lift i x)⟩
  change E (t.lift i _) = _
  rw [t.shift, map_add, hc, apply_ite E, hx, map_zero]
  rfl

private theorem taylor_iterate {I : Ideal T} (n : ℕ) (z : Fin l → T)
    (hz : ∀ i, z i ^ (n+1) = 0) (hi : ∀ i, z i ∈ I)
    (m : ℕ) (u : Fin m → Fin l) (p : R →ₐ[𝓞 H] T) :
    ∃ q : R →ₐ[𝓞 H] T,
      (∀ j, q (f (MvPolynomial.X j)) = p (f (MvPolynomial.X j)) +
        ∑ a, if u a = j then z (u a) else 0) ∧
      (∀ x, q x - p x ∈ I) ∧
      ∀ x, q x = ∑ ν ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (n+1)),
        p ((Fin.foldr m (fun a acc ↦ (frameTaylorDir t.ofFrameTaylor (u a) (ν a)).comp acc)
          LinearMap.id) x) * ∏ a, z (u a) ^ ν a := by
  induction m generalizing p with
  | zero =>
    refine ⟨p, fun j ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    · rw [sub_self]
      exact I.zero_mem
    · simp only [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton,
        Fin.foldr_zero, LinearMap.id_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ m ih =>
    obtain ⟨p', hp, he⟩ := taylor_step t p (u 0) (z (u 0)) n (hz _)
    obtain ⟨q, hq, hI, h⟩ := ih (fun a ↦ u a.succ) p'
    refine ⟨q, fun j ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hq, hp, add_assoc, Fin.sum_univ_succ]
    · rw [← sub_add_sub_cancel (q x) (p' x) (p x)]
      refine I.add_mem (hI x) ?_
      rw [he, Finset.sum_range_succ', pow_zero, mul_one]
      have hd : frameTaylorDir t.ofFrameTaylor (u 0) 0 x = x :=
        (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (t.origin _ _)
      rw [hd, add_sub_cancel_right]
      exact I.sum_mem fun k _ ↦ I.mul_mem_left _ (I.pow_mem_of_mem (hi _) _ (Nat.succ_pos _))
    · let S := fun _ : Fin (m+1) ↦ Finset.range (n+1)
      have hs : Fintype.piFinset S =
          (S 0 ×ˢ Fintype.piFinset (Fin.tail S)).map
            (Fin.consEquiv (fun _ ↦ ℕ)).toEmbedding := by
        simpa only [Finset.filter_true] using
          (Finset.filter_piFinset_eq_map_consEquiv S (fun _ ↦ True))
      rw [h, hs, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
      simp only [Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.foldr_succ,
        Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply, he, Finset.sum_mul, mul_assoc]
      rfl

/-- Paper: Complete III.4.2.3.5, p. 319. For the scalar module, Taylor
transport from one lift to another is a finite sum at every finite bound.
The terms outside the box of coordinate orders at most `n` vanish. -/
theorem FrameTaylor.scalar_transport {I : Ideal T} (γ : RamifiedDividedPowers M I) (n : ℕ)
    (hb : γ.factorialFiltration (n+1) = ⊥) (p q : R →ₐ[𝓞 H] T)
    (h : ∀ x, q x - p x ∈ I) (x : R) :
    let z := fun i ↦ q (f (MvPolynomial.X i)) - p (f (MvPolynomial.X i))
    let term := fun ν : Fin l → ℕ ↦ (∏ i, γ.dpow (ν i) (z i)) *
      p (multiScalarFactorial M ν • frameTaylorPartial t.ofFrameTaylor ν x)
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧ q x = ∑ ν ∈ s, term ν := by
  intro z term
  have hi (i) : z i ∈ I := h _
  have hn := γ.isNil_of_factorialFiltration_eq_bot _ hb
  obtain ⟨u, hu, hiu, he⟩ := taylor_iterate t n z
    (fun i ↦ (hn _ (hi i)).1 _ le_rfl) hi l id p
  have hc : u.comp f = q.comp f := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, hu, id_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, z, add_sub_cancel]
  have eu : u = q := by
    apply AlgHom.toRingHom_injective
    exact etale_ext_nil f.toRingHom t.etale _ _ (congrArg AlgHom.toRingHom hc)
      (fun y ↦ (hn _ (by
        change u y - q y ∈ I
        rw [← sub_sub_sub_cancel_right _ _ (p y)]
        exact I.sub_mem (hiu y) (h y))).2)
  have ht (ν : Fin l → ℕ) : term ν =
      p (frameTaylorPartial t.ofFrameTaylor ν x) * ∏ i, z i ^ ν i := by
    dsimp only [term]
    simp only [Algebra.smul_def, map_mul, p.commutes, multiScalarFactorial, map_prod,
      fun i ↦ γ.pow_eq_scalarFactorial_mul_dpow (hi i) (ν i), Finset.prod_mul_distrib]
    ac_rfl
  refine ⟨Fintype.piFinset (fun _ : Fin l ↦ Finset.range (n+1)), fun ν hν ↦ ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hν
    obtain ⟨i, hν⟩ := hν
    rw [ht, Finset.prod_eq_zero (Finset.mem_univ i) ((hn _ (hi i)).1 _ hν), mul_zero]
  · rw [← eu, he]
    apply Finset.sum_congr rfl
    intro ν _
    rw [ht, frameTaylorPartial, Fin.foldr_eq_finRange_foldr]
    rfl


/-- The scalar operator is recovered from the degree-zero differential
at a nonzero multi-index, and at the origin from the constant term. -/
theorem FrameTaylor.scalarOp (M : IntegralModel c) (ν : Fin l → ℕ) (x : R) :
    (trivialConnectionOperators M t.ofFrameTaylor).op ν x =
      multiScalarFactorial M ν • frameTaylorPartial t.ofFrameTaylor ν x := by
  by_cases h : ν = 0
  · subst ν
    have hd (i : Fin l) : frameTaylorDir t.ofFrameTaylor i 0 = LinearMap.id :=
      LinearMap.ext fun y ↦ (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (t.origin i y)
    have he (is : List (Fin l)) :
        is.foldr (fun i acc ↦ (frameTaylorDir t.ofFrameTaylor i 0).comp acc)
          LinearMap.id = LinearMap.id := by
      induction is with
      | nil => rfl
      | cons i is ih => rw [List.foldr_cons, ih, hd, LinearMap.id_comp]
    simp only [RamifiedConnectionOperators.op_zero, multiScalarFactorial, Pi.zero_apply,
      scalarFactorial_zero, Finset.prod_const_one, one_smul, frameTaylorPartial, he]
  obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := l) x
  dsimp only at hu
  let v : NonzeroMultiIndex l := ⟨ν, h⟩
  have hc := dividedDiffDifferential_deg0 M t.ofFrameTaylor u v
  have hempty : (fun k : Fin 0 ↦ (fun _ : Fin 1 ↦ v) k.succ) = Fin.elim0 :=
    funext fun k ↦ Fin.elim0 k
  rw [dividedDiffDifferential_coeff, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    hempty, hu] at hc
  exact hc
section ScalarScheme

open CategoryTheory AlgebraicGeometry Opposite

/-- Pullback along a map over the base commutes with base scalars. -/
theorem RamifiedCrisObj.vertex_scalar_comm (P : Type) [CommRing P] [Algebra (𝓞 H) P]
    (Y : Over (specB H)) (hY : Y = Over.mk (Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap (𝓞 H) P)).op)) {S : Over (specB H)}
    (q : S ⟶ Y) (b : 𝓞 H) :
    q.left.appTop (((Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫
      (eqToHom (congrArg Over.left hY)).appTop) (algebraMap (𝓞 H) P b)) =
      overSpecBAlgMap (T := S) ⊤ b := by
  subst Y
  let a := CommRingCat.ofHom (algebraMap (𝓞 H) P)
  have h : a ≫ (Scheme.ΓSpecIso (CommRingCat.of P)).inv ≫ q.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv ≫ S.hom.appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop, show q.left ≫ Spec.map a = S.hom from Over.w q]
    rfl
  have hs : S.hom.appLE ⊤ ⊤ (by simp) = S.hom.appTop := Scheme.Hom.appLE_eq_app _ (U := ⊤)
  rw [eqToHom_refl, Scheme.Hom.id_appTop, overSpecBAlgMap, hs]
  exact ConcreteCategory.congr_hom h b

variable (M : IntegralModel c)
local notation "Xr" => (Over.mk (Scheme.Spec.map
  (op (CommRingCat.ofHom (algebraMap (𝓞 H) R)))) : Over (specB H))
local notation "O" => trivialRamifiedCrisObj M Xr
local notation "σ" => (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R))))

/-- Paper: Complete III.4.2.3.5, p. 319. On a bounded thickening, the
two pullbacks of scalars on the affine satisfy the transport formula. -/
theorem FrameTaylor.scalar_pullback (T : RamifiedCrisObj M Xr)
    (p q : T ⟶ O) (n : ℕ) (x : R) :
    letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    (T.dpow ⊤).factorialFiltration (n+1) = ⊥ →
    let z := fun i ↦ q.t.left.appTop (σ (f (MvPolynomial.X i))) -
      p.t.left.appTop (σ (f (MvPolynomial.X i)))
    let term := fun ν : Fin l → ℕ ↦ (∏ i, (T.dpow ⊤).dpow (ν i) (z i)) *
      p.t.left.appTop (σ ((trivialConnectionOperators M t.ofFrameTaylor).op ν x))
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
      q.t.left.appTop (σ x) = ∑ ν ∈ s, term ν := by
  let : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  intro hb z term
  have hc (u : T ⟶ O) (b : 𝓞 H) :
      u.t.left.appTop (σ (algebraMap (𝓞 H) R b)) = overSpecBAlgMap (T := T.T) ⊤ b := by
    have h := RamifiedCrisObj.vertex_scalar_comm R Xr rfl u.t b
    rw [eqToHom_refl, Scheme.Hom.id_appTop] at h
    exact h
  let P (u : T ⟶ O) : R →ₐ[𝓞 H] Γ(T.T.left, ⊤) :=
    { toRingHom := u.t.left.appTop.hom.comp σ, commutes' := hc u }
  have hm (u : T ⟶ O) : T.i ≫ u.t.left = T.U.hom :=
    u.comm.trans u.u.w
  have hk (y : R) : P q y - P p y ∈ RingHom.ker (T.i.app ⊤).hom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    have h := congrArg Scheme.Hom.appTop ((hm q).trans (hm p).symm)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    exact ConcreteCategory.congr_hom h (σ y)
  dsimp only [term]
  simp_rw [FrameTaylor.scalarOp t M]
  exact t.scalar_transport (T.dpow ⊤) n hb (P p) (P q) hk x

end ScalarScheme

end TaylorEvaluation

end Masullo.ADIII
