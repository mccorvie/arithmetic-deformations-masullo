module

public import Mathlib.RingTheory.PowerSeries.Ideal
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.AppendixA.SingularComparison.ElementaryDivisors_Rank_Imports

/-! # Generic rank from the cohomology of successive reductions

For a finite module over a power series ring, the ranks of the quotients by powers
of the parameter grow with eventual slope equal to the generic rank. In the cone
of multiplication by a power of the parameter there is also a contribution from
torsion in the next degree. This contribution stabilizes, so it disappears on
subtracting two successive ranks.
-/

public section
noncomputable section
namespace Masullo.ADI.Scholze
open scoped TensorProduct Pointwise
open Module

section Rank
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
open scoped PowerSeries
open PowerSeries
variable {M : Type} [AddCommGroup M] [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]

private theorem ed_rank_le_fibre (A B U : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [AddCommGroup U] [Module A U]
    [Module.Finite A U] : finrank A U ≤ finrank B (B ⊗[A] U) := by
  let n := finrank B (B ⊗[A] U)
  by_contra! h
  have ha := (TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank
    (R := A) (M := U) (FractionRing A) n).mpr
      ((TensorProduct.isBaseChange A U (FractionRing A)).finrank_eq.symm ▸ h)
  have hz := (Ideal.map_eq_bot_iff_of_injective (IsFractionRing.injective A (FractionRing A))).mp ha
  have hb := (TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank
    (R := B) (M := B ⊗[A] U) (FractionRing B) n).mp (by
      rw [TauCeti.fittingIdeal_baseChange, hz, Ideal.map_bot, Ideal.map_bot])
  rw [(TensorProduct.isBaseChange B (B ⊗[A] U) (FractionRing B)).finrank_eq] at hb
  exact (lt_irrefl n) hb

private theorem ed_rank_le_mod_X (R M : Type) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]
    [Module.Finite R⟦X⟧ M] :
    let P := (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M)
    Module.Finite R (M ⧸ P) ∧ finrank R⟦X⟧ M ≤ finrank R (M ⧸ P) := by
  let : Algebra R⟦X⟧ R := (constantCoeff : R⟦X⟧ →+* R).toAlgebra
  have : IsScalarTower R R⟦X⟧ R := IsScalarTower.of_algebraMap_eq fun r ↦
    (constantCoeff_C r).symm
  let a := Algebra.ofId R⟦X⟧ R
  have ha : Function.Surjective a := fun r ↦ ⟨C r, constantCoeff_C r⟩
  have hk : RingHom.ker a = Ideal.span {X} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
    rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective ha
  let w := ((e.toLinearEquiv.rTensor M).symm.trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker a))) ≪≫ₗ
    Submodule.quotEquivOfEq _ ((X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M))
      (by rw [hk, Submodule.ideal_span_singleton_smul])
  let v : (R ⊗[R⟦X⟧] M) ≃ₗ[R] _ := w.restrictScalars R
  exact ⟨Module.Finite.equiv v, (ed_rank_le_fibre R⟦X⟧ R M).trans_eq v.finrank_eq⟩

-- When X acts injectively, lifting independent vectors gives the reverse inequality.
private theorem ed_specialize [Module.Finite R⟦X⟧ M]
    (hx : ∀ x : M, (X : R⟦X⟧) • x = 0 → x = 0) :
    finrank R (M ⧸ ((X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M))) = finrank R⟦X⟧ M := by
  let P := (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ M)
  refine le_antisymm ?_ (ed_rank_le_mod_X R M).2
  let n := finrank R (M ⧸ P)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := M ⧸ P) (le_refl n)
  choose w hw using fun i ↦ P.mkQ_surjective (v i)
  let F : (Fin n → R⟦X⟧) →ₗ[R⟦X⟧] M :=
    LinearMap.lsum R⟦X⟧ (fun _ : Fin n ↦ R⟦X⟧) R⟦X⟧
      (fun i ↦ LinearMap.toSpanSingleton R⟦X⟧ M (w i))
  have hF (c : Fin n → R⟦X⟧) : P.mkQ (F c) = ∑ i, constantCoeff (c i) • v i := by
    simp only [F, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hw, ← IsScalarTower.algebraMap_smul R⟦X⟧ (constantCoeff (c i)), ← map_smul, ← sub_eq_zero,
      ← map_sub, ← sub_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [show algebraMap R R⟦X⟧ = C from rfl, sub_const_eq_X_mul_shift, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_top)
  have hker : LinearMap.ker F ≤ Ideal.span {(X : R⟦X⟧)} • LinearMap.ker F := by
    rw [Submodule.ideal_span_singleton_smul]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hc0 := hF c
    rw [hc, map_zero] at hc0
    choose b hb using fun i ↦ X_dvd_iff.mpr
      ((Fintype.linearIndependent_iff.mp hv) _ hc0.symm i)
    have hcb : c = (X : R⟦X⟧) • b := funext fun i ↦ hb i
    rw [hcb, map_smul] at hc
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨b, hx _ hc, hcb.symm⟩
  have hj : Ideal.span {(X : R⟦X⟧)} ≤ Ring.jacobson R⟦X⟧ := by
    rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
    exact fun y ↦ isUnit_iff_constantCoeff.mpr (by simp)
  have hi := LinearMap.ker_eq_bot.mp (Submodule.eq_bot_of_le_smul_of_le_jacobson _
    _ (IsNoetherian.noetherian _) hker hj)
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hi

private theorem ed_finite_add (R : Type) [CommRing R] [IsDomain R]
    {A B T : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup T] [Module R T] [Module.Finite R A] [Module.Finite R T]
    (f : A →ₗ[R] B) (g : B →ₗ[R] T) (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Finite R B ∧ finrank R B = finrank R A + finrank R T := by
  have := Module.Finite.of_exact he hg
  refine ⟨this, ?_⟩
  rw [← (LinearMap.ker g).finrank_quotient_add_finrank, (g.quotKerEquivOfSurjective hg).finrank_eq,
    LinearMap.exact_iff.mp he, LinearMap.finrank_range_of_inj hf, add_comm]

private theorem ed_filtration [Module.Finite R⟦X⟧ M] (U : Submodule R⟦X⟧ M)
    [Module.Finite R (M ⧸ U)] :
    let V := (X : R⟦X⟧) • U
    Module.Finite R (M ⧸ V) ∧
      finrank R (M ⧸ V) = finrank R (U ⧸ ((X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ U))) +
        finrank R (M ⧸ U) := by
  let V := (X : R⟦X⟧) • U
  let W := (X : R⟦X⟧) • (⊤ : Submodule R⟦X⟧ U)
  have hle : V ≤ U := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact U.smul_mem _ hu
  let a := V.mkQ.comp U.subtype
  have ha : LinearMap.ker a = W := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.subtype_apply, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨x, hx, he⟩ ↦ ⟨⟨x, hx⟩, Submodule.mem_top, Subtype.ext he⟩,
      fun ⟨x, _, he⟩ ↦ ⟨x.val, x.property, congrArg Subtype.val he⟩⟩
  have hw : Module.Finite R (U ⧸ W) := (ed_rank_le_mod_X R U).1
  let e := (Submodule.quotEquivOfEq W _ ha.symm).trans a.quotKerEquivRange
  have : Module.Finite R (LinearMap.range a) := Module.Finite.equiv (e.restrictScalars R)
  refine (ed_finite_add R ((LinearMap.range a).subtype.restrictScalars R)
    ((Submodule.factor hle).restrictScalars R) (LinearMap.range a).injective_subtype
    ?_ (Submodule.factor_surjective hle)).imp_right fun h ↦
      h.trans (congrArg (· + finrank R (M ⧸ U)) (e.restrictScalars R).symm.finrank_eq)
  intro y
  change Submodule.factor hle y = 0 ↔ ∃ z : LinearMap.range a, z.val = y
  obtain ⟨x, rfl⟩ := V.mkQ_surjective y
  rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hx ↦ ⟨⟨_, ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z, u, rfl⟩, he⟩
  have hz := congrArg (Submodule.factor hle) he
  exact (Submodule.Quotient.mk_eq_zero U).mp
    (hz.symm.trans ((Submodule.Quotient.mk_eq_zero U).mpr u.property))

private theorem ed_finite_mod [Module.Finite R⟦X⟧ M] (m : ℕ) :
    Module.Finite R (M ⧸ ((X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ M))) := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    infer_instance
  | succ m ih =>
    rw [pow_succ', mul_smul]
    exact (ed_filtration _).1

private theorem ed_finite_torsion [Module.Finite R⟦X⟧ M] (m : ℕ) :
    Module.Finite R (Submodule.torsionBy R⟦X⟧ M (X ^ m)) := by
  let T := Submodule.torsionBy R⟦X⟧ M (X ^ m)
  have he : (X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ T) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    exact Subtype.ext x.property
  have hh := ed_finite_mod (R := R) (M := T) m
  rw [he] at hh
  exact Module.Finite.equiv ((Submodule.quotEquivOfEqBot (⊥ : Submodule R⟦X⟧ T) rfl).restrictScalars R)

private theorem ed_stable (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R⟦X⟧ M] [Module.Finite R⟦X⟧ M] :
    ∃ n, ∀ m : ℕ, n ≤ m → Submodule.torsionBy R⟦X⟧ M (X ^ (m + 1)) =
      Submodule.torsionBy R⟦X⟧ M (X ^ m) := by
  let a : ℕ →o Submodule R⟦X⟧ M :=
    ⟨fun m ↦ Submodule.torsionBy R⟦X⟧ M (X ^ m), monotone_nat_of_le_succ fun m y hy ↦ by
      rw [Submodule.mem_torsionBy_iff, pow_succ', mul_smul,
        (Submodule.mem_torsionBy_iff _ _).mp hy, smul_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance a
  exact ⟨n, fun m hm ↦ (hn _ (hm.trans (Nat.le_succ m))).symm.trans (hn m hm)⟩

private theorem ed_step [Module.Finite R⟦X⟧ M] (m : ℕ)
    (hm : Submodule.torsionBy R⟦X⟧ M (X ^ (m + 1)) = Submodule.torsionBy R⟦X⟧ M (X ^ m)) :
    finrank R (M ⧸ ((X : R⟦X⟧) ^ (m + 1) • (⊤ : Submodule R⟦X⟧ M))) = finrank R⟦X⟧ M +
      finrank R (M ⧸ ((X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ M))) := by
  let U := (X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ M)
  have hx (x : U) (h : (X : R⟦X⟧) • x = 0) : x = 0 := by
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property
    have ht : y ∈ Submodule.torsionBy R⟦X⟧ M (X ^ (m + 1)) := by
      rw [Submodule.mem_torsionBy_iff, pow_succ', mul_smul, hy]
      exact congrArg Subtype.val h
    rw [hm] at ht
    exact Subtype.ext (hy.symm.trans ht)
  have hr : finrank R⟦X⟧ U = finrank R⟦X⟧ M := by
    let f := ((X : R⟦X⟧) ^ m) • LinearMap.id (M := M) (R := R⟦X⟧)
    have hf : LinearMap.range f = U := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨y, he⟩ ↦ ⟨y, Submodule.mem_top, he⟩, fun ⟨y, _, he⟩ ↦ ⟨y, he⟩⟩
    have ht : LinearMap.ker f ≤ Submodule.torsion R⟦X⟧ M :=
      fun _ h ↦ ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m X_ne_zero)⟩, h⟩
    rw [← hf, ← f.quotKerEquivRange.finrank_eq, finrank_quotient_eq_of_le_torsion ht]
  have := ed_finite_mod (R := R) (M := M) m
  rw [pow_succ', mul_smul, (ed_filtration U).2, ed_specialize hx, hr]

variable {N P : Type} [AddCommGroup N] [Module R⟦X⟧ N] [Module R N] [IsScalarTower R R⟦X⟧ N]
    [AddCommGroup P] [Module R⟦X⟧ P] [Module R P] [IsScalarTower R R⟦X⟧ P]

private theorem ed_precision [Module.Finite R⟦X⟧ M] [Module.Finite R⟦X⟧ N] (m : ℕ)
    (a : M →ₗ[R⟦X⟧] P) (b : P →ₗ[R⟦X⟧] N)
    (ha : Function.Exact (fun x : M ↦ (X : R⟦X⟧) ^ m • x) a)
    (hab : Function.Exact a b)
    (hb : Function.Exact b (fun x : N ↦ (X : R⟦X⟧) ^ m • x)) :
    Module.Finite R P ∧ finrank R P =
      finrank R (M ⧸ ((X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ M))) +
      finrank R (Submodule.torsionBy R⟦X⟧ N (X ^ m)) := by
  have hk : LinearMap.ker a = (X : R⟦X⟧) ^ m • (⊤ : Submodule R⟦X⟧ M) := by
    ext y
    rw [LinearMap.mem_ker, ha y, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, hz⟩, fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩⟩
  have hr : LinearMap.range b = Submodule.torsionBy R⟦X⟧ N (X ^ m) :=
    SetLike.ext fun y ↦ (hb y).symm
  have h₁ : Module.Finite R (M ⧸ LinearMap.ker a) := by rw [hk]; exact ed_finite_mod m
  have h₂ : Module.Finite R (LinearMap.range b) := by rw [hr]; exact ed_finite_torsion m
  let e := a.quotKerEquivRange.restrictScalars R
  have := Module.Finite.equiv e
  rw [← hk, ← hr, e.finrank_eq]
  refine ed_finite_add R ((LinearMap.range a).subtype.restrictScalars R)
    (b.rangeRestrict.restrictScalars R) (LinearMap.range a).injective_subtype ?_
    b.surjective_rangeRestrict
  intro x
  change b.rangeRestrict x = 0 ↔ ∃ y : LinearMap.range a, y.val = x
  rw [Subtype.ext_iff]
  exact (hab x).trans ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, he⟩ ↦ he ▸ y.property⟩

variable [Algebra R ℚ] [FaithfulSMul R ℚ]

local notation "Q[" m "]" => Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (m : ℕ)}

private theorem ed_rational_dimension {W V : Type} [AddCommGroup W] [Module R W] [Module.Finite R W]
    [AddCommGroup V] [Module R V] (m : ℕ+)
    (e : (W ⊗[R] ℚ) ≃+ (Q[m] ⊗[R] V)) :
    Module.Finite ℚ (ℚ ⊗[R] V) ∧ finrank R W = m.val * finrank ℚ (ℚ ⊗[R] V) := by
  let u := (TensorProduct.comm R ℚ W).toAddEquiv.trans e
  let v := u.toLinearEquiv (map_rat_smul u)
  let w := v ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange R ℚ ℚ Q[m] V).symm
  have hr : finrank ℚ Q[m] = m.val := by
    rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]
  have he := w.finrank_eq
  rw [(TensorProduct.isBaseChange R W ℚ).finrank_eq, finrank_tensorProduct, hr] at he
  refine ⟨?_, he⟩
  rcases subsingleton_or_nontrivial (ℚ ⊗[R] V) with h | h
  · infer_instance
  have : Nontrivial Q[m] := nontrivial_of_finrank_pos (R := ℚ) (hr.symm ▸ m.pos)
  have := Module.Finite.equiv w
  have : Nontrivial (Q[m] ⊗[ℚ] (ℚ ⊗[R] V)) :=
    TensorProduct.nontrivial_of_linearMap_injective_of_flat_right ℚ _ _
      (Algebra.linearMap ℚ Q[m]) (algebraMap ℚ Q[m]).injective
  have ht : 0 < finrank ℚ (Q[m] ⊗[ℚ] (ℚ ⊗[R] V)) := finrank_pos
  rw [finrank_tensorProduct, hr] at ht
  exact finite_of_finrank_pos (Nat.pos_of_mul_pos_left ht)

/-- For a finite adjacent pair of cohomology modules over a power series ring,
the dimensions of the rational reductions determine the generic rank. -/
private theorem rank_of_precision (R M N V : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra R ℚ] [FaithfulSMul R ℚ] [AddCommGroup M] [Module R⟦X⟧ M] [Module.Finite R⟦X⟧ M]
    [AddCommGroup N] [Module R⟦X⟧ N] [Module.Finite R⟦X⟧ N] [AddCommGroup V] [Module R V]
    (h : ∀ m : ℕ+, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R⟦X⟧ W)
        (a : M →ₗ[R⟦X⟧] W) (b : W →ₗ[R⟦X⟧] N),
      Function.Exact (fun x : M ↦ (X : R⟦X⟧) ^ m.val • x) a ∧ Function.Exact a b ∧
      Function.Exact b (fun x : N ↦ (X : R⟦X⟧) ^ m.val • x) ∧
      (letI : Module R W := Module.compHom W (algebraMap R R⟦X⟧)
       Nonempty ((W ⊗[R] ℚ) ≃+ (Q[m] ⊗[R] V)))) :
    Module.Finite ℚ (ℚ ⊗[R] V) ∧ finrank R⟦X⟧ M = finrank ℚ (ℚ ⊗[R] V) := by
  let : Module R M := Module.compHom M (algebraMap R R⟦X⟧)
  let : Module R N := Module.compHom N (algebraMap R R⟦X⟧)
  have : IsScalarTower R R⟦X⟧ M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R⟦X⟧ N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hr (n : ℕ) (hn : 0 < n) :
      Module.Finite ℚ (ℚ ⊗[R] V) ∧
      finrank R (M ⧸ ((X : R⟦X⟧) ^ n • (⊤ : Submodule R⟦X⟧ M))) +
        finrank R (Submodule.torsionBy R⟦X⟧ N (X ^ n)) = n * finrank ℚ (ℚ ⊗[R] V) := by
    obtain ⟨W, _, _, a, b, ha, hab, hb, ⟨e⟩⟩ := h ⟨n, hn⟩
    let : Module R W := Module.compHom W (algebraMap R R⟦X⟧)
    have : IsScalarTower R R⟦X⟧ W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    obtain ⟨hw, he⟩ := ed_precision n a b ha hab hb
    obtain ⟨hf, hd⟩ := ed_rational_dimension (R := R) (V := V) (W := W) ⟨n, hn⟩ e
    exact ⟨hf, he.symm.trans hd⟩
  obtain ⟨s, hs⟩ := ed_stable R M
  obtain ⟨t, ht⟩ := ed_stable R N
  let n := s + t + 1
  obtain ⟨hf, hd⟩ := hr n (by dsimp [n]; omega)
  have hd' := (hr (n + 1) (Nat.succ_pos _)).2
  rw [ed_step n (hs n (by dsimp [n]; omega)), ht n (by dsimp [n]; omega),
    add_assoc, hd, Nat.succ_mul n, add_comm] at hd'
  exact ⟨hf, Nat.add_left_cancel hd'⟩

end Rank

section Cones
open CategoryTheory DerivedCategory
open scoped PowerSeries
attribute [local instance] HasDerivedCategory.standard derivedHomologyFunctorLinear

local notation "Q[" m "]" => Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (m : ℕ)}

/-- Compute generic rank from rational cohomology at every positive precision.
The exact cohomology sequence of the cone includes the power torsion in the next degree. -/
theorem rank_from_cones {R V : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra R ℚ] [FaithfulSMul R ℚ] [AddCommGroup V] [Module R V]
    (K : CochainComplex (ModuleCat.{0} R⟦X⟧) ℤ) (i : ℤ)
    (hf : ∀ j, Module.Finite R⟦X⟧ (K.homology j))
    (h : ∀ m : ℕ+,
      let W := (CochainComplex.mappingCone (((PowerSeries.X : R⟦X⟧) ^ m.val) • 𝟙 K)).homology i
      letI : Module R W := Module.compHom W (algebraMap R R⟦X⟧)
      Nonempty ((W ⊗[R] ℚ) ≃+ (Q[m] ⊗[R] V))) :
    Module.Finite ℚ (ℚ ⊗[R] V) ∧ finrank R⟦X⟧ (K.homology i) = finrank ℚ (ℚ ⊗[R] V) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} R⟦X⟧)
  let η := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R⟦X⟧)
  let A := fun j ↦ (H j).obj (Q.obj K)
  let eK (j : ℤ) : A j ≃ₗ[R⟦X⟧] K.homology j := ((η j).app K).toLinearEquiv
  have hfin (j : ℤ) : Module.Finite R⟦X⟧ (A j) :=
    Module.Finite.equiv (eK j).symm
  rw [← (eK i).finrank_eq]
  have := hfin i
  have := hfin (i+1)
  apply rank_of_precision R (A i) (A (i+1)) V
  intro m
  let c := (PowerSeries.X : R⟦X⟧) ^ m.val
  let P := CochainComplex.mappingCone (c • 𝟙 K)
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (c • 𝟙 K))
  have hT : T ∈ distTriang _ := mappingCone_triangle_distinguished _
  let a := (H i).map T.mor₂
  let b := (H 0).homologySequenceδ T i (i+1) rfl
  have hm (j : ℤ) : (H j).map T.mor₁ = c • 𝟙 (A j) := by
    change (H j).map (Q.map (c • 𝟙 K)) = _
    rw [Functor.map_smul, Functor.map_smul, Q.map_id, (H j).map_id]
  let W := (H i).obj (Q.obj P)
  refine ⟨W, inferInstance, inferInstance, a.hom, b.hom, ?_, ?_, ?_, ?_⟩
  · have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((H 0).homologySequence_exact₂ T hT i)
    change Function.Exact ((H i).map T.mor₁).hom a.hom at he
    rw [hm] at he
    exact he
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((H 0).homologySequence_exact₃ T hT i (i+1) rfl)
  · have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((H 0).homologySequence_exact₁ T hT i (i+1) rfl)
    change Function.Exact b.hom ((H (i+1)).map T.mor₁).hom at he
    rw [hm] at he
    exact he
  · let : Module R W := Module.compHom W (algebraMap R R⟦X⟧)
    let : Module R (P.homology i) := Module.compHom _ (algebraMap R R⟦X⟧)
    have : IsScalarTower R R⟦X⟧ W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower R R⟦X⟧ (P.homology i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let e : W ≃ₗ[R⟦X⟧] P.homology i := ((η i).app P).toLinearEquiv
    exact ⟨((e.restrictScalars R).rTensor ℚ).toAddEquiv.trans (h m).some⟩

end Cones

section Restriction
open CategoryTheory PowerSeries
open scoped PowerSeries
attribute [local instance] HasDerivedCategory.standard

-- Approximate a series one coefficient at a time, using separatedness on the target.
private theorem ed_extend_smul {R M N : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R⟦X⟧ M] [AddCommGroup N] [Module R⟦X⟧ N] [Module.Finite R⟦X⟧ N]
    (e : M ≃+ N) (hc : ∀ c : R, ∀ x, e (C c • x) = C c • e x)
    (hx : ∀ x, e ((X : R⟦X⟧) • x) = (X : R⟦X⟧) • e x) (f : R⟦X⟧) (x : M) :
    e (f • x) = f • e x := by
  have hj : Ideal.span {(X : R⟦X⟧)} ≤ Ring.jacobson R⟦X⟧ := by
    rw [Ideal.span_singleton_le_iff_mem, Ring.mem_jacobson_iff]
    exact fun y ↦ isUnit_iff_constantCoeff.mpr (by simp)
  rw [← sub_eq_zero, ← Submodule.mem_bot R⟦X⟧, ← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ hj,
    Submodule.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  induction n generalizing f with
  | zero => rw [pow_zero, one_smul]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr (show constantCoeff (f - C (constantCoeff f)) = 0 by simp)
    rw [sub_eq_iff_eq_add.mp hg, add_smul, add_smul, mul_smul, mul_smul, map_add, hx, hc,
      add_sub_add_right_eq_sub, ← smul_sub, pow_succ', mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (ih g)

local notation "B(" n ")" => Localization.Away ((n : ℕ+) : ℤ)
local notation "D(" n ")" => PowerSeries (Localization.Away ((n : ℕ+) : ℤ))

private theorem ed_constants (n : ℕ+) {M N : Type} [AddCommGroup M] [Module D(n) M]
    [AddCommGroup N] [Module D(n) N] (e : M ≃+ N) (c : B(n)) (x : M) :
    e (C c • x) = C c • e x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (n.val : ℤ)) c
  have hu : IsUnit (C (algebraMap ℤ B(n) s.val)) := (IsLocalization.map_units B(n) s).map C
  apply hu.smul_left_cancel.mp
  have hz (z : ℤ) (y : M) :
      e (C (algebraMap ℤ B(n) z) • y) = C (algebraMap ℤ B(n) z) • e y := by
    have he : algebraMap ℤ B(n) z = (z : B(n)) := by
      simpa only [Int.cast_id] using map_intCast (algebraMap ℤ B(n)) z
    rw [he, map_intCast, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]
  rw [← hz, ← mul_smul, ← mul_smul, ← map_mul, mul_comm, hs, hz]

/-- An isomorphism after restriction to a ring acting by the parameter already
identifies finite cohomology over the power series ring. -/
theorem homology_equiv_of_restriction {A : Type} [CommRing A] (n : ℕ+)
    [IsNoetherianRing B(n)] (φ : A →+* D(n)) (t : A) (ht : φ t = X)
    (K L : CochainComplex (ModuleCat.{0} D(n)) ℤ) (i : ℤ)
    [Module.Finite D(n) (L.homology i)]
    (e : (ModuleCat.restrictScalars.{0} φ).mapDerivedCategory.obj (DerivedCategory.Q.obj K) ≅
      (ModuleCat.restrictScalars.{0} φ).mapDerivedCategory.obj (DerivedCategory.Q.obj L)) :
    Nonempty (K.homology i ≃ₗ[D(n)] L.homology i) := by
  let U := ModuleCat.restrictScalars.{0} φ
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) i
  let η := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} D(n)) i
  let u (P : CochainComplex (ModuleCat.{0} D(n)) ℤ) :
      H.obj (U.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≅ U.obj (P.homology i) :=
    (U.mapDerivedCategoryHomologyIso i).app _ ≪≫ U.mapIso (η.app P)
  let a : U.obj (K.homology i) ≃ₗ[A] U.obj (L.homology i) :=
    ((u K).symm ≪≫ H.mapIso e ≪≫ u L).toLinearEquiv
  let b : K.homology i ≃+ L.homology i := a.toAddEquiv
  have hx (x : K.homology i) : b ((X : D(n)) • x) = (X : D(n)) • b x := by
    rw [← ht]
    exact a.map_smul t x
  exact ⟨b.toLinearEquiv (ed_extend_smul b (ed_constants n b) hx)⟩

end Restriction
end Masullo.ADI.Scholze
