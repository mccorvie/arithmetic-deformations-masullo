module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Germs_Imports

/-! Complete IV.1.8.3, p. 399. Extending the identity on an affinoid.

We use the henselian argument of LocalCompletionGerms with the parameter
varying in a profinite space. Evaluation at the distinguished point is a
henselian quotient on germs. This also gives uniqueness after shrinking.
-/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.Spread

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory
open Filter Topology
open scoped TensorProduct

universe u

variable {H : Type u} [Field H] [NumberField H]

section CompleteFamilies

open Polynomial

private theorem gabber_monic {R : Type u} [CommRing R] (n : ℕ) (a : Fin (n + 1) → R) :
    (Polynomial.X ^ n * (Polynomial.X - 1) + ∑ i, C (a i) * Polynomial.X ^ (i : ℕ) : R[X]).Monic := by
  nontriviality R
  rw [← C_1]
  apply ((monic_X_pow n).mul (monic_X_sub_C 1)).add_of_left
  apply degree_lt_degree
  rw [(monic_X_pow n).natDegree_mul (monic_X_sub_C 1), natDegree_X_pow, natDegree_X_sub_C]
  exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt)))

/-- Gabber's criterion only needs each finite tuple of errors to come from
an ideal of definition of some complete ring. -/
private theorem hensel_of_small {A : Type u} [CommRing A] (I : Ideal A)
    (small : ∀ (n : ℕ) (x : Fin (n + 1) → I),
      ∃ (R : Type u) (_ : CommRing R) (J : Ideal R) (_ : IsAdicComplete J R)
        (f : R →+* A) (y : Fin (n + 1) → J), ∀ i, f (y i) = x i) :
    HenselianPair A I := by
  apply ((henselianPair_tfae_exists.{u, u} A I).out 5 1).mp
  constructor
  · apply le_trans _ Ideal.jacobson_bot.symm.le
    intro x hx
    apply Ring.mem_jacobson_iff.mpr
    intro b
    obtain ⟨R, _, J, _, f, y, hy⟩ := small 0 (fun _ ↦ ⟨x * b, I.mul_mem_right b hx⟩)
    have hu := (Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J (y 0).property) 1).map f
    rw [mul_one, map_add, map_one, hy] at hu
    exact hu
  rintro g _ n hn x rfl
  obtain ⟨R, _, J, _, f, y, hy⟩ := small n x
  have := IsAdicComplete.henselianRing R J
  have hh := ((henselianPair_tfae_exists.{u, u} R J).out 1 5).mp
    (henselianPair_of_henselianRing R J)
  obtain ⟨z, hz, hr⟩ := hh.2 _ (gabber_monic n (fun i ↦ (y i : R))) n hn y rfl
  have hu := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J hz) 1
  rw [mul_one, sub_add_cancel] at hu
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
    eval_finsetSum, eval_C] at hr ⊢
  have he := congrArg f hr
  simp only [map_add, map_mul, map_sub, map_one, map_pow, map_sum, hy, map_zero] at he
  refine ⟨f z, ?_, he⟩
  have hm := congrArg (Ideal.Quotient.mk I) he
  have hx (i) := Ideal.Quotient.eq_zero_iff_mem.mpr (x i).property
  simp only [map_add, map_mul, map_sum, hx,
    zero_mul, Finset.sum_const_zero, add_zero, map_zero] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mp (((hu.map f).pow n |>.map
    (Ideal.Quotient.mk I)).mul_right_eq_zero.mp hm)

end CompleteFamilies

section ContinuousFamilies

/-- The compact-open topology is adic for the constant parameter. Pointwise
division by its powers is continuous because it is a unit in the Tate ring. -/
private theorem complete_plus_functions (W : UniformTateTest (𝓞 H))
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] (t : W.plus)
    (ht : Huber.IsPseudoUniformizer (t : W.carrier)) :
    IsAdicComplete (Ideal.span {ContinuousMap.const X t}) C(X, W.plus) := by
  have : IsUniformAddGroup W.plus := W.isUniformAddGroup_plus
  have : CompleteSpace W.plus := W.completeSpace_plus
  have ha : IsAdic (Ideal.span {t}) := W.plus.isAdic_span_singleton_of_isOpen_of_isBounded
    W.isOpen_plus (Huber.IsUniform.isBounded_powerBoundedSubring.subset W.le_powerBounded)
    ht t.property
  let J := Ideal.span {ContinuousMap.const X t}
  have hm (n : ℕ) (f : C(X, W.plus)) :
      f ∈ J ^ n ↔ ∀ x, f x ∈ (Ideal.span {t} : Ideal W.plus) ^ n := by
    simp only [J, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨g, rfl⟩ x
      exact ⟨g x, by rw [mul_apply, pow_apply, ContinuousMap.const_apply]⟩
    · intro h
      choose g hg using h
      obtain ⟨u, hu⟩ := ht.isUnit.pow n
      have he : (fun x ↦ (g x : W.carrier)) = fun x ↦ (↑u⁻¹ : W.carrier) * f x := by
        funext x
        rw [hg, Subring.coe_mul, Subring.coe_pow, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have hc : Continuous g := continuous_induced_rng.mpr (by
        rw [Function.comp_def, he]
        exact continuous_const.mul (continuous_subtypeVal.comp f.continuous))
      refine ⟨⟨g, hc⟩, ContinuousMap.ext fun x ↦ ?_⟩
      rw [mul_apply, pow_apply, ContinuousMap.const_apply]
      exact hg x
  have hj : IsAdic J := by
    rw [isAdic_iff]
    constructor
    · intro n
      have he : (↑(J ^ n) : Set C(X, W.plus)) =
          {f : C(X, W.plus) | Set.MapsTo f Set.univ
            (↑((Ideal.span {t} : Ideal W.plus) ^ n) : Set W.plus)} :=
        Set.ext fun f ↦ (hm n f).trans ⟨fun h x _ ↦ h x, fun h x ↦ h (Set.mem_univ x)⟩
      rw [he]
      exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ((isAdic_iff.mp ha).1 n)
    · intro U hU
      obtain ⟨⟨_, n⟩, -, h⟩ := ha.hasBasis_nhds_zero.nhds_continuousMapConst
        (X := X) |>.mem_iff.mp hU
      exact ⟨n, fun f hf ↦ h (fun x _ ↦ (hm n f).mp hf x)⟩
  -- As in TauCeti.Topology.ContinuousMap.CompactConvergence.Group, induce
  -- the uniform group structure along the embedding into uniform convergence.
  have : IsUniformAddGroup C(X, W.plus) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing.isUniformAddGroup
      (AddMonoidHom.mk' (ContinuousMap.toUniformOnFunIsCompact : C(X, W.plus) → _) fun _ _ ↦ rfl)
  exact hj.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end ContinuousFamilies

variable {X : Type u} [TopologicalSpace X] (x : X)
  {R A : Type u} [CommRing R] [CommRing A] [TopologicalSpace R] [IsTopologicalRing R]

private def vanishing (x : X) (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : Ideal C(X, R) where
  carrier := {f | ∀ᶠ y in 𝓝 x, f y = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  add_mem' ha hb := (ha.and hb).mono fun _ h ↦ by rw [add_apply, h.1, h.2, add_zero]
  smul_mem' a _ hb := hb.mono fun _ h ↦ by rw [smul_eq_mul, mul_apply, h, mul_zero]

local notation "Germ" x:arg R:arg => C(X, R) ⧸ vanishing x R

private def value : Germ x R →+* R :=
  Ideal.Quotient.lift _ ((ContinuousMap.evalAlgHom R R x).toRingHom) fun f h ↦
    (show ∀ᶠ y in 𝓝 x, f y = 0 from h).self_of_nhds

private theorem value_mk (f : C(X, R)) :
    value x (Ideal.Quotient.mk (vanishing x R) f) = f x := rfl

private theorem germ_eq (f g : C(X, R)) :
    Ideal.Quotient.mk (vanishing x R) f = Ideal.Quotient.mk _ g ↔ ∀ᶠ y in 𝓝 x, f y = g y := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact eventually_congr (Eventually.of_forall fun _ ↦ sub_eq_zero)

private def restrictGerm {U : Set X} (h : IsClopen U) (hx : x ∈ U) (W : UniformTateTest (𝓞 H)) :
    C(U, W.plus) →+* Germ x W.carrier := by
  classical
  let i : C(X, U) := ⟨fun y ↦ if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, hx⟩, by
    apply continuous_induced_rng.mpr
    have he : (fun y ↦ ((if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, hx⟩ : U) : X)) =
        U.piecewise id (fun _ ↦ x) := by
      ext y
      simp only [Set.piecewise, id_eq]
      split <;> rfl
    rw [Function.comp_def, he]
    exact continuous_id.piecewise
      (by rw [h.frontier_eq]; simp only [Set.notMem_empty, false_implies, implies_true])
      continuous_const⟩
  exact (Ideal.Quotient.mk _).comp ((RingHom.compLeftContinuous X W.plus.subtype
    continuous_subtypeVal).comp (ContinuousMap.compRightAlgHom W.plus W.plus i).toRingHom)

private theorem hensel_base [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (W : UniformTateTest (𝓞 H)) :
    HenselianPair (Germ x W.carrier) (RingHom.ker (value x)) := by
  classical
  apply hensel_of_small
  intro n v
  choose f hf using fun i ↦ Ideal.Quotient.mk_surjective (v i).val
  have h0 (i) : f i x = 0 :=
    (congrArg (value x) (hf i)).trans (v i).property
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := W.carrier)
  let z : W.plus := ⟨t, W.mem_plus_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent⟩
  let b (i) (y : X) := (↑ht.isUnit.unit⁻¹ : W.carrier) * f i y
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, b i y ∈ W.plus :=
    eventually_all.mpr fun i ↦ (continuous_const.mul (f i).continuous).continuousAt.preimage_mem_nhds
      (W.isOpen_plus.mem_nhds (by rw [Pi.mul_apply, h0, mul_zero]; exact W.plus.zero_mem))
  obtain ⟨U, ⟨hU, hx⟩, hu⟩ := (nhds_basis_isClopen x).mem_iff.mp hs
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.1.isCompact
  let y (i) : C(U, W.plus) := ⟨fun a ↦ ⟨b i a.val, hu a.property i⟩,
    continuous_induced_rng.mpr (continuous_const.mul ((f i).continuous.comp continuous_subtypeVal))⟩
  let c := ContinuousMap.const U z
  refine ⟨_, inferInstance, _, complete_plus_functions W U z ht, restrictGerm x hU hx W,
    fun i ↦ ⟨c * y i, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩, fun i ↦ ?_⟩
  rw [← hf i]
  apply (germ_eq x _ _).mpr
  filter_upwards [hU.2.mem_nhds hx] with a ha
  change t * (↑ht.isUnit.unit⁻¹ * f i (if h : a ∈ U then (⟨a, h⟩ : U) else ⟨x, hx⟩).val) = _
  rw [dite_eq_left ha, ← mul_assoc,
    show t * (↑ht.isUnit.unit⁻¹ : W.carrier) = 1 from ht.isUnit.unit.mul_inv, one_mul]

section

variable [TopologicalSpace A] [IsTopologicalRing A]

private def onGerms (i : R →+* A) (hi : Continuous i) : Germ x R →+* Germ x A :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (RingHom.compLeftContinuous X i hi))
    fun f h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <|
      (show ∀ᶠ y in 𝓝 x, f y = 0 from h).mono fun _ hy ↦
        (congrArg i hy).trans (map_zero _)

private theorem finite_germs [Algebra R A] [IsModuleTopology R A]
    [Module.Projective R A] [Module.Finite R A]
    (hc : Continuous (algebraMap R A)) :
    let i := onGerms x _ hc
    letI := i.toAlgebra
    Module.Finite (Germ x R) (Germ x A) ∧
      (RingHom.ker (value (R := R) x)).map i = RingHom.ker (value (R := A) x) := by
  let i := onGerms x _ hc
  let := i.toAlgebra
  obtain ⟨n, p, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  let w (k : Fin n) := Ideal.Quotient.mk (vanishing x A) (ContinuousMap.const X (p (Pi.single k 1)))
  let b (f : C(X, A)) (k : Fin n) : C(X, R) := ⟨fun y ↦ j (f y) k,
    (continuous_apply k).comp ((IsModuleTopology.continuous_of_linearMap j).comp f.continuous)⟩
  have he (f : C(X, A)) :
      ∑ k, i (Ideal.Quotient.mk _ (b f k)) * w k = Ideal.Quotient.mk _ f := by
    let g (k : Fin n) := (RingHom.compLeftContinuous X _ hc (b f k)) *
      ContinuousMap.const X (p (Pi.single k 1))
    suffices ∑ k, g k = f by
      have h := congrArg (Ideal.Quotient.mk (vanishing x A)) this
      rw [map_sum] at h
      exact h
    apply ContinuousMap.ext
    intro y
    rw [sum_apply]
    have hd : ∑ k, j (f y) k • Pi.single k (1 : R) = j (f y) := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    have h := congrArg p hd
    rw [map_sum, show p (j (f y)) = _ from LinearMap.congr_fun hj (f y)] at h
    simp only [map_smul, Algebra.smul_def (A := A)] at h
    exact h
  dsimp only
  constructor
  · refine ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range w, ?_⟩⟩
    apply top_unique
    intro z _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← he]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _
      (Ideal.Quotient.mk (vanishing x R) (b f k)) (Submodule.subset_span (Set.mem_range_self k))
  · apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (congrArg (algebraMap R A) (show f x = 0 from hz)).trans (map_zero _)
    · intro z hz
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← he]
      refine Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
      show j (f x) k = 0
      rw [show f x = 0 from hz, map_zero]
      rfl

end

variable [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

private theorem hensel (W : UniformTateTest (𝓞 H))
    (A : CommAlgCat.FiniteEtale.{u} W.carrier) [TopologicalSpace A.obj]
    [IsTopologicalRing A.obj] [IsModuleTopology W.carrier A.obj] :
    HenselianPair (Germ x A.obj) (RingHom.ker (value x)) := by
  have : Module.FinitePresentation W.carrier A.obj := .of_finite_of_finitePresentation _ _
  have : Module.Projective W.carrier A.obj := Module.Flat.projective_of_finitePresentation
  have hc : Continuous (algebraMap W.carrier A.obj) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap W.carrier A.obj)
  let i := onGerms x _ hc
  let := i.toAlgebra
  obtain ⟨hf, hk⟩ := finite_germs x hc
  rw [← hk]
  exact henselianPair_map_of_isIntegral _ (hensel_base x W)

section

open Algebra.TensorProduct

variable {G Y : Type u} [CommRing G] [CommRing Y] [Algebra A R] [Algebra A G] [Algebra A Y]

private theorem lift_etale_map [Algebra.Etale A Y] (q : R →ₐ[A] G)
    (hq : Function.Surjective q) (hh : HenselianPair R (RingHom.ker q.toRingHom))
    (f : Y →ₐ[A] G) : ∃ g : Y →ₐ[A] R, q.comp g = f := by
  let I := RingHom.ker q.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let a := e.symm.toAlgHom.comp f
  let b := AlgHom.liftEquiv A R Y (R ⧸ I) a
  have hl := ((henselianPair_tfae_exists.{u, u} R I).out 1 2).mp hh
  obtain ⟨t, ht⟩ := hl (R ⊗[A] Y) b
  let g := (t.restrictScalars A).comp includeRight
  refine ⟨g, AlgHom.ext fun y ↦ ?_⟩
  have he : Ideal.Quotient.mk I (g y) = a y :=
    (AlgHom.congr_fun ht (1 ⊗ₜ[A] y)).trans
      (AlgHom.congr_fun ((AlgHom.liftEquiv A R Y (R ⧸ I)).symm_apply_apply a) y)
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply (f y)))

end

-- Choose representatives of the images of a finite presentation. All
-- relations hold simultaneously on one neighbourhood of the point.
private theorem spread {Y : Type u} [CommRing Y] [Algebra A Y] [Algebra.FinitePresentation A Y]
    (a : A →+* C(X, R)) (f : Y →+* Germ x R)
    (hf : ∀ b, f (algebraMap A Y b) = Ideal.Quotient.mk _ (a b)) :
    ∃ g : Y → C(X, R), (∀ y, Ideal.Quotient.mk _ (g y) = f y) ∧
      ∀ᶠ z in 𝓝 x, ∃ p : Y →+* R, (∀ y, p y = g y z) ∧ ∀ b, p (algebraMap A Y b) = a b z := by
  let := a.toAlgebra
  let q := Ideal.Quotient.mkₐ A (vanishing x R)
  let l : Y →ₐ[A] Germ x R := { toRingHom := f, commutes' := hf }
  obtain ⟨n, c, hc, t, ht⟩ := Algebra.FinitePresentation.out (R := A) (A := Y)
  choose z hz using fun i ↦ Ideal.Quotient.mkₐ_surjective A (vanishing x R) (l (c (MvPolynomial.X i)))
  let b : MvPolynomial (Fin n) A →ₐ[A] C(X, R) := MvPolynomial.aeval z
  have he : q.comp b = l.comp c := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hz i
  choose d hd using (show Function.Surjective c from hc)
  refine ⟨fun y ↦ b (d y), fun y ↦ (AlgHom.congr_fun he (d y)).trans (congrArg l (hd y)), ?_⟩
  have hzero (u) (hu : u ∈ (t : Set _)) : ∀ᶠ w in 𝓝 x, b u w = 0 := by
    have hcu : u ∈ RingHom.ker c.toRingHom := ht ▸ (Ideal.subset_span hu : u ∈ Ideal.span (t : Set _))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (b u) = 0 from
      (AlgHom.congr_fun he u).trans ((congrArg l (show c u = 0 from hcu)).trans (map_zero _)))
  filter_upwards [(eventually_all_finite t.finite_toSet).mpr hzero] with w hw
  let e := (ContinuousMap.evalAlgHom R R w).toRingHom
  let := (e.comp a).toAlgebra
  let r : C(X, R) →ₐ[A] R := { toRingHom := e, commutes' := fun _ ↦ rfl }
  have hk : RingHom.ker c.toRingHom ≤ RingHom.ker (r.comp b).toRingHom := by
    rw [← ht]
    exact Ideal.span_le.mpr hw
  let p := AlgHom.liftOfSurjective c hc _ hk
  refine ⟨p.toRingHom, fun y ↦ ?_, p.commutes⟩
  exact (congrArg p (hd y).symm).trans (AlgHom.liftOfSurjective_apply c hc _ hk (d y))

private def family {Y : Type u} [CommRing Y] (p : X → Y →+* R)
    (hp : ∀ y, Continuous (fun z ↦ p z y)) : Y →+* C(X, R) where
  toFun y := ⟨_, hp y⟩
  map_zero' := ContinuousMap.ext fun z ↦ map_zero (p z)
  map_one' := ContinuousMap.ext fun z ↦ map_one (p z)
  map_add' y t := ContinuousMap.ext fun z ↦ map_add (p z) y t
  map_mul' y t := ContinuousMap.ext fun z ↦ map_mul (p z) y t

private theorem lift_family [TopologicalSpace A] [IsTopologicalRing A] [Algebra R A]
    [Algebra.Etale R A] (hh : HenselianPair (Germ x A) (RingHom.ker (value x)))
    (a : R →+* C(X, A)) (ha : ∀ r, a r x = algebraMap R A r) :
    ∃ g : A → C(X, A), (∀ y, g y x = y) ∧
      ∀ᶠ z in 𝓝 x, ∃ p : A →+* A, (∀ y, p y = g y z) ∧ ∀ b, p (algebraMap R A b) = a b z := by
  let := ((Ideal.Quotient.mk (vanishing x A)).comp a).toAlgebra
  let q : Germ x A →ₐ[R] A := { toRingHom := value x, commutes' := ha }
  have hq : Function.Surjective q := fun y ↦ ⟨Ideal.Quotient.mk _ (ContinuousMap.const X y), rfl⟩
  obtain ⟨l, hl⟩ := lift_etale_map q hq hh (AlgHom.id R A)
  obtain ⟨g, hg, h⟩ := spread x a l.toRingHom l.commutes
  exact ⟨g, fun y ↦ (congrArg q (hg y)).trans (AlgHom.congr_fun hl y), h⟩

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. Extend the identity
over the action on an affinoid. Only the maps near the identity are
required to induce the given action on scalars. -/
theorem lift_identity (W : UniformTateTest (𝓞 H)) (A : CommAlgCat.FiniteEtale.{u} W.carrier)
    (s : X → W.carrier →+* W.carrier) (hs : ∀ b, Continuous fun z ↦ s z b)
    (hx : s x = RingHom.id _) :
    ∃ p : X → A.obj →+* A.obj, p x = RingHom.id _ ∧
      (∀ y, letI := moduleTopology W.carrier A.obj
            Continuous (fun z ↦ p z y)) ∧
      ∀ᶠ z in 𝓝 x, ∀ b, p z (algebraMap W.carrier A.obj b) = algebraMap W.carrier A.obj (s z b) := by
  classical
  let := moduleTopology W.carrier A.obj
  have := IsModuleTopology.isTopologicalRing W.carrier A.obj
  let r := algebraMap W.carrier A.obj
  have hr : Continuous r := IsModuleTopology.continuous_of_linearMap (Algebra.linearMap W.carrier A.obj)
  obtain ⟨g, hg, h⟩ := lift_family (R := W.carrier) x (hensel x W A)
    (family (fun z ↦ r.comp (s z)) (fun b ↦ hr.comp (hs b))) (fun b ↦ by
      show r (s x b) = _
      rw [hx]; rfl)
  obtain ⟨U, ⟨hU, hu⟩, hm⟩ := (nhds_basis_isClopen x).mem_iff.mp h
  choose p hp hb using fun z (hz : z ∈ U) ↦ hm hz
  let q (z) := if hz : z ∈ U then p z hz else RingHom.id _
  have he (z) (hz : z ∈ U) : q z = p z hz := dite_eq_left hz
  refine ⟨q, RingHom.ext fun y ↦ (RingHom.congr_fun (he x hu) y).trans ((hp x hu y).trans (hg y)),
    fun y ↦ ?_, ?_⟩
  · refine ((g y).continuous.piecewise (s := U) (g := fun _ ↦ y)
      (by rw [hU.frontier_eq]; simp) continuous_const).congr fun z ↦ ?_
    by_cases hz : z ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, he z hz, hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, show q z = RingHom.id _ from dite_eq_right hz]
      rfl
  · filter_upwards [hU.2.mem_nhds hu] with z hz
    rw [he z hz]
    exact hb z hz

private theorem eventually_ext {Y : Type u} [CommRing Y] [Algebra A Y] [Algebra.FiniteType A Y]
    (p q : X → Y →+* R)
    (hb : ∀ᶠ z in 𝓝 x, ∀ a, p z (algebraMap A Y a) = q z (algebraMap A Y a))
    (he : ∀ y, ∀ᶠ z in 𝓝 x, p z y = q z y) : ∀ᶠ z in 𝓝 x, p z = q z := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := A) (A := Y)
  filter_upwards [hb, (eventually_all_finite t.finite_toSet).mpr fun y _ ↦ he y] with z hz hy
  let := ((p z).comp (algebraMap A Y)).toAlgebra
  let f : Y →ₐ[A] R := { toRingHom := p z, commutes' := fun _ ↦ rfl }
  let g : Y →ₐ[A] R := { toRingHom := q z, commutes' := fun a ↦ (hz a).symm }
  have eq : f = g := AlgHom.ext_of_adjoin_eq_top ht hy
  exact congrArg AlgHom.toRingHom eq

open Algebra.FormallyUnramified in
/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. Two continuous
families of maps with the same scalar part and the same specialization
agree near the distinguished parameter. -/
theorem unique {Y : Type u} [CommRing Y] [Algebra A Y] [Algebra.Etale A Y]
    (W : UniformTateTest (𝓞 H)) (Z : CommAlgCat.FiniteEtale.{u} W.carrier)
    (p q : X → Y →+* Z.obj)
    (hp : ∀ y, letI := moduleTopology W.carrier Z.obj
               Continuous (fun z ↦ p z y))
    (hq : ∀ y, letI := moduleTopology W.carrier Z.obj
               Continuous (fun z ↦ q z y))
    (hb : ∀ᶠ z in 𝓝 x, ∀ a, p z (algebraMap A Y a) = q z (algebraMap A Y a))
    (he : p x = q x) : ∀ᶠ z in 𝓝 x, p z = q z := by
  let := moduleTopology W.carrier Z.obj
  have := IsModuleTopology.isTopologicalRing W.carrier Z.obj
  let m := Ideal.Quotient.mk (vanishing x Z.obj)
  let i := m.comp (family p hp)
  let j := m.comp (family q hq)
  let := (i.comp (algebraMap A Y)).toAlgebra
  let f : Y →ₐ[A] Germ x Z.obj := { toRingHom := i, commutes' := fun _ ↦ rfl }
  let g : Y →ₐ[A] Germ x Z.obj :=
    { toRingHom := j,
      commutes' := fun a ↦ (germ_eq x (family q hq _) (family p hp _)).mpr
        (hb.mono fun _ h ↦ (h a).symm) }
  let e := value (R := Z.obj) x
  let := (e.comp (algebraMap A (Germ x Z.obj))).toAlgebra
  let l : Germ x Z.obj →ₐ[A] Z.obj := { toRingHom := e, commutes' := fun _ ↦ rfl }
  have hl : l.comp f = l.comp g := AlgHom.ext (RingHom.congr_fun he)
  let d := equalizerIdempotent f g
  have hz : 1 - d ∈ RingHom.ker e := by
    show l (1 - equalizerIdempotent f g) = 0
    rw [map_sub, map_one, map_equalizerIdempotent, hl, equalizerIdempotent_self, sub_self]
  have hj := (hensel x W Z).le_jacobson hz
  rw [Ideal.jacobson_bot] at hj
  have h := Ring.mem_jacobson_iff.mp hj (-1)
  rw [mul_neg_one, neg_sub, sub_add_cancel] at h
  have hd : d = 1 := h.mul_right_inj.mp
    ((isIdempotentElem_equalizerIdempotent f g).eq.trans (mul_one _).symm)
  have eq : f = g := equalizerIdempotent_eq_one_iff.mp hd
  exact eventually_ext x p q hb fun y ↦ (germ_eq x (family p hp y) (family q hq y)).mp
    (AlgHom.congr_fun eq y)

end Masullo.PartIV.Chapter1.IntermediateQuotient.Spread
