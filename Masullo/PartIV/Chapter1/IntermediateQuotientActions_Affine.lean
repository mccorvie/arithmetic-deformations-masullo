module

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Affine_Imports

/-! Complete §IV.1.8.3, p. 399. Local extension and equality of finite étale maps
in a profinite parameter neighbourhood, and the affine cocycle argument. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient
open Polynomial Filter Topology CategoryTheory
open scoped TensorProduct
universe u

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


section
variable {X A : Type u} [TopologicalSpace X] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] (p : X)

private def germMap : C(X, A) →+* Germ (𝓝 p) A :=
  (Germ.coeRingHom (𝓝 p)).comp (FunLike.coeRingHom C(X, A))

private def germIdeal : Ideal C(X,A) :=
  RingHom.ker (germMap p)

private theorem mem_germIdeal (f : C(X,A)) :
    f ∈ germIdeal (A := A) p ↔ ∀ᶠ x in 𝓝 p, f x = 0 := by
  change (↑(f : X → A) : Germ (𝓝 p) A) = 0 ↔ _
  rw [← Germ.coe_zero, Germ.coe_eq]
  rfl

private def germEval : C(X,A) ⧸ germIdeal (A := A) p →+* A :=
  Ideal.Quotient.lift _ (Pi.evalRingHom (fun _ : X ↦ A) p |>.comp
    (FunLike.coeRingHom C(X,A))) fun f hf ↦ ((mem_germIdeal p f).mp hf).self_of_nhds

private theorem germEval_mk (f : C(X,A)) :
    germEval p (Ideal.Quotient.mk (germIdeal (A := A) p) f) = f p := by rfl

private theorem germ_henselian [ZeroDimensionalSpace X]
    (S : Subring A) (hS : IsOpen (S : Set A))
    (t : Aˣ) (ht : (t : A) ∈ S)
    [IsAdicComplete (Ideal.span {ContinuousMap.const X (⟨t.val, ht⟩ : S)}) C(X,S)] :
    HenselianPair (C(X,A) ⧸ germIdeal (A := A) p) (RingHom.ker (germEval p)) := by
  classical
  apply hensel_of_small
  intro n x
  let J : Ideal C(X,S) := Ideal.span {ContinuousMap.const X (⟨t.val, ht⟩ : S)}
  let inc : C(X,S) →+* C(X,A) :=
    { toFun := fun f ↦ ⟨fun y ↦ f y, continuous_subtypeVal.comp f.continuous⟩
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl
      map_zero' := by ext; rfl
      map_add' := by intros; ext; rfl }
  let q := Ideal.Quotient.mk (germIdeal (A := A) p)
  let F := q.comp inc
  have h (i : Fin (n + 1)) : ∃ z : J, F z = x i := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := germIdeal (A := A) p) (x i).val
    have hfp : f p = 0 := by
      rw [← germEval_mk p f, hf]
      exact (x i).prop
    have hc : Continuous (fun y ↦ (↑t⁻¹ : A) * f y) :=
      continuous_const.mul f.continuous
    have hn : {y | (↑t⁻¹ : A) * f y ∈ S} ∈ 𝓝 p :=
      (hS.preimage hc).mem_nhds (by
        change (↑t⁻¹ : A) * f p ∈ S
        rw [hfp, mul_zero]
        exact S.zero_mem)
    obtain ⟨V, ⟨hV, hpV⟩, hsub⟩ := (nhds_basis_isClopen p).mem_iff.mp hn
    let k : X → A := V.piecewise (fun y ↦ (↑t⁻¹ : A) * f y) (fun _ ↦ 0)
    have hk : Continuous k := hc.piecewise (by rw [hV.frontier_eq]; simp) continuous_const
    have hmem (y) : k y ∈ S := by
      by_cases hy : y ∈ V
      · change V.piecewise (fun y ↦ (↑t⁻¹ : A) * f y) (fun _ ↦ 0) y ∈ S
        rw [Set.piecewise_eq_of_mem _ _ _ hy]
        exact hsub hy
      · change V.piecewise (fun y ↦ (↑t⁻¹ : A) * f y) (fun _ ↦ 0) y ∈ S
        rw [Set.piecewise_eq_of_notMem _ _ _ hy]
        exact S.zero_mem
    let g : C(X,S) := ⟨fun y ↦ ⟨k y, hmem y⟩, hk.subtype_mk _⟩
    let z : C(X,S) := ContinuousMap.const X (⟨t.val, ht⟩ : S) * g
    refine ⟨⟨z, Ideal.mem_span_singleton.mpr ⟨g, rfl⟩⟩, ?_⟩
    rw [← hf]
    apply Ideal.Quotient.eq.mpr
    apply (mem_germIdeal p _).mpr
    filter_upwards [hV.isOpen.mem_nhds hpV] with y hy
    change (t.val * k y - f y) = 0
    rw [show k y = (↑t⁻¹ : A) * f y from Set.piecewise_eq_of_mem _ _ _ hy,
      ← mul_assoc, Units.mul_inv, one_mul, sub_self]
  choose z hz using h
  exact ⟨C(X,S), inferInstance, J, inferInstance, F, z, hz⟩


end

private theorem lift_etale_map {R G A Y : Type u} [CommRing R] [CommRing G]
    [CommRing A] [CommRing Y] [Algebra A R] [Algebra A G] [Algebra A Y]
    [Algebra.Etale A Y] (q : R →ₐ[A] G)
    (hq : Function.Surjective q) (hh : HenselianPair R (RingHom.ker q.toRingHom))
    (f : Y →ₐ[A] G) : ∃ g : Y →ₐ[A] R, q.comp g = f := by
  let I := RingHom.ker q.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let a := e.symm.toAlgHom.comp f
  let b := AlgHom.liftEquiv A R Y (R ⧸ I) a
  have hl := ((henselianPair_tfae_exists.{u, u} R I).out 1 2).mp hh
  obtain ⟨t, ht⟩ := hl (R ⊗[A] Y) b
  let g := (t.restrictScalars A).comp Algebra.TensorProduct.includeRight
  refine ⟨g, AlgHom.ext fun y ↦ ?_⟩
  have he : Ideal.Quotient.mk I (g y) = a y :=
    (AlgHom.congr_fun ht (1 ⊗ₜ[A] y)).trans
      (AlgHom.congr_fun ((AlgHom.liftEquiv A R Y (R ⧸ I)).symm_apply_apply a) y)
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply (f y)))


section
variable {X A R P : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing R] [CommRing P] [Algebra R P] [Algebra.Etale R P] (p : X)

private theorem spread_etale_map
    (hh : HenselianPair (C(X,A) ⧸ germIdeal (A := A) p) (RingHom.ker (germEval p)))
    (φ : R →+* C(X,A)) (f : P →+* A)
    (hf : ∀ b : R, f (algebraMap R P b) = φ b p) :
    ∃ (V : Set X) (hp : p ∈ V), IsClopen V ∧
      ∃ g : P →+* C(V,A), (∀ b : R, ∀ x : V, g (algebraMap R P b) x = φ b x) ∧
        ∀ y : P, g y ⟨p, hp⟩ = f y := by
  classical
  let I := germIdeal (A := A) p
  let q₀ := Ideal.Quotient.mk I
  let ev := germEval (A := A) p
  let : Algebra R C(X,A) := φ.toAlgebra
  let : Algebra R (C(X,A) ⧸ I) := (q₀.comp φ).toAlgebra
  let : Algebra R A := (ev.comp (q₀.comp φ)).toAlgebra
  let q : C(X,A) →ₐ[R] C(X,A) ⧸ I := { q₀ with commutes' := fun _ ↦ rfl }
  let e : (C(X,A) ⧸ I) →ₐ[R] A := { ev with commutes' := fun _ ↦ rfl }
  let f' : P →ₐ[R] A := { f with commutes' := hf }
  have he : Function.Surjective e := fun a ↦ ⟨q₀ (ContinuousMap.const X a), rfl⟩
  obtain ⟨g, hg⟩ := lift_etale_map e he hh f'
  obtain ⟨n, a, ha, r, hr⟩ := Algebra.FinitePresentation.out (R := R) (A := P)
  choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (g (a (MvPolynomial.X i)))
  let b : MvPolynomial (Fin n) R →ₐ[R] C(X,A) := MvPolynomial.aeval z
  have hb : q.comp b = g.comp a := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hz i
  have hzero (x) (hx : x ∈ (r : Set _)) : ∀ᶠ v in 𝓝 p, b x v = 0 := by
    apply (mem_germIdeal p _).mp
    have hax : x ∈ RingHom.ker a.toRingHom :=
      hr ▸ (Ideal.subset_span hx : x ∈ Ideal.span (r : Set _))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (AlgHom.congr_fun hb x).trans ((congrArg g (show a x = 0 from hax)).trans (map_zero _))
  have hn := (eventually_all_finite r.finite_toSet).mpr hzero
  obtain ⟨V, ⟨hV, hpV⟩, hsub⟩ := (nhds_basis_isClopen p).mem_iff.mp hn
  let res₀ : C(X,A) →+* C(V,A) :=
    { toFun := fun k ↦ ⟨fun v ↦ k v, k.continuous.comp continuous_subtypeVal⟩
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl
      map_zero' := by ext; rfl
      map_add' := by intros; ext; rfl }
  let : Algebra R C(V,A) := (res₀.comp φ).toAlgebra
  let res : C(X,A) →ₐ[R] C(V,A) := { res₀ with commutes' := fun _ ↦ rfl }
  have hk : RingHom.ker a.toRingHom ≤ RingHom.ker (res.comp b).toRingHom := by
    rw [← hr]
    apply Ideal.span_le.mpr
    intro x hx
    apply ContinuousMap.ext
    intro v
    exact hsub v.prop x hx
  let l := AlgHom.liftOfSurjective a ha (res.comp b) hk
  refine ⟨V, hpV, hV, l.toRingHom, fun b v ↦ DFunLike.congr_fun (l.commutes b) v, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := ha y
  have hl : l (a x) = res (b x) := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hh := AlgHom.congr_fun hg (a x)
  have hbe : e (q (b x)) = e (g (a x)) := congrArg e (AlgHom.congr_fun hb x)
  exact (congrArg (fun k : C(V,A) ↦ k ⟨p, hpV⟩) hl).trans (hbe.trans hh)

end

section
open Masullo.PartIV.Chapter1 TauCeti
private theorem complete_plus_functions {B : Type u} [CommRing B] (W : UniformTateTest B)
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
          {f : C(X, W.plus) | Set.MapsTo f Set.univ (↑((Ideal.span {t} : Ideal W.plus) ^ n) : Set W.plus)} :=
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


private theorem test_germ_henselian {B X : Type u} [CommRing B]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (p : X) (W : UniformTateTest B) :
    HenselianPair (C(X,W.carrier) ⧸ germIdeal (A := W.carrier) p)
      (RingHom.ker (germEval p)) := by
  have hplus : Huber.IsRingOfIntegralElements W.plus :=
    ⟨W.isOpen_plus, W.isIntegrallyClosedIn_plus, W.le_powerBounded⟩
  obtain ⟨t, ht⟩ := hplus.exists_isPseudoUniformizer
  obtain ⟨v, hv⟩ := ht.isUnit
  have hv' : (v : W.carrier) ∈ W.plus := hv.symm ▸ t.prop
  have hvp : Huber.IsPseudoUniformizer (v : W.carrier) := by
    rw [hv]
    exact ht
  have : IsAdicComplete (Ideal.span {ContinuousMap.const X (⟨v.val, hv'⟩ : W.plus)}) C(X,W.plus) :=
    complete_plus_functions W X ⟨v.val, hv'⟩ hvp
  exact germ_henselian p W.plus W.isOpen_plus v hv'

end


section FiniteGerms

variable {X R A : Type u} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [CommRing A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalRing A] [IsModuleTopology R A]

private def functionsMap : C(X,R) →+* C(X,A) where
  toFun f := ⟨fun x ↦ algebraMap R A (f x),
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap R A)).comp f.continuous⟩
  map_one' := ContinuousMap.ext fun _ ↦ map_one (algebraMap R A)
  map_zero' := ContinuousMap.ext fun _ ↦ map_zero (algebraMap R A)
  map_mul' f g := ContinuousMap.ext fun x ↦ map_mul (algebraMap R A) (f x) (g x)
  map_add' f g := ContinuousMap.ext fun x ↦ map_add (algebraMap R A) (f x) (g x)

private def finiteGermMap (p : X) : C(X,R) ⧸ germIdeal (A := R) p →+*
    C(X,A) ⧸ germIdeal (A := A) p :=
  Ideal.quotientMap _ ((functionsMap (X := X) (R := R) (A := A))) (by
    intro f hf
    apply (mem_germIdeal p _).mpr
    filter_upwards [(mem_germIdeal p _).mp hf] with x hx
    change algebraMap R A (f x) = 0
    rw [hx, map_zero])

private theorem finite_germ_henselian (p : X) [Module.Finite R A] [Module.Projective R A]
    (hh : HenselianPair (C(X,R) ⧸ germIdeal (A := R) p) (RingHom.ker (germEval p))) :
    HenselianPair (C(X,A) ⧸ germIdeal (A := A) p) (RingHom.ker (germEval p)) := by
  classical
  let G := C(X,R) ⧸ germIdeal (A := R) p
  let H := C(X,A) ⧸ germIdeal (A := A) p
  let f : G →+* H := finiteGermMap p
  let : Algebra G H := f.toAlgebra
  let qR := Ideal.Quotient.mk (germIdeal (A := R) p)
  let qA := Ideal.Quotient.mk (germIdeal (A := A) p)
  obtain ⟨n, proj, incl, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  let basis (i : Fin n) : C(X,A) := ContinuousMap.const X (proj (Pi.single i 1))
  let coeff (g : C(X,A)) (i : Fin n) : C(X,R) :=
    ⟨fun x ↦ incl (g x) i, (continuous_apply i).comp
      ((IsModuleTopology.continuous_of_linearMap incl).comp g.continuous)⟩
  have hexp (g : C(X,A)) : qA g = ∑ i, f (qR (coeff g i)) * qA (basis i) := by
    have he : g = ∑ i, (functionsMap (X := X) (R := R) (A := A)) (coeff g i) * basis i := by
      apply ContinuousMap.ext
      intro x
      have h : ∑ i : Fin n, incl (g x) i • Pi.single i (1 : R) = incl (g x) := by
        ext t
        simp [Finset.sum_apply, Pi.single_apply]
      symm
      calc
        _ = ∑ i : Fin n, incl (g x) i • proj (Pi.single i 1) := by
          simp only [sum_apply, mul_apply]
          exact Finset.sum_congr rfl fun i _ ↦ (Algebra.smul_def (incl (g x) i) (proj (Pi.single i 1))).symm
        _ = proj (∑ i : Fin n, incl (g x) i • Pi.single i 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (map_smul proj _ _).symm
        _ = g x := by rw [h]; exact LinearMap.congr_fun hpi (g x)
    exact (congrArg qA he).trans (by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_mul qA _ _)
  have : Module.Finite G H := by
    rw [Module.finite_def, Submodule.fg_def]
    refine ⟨Set.range fun i : Fin n ↦ qA (basis i), Set.finite_range _, eq_top_iff.mpr ?_⟩
    intro x _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hexp]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ (qR (coeff g i)) (Submodule.subset_span (Set.mem_range_self i))
  have he : (RingHom.ker (germEval (A := R) p)).map f = RingHom.ker (germEval (A := A) p) := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change g p = 0 at hx
      change algebraMap R A (g p) = 0
      rw [hx, map_zero]
    · intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change g p = 0 at hx
      rw [hexp]
      apply Ideal.sum_mem
      intro i _
      apply Ideal.mul_mem_right
      apply Ideal.mem_map_of_mem f
      change coeff g i p = 0
      change incl (g p) i = 0
      rw [hx, map_zero]; rfl
  exact he ▸ henselianPair_map_of_isIntegral (RingHom.ker (germEval (A := R) p)) hh

end FiniteGerms

section ParameterMaps

variable {X R P A : Type u} [TopologicalSpace X] [CommRing R] [CommRing P]
  [Algebra R P] [Algebra.Etale R P] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

private def bundleRingHom (f : X → P →+* A) (hf : ∀ y, Continuous (fun x ↦ f x y)) :
    P →+* C(X,A) where
  toFun y := ⟨fun x ↦ f x y, hf y⟩
  map_one' := ContinuousMap.ext fun x ↦ map_one (f x)
  map_zero' := ContinuousMap.ext fun x ↦ map_zero (f x)
  map_add' y z := ContinuousMap.ext fun x ↦ map_add (f x) y z
  map_mul' y z := ContinuousMap.ext fun x ↦ map_mul (f x) y z

open Algebra.FormallyUnramified in
private theorem germ_equal_near (p : X)
    (hh : HenselianPair (C(X,A) ⧸ germIdeal (A := A) p) (RingHom.ker (germEval p)))
    (φ : R →+* C(X,A)) (f g : P →+* C(X,A))
    (hf : ∀ b : R, f (algebraMap R P b) = φ b)
    (hg : ∀ b : R, g (algebraMap R P b) = φ b)
    (he : ∀ y : P, f y p = g y p) : ∀ᶠ x in 𝓝 p, ∀ y : P, f y x = g y x := by
  let : Algebra R C(X,A) := φ.toAlgebra
  let f' : P →ₐ[R] C(X,A) := { f with commutes' := hf }
  let g' : P →ₐ[R] C(X,A) := { g with commutes' := hg }
  let ev (x : X) : C(X,A) →+* A := (Pi.evalRingHom (fun _ : X ↦ A) x).comp
    (FunLike.coeRingHom C(X,A))
  let d := equalizerIdempotent f' g'
  have hkey (x : X) : d x = 1 ↔ ∀ y : P, f y x = g y x := by
    let : Algebra R A := ((ev x).comp φ).toAlgebra
    let ev' : C(X,A) →ₐ[R] A := { ev x with commutes' := fun _ ↦ rfl }
    change ev' d = 1 ↔ _
    rw [show d = equalizerIdempotent f' g' from rfl, map_equalizerIdempotent,
      equalizerIdempotent_eq_one_iff, AlgHom.ext_iff]
    rfl
  let q := Ideal.Quotient.mk (germIdeal (A := A) p)
  have hm : q d - 1 ∈ RingHom.ker (germEval (A := A) p) := by
    change germEval p (q d - 1) = 0
    rw [map_sub, map_one, germEval_mk, (hkey p).mpr he, sub_self]
  have hj : q d - 1 ∈ Ring.jacobson (C(X,A) ⧸ germIdeal (A := A) p) := Ideal.jacobson_bot.le (hh.le_jacobson hm)
  have hu := Ring.mem_jacobson_iff.mp hj 1
  rw [mul_one, sub_add_cancel] at hu
  have hd : q d = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp
    ((isIdempotentElem_equalizerIdempotent f' g').map q)
  have hzero : ∀ᶠ x in 𝓝 p, d x - 1 = 0 :=
    (mem_germIdeal p (d - 1)).mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, hd, sub_self]))
  filter_upwards [hzero] with x hx
  exact (hkey x).mp (sub_eq_zero.mp hx)

end ParameterMaps

section AffineComparison
open Masullo.PartIV.Chapter1
variable {B X : Type u} [CommRing B] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] (W : UniformTateTest B)
  {R P A : Type u} [CommRing R] [CommRing P] [Algebra R P] [Algebra.Etale R P]
  [CommRing A] [Algebra W.carrier A] [Module.Finite W.carrier A] [Module.Projective W.carrier A]

/-- A finite étale map into a finite projective section algebra at a point extends to
continuous maps over a clopen neighbourhood of that point. -/
theorem affine_compare_near (p : X) (φ : X → R →+* A)
    (hφ : letI := moduleTopology W.carrier A; ∀ b, Continuous (fun x ↦ φ x b))
    (f : P →+* A) (hf : ∀ b : R, f (algebraMap R P b) = φ p b) :
    ∃ (V : Set X) (hp : p ∈ V), IsClopen V ∧ ∃ g : V → P →+* A,
      (∀ b : R, ∀ x : V, g x (algebraMap R P b) = φ x b) ∧
      (∀ y : P, g ⟨p, hp⟩ y = f y) ∧
      (letI := moduleTopology W.carrier A; ∀ y, Continuous (fun x ↦ g x y)) := by
  let := moduleTopology W.carrier A
  let := IsModuleTopology.isTopologicalRing W.carrier A
  let φ' := bundleRingHom φ hφ
  have hg := finite_germ_henselian p (A := A) (test_germ_henselian p W)
  obtain ⟨V, hp, hV, g, hbase, hpoint⟩ := spread_etale_map p hg φ' f hf
  let ev (x : V) : C(V,A) →+* A := (Pi.evalRingHom (fun _ : V ↦ A) x).comp
    (FunLike.coeRingHom C(V,A))
  exact ⟨V, hp, hV, fun x ↦ (ev x).comp g, hbase, hpoint, fun y ↦ (g y).continuous⟩

/-- Equality of two continuous families of étale maps over the same parameterized
base map at a point holds on a neighbourhood. -/
theorem affine_equal_near (p : X) (φ : X → R →+* A) (f g : X → P →+* A)
    (hf : ∀ x b, f x (algebraMap R P b) = φ x b)
    (hg : ∀ x b, g x (algebraMap R P b) = φ x b)
    (hc : letI := moduleTopology W.carrier A;
      (∀ y, Continuous (fun x ↦ f x y)) ∧ (∀ y, Continuous (fun x ↦ g x y)))
    (he : ∀ y, f p y = g p y) : ∀ᶠ x in 𝓝 p, ∀ y, f x y = g x y := by
  let := moduleTopology W.carrier A
  let := IsModuleTopology.isTopologicalRing W.carrier A
  have hφ (b : R) : Continuous (fun x ↦ φ x b) :=
    (hc.1 (algebraMap R P b)).congr fun x ↦ hf x b
  exact germ_equal_near p
    (finite_germ_henselian p (A := A) (test_germ_henselian p W))
    (bundleRingHom φ hφ) (bundleRingHom f hc.1) (bundleRingHom g hc.2)
    (fun b ↦ ContinuousMap.ext fun x ↦ hf x b)
    (fun b ↦ ContinuousMap.ext fun x ↦ hg x b) he

end AffineComparison

section VaryTest
open scoped Pointwise
open Masullo.PartIV.Chapter1 TauCeti Filter Topology Huber
variable {L : Type u} [TopologicalSpace L]
/-- A family of morphisms of uniform Tate tests that is continuous on each element
can be evaluated on a varying continuous element. -/
theorem continuous_varying_test_map {R : Type u} [CommRing R] {S T : UniformTateTest R}
    (f : L → (S ⟶ T)) (hf : ∀ b, Continuous (fun a ↦ (f a).toRingHom b))
    (x : L → S.carrier) (hx : Continuous x) :
    Continuous (fun a ↦ (f a).toRingHom (x a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hd : Tendsto (fun b ↦ (f b).toRingHom (x b - x a)) (nhds a) (nhds 0) := by
    intro s hs
    rw [Filter.mem_map]
    obtain ⟨V', hv, hm⟩ := isBounded_iff.mp
      (IsUniform.isBounded_powerBoundedSubring (A := T.carrier)) s hs
    obtain ⟨t, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
    have ht := hu.isUnit
    have hn := hu.isTopologicallyNilpotent
    obtain ⟨V'', hsub, ho, h0⟩ := mem_nhds_iff.mp hv
    obtain ⟨n, hn'⟩ := ((hn.map (f a).continuous_toRingHom).eventually_mem
      (ho.mem_nhds h0)).exists
    have hn'' : (f a).toRingHom (t ^ n) ∈ V'' := by rw [map_pow]; exact hn'
    have hz : (0 : S.carrier) ∈ (ht.unit ^ n) • (S.plus : Set S.carrier) :=
      ⟨0, S.plus.zero_mem, smul_zero _⟩
    have hlim := (hx.sub (continuous_const (y := x a))).tendsto a
    simp only [Pi.sub_apply, sub_self] at hlim
    filter_upwards [(hf _).continuousAt.preimage_mem_nhds (ho.mem_nhds hn''),
      hlim.eventually_mem ((S.isOpen_plus.smul _).mem_nhds hz)] with b hb hb'
    obtain ⟨y, hy, he⟩ := hb'
    have he' : t ^ n * y = x b - x a := he
    rw [Set.mem_preimage]
    rw [← he', map_mul]
    exact hm (Set.mul_mem_mul (hsub hb) (T.le_powerBounded ((f b).map_mem_plus _ hy)))
  have h := hd.add ((hf (x a)).tendsto a)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun b ↦ by rw [map_sub, sub_add_cancel])

end VaryTest

section Semilinear
open Masullo.PartIV.Chapter1 TauCeti Filter Topology

variable {B : Type u} [CommRing B] {W : UniformTateTest B}
  {P : Type u} [CommRing P] [Algebra W.carrier P] [Module.Finite W.carrier P]
  [Module.Projective W.carrier P]

private theorem semilinear_smul (φ : W ⟶ W) (f : P →+* P)
    (hf : ∀ b, f (algebraMap W.carrier P b) = algebraMap W.carrier P (φ.toRingHom b))
    (b : W.carrier) (y : P) : f (b • y) = φ.toRingHom b • f y := by
  rw [Algebra.smul_def, map_mul, hf, Algebra.smul_def]

private theorem semilinear_continuous (φ : W ⟶ W) (f : P →+* P)
    (hf : ∀ b, f (algebraMap W.carrier P b) = algebraMap W.carrier P (φ.toRingHom b)) :
    letI := moduleTopology W.carrier P; Continuous f := by
  let := moduleTopology W.carrier P
  have := IsModuleTopology.toContinuousAdd W.carrier P
  let l : P →ₛₗ[φ.toRingHom] P := ⟨f.toAddMonoidHom, semilinear_smul φ f hf⟩
  exact IsModuleTopology.continuous_of_linearMapₛₗ φ.continuous_toRingHom l

private theorem semilinear_vary {L : Type u} [TopologicalSpace L] (φ : L → (W ⟶ W))
    (f : L → P →+* P)
    (hf : ∀ x b, f x (algebraMap W.carrier P b) = algebraMap W.carrier P ((φ x).toRingHom b))
    (hφ : ∀ b, Continuous (fun x ↦ (φ x).toRingHom b))
    (hc : letI := moduleTopology W.carrier P; ∀ y, Continuous (fun x ↦ f x y))
    (z : L → P) (hz : letI := moduleTopology W.carrier P; Continuous z) :
    letI := moduleTopology W.carrier P; Continuous (fun x ↦ f x (z x)) := by
  let := moduleTopology W.carrier P
  have := IsModuleTopology.toContinuousAdd W.carrier P
  obtain ⟨n, p, j, _, _, hj⟩ := Module.Finite.exists_comp_eq_id_of_projective W.carrier P
  let b (i : Fin n) : L → W.carrier := fun x ↦ j (z x) i
  have hb (i : Fin n) : Continuous (b i) :=
    (continuous_apply i).comp ((IsModuleTopology.continuous_of_linearMap j).comp hz)
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_varying_test_map φ hφ (b i) (hb i)).smul (hc (p (Pi.single i 1)))).congr fun x ↦ ?_
  have he : ∑ i, b i x • Pi.single i (1 : W.carrier) = j (z x) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, b]
  calc
    _ = f x (p (∑ i, b i x • Pi.single i (1 : W.carrier))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, semilinear_smul _ _ (hf x)]; rfl
    _ = _ := by rw [he]; exact congrArg (f x) (LinearMap.congr_fun hj (z x))

end Semilinear

section Cocycle
open Masullo.PartIV.Chapter1 TauCeti Filter Topology

variable {B G : Type u} [CommRing B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
  (W : UniformTateTest B) (P : Type u) [CommRing P] [Algebra W.carrier P]
  [Module.Finite W.carrier P] [Module.Projective W.carrier P] [Algebra.Etale W.carrier P]

/-- A normalized continuous family of semilinear maps lifting a group action on
one test satisfies the cocycle on a neighbourhood of the identity pair. -/
theorem affine_cocycle_near (φ : G → (W ⟶ W))
    (hmul : ∀ u v, φ (u * v) = φ u ≫ φ v)
    (hφ : ∀ b, Continuous (fun u ↦ (φ u).toRingHom b))
    (f : G → P →+* P) (hf1 : f 1 = RingHom.id P)
    (hbase : ∀ u b, f u (algebraMap W.carrier P b) = algebraMap W.carrier P ((φ u).toRingHom b))
    (hc : letI := moduleTopology W.carrier P; ∀ y, Continuous (fun u ↦ f u y)) :
    ∀ᶠ z : G × G in 𝓝 (1, 1), ∀ y, f (z.1 * z.2) y = f z.2 (f z.1 y) := by
  let := moduleTopology W.carrier P
  apply affine_equal_near W (1, 1)
    (fun z : G × G ↦ (algebraMap W.carrier P).comp (φ (z.1 * z.2)).toRingHom)
    (fun z ↦ f (z.1 * z.2)) (fun z ↦ (f z.2).comp (f z.1))
  · intro z b
    exact hbase (z.1 * z.2) b
  · intro z b
    change f z.2 (f z.1 (algebraMap W.carrier P b)) = _
    rw [hbase, hbase, hmul]; rfl
  · refine ⟨fun y ↦ (hc y).comp continuous_mul, fun y ↦ ?_⟩
    exact semilinear_vary (W := W) (fun z : G × G ↦ φ z.2) (fun z ↦ f z.2)
      (fun z ↦ hbase z.2) (fun b ↦ (hφ b).comp continuous_snd)
      (fun y ↦ (hc y).comp continuous_snd) (fun z ↦ f z.1 y) ((hc y).comp continuous_fst)
  · intro y
    simp only [one_mul, hf1, RingHom.id_apply, RingHom.comp_apply]

end Cocycle

section LocalAction
open Masullo.PartIV.Chapter1 TauCeti Filter Topology
variable {B G : Type u} [CommRing B] [Group G] [TopologicalSpace G]
  [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G] [NonarchimedeanGroup G]
  (W : UniformTateTest B) (P : Type u) [CommRing P] [Algebra W.carrier P]
  [Module.Finite W.carrier P] [Module.Projective W.carrier P] [Algebra.Etale W.carrier P]

/-- Shrink an open subgroup inside a neighbourhood of its identity. -/
theorem smaller_open_subgroup {U : OpenSubgroup G} {s : Set U}
    (hs : s ∈ 𝓝 (1 : U)) : ∃ (V : OpenSubgroup G) (hVU : V ≤ U),
      ∀ v : V, Subgroup.inclusion hVU v ∈ s := by
  have hn : (Subtype.val : U → G) '' s ∈ 𝓝 (1 : G) := by
    simpa only [Subgroup.coe_one] using
      U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : U) ▸ Filter.image_mem_map hs
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ hn
  have hVU : V ≤ U := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := hV hv
    exact u.property
  refine ⟨V, hVU, fun v ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := hV v.property
  exact (Subtype.ext he : u = Subgroup.inclusion hVU v) ▸ hu

/-- A continuous action on one affine test lifts locally to a finite étale section algebra.
A specified semilinear map commuting with the base action is retained. -/
theorem affine_local_action (φ : G → (W ⟶ W))
    (h1 : φ 1 = 𝟙 W) (hmul : ∀ u v, φ (u * v) = φ u ≫ φ v)
    (hφ : ∀ b, Continuous (fun u ↦ (φ u).toRingHom b))
    (γ : W ⟶ W) (l : P →+* P) (hl : ∀ b, l (algebraMap W.carrier P b) =
      algebraMap W.carrier P (γ.toRingHom b))
    (hcomm : ∀ u, φ u ≫ γ = γ ≫ φ u) :
    ∃ (U : OpenSubgroup G) (op : U → P →+* P),
      (∀ u b, op u (algebraMap W.carrier P b) = algebraMap W.carrier P ((φ u.val).toRingHom b)) ∧
      op 1 = RingHom.id P ∧ (∀ u v, op (u * v) = (op v).comp (op u)) ∧
      (∀ u, (op u).comp l = l.comp (op u)) ∧
      (letI := moduleTopology W.carrier P; ∀ y, Continuous (fun u ↦ op u y)) := by
  let := moduleTopology W.carrier P
  have := IsModuleTopology.toContinuousAdd W.carrier P
  have ha : Continuous (algebraMap W.carrier P) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap W.carrier P)
  obtain ⟨s, hmem, hs, op, hbase, hone, hc⟩ := affine_compare_near W (1 : G)
    (fun u ↦ (algebraMap W.carrier P).comp (φ u).toRingHom)
    (fun b ↦ ha.comp (hφ b)) (RingHom.id P) (by rw [h1]; intro b; rfl)
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean s (hs.isOpen.mem_nhds hmem)
  let incl : U → s := fun u ↦ ⟨u.val, hU u.property⟩
  let f (u : U) := op (incl u)
  have hbase' (u : U) (b : W.carrier) : f u (algebraMap W.carrier P b) =
      algebraMap W.carrier P ((φ u.val).toRingHom b) := hbase b (incl u)
  have hf1 : f 1 = RingHom.id P := RingHom.ext hone
  have hcf (y : P) : Continuous (fun u : U ↦ f u y) :=
    (hc y).comp (continuous_subtypeVal.subtype_mk _)
  let : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed.isCompact)
  have he := affine_cocycle_near W P (fun u : U ↦ φ u.val)
    (fun u v ↦ hmul u.val v.val) (fun b ↦ (hφ b).comp continuous_subtypeVal)
    f hf1 hbase' hcf
  have hcomm' : ∀ᶠ u : U in 𝓝 1, ∀ y, f u (l y) = l (f u y) := by
    apply affine_equal_near W (1 : U)
      (fun u ↦ (algebraMap W.carrier P).comp ((γ ≫ φ u.val).toRingHom))
      (fun u ↦ (f u).comp l) (fun u ↦ l.comp (f u))
    · intro u b
      rw [RingHom.comp_apply, hl, hbase']; rfl
    · intro u b
      rw [RingHom.comp_apply, hbase', hl, ← hcomm]; rfl
    · exact ⟨fun y ↦ hcf (l y), fun y ↦ (semilinear_continuous γ l hl).comp (hcf y)⟩
    · intro y
      simp only [hf1, RingHom.comp_apply, RingHom.id_apply]
  rw [nhds_prod_eq] at he
  obtain ⟨s₁, hs₁, s₂, hs₂, hh⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨V, hVU, hV⟩ := smaller_open_subgroup (inter_mem (inter_mem hs₁ hs₂) hcomm')
  let i := Subgroup.inclusion hVU
  refine ⟨V, fun v ↦ f (i v), fun v ↦ hbase' (i v), ?_, ?_, ?_, ?_⟩
  · change f (i 1) = RingHom.id P
    rw [map_one, hf1]
  · intro u v
    apply RingHom.ext
    intro y
    change f (i (u * v)) y = f (i v) (f (i u) y)
    rw [map_mul]
    exact @hh (i u, i v) ⟨(hV u).1.1, (hV v).1.2⟩ y
  · intro u
    exact RingHom.ext (hV u).2
  · intro y
    exact (hcf y).comp (continuous_subtypeVal.subtype_mk _)

end LocalAction

section HenselComparison

open Algebra.TensorProduct

private theorem hensel_comparison {R S : Type u} [CommRing R] [CommRing S]
    (r : R →+* S) (hr : Function.Surjective r) (hh : HenselianPair R (RingHom.ker r))
    (P Q : CommAlgCat.FiniteEtale.{u} R) :
    letI := r.toAlgebra
    ∀ (b : S ⊗[R] P.obj ≃ₐ[S] S ⊗[R] Q.obj), ∃ e : P.obj ≃ₐ[R] Q.obj,
      ∀ x, b (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] e x := by
  let := r.toAlgebra
  intro b
  let I := RingHom.ker r
  let S₀ := R ⧸ I
  let e₀ := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hr
  let p := Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : P.obj ≃ₐ[R] P.obj)
  let q := Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : Q.obj ≃ₐ[R] Q.obj)
  let b' : S₀ ⊗[R] P.obj ≃ₐ[S₀] S₀ ⊗[R] Q.obj :=
    AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (p.trans ((b.restrictScalars R).trans q.symm))
  let F := CommAlgCat.FiniteEtale.baseChange.{u,u,u} R S₀
  have : F.IsEquivalence := isEquivalence_baseChange_quotient R I hh
  let i : F.obj P ≅ F.obj Q := CommAlgCat.FiniteEtale.isoMk b'
  let j := F.preimageIso i
  let d := CommAlgCat.algEquivOfIso ((CommAlgCat.finiteEtale R).ι.mapIso j)
  refine ⟨d, fun x ↦ ?_⟩
  have he := F.map_preimage i.hom
  have hb' : b' (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] d x := by
    exact (DFunLike.congr_fun (congrArg (fun l : F.obj P ⟶ F.obj Q ↦ l.hom.hom) he) (1 ⊗ₜ[R] x)).symm.trans rfl
  have hq := congrArg q hb'
  change q (q.symm (b (p (1 ⊗ₜ[R] x)))) = q (1 ⊗ₜ[R] d x) at hq
  rw [AlgEquiv.apply_symm_apply] at hq
  simpa only [p, q, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq] using hq

end HenselComparison

private theorem hensel_comparison_ring {R S A B : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Module.Finite R A]
    [Module.Finite R B] [Algebra.Etale R A] [Algebra.Etale R B]
    (r : R →+* S) (hr : Function.Surjective r) (hh : HenselianPair R (RingHom.ker r)) :
    letI := r.toAlgebra
    ∀ b : S ⊗[R] A ≃ₐ[S] S ⊗[R] B, ∃ e : A ≃ₐ[R] B,
      ∀ x, b (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] e x := by
  let := r.toAlgebra
  intro b
  exact hensel_comparison r hr hh (CommAlgCat.FiniteEtale.of R A) (CommAlgCat.FiniteEtale.of R B) b


section
variable {R : Type u} [CommRing R] (J : Ideal R) (I : ℕ → Ideal R)

private def eventuallyIdeal {A : Type u} [CommRing A] (K : ℕ → Ideal A) : Ideal A where
  carrier := {x | ∀ᶠ n in atTop, x ∈ K n}
  zero_mem' := Filter.Eventually.of_forall fun _ ↦ Ideal.zero_mem _
  add_mem' hx hy := (hx.and hy).mono fun _ h ↦ Ideal.add_mem _ h.1 h.2
  smul_mem' a _ hx := hx.mono fun _ h ↦ Ideal.mul_mem_left _ a h

private theorem eventual_extension {A : Type u} [CommRing A] [Algebra R A]
    (hJ : ∀ x ∈ J, ∀ᶠ n in atTop, x ∈ I n)
    (x : A) (hx : x ∈ J.map (algebraMap R A)) :
    ∀ᶠ n in atTop, x ∈ (I n).map (algebraMap R A) := by
  suffices J.map (algebraMap R A) ≤ eventuallyIdeal (fun n ↦ (I n).map (algebraMap R A)) from this hx
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  exact (hJ r hr).mono fun n hn ↦ Ideal.mem_map_of_mem _ hn

private def factorAlg {A : Type u} [CommRing A] [Algebra R A] (K L : Ideal A) (h : K ≤ L) :
    (A ⧸ K) →ₐ[R] A ⧸ L :=
  { Ideal.Quotient.factor h with commutes' := fun _ ↦ rfl }

private theorem factorAlg_mk {A : Type u} [CommRing A] [Algebra R A] (K L : Ideal A) (h : K ≤ L) (x : A) :
    factorAlg (R := R) K L h (Ideal.Quotient.mk K x) = Ideal.Quotient.mk L x := by rfl

/-- Finite presentation spreads an isomorphism through a family of quotient stages
whose kernels are eventually cofinal on every finite subset of the limiting ideal. -/
private theorem spread_quotient_iso {P Q : Type u} [CommRing P] [CommRing Q] [Algebra R P] [Algebra R Q]
    [Algebra.FinitePresentation R P] [Algebra.FinitePresentation R Q]
    (hI : ∀ n, I n ≤ J) (hJ : ∀ x ∈ J, ∀ᶠ n in atTop, x ∈ I n)
    (e : (P ⧸ J.map (algebraMap R P)) ≃ₐ[R] (Q ⧸ J.map (algebraMap R Q))) :
    ∃ n, ∃ d : (P ⧸ (I n).map (algebraMap R P)) ≃ₐ[R] (Q ⧸ (I n).map (algebraMap R Q)),
      ∀ x : P, factorAlg (R := R) _ _ (Ideal.map_mono (hI n)) (d (Ideal.Quotient.mk _ x)) =
        e (Ideal.Quotient.mk _ x) := by
  let JP := J.map (algebraMap R P)
  let JQ := J.map (algebraMap R Q)
  let pJ := Ideal.Quotient.mkₐ R JP
  let qJ := Ideal.Quotient.mkₐ R JQ
  obtain ⟨m, p, hp, S, hS⟩ := Algebra.FinitePresentation.out (R := R) (A := P)
  obtain ⟨k, q, hq, T, hT⟩ := Algebra.FinitePresentation.out (R := R) (A := Q)
  choose b hb using fun i : Fin m ↦ Ideal.Quotient.mk_surjective (I := JQ) (e (pJ (p (MvPolynomial.X i))))
  choose a ha using fun i : Fin k ↦ Ideal.Quotient.mk_surjective (I := JP) (e.symm (qJ (q (MvPolynomial.X i))))
  let B : MvPolynomial (Fin m) R →ₐ[R] Q := MvPolynomial.aeval b
  let A : MvPolynomial (Fin k) R →ₐ[R] P := MvPolynomial.aeval a
  have hpq : qJ.comp B = e.toAlgHom.comp (pJ.comp p) := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hb i
  have hqp : pJ.comp A = e.symm.toAlgHom.comp (qJ.comp q) := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact ha i
  have hBP (x) (hx : x ∈ (S : Set _)) : B x ∈ JQ := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hpx : p x = 0 := show x ∈ RingHom.ker p.toRingHom from hS ▸ Ideal.subset_span hx
    exact (AlgHom.congr_fun hpq x).trans (by simp only [AlgHom.comp_apply, hpx, map_zero])
  have hAQ (x) (hx : x ∈ (T : Set _)) : A x ∈ JP := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hqx : q x = 0 := show x ∈ RingHom.ker q.toRingHom from hT ▸ Ideal.subset_span hx
    exact (AlgHom.congr_fun hqp x).trans (by simp only [AlgHom.comp_apply, hqx, map_zero])
  choose w hw using fun i ↦ hq (b i)
  choose v hv using fun i ↦ hp (a i)
  have hAp (i : Fin m) : A (w i) - p (MvPolynomial.X i) ∈ JP := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    change pJ (A (w i)) = pJ (p (MvPolynomial.X i))
    exact (AlgHom.congr_fun hqp (w i)).trans (by
      change e.symm (qJ (q (w i))) = _
      rw [hw]
      exact (congrArg e.symm (hb i)).trans (e.symm_apply_apply _))
  have hBq (i : Fin k) : B (v i) - q (MvPolynomial.X i) ∈ JQ := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    change qJ (B (v i)) = qJ (q (MvPolynomial.X i))
    exact (AlgHom.congr_fun hpq (v i)).trans (by
      change e (pJ (p (v i))) = _
      rw [hv]
      exact (congrArg e (ha i)).trans (e.apply_symm_apply _))
  have h1 := (eventually_all_finite S.finite_toSet).mpr (fun x hx ↦ eventual_extension J I hJ _ (hBP x hx))
  have h2 := (eventually_all_finite T.finite_toSet).mpr (fun x hx ↦ eventual_extension J I hJ _ (hAQ x hx))
  have h3 := eventually_all.mpr fun i ↦ eventual_extension J I hJ _ (hAp i)
  have h4 := eventually_all.mpr fun i ↦ eventual_extension J I hJ _ (hBq i)
  obtain ⟨n, hBPn, hAQn, hApn, hBqn⟩ := (h1.and (h2.and (h3.and h4))).exists
  let IP := (I n).map (algebraMap R P)
  let IQ := (I n).map (algebraMap R Q)
  let pI := Ideal.Quotient.mkₐ R IP
  let qI := Ideal.Quotient.mkₐ R IQ
  have hkB : RingHom.ker p.toRingHom ≤ RingHom.ker (qI.comp B).toRingHom := by
    rw [← hS]
    exact Ideal.span_le.mpr fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hBPn x hx)
  have hkA : RingHom.ker q.toRingHom ≤ RingHom.ker (pI.comp A).toRingHom := by
    rw [← hT]
    exact Ideal.span_le.mpr fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hAQn x hx)
  let f := AlgHom.liftOfSurjective p hp (qI.comp B) hkB
  let g := AlgHom.liftOfSurjective q hq (pI.comp A) hkA
  have hf : IP ≤ RingHom.ker f.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change f (algebraMap R P r) = 0
    exact (f.commutes r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
  have hg : IQ ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change g (algebraMap R Q r) = 0
    exact (g.commutes r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
  let f' := AlgHom.liftOfSurjective pI (Ideal.Quotient.mkₐ_surjective R IP) f
    (fun _ hx ↦ hf (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  let g' := AlgHom.liftOfSurjective qI (Ideal.Quotient.mkₐ_surjective R IQ) g
    (fun _ hx ↦ hg (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  have hgf : g'.comp f' = AlgHom.id R (P ⧸ IP) := by
    have hgen : (g'.comp f').comp (pI.comp p) = pI.comp p := MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, f', g', AlgHom.liftOfSurjective_apply, f, B,
        MvPolynomial.aeval_X]
      rw [← hw i]
      change g (q (w i)) = pI (p (MvPolynomial.X i))
      simp only [g, AlgHom.liftOfSurjective_apply, AlgHom.comp_apply]
      exact sub_eq_zero.mp ((pI.toRingHom.map_sub _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hApn i)))
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mkₐ_surjective R IP) x
    obtain ⟨z, rfl⟩ := hp y
    exact AlgHom.congr_fun hgen z
  have hfg : f'.comp g' = AlgHom.id R (Q ⧸ IQ) := by
    have hgen : (f'.comp g').comp (qI.comp q) = qI.comp q := MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, f', g', AlgHom.liftOfSurjective_apply, g, A,
        MvPolynomial.aeval_X]
      rw [← hv i]
      change f (p (v i)) = qI (q (MvPolynomial.X i))
      simp only [f, AlgHom.liftOfSurjective_apply, AlgHom.comp_apply]
      exact sub_eq_zero.mp ((qI.toRingHom.map_sub _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hBqn i)))
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (Ideal.Quotient.mkₐ_surjective R IQ) x
    obtain ⟨z, rfl⟩ := hq y
    exact AlgHom.congr_fun hgen z
  refine ⟨n, AlgEquiv.ofAlgHom f' g' hfg hgf, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hp x
  change factorAlg IQ JQ (Ideal.map_mono (hI n)) (f' (pI (p z))) = e (pJ (p z))
  simp only [f', AlgHom.liftOfSurjective_apply, f, AlgHom.comp_apply]
  exact (factorAlg_mk IQ JQ (Ideal.map_mono (hI n)) (B z)).trans (AlgHom.congr_fun hpq z)

end

section QuotientHensel

open Algebra.TensorProduct

private def quotient_baseChange {R S P : Type u} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R P] (r : R →+* S) (hr : Function.Surjective r) :
    letI := r.toAlgebra
    (P ⧸ (RingHom.ker r).map (algebraMap R P)) ≃ₐ[R] S ⊗[R] P := by
  let := r.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hr
  exact ((quotIdealMapEquivQuotTensor P (RingHom.ker r)).restrictScalars R).trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : P ≃ₐ[R] P))

private theorem quotient_baseChange_mk {R S P : Type u} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R P] (r : R →+* S) (hr : Function.Surjective r) (x : P) :
    letI := r.toAlgebra
    quotient_baseChange r hr (Ideal.Quotient.mk ((RingHom.ker r).map (algebraMap R P)) x) = 1 ⊗ₜ[R] x := by
  let := r.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hr
  exact (congrArg (Algebra.TensorProduct.congr e (AlgEquiv.refl : P ≃ₐ[R] P))
    (quotIdealMapEquivQuotTensor_mk P (RingHom.ker r) x)).trans
    ((Algebra.TensorProduct.map_tmul e.toAlgHom (AlgEquiv.refl : P ≃ₐ[R] P).toAlgHom 1 x).trans
      (congrArg (· ⊗ₜ[R] x) (map_one e)))

private theorem hensel_quotient_comparison {S G R : Type u} [CommRing S] [CommRing G] [CommRing R]
    (q : S →+* G) (hq : Function.Surjective q) (r : G →+* R) (hr : Function.Surjective r)
    (hh : HenselianPair G (RingHom.ker r))
    {A B : Type u} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    [Module.Finite S A] [Module.Finite S B] [Algebra.Etale S A] [Algebra.Etale S B]
    (e : (A ⧸ (RingHom.ker (r.comp q)).map (algebraMap S A)) ≃ₐ[S]
      (B ⧸ (RingHom.ker (r.comp q)).map (algebraMap S B))) :
    ∃ d : (A ⧸ (RingHom.ker q).map (algebraMap S A)) ≃ₐ[S]
      (B ⧸ (RingHom.ker q).map (algebraMap S B)),
      ∀ x : A,
        factorAlg (R := S) _ _ (Ideal.map_mono (show RingHom.ker q ≤ RingHom.ker (r.comp q) from
          fun z hz ↦ (RingHom.comp_apply r q z).trans ((congrArg r hz).trans (map_zero r))))
          (d (Ideal.Quotient.mk _ x)) = e (Ideal.Quotient.mk _ x) := by
  let s := r.comp q
  let := q.toAlgebra
  let := r.toAlgebra
  let := s.toAlgebra
  have : IsScalarTower S G R := .of_algebraMap_eq fun _ ↦ rfl
  have hs : Function.Surjective s := hr.comp hq
  let p0 := quotient_baseChange (P := A) s hs
  let q0 := quotient_baseChange (P := B) s hs
  let b0 := AlgEquiv.extendScalarsOfSurjective hs (p0.symm.trans (e.trans q0))
  let cp := cancelBaseChange S G R R A
  let cq := cancelBaseChange S G R R B
  let b := cp.trans (b0.trans cq.symm)
  obtain ⟨g, hg⟩ := hensel_comparison_ring (A := G ⊗[S] A) (B := G ⊗[S] B) r hr hh b
  let pG := quotient_baseChange (P := A) q hq
  let qG := quotient_baseChange (P := B) q hq
  let d := pG.trans ((g.restrictScalars S).trans qG.symm)
  let fQ := factorAlg (R := S) ((RingHom.ker q).map (algebraMap S B))
    ((RingHom.ker s).map (algebraMap S B)) (Ideal.map_mono (show RingHom.ker q ≤ RingHom.ker s from
      fun z hz ↦ (RingHom.comp_apply r q z).trans ((congrArg r hz).trans (map_zero r))))
  have hval (z : B ⧸ (RingHom.ker q).map (algebraMap S B)) :
      q0 (fQ z) = cq (1 ⊗ₜ[G] qG z) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    change quotient_baseChange s hs (factorAlg _ _ _ (Ideal.Quotient.mk _ y)) =
      cq (1 ⊗ₜ[G] quotient_baseChange q hq (Ideal.Quotient.mk _ y))
    rw [factorAlg_mk, quotient_baseChange_mk, quotient_baseChange_mk, cancelBaseChange_tmul,
      Algebra.smul_def, mul_one, map_one]
  refine ⟨d, fun x ↦ ?_⟩
  have hdx : qG (d (Ideal.Quotient.mk _ x)) = g (1 ⊗ₜ[S] x) := by
    change qG (qG.symm (g (pG (Ideal.Quotient.mk _ x)))) = _
    rw [AlgEquiv.apply_symm_apply, quotient_baseChange_mk]
  have hcp : cp (1 ⊗ₜ[G] (1 ⊗ₜ[S] x)) = 1 ⊗ₜ[S] x := by
    rw [cancelBaseChange_tmul, Algebra.smul_def, mul_one, map_one]
  have hb0 : b0 (1 ⊗ₜ[S] x) = q0 (e (Ideal.Quotient.mk _ x)) := by
    change q0 (e (p0.symm (1 ⊗ₜ[S] x))) = _
    rw [← quotient_baseChange_mk (P := A) s hs x, AlgEquiv.symm_apply_apply]
  have hgy := hg (1 ⊗ₜ[S] x)
  have hgy' := congrArg (fun z : R ⊗[G] (G ⊗[S] B) ↦ cq z) hgy
  simp only [b, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, hcp] at hgy'
  apply q0.injective
  calc
    _ = cq (1 ⊗ₜ[G] qG (d (Ideal.Quotient.mk _ x))) := hval _
    _ = cq (1 ⊗ₜ[G] g (1 ⊗ₜ[S] x)) := congrArg (fun z ↦ cq (1 ⊗ₜ[G] z)) hdx
    _ = b0 (1 ⊗ₜ[S] x) := hgy'.symm
    _ = _ := hb0

end QuotientHensel

section SpreadHensel

private theorem spread_hensel_quotient_iso {S G R : Type u} [CommRing S] [CommRing G] [CommRing R]
    (q : S →+* G) (hq : Function.Surjective q) (r : G →+* R) (hr : Function.Surjective r)
    (hh : HenselianPair G (RingHom.ker r))
    (P Q : CommAlgCat.FiniteEtale.{u} S)
    (I : ℕ → Ideal S) (hI : ∀ n, I n ≤ RingHom.ker q)
    (hJ : ∀ x ∈ RingHom.ker q, ∀ᶠ n in atTop, x ∈ I n)
    (hK : ∀ n, I n ≤ RingHom.ker (r.comp q))
    (e : (P.obj ⧸ (RingHom.ker (r.comp q)).map (algebraMap S P.obj)) ≃ₐ[S]
      (Q.obj ⧸ (RingHom.ker (r.comp q)).map (algebraMap S Q.obj))) :
    ∃ n, ∃ d : (P.obj ⧸ (I n).map (algebraMap S P.obj)) ≃ₐ[S]
      (Q.obj ⧸ (I n).map (algebraMap S Q.obj)), ∀ x : P.obj,
        Ideal.Quotient.factor (Ideal.map_mono (hK n)) (d (Ideal.Quotient.mk _ x)) =
          e (Ideal.Quotient.mk _ x) := by
  obtain ⟨g, hg⟩ := hensel_quotient_comparison q hq r hr hh (A := P.obj) (B := Q.obj) e
  obtain ⟨n, d, hd⟩ := spread_quotient_iso (RingHom.ker q) I hI hJ g
  let p := factorAlg (R := S) ((I n).map (algebraMap S Q.obj))
    ((RingHom.ker q).map (algebraMap S Q.obj)) (Ideal.map_mono (hI n))
  let t := factorAlg (R := S) ((RingHom.ker q).map (algebraMap S Q.obj))
    ((RingHom.ker (r.comp q)).map (algebraMap S Q.obj)) (Ideal.map_mono (show RingHom.ker q ≤
      RingHom.ker (r.comp q) from fun z hz ↦ (RingHom.comp_apply r q z).trans ((congrArg r hz).trans (map_zero r))))
  have he (z : Q.obj ⧸ (I n).map (algebraMap S Q.obj)) :
      Ideal.Quotient.factor (Ideal.map_mono (hK n)) z = t (p z) := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  exact ⟨n, d, fun x ↦ (he _).trans ((congrArg t (hd x)).trans (hg x))⟩

/-- Evaluation of continuous functions at a parameter. -/
@[expose] def functionsEval {R X : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace X] (p : X) : C(X,R) →+* R :=
  (Pi.evalRingHom (fun _ : X ↦ R) p).comp (FunLike.coeRingHom C(X,R))

/-- Restriction of continuous functions to a clopen subset is surjective. -/
theorem functionsRestrict_surjective {R X : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace X] {V : Set X} (hV : IsClopen V) :
    Function.Surjective (ContinuousMap.compRightAlgHom R R
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(V,X))).toRingHom := by
  classical
  intro f
  let k (x : X) : R := if h : x ∈ V then f ⟨x,h⟩ else 0
  have hk : Continuous k := by
    rw [continuous_iff_continuousAt]
    have hin : ContinuousOn k V := continuousOn_iff_continuous_domRestrict.mpr (by
      have h : V.domRestrict k = (f : V → R) := funext fun x ↦ dite_eq_left x.prop
      rw [h]
      exact f.continuous)
    have hout : ContinuousOn k Vᶜ := continuousOn_iff_continuous_domRestrict.mpr (by
      have h : (Vᶜ).domRestrict k = fun _ ↦ (0 : R) := funext fun x ↦ dite_eq_right x.prop
      rw [h]
      exact continuous_const)
    intro x
    by_cases h : x ∈ V
    · exact (hin x h).continuousAt (hV.isOpen.mem_nhds h)
    · exact (hout x h).continuousAt (hV.isClosed.isOpen_compl.mem_nhds h)
  exact ⟨⟨k,hk⟩, ContinuousMap.ext fun x ↦ dite_eq_left x.prop⟩

/-- Extend a normalized finite étale comparison over a cofinal family of
quotients by functions vanishing near the identity parameter. -/
theorem affine_quotient_iso_near {B X : Type u} [CommRing B] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (W : UniformTateTest B) (p : X) (P Q : CommAlgCat.FiniteEtale.{u} C(X,W.carrier))
    (I : ℕ → Ideal C(X,W.carrier))
    (hI : ∀ n (f : C(X,W.carrier)), f ∈ I n → ∀ᶠ x in 𝓝 p, f x = 0)
    (hJ : ∀ (f : C(X,W.carrier)), (∀ᶠ x in 𝓝 p, f x = 0) → ∀ᶠ n in atTop, f ∈ I n)
    (hK : ∀ n, I n ≤ RingHom.ker (functionsEval (R := W.carrier) p))
    (e : (P.obj ⧸ (RingHom.ker (functionsEval (R := W.carrier) p)).map (algebraMap C(X,W.carrier) P.obj))
      ≃ₐ[C(X,W.carrier)]
      (Q.obj ⧸ (RingHom.ker (functionsEval (R := W.carrier) p)).map (algebraMap C(X,W.carrier) Q.obj))) :
    ∃ n, ∃ d : (P.obj ⧸ (I n).map (algebraMap C(X,W.carrier) P.obj)) ≃ₐ[C(X,W.carrier)]
      (Q.obj ⧸ (I n).map (algebraMap C(X,W.carrier) Q.obj)), ∀ x : P.obj,
        Ideal.Quotient.factor (Ideal.map_mono (hK n)) (d (Ideal.Quotient.mk _ x)) = e (Ideal.Quotient.mk _ x) := by
  let J := germIdeal (A := W.carrier) p
  let q := Ideal.Quotient.mk J
  let r : C(X,W.carrier) ⧸ J →+* W.carrier := germEval p
  have hq := Ideal.Quotient.mk_surjective (I := J)
  have hr : Function.Surjective r := fun x ↦ ⟨q (ContinuousMap.const X x), rfl⟩
  have hqker : RingHom.ker q = J := Ideal.mk_ker
  have hI' (n : ℕ) : I n ≤ RingHom.ker q := by
    rw [hqker]
    exact fun f hf ↦ (mem_germIdeal p f).mpr (hI n f hf)
  have hJ' (f) (hf : f ∈ RingHom.ker q) : ∀ᶠ n in atTop, f ∈ I n :=
    hJ f ((mem_germIdeal p f).mp (show f ∈ J from hqker ▸ hf))
  exact spread_hensel_quotient_iso q hq r hr (test_germ_henselian p W) P Q I hI' hJ' hK e

end SpreadHensel

/-- A cartesian pullback along a surjective base map is the corresponding
quotient of the source algebra. -/
theorem cartesian_quotient {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra S B]
    (r : R →+* S) (hr : Function.Surjective r) (f : A →+* B)
    (hf : letI := r.toAlgebra; ∃ e : S ⊗[R] A ≃ₐ[S] B, ∀ x, e (1 ⊗ₜ x) = f x) :
    letI : Algebra R B := ((algebraMap S B).comp r).toAlgebra
    ∃ e : (A ⧸ (RingHom.ker r).map (algebraMap R A)) ≃ₐ[R] B,
      ∀ x, e (Ideal.Quotient.mk _ x) = f x := by
  let := r.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp r).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, he⟩ := hf
  exact ⟨(quotient_baseChange r hr).trans (e.restrictScalars R), fun x ↦
    (congrArg e (quotient_baseChange_mk r hr x)).trans (he x)⟩

end Masullo.PartIV.Chapter1.IntermediateQuotient
