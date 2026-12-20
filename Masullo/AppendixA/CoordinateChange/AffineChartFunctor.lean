module

public import Masullo.AppendixA.CoordinateChange.ParameterLifts
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Masullo.AppendixA.CoordinateChange.AffineChartFunctor_Imports

/-! Complete, Appendix A.

ADI v1, §§3.4–3.5. The category of affine charts has all underlying
algebra maps, including identity maps between different charts. -/

public section
noncomputable section
namespace Masullo.ADI
open CategoryTheory CochainComplex
open Masullo.ADII (h)
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

namespace FramedPresentation

section AdjoinHelpers
open MvPolynomial RingTheory.Sequence
variable {k n : ℕ}

/-- Collect the last block of variables over the polynomial ring in the first block. -/
private def acf320_split (k n : ℕ) : P[k+n] ≃ₐ[S] MvPolynomial (Fin n) P[k] :=
  (renameEquiv S (finSumFinEquiv.symm.trans (Equiv.sumComm _ _))).trans
    (sumAlgEquiv S (Fin n) (Fin k))

private theorem acf320_split_left (p : P[k]) : acf320_split k n (Graph.left k n p) = C p := by
  have e : (acf320_split k n).toAlgHom.comp (Graph.left k n) =
      IsScalarTower.toAlgHom S P[k] (MvPolynomial (Fin n) P[k]) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [acf320_split, Graph.left, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.trans_apply, rename_X, renameEquiv_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl, sumAlgEquiv_X_inr,
      IsScalarTower.coe_toAlgHom', algebraMap_eq]
  exact AlgHom.congr_fun e p

private theorem acf320_split_right (i : Fin n) : acf320_split k n (X (Fin.natAdd k i)) = X i := by
  simp only [acf320_split, AlgEquiv.trans_apply, rename_X, renameEquiv_apply, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr, sumAlgEquiv_X_inl]

/-- Translation of the variables of a polynomial ring by constants. -/
private def acf320_translate {Q : Type*} [CommRing Q] (c : Fin n → Q) :
    MvPolynomial (Fin n) Q ≃ₐ[Q] MvPolynomial (Fin n) Q :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_sub, aeval_X, ← algebraMap_eq, AlgHom.commutes,
        add_sub_cancel_right, AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, map_add, aeval_X, ← algebraMap_eq, AlgHom.commutes,
        sub_add_cancel, AlgHom.id_apply])

private theorem acf320_translate_apply {Q : Type*} [CommRing Q] (c : Fin n → Q) (i : Fin n) :
    acf320_translate c (X i - C (c i)) = X i := by
  rw [map_sub, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
  change aeval (fun i ↦ X i + C (c i)) (X i) - C (c i) = X i
  rw [aeval_X, add_sub_cancel_right]

/-- After translating the new variables, every graph equation becomes a variable. -/
private def acf320_frame (c : Fin n → P[k]) : P[k+n] ≃+* MvPolynomial (Fin n) P[k] :=
  (acf320_split k n).toRingEquiv.trans (acf320_translate c).toRingEquiv

private theorem acf320_frame_left (c : Fin n → P[k]) (p : P[k]) :
    acf320_frame c (Graph.left k n p) = C p := by
  change acf320_translate c (acf320_split k n (Graph.left k n p)) = C p
  rw [acf320_split_left, ← algebraMap_eq, AlgEquiv.commutes]

private theorem acf320_frame_equation (c : Fin n → P[k]) (i : Fin n) :
    acf320_frame c (Graph.equation c i) = X i := by
  change acf320_translate c (acf320_split k n (Graph.equation c i)) = X i
  rw [Graph.equation, map_sub, acf320_split_right, acf320_split_left, acf320_translate_apply]

/-- Over any coefficient ring, a weakly regular sequence of constants followed by the
variables is weakly regular. -/
private theorem acf320_constants_variables {Q : Type*} [CommRing Q] (L : List Q)
    (hL : IsWeaklyRegular Q L) :
    IsWeaklyRegular (MvPolynomial (Fin n) Q)
      (L.map C ++ List.ofFn (X : Fin n → MvPolynomial (Fin n) Q)) := by
  let I := Ideal.ofList L
  let m : MvPolynomial (Fin n) Q →+* MvPolynomial (Fin n) (Q ⧸ I) := map (Ideal.Quotient.mk I)
  have hm : Function.Surjective m := map_surjective _ Ideal.Quotient.mk_surjective
  have hker : (Ideal.ofList (L.map (C (σ := Fin n))) • ⊤ : Ideal (MvPolynomial (Fin n) Q)) =
      RingHom.ker m := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, MvPolynomial.ker_map, Ideal.mk_ker]
    exact (Ideal.map_ofList C L).symm
  rw [isWeaklyRegular_append_iff]
  refine ⟨hL.of_flat («S» := MvPolynomial (Fin n) Q), ?_⟩
  let e := (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hm)
  have hX := isWeaklyRegular_map_X (R := Q ⧸ I) (List.finRange n) (List.nodup_finRange n)
  rw [← List.ofFn_eq_map] at hX
  refine (e.toAddEquiv.isWeaklyRegular_congr
    (bs := List.ofFn (X : Fin n → MvPolynomial (Fin n) (Q ⧸ I))) ?_).mpr hX
  refine List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn]) fun i hi hj x ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change m (X _ * p) = X _ * m p
  rw [map_mul]
  exact congrArg (· * m p) (map_X _ _)

/-- Old equations followed by graph equations of fresh variables stay weakly regular. -/
private theorem acf320_weaklyRegular (L : List P[k]) (hL : IsWeaklyRegular P[k] L)
    (c : Fin n → P[k]) :
    IsWeaklyRegular P[k+n] (L.map (Graph.left k n) ++ List.ofFn (Graph.equation c)) := by
  have hr := acf320_constants_variables (n := n) L hL
  have he : L.map C ++ List.ofFn (X : Fin n → MvPolynomial (Fin n) P[k]) =
      (L.map (Graph.left k n) ++ List.ofFn (Graph.equation c)).map (acf320_frame c) := by
    rw [List.map_append, List.map_map, List.map_ofFn]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun p _ ↦ (acf320_frame_left c p).symm)
      (congrArg List.ofFn (funext fun i ↦ (acf320_frame_equation c i).symm))
  rw [he] at hr
  exact ((acf320_frame c).toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun r _ x ↦ map_mul (acf320_frame c) r x))).mpr hr

/-- The evaluation of the fresh variables has the expected kernel. -/
private theorem acf320_ker {R : Type*} [CommRing R] [Algebra S R] (ε : P[k] →ₐ[S] R)
    {m : ℕ} (f : Fin m → P[k]) (hf : Ideal.span (Set.range f) = RingHom.ker ε.toRingHom)
    (c : Fin n → P[k]) :
    Ideal.span (Set.range (Fin.append (Graph.left k n ∘ f) (Graph.equation c))) =
      RingHom.ker (ε.comp (Graph.augment c)).toRingHom := by
  have hl (p : P[k]) : Graph.augment c (Graph.left k n p) = p :=
    AlgHom.congr_fun (Graph.augment_factors c).1 p
  have hg : Ideal.span (Set.range (Graph.equation c)) = RingHom.ker (Graph.augment c).toRingHom :=
    (Graph.ker_augment c).symm
  have hr : Set.range (Fin.append (Graph.left k n ∘ f) (Graph.equation c)) =
      Graph.left k n '' Set.range f ∪ Set.range (Graph.equation c) := by
    rw [← Set.range_comp]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · exact Or.inl ⟨i, (Fin.append_left _ _ i).symm⟩
      · exact Or.inr ⟨i, (Fin.append_right _ _ i).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd n i, Fin.append_left _ _ i⟩
      · exact ⟨Fin.natAdd m i, Fin.append_right _ _ i⟩
  rw [hr, Ideal.span_union, hg]
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) fun p hp ↦ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change ε (Graph.augment c (Graph.left k n (f i))) = 0
      rw [hl]
      exact RingHom.mem_ker.mp (hf ▸ Ideal.subset_span (Set.mem_range_self i))
    · change ε (Graph.augment c p) = 0
      rw [show Graph.augment c p = 0 from hp, map_zero]
  · intro p hp
    have h1 : Graph.left k n (Graph.augment c p) ∈
        Ideal.span (Graph.left k n '' Set.range f) := by
      have h0 : Graph.augment c p ∈ Ideal.span (Set.range f) := hf ▸ hp
      have := Ideal.mem_map_of_mem (Graph.left k n) h0
      rwa [Ideal.map_span] at this
    have h2 : p - Graph.left k n (Graph.augment c p) ∈ RingHom.ker (Graph.augment c).toRingHom := by
      change Graph.augment c (p - Graph.left k n (Graph.augment c p)) = 0
      rw [map_sub, hl, sub_self]
    exact add_sub_cancel (Graph.left k n (Graph.augment c p)) p ▸
      Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)

variable {R : Type*} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (U : FramedPresentation g) (c : Fin n → P[U.vars])

/-- The presentation with fresh variables `Z_i` and appended equations `Z_i - c_i`. -/
private def acf320_data : Presentation P[U.vars+n] R where
  lambda := (toric_polynomial (Fin (U.vars+n))).choose
  special := (toric_polynomial (Fin (U.vars+n))).choose_spec.1
  adams_q := fun _ hk ↦ (toric_polynomial (Fin (U.vars+n))).choose_spec.2.1.adams_eq_pow hk
  flat := inferInstance
  finiteType := inferInstance
  smooth := U.data.smooth
  ε := U.data.ε.comp (Graph.augment c)
  onto := fun y ↦ by
    obtain ⟨p, rfl⟩ := U.data.onto y
    exact ⟨Graph.left U.vars n p,
      congrArg U.data.ε (AlgHom.congr_fun (Graph.augment_factors c).1 p)⟩
  arity := U.data.arity + n
  equation := Fin.append (Graph.left U.vars n ∘ U.data.equation) (Graph.equation c)
  generates := acf320_ker U.data.ε U.data.equation U.data.generates c

private theorem acf320_data_equation : List.ofFn (acf320_data U c).equation =
    (List.ofFn U.data.equation).map (Graph.left U.vars n) ++ List.ofFn (Graph.equation c) := by
  rw [List.map_ofFn]
  exact List.ofFn_fin_append _ _

private theorem acf320_data_left :
    (acf320_data U c).ε.comp (Graph.left U.vars n) = U.data.ε := by
  change (U.data.ε.comp (Graph.augment c)).comp (Graph.left U.vars n) = U.data.ε
  rw [AlgHom.comp_assoc, (Graph.augment_factors c).1, AlgHom.comp_id]

private theorem acf320_data_fresh (i : Fin n) :
    (acf320_data U c).ε (X (Fin.natAdd U.vars i)) = U.data.ε (c i) := by
  change U.data.ε (Graph.augment c (X (Fin.natAdd U.vars i))) = U.data.ε (c i)
  rw [Graph.augment, aeval_X, Fin.addCases_right]

private theorem acf320_data_regular : (acf320_data U c).RegularEquations := by
  rw [Presentation.RegularEquations]
  constructor
  · rw [acf320_data_equation]
    exact acf320_weaklyRegular _ U.regular.toIsWeaklyRegular c
  · have hU := U.regular.top_ne_smul
    rw [Ideal.smul_eq_mul, Ideal.mul_top, show Ideal.ofList (List.ofFn U.data.equation) =
      Ideal.span (Set.range U.data.equation) by simp only [Ideal.ofList, List.mem_ofFn, Set.range],
      U.data.generates] at hU
    rw [Ideal.smul_eq_mul, Ideal.mul_top, show Ideal.ofList (List.ofFn (acf320_data U c).equation) =
      Ideal.span (Set.range (acf320_data U c).equation) by
        simp only [Ideal.ofList, List.mem_ofFn, Set.range], (acf320_data U c).generates]
    intro h
    refine hU (((Ideal.eq_top_iff_one _).mpr ?_).symm)
    have h1 : (1 : P[U.vars+n]) ∈ RingHom.ker (acf320_data U c).ε.toRingHom := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1 ⊢
    exact h1

/-- The old auxiliary variables followed by the fresh ones. -/
private def acf320_index (n : ℕ) : Fin (U.data.arity + n) → Fin (U.vars + n) :=
  Fin.append (fun i ↦ Fin.castAdd n (U.auxiliary i).val) (Fin.natAdd U.vars)

private theorem acf320_index_left (i : Fin U.data.arity) :
    acf320_index U n (Fin.castAdd n i) = Fin.castAdd n (U.auxiliary i).val :=
  Fin.append_left _ _ i

private theorem acf320_index_right (i : Fin n) :
    acf320_index U n (Fin.natAdd U.data.arity i) = Fin.natAdd U.vars i :=
  Fin.append_right _ _ i

private theorem acf320_castAdd_ne (i : Fin k) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd k j := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem acf320_index_bijective : ∃ H : ∀ i, acf320_index U n i ∉
      Set.range (U.coord.trans (Fin.castAddEmb n)),
    Function.Bijective fun i ↦
      (⟨acf320_index U n i, H i⟩ : {j // j ∉ Set.range (U.coord.trans (Fin.castAddEmb n))}) := by
  refine ⟨fun i ↦ ?_, fun i j e ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [acf320_index_left]
      rintro ⟨a, ha⟩
      exact (U.auxiliary i).property ⟨a, Fin.castAdd_injective _ _ ha⟩
    · rw [acf320_index_right]
      rintro ⟨a, ha⟩
      exact acf320_castAdd_ne _ _ ha
  · replace e : acf320_index U n i = acf320_index U n j := congrArg Subtype.val e
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [acf320_index_left, acf320_index_left] at e
        exact congrArg _ (U.auxiliary.injective (Subtype.ext (Fin.castAdd_injective _ _ e)))
      | right j =>
        rw [acf320_index_left, acf320_index_right] at e
        exact (acf320_castAdd_ne _ _ e).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [acf320_index_left, acf320_index_right] at e
        exact (acf320_castAdd_ne _ _ e.symm).elim
      | right j =>
        rw [acf320_index_right, acf320_index_right] at e
        exact congrArg _ (Fin.natAdd_injective _ _ e)
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left j =>
      have hj' : j ∉ Set.range U.coord := by
        rintro ⟨a, rfl⟩
        exact hj ⟨a, rfl⟩
      refine ⟨Fin.castAdd n (U.auxiliary.symm ⟨j, hj'⟩), Subtype.ext ?_⟩
      exact (acf320_index_left U _).trans (by rw [Equiv.apply_symm_apply])
    | right j => exact ⟨Fin.natAdd _ j, Subtype.ext (acf320_index_right U j)⟩

private def acf320_auxiliary (n : ℕ) : Fin (U.data.arity + n) ≃
    {j : Fin (U.vars+n) // j ∉ Set.range (U.coord.trans (Fin.castAddEmb n))} :=
  Equiv.ofBijective _ (acf320_index_bijective U).choose_spec

private theorem acf320_auxiliary_val (i : Fin (U.data.arity + n)) :
    (acf320_auxiliary U n i).val = acf320_index U n i := rfl

private theorem acf320_pderiv_left (i : Fin k) (p : P[k]) :
    pderiv (Fin.castAdd n i) (Graph.left k n p) = Graph.left k n (pderiv i p) :=
  pderiv_rename (Fin.castAdd_injective k n) i p

private theorem acf320_pderiv_left_fresh (i : Fin n) (p : P[k]) :
    pderiv (Fin.natAdd k i) (Graph.left k n p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
  exact acf320_castAdd_ne _ _ hj

private theorem acf320_jacobian : IsUnit (Matrix.of fun i j : Fin (U.data.arity + n) ↦
    (acf320_data U c).ε
      (pderiv (acf320_auxiliary U n j).val ((acf320_data U c).equation i))).det := by
  have hl (p : P[U.vars]) : (acf320_data U c).ε (Graph.left U.vars n p) = U.data.ε p :=
    AlgHom.congr_fun (acf320_data_left U c) p
  have he₁ (i : Fin U.data.arity) : (acf320_data U c).equation (Fin.castAdd n i) =
      Graph.left U.vars n (U.data.equation i) := Fin.append_left _ _ i
  have he₂ (i : Fin n) : (acf320_data U c).equation (Fin.natAdd U.data.arity i) =
      Graph.equation c i := Fin.append_right _ _ i
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  refine Eq.mpr (congrArg (fun M : Matrix _ _ R ↦ IsUnit M.det)
    (show _ = Matrix.fromBlocks (Matrix.of fun i j : Fin U.data.arity ↦
        U.data.ε (pderiv (U.auxiliary j).val (U.data.equation i))) 0
      (Matrix.of fun (i : Fin n) (j : Fin U.data.arity) ↦ (acf320_data U c).ε
        (pderiv (Fin.castAdd n (U.auxiliary j).val) (Graph.equation c i))) 1 from ?_)) ?_
  · ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₁₁, acf320_auxiliary_val, acf320_index_left, he₁,
        acf320_pderiv_left, hl]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂, acf320_auxiliary_val,
        acf320_index_right, he₁, acf320_pderiv_left_fresh, map_zero, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₁, acf320_auxiliary_val,
        acf320_index_left, he₂]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₂, acf320_auxiliary_val, acf320_index_right, he₂, Graph.equation,
        map_sub, acf320_pderiv_left_fresh, sub_zero]
      by_cases hij : i = j
      · rw [hij, pderiv_X_self, map_one, Matrix.one_apply_eq]
      · rw [pderiv_X_of_ne fun e ↦ hij (Fin.natAdd_injective _ _ e), map_zero,
          Matrix.one_apply_ne hij]
  · rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact U.jacobian

/-- The enlarged presentation keeps the old frame and adds the fresh variables to the
auxiliary block. -/
private def acf320_framed : FramedPresentation g where
  toPolynomialPresentation :=
    ⟨U.vars+n, acf320_data U c, (toric_polynomial (Fin (U.vars+n))).choose_spec.2.2⟩
  coord := U.coord.trans (Fin.castAddEmb n)
  auxiliary := acf320_auxiliary U n
  extendsChart := by
    rw [← U.extendsChart, ← acf320_data_left U c, AlgHom.comp_assoc, Graph.left,
      rename_comp_rename]
    rfl
  regular := acf320_data_regular U c
  jacobian := acf320_jacobian U c

end AdjoinHelpers

variable {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    {d e : ℕ} {g : Chart S R d} {g' : Chart S R' e}
    (T : FramedPresentation g) (U : FramedPresentation g') (φ : R →ₐ[S] R')

/-- Paper: Complete Lemma A.3.4.5, p. 487. Fresh parameters lift all source variables, also
for the compatible lifts of Definition 3.4.17 (p. 32). With the optional last variable the appended list ends in U−1. Omitting it
gives the graph presentation of Definition 3.4.7. -/
theorem adjoin_lift (a : Fin T.vars → P[U.vars])
    (_ha : ∀ j, U.data.ε (a j) = φ (T.data.ε (MvPolynomial.X j))) (extra : Bool) :
    let n := T.vars + extra.toNat
    let ins := Graph.left U.vars n
    let fresh := fun j : Fin T.vars ↦ Fin.natAdd U.vars (Fin.castAdd extra.toNat j)
    let added := List.ofFn fun j ↦ MvPolynomial.X (fresh j) - ins (a j)
    let last := List.ofFn fun j : Fin extra.toNat ↦
      MvPolynomial.X (Fin.natAdd U.vars (Fin.natAdd T.vars j)) - 1
    ∃ (W : Presentation P[U.vars+n] R') (t : ∀ i : Fin (U.vars+n), W.lambda.IsLine (MvPolynomial.X i))
      (V : FramedPresentation g') (l : ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ)
      (u : ParameterLift U.toPolynomialPresentation V.toPolynomialPresentation (AlgHom.id S R')),
      W.ε.comp ins = U.data.ε ∧ List.ofFn W.equation = (List.ofFn U.data.equation).map ins ++ added ++ last ∧
      V.toPolynomialPresentation = ⟨U.vars+n,W,t⟩ ∧
      (∀ j, (l.vars j).val = (fresh j).val) ∧ (∀ i, (u.vars i).val = i.val) ∧
      (∀ i, (V.coord i).val = (U.coord i).val) := by
  intro n ins fresh added last
  let c : Fin n → P[U.vars] := Fin.append a fun _ ↦ 1
  have hfresh : Function.Injective fresh :=
    (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  let l : ParameterLift T.toPolynomialPresentation
      (acf320_framed U c).toPolynomialPresentation φ :=
    ⟨⟨fresh, hfresh⟩, MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, ← _ha j]
      refine (acf320_data_fresh U c (Fin.castAdd _ j)).trans ?_
      exact congrArg U.data.ε (Fin.append_left a _ j)⟩
  let u : ParameterLift U.toPolynomialPresentation
      (acf320_framed U c).toPolynomialPresentation (AlgHom.id S R') :=
    ⟨Fin.castAddEmb n, (acf320_data_left U c).trans (AlgHom.id_comp _).symm⟩
  refine ⟨acf320_data U c, (toric_polynomial (Fin (U.vars+n))).choose_spec.2.2,
    acf320_framed U c, l, u, acf320_data_left U c, ?_, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [acf320_data_equation, List.append_assoc]
  refine congrArg (_ ++ ·) ?_
  have hc : Graph.equation c = Fin.append (fun j ↦ MvPolynomial.X (fresh j) - ins (a j))
      (fun j : Fin extra.toNat ↦
        MvPolynomial.X (Fin.natAdd U.vars (Fin.natAdd T.vars j)) - 1) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, Graph.equation]
      exact congrArg (fun p ↦ MvPolynomial.X (fresh j) - ins p) (Fin.append_left a _ j)
    · rw [Fin.append_right, Graph.equation]
      exact congrArg (MvPolynomial.X (Fin.natAdd U.vars (Fin.natAdd T.vars j)) - ·)
        ((congrArg ins (Fin.append_right a _ j)).trans (map_one ins))
  rw [hc]
  exact List.ofFn_fin_append _ _

end FramedPresentation

/-- Paper: Complete Proposition A.3.4.19, p. 496. A smooth affine algebra together with a chosen chart. -/
structure AffineChart where
  ring : CommAlgCat.{0} S
  dim : ℕ
  chart : Chart S ring dim

namespace AffineChart
/-- Paper: Complete Proposition A.3.4.19, p. 496. Every S-algebra map is a morphism, regardless of its
effect on the chosen coordinates. -/
instance instCategoryAffineChart : Category AffineChart where
  Hom X Y := X.ring →ₐ[S] Y.ring
  id X := AlgHom.id S X.ring
  comp f g := g.comp f

/-- Paper: Complete Proposition A.3.4.3, p. 486. The object in D(Ŝ) represented by the chart's
completed Aomoto–Jackson complex. -/
@[expose] def object (X : AffineChart) := overHat.obj X.chart.complex

section SweepHelpers

private theorem sw_adic_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [Subsingleton M] : Subsingleton (AdicCompletion I M) :=
  ⟨fun _ _ ↦ AdicCompletion.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- A chart on the zero ring has zero completed complex. -/
private theorem sw_object_isZero (X : AffineChart) [Subsingleton X.ring] :
    Limits.IsZero X.object := by
  have hc : Limits.IsZero X.chart.complex := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i x
    have : Subsingleton (AdicCompletion (hIdeal X.ring) X.ring) := sw_adic_subsingleton _
    exact funext fun _ ↦ Subsingleton.elim _ _
  have : overHat.PreservesZeroMorphisms :=
    inferInstanceAs (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).PreservesZeroMorphisms)
  exact overHat.map_isZero hc

/-- Every framed presentation of the source lifts along `φ` into some framed
presentation of a nonzero target (Lemma 3.4.5 with no extra variable). -/
private theorem sw_exists_lift {X Y : AffineChart} [Nontrivial Y.ring] (φ : X.ring →ₐ[S] Y.ring)
    (T : FramedPresentation X.chart) : ∃ V : FramedPresentation Y.chart,
      Nonempty (ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ) := by
  obtain ⟨U, -⟩ := FramedPresentation.exists_of_chart Y.chart
  choose a ha using fun j : Fin T.vars ↦ U.data.onto (φ (T.data.ε (MvPolynomial.X j)))
  obtain ⟨-, -, V, l, -⟩ := FramedPresentation.adjoin_lift T U φ a ha false
  exact ⟨V, ⟨l⟩⟩

private theorem sw_exists_triple {X Y : AffineChart} [Nontrivial Y.ring] (φ : X.ring →ₐ[S] Y.ring) :
    ∃ (T : FramedPresentation X.chart) (V : FramedPresentation Y.chart),
      Nonempty (ParameterLift T.toPolynomialPresentation V.toPolynomialPresentation φ) := by
  have : Nontrivial X.ring := φ.toRingHom.domain_nontrivial
  obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart X.chart
  exact ⟨T, sw_exists_lift φ T⟩

/-- The translation `X₀ ↦ X₀ + 1` is an S-algebra automorphism of the line. -/
private theorem sw_translation_equiv :
    ∃ σ : P[1] ≃ₐ[S] P[1], σ (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 + 1)
    (MvPolynomial.aeval fun _ ↦ MvPolynomial.X 0 - 1) ?_ ?_, ?_⟩
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sub, map_one, MvPolynomial.aeval_X,
      AlgHom.id_apply, Fin.fin_one_eq_zero i, add_sub_cancel_right]
  · refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_one, MvPolynomial.aeval_X,
      AlgHom.id_apply, Fin.fin_one_eq_zero i, sub_add_cancel]
  · exact MvPolynomial.aeval_X _ _

private theorem sw_object_eq (X : AffineChart) : X.object = overHat.obj X.chart.complex := rfl

private theorem sw_line_complex :
    (⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩ : AffineChart).chart.complex =
      (Graph.identityChart 1).complex := rfl

end SweepHelpers

/-- Paper: Complete Lemma A.3.4.16, p. 495. The affine pullback is characterized by the formula for
every independently chosen pair of presentations and parameter lift. -/
theorem existsUnique_map {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) :
    ∃! f : X.object ⟶ Y.object, ∀ (T : FramedPresentation X.chart) (U : FramedPresentation Y.chart)
      (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ), f = T.pullback U l := by
  rcases subsingleton_or_nontrivial Y.ring with _ | _
  · have hz := sw_object_isZero Y
    exact ⟨0, fun _ _ _ ↦ hz.eq_of_tgt _ _, fun _ _ ↦ hz.eq_of_tgt _ _⟩
  · obtain ⟨T, V, ⟨l⟩⟩ := sw_exists_triple φ
    exact ⟨T.pullback V l, fun T' U' l' ↦ T.pullback_eq V T' U' l l', fun _ hf ↦ hf T V l⟩

/-- Paper: Complete Proposition A.3.4.19, p. 496. The pullback for an arbitrary map of algebras. -/
def map {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) : X.object ⟶ Y.object :=
  (existsUnique_map φ).exists.choose

/-- Paper: Complete Proposition A.3.4.6, p. 488. Evaluation of the chart map by any chosen parameter lift. -/
theorem map_of_lift {X Y : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (T : FramedPresentation X.chart)
    (U : FramedPresentation Y.chart) (l : ParameterLift T.toPolynomialPresentation U.toPolynomialPresentation φ) :
    map φ = T.pullback U l :=
  (existsUnique_map φ).exists.choose_spec T U l

/-- Paper: Complete Proposition A.3.4.19, p. 496. Identity in the chosen chart. -/
theorem map_id (X : AffineChart) : map (X := X) (Y := X) (AlgHom.id S X.ring) = 𝟙 X.object := by
  rcases subsingleton_or_nontrivial X.ring with _ | _
  · exact (sw_object_isZero X).eq_of_src _ _
  · obtain ⟨T, -⟩ := FramedPresentation.exists_of_chart X.chart
    obtain ⟨V, ⟨l⟩⟩ := sw_exists_lift (X := X) (AlgHom.id S X.ring) T
    rw [map_of_lift _ T V l]
    exact T.pullback_id V l

/-- Paper: Complete Proposition A.3.4.19, p. 496. Covariance in the S-algebra maps. -/
theorem map_comp {X Y Z : AffineChart} (φ : X.ring →ₐ[S] Y.ring) (ψ : Y.ring →ₐ[S] Z.ring) :
    map (X := X) (Y := Z) (ψ.comp φ) = map (X := X) (Y := Y) φ ≫ map (X := Y) (Y := Z) ψ := by
  rcases subsingleton_or_nontrivial Z.ring with _ | _
  · exact (sw_object_isZero Z).eq_of_tgt _ _
  · have : Nontrivial Y.ring := ψ.toRingHom.domain_nontrivial
    obtain ⟨T, U, ⟨l⟩⟩ := sw_exists_triple φ
    obtain ⟨V, ⟨m⟩⟩ := sw_exists_lift ψ U
    rw [map_of_lift _ T U l, map_of_lift _ U V m, map_of_lift _ T V (l.comp m)]
    exact T.pullback_comp U V l m

/-- Paper: Complete Proposition A.3.4.19, p. 496. Affine functor to the derived category over the completed base. -/
@[expose] def functor : AffineChart ⥤ DerivedCategory (ModuleCat.{0} Sh) where
  obj := object
  map {X Y} f := map (X := X) (Y := Y) f
  map_id := map_id
  map_comp {X Y Z} f g := map_comp (X := X) (Y := Y) (Z := Z) f g

/-- Paper: Complete Proposition A.3.4.3, p. 486. Coordinate transport is the pullback of the identity
of the underlying algebra, with different charts at its two ends. -/
@[expose] def change {R : CommAlgCat.{0} S} {d e : ℕ} (g : Chart S R d) (g' : Chart S R e) :=
  map (X := ⟨R,d,g⟩) (Y := ⟨R,e,g'⟩) (AlgHom.id S R)

/-- Paper: Complete Proposition A.3.4.3, p. 486. Coordinate transport is invertible in D(Ŝ). -/
theorem change_isIso {R : CommAlgCat.{0} S} {d e : ℕ} (g : Chart S R d) (g' : Chart S R e) :
    IsIso (change g g') :=
  ⟨⟨change g' g,
    (map_comp (X := ⟨R,d,g⟩) (Y := ⟨R,e,g'⟩) (Z := ⟨R,d,g⟩)
      (AlgHom.id S R) (AlgHom.id S R)).symm.trans
      (map_id ⟨R,d,g⟩),
    (map_comp (X := ⟨R,e,g'⟩) (Y := ⟨R,d,g⟩) (Z := ⟨R,e,g'⟩)
      (AlgHom.id S R) (AlgHom.id S R)).symm.trans
      (map_id ⟨R,e,g'⟩)⟩⟩

/-- Paper: Complete Proposition A.3.3.21, p. 482. Transport through a third chart agrees with direct transport. -/
theorem change_cocycle {R : CommAlgCat.{0} S} {a b c : ℕ}
    (g : Chart S R a) (g' : Chart S R b) (g'' : Chart S R c) :
    change g g' ≫ change g' g'' = change g g'' :=
  (map_comp (X := ⟨R,a,g⟩) (Y := ⟨R,b,g'⟩) (Z := ⟨R,c,g''⟩) (AlgHom.id S R) (AlgHom.id S R)).symm

/-- Paper: Complete Proposition A.3.4.10, p. 489. Independent changes of coordinates on the source
and target commute with pullback.

Forward proof: the manuscript proves A.3.4.10 for explicitly constructed lifts, before the
independence of lifts (Lemma A.3.4.16) and the composition law (Proposition A.3.4.19). The proof
here instead goes through `map_comp` and the uniqueness `existsUnique_map`, hence through
`FramedPresentation.pullback_eq` (A.3.4.16) in `Masullo.AppendixA.CoordinateChange.ParameterLifts`.
The cochain-level core of the manuscript's argument, which does not use `pullback_eq`, is
`ParameterLift.map_square` in that module. -/
theorem change_natural {R R' : CommAlgCat.{0} S} (φ : R →ₐ[S] R') {a b c d : ℕ}
    (g : Chart S R a) (g' : Chart S R b) (k : Chart S R' c) (k' : Chart S R' d) :
    map (X := ⟨R,a,g⟩) (Y := ⟨R',c,k⟩) φ ≫ change k k' =
      change g g' ≫ map (X := ⟨R,b,g'⟩) (Y := ⟨R',d,k'⟩) φ := by
  have h₁ := map_comp (X := ⟨R,a,g⟩) (Y := ⟨R',c,k⟩) (Z := ⟨R',d,k'⟩) φ (AlgHom.id S R')
  have h₂ := map_comp (X := ⟨R,a,g⟩) (Y := ⟨R,b,g'⟩) (Z := ⟨R',d,k'⟩) (AlgHom.id S R) φ
  rw [AlgHom.id_comp] at h₁
  rw [AlgHom.comp_id] at h₂
  exact h₁.symm.trans h₂

section SpecialReductionHelpers
/-- An additive map killing `h`-multiples is linear over `q ↦ 1`. -/
private theorem rf2A_semilinear {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module ℤ N]
    (p : M →+ N) (hp : ∀ x, p (h • x) = 0) (c : S) (x : M) :
    p (c • x) = (Polynomial.evalRingHom (1 : ℤ) c) • p x := by
  obtain ⟨y, hy⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := c) (a := (1 : ℤ))
  have hc : c = Polynomial.C (c.eval 1) + h * y := by
    rw [← sub_eq_iff_eq_add', hy]; rfl
  have h1 : c • x = (c.eval 1 : ℤ) • x + h • (y • x) := by
    conv_lhs => rw [hc]
    rw [add_smul, mul_smul, show Polynomial.C (c.eval 1) = ((c.eval 1 : ℤ) : S) from
      Polynomial.C_eq_intCast _, Int.cast_smul_eq_zsmul]
  rw [h1, map_add, hp, add_zero, map_zsmul, Polynomial.coe_evalRingHom]

private theorem rf2A_aug (c : Sh) (y : S) (hy : c.val 1 = Submodule.Quotient.mk y) :
    ADII.completedBaseAug c = Polynomial.evalRingHom (1 : ℤ) y := by
  have he : ((Ih) ^ 1 • ⊤ : Ideal S) = (Ih) ^ 1 := by simp
  have h1 : AdicCompletion.evalₐ Ih 1 c = Ideal.Quotient.mk _ y := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ Ih c (le_of_eq he)]
    exact congrArg (Ideal.Quotient.factor (le_of_eq he)) hy
  have h0 : AdicCompletion.evalOneₐ Ih c = Ideal.Quotient.mk Ih y := by
    rw [← AdicCompletion.factorₐ_evalₐ_one, h1]; rfl
  exact (congrArg (Ideal.Quotient.lift Ih (Polynomial.evalRingHom (1 : ℤ)) (fun a ha ↦ by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [h])) h0).trans (Ideal.Quotient.lift_mk _ _ _)

/-- The `Ŝ`-linear extension to the `h`-completion. -/
private theorem rf2A_exists_hat {M : ModuleCat.{0} S} {N : ModuleCat.{0} ℤ} (p : M →+ N)
    (hp : ∀ x, p (h • x) = 0) :
    ∃ f : ADII.ToricPresentation.hCompletion.obj M ⟶ (ModuleCat.restrictScalars ADII.completedBaseAug).obj N,
      ∀ x : M, f (AdicCompletion.of Ih M x) = p x := by
  let pl : M →+ N := p
  have hk : ((Ih) ^ 1 • ⊤ : Submodule S M).toAddSubgroup ≤ p.ker := by
    intro x hx
    rw [pow_one] at hx
    rw [AddMonoidHom.mem_ker]
    refine Submodule.smul_induction_on hx (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [mul_comm, mul_smul, hp]
    · rw [map_add, hx, hy, add_zero]
  let pb : (M ⧸ ((Ih) ^ 1 • ⊤ : Submodule S M)) →+ N := QuotientAddGroup.lift _ p hk
  refine ⟨ModuleCat.ofHom (X := AdicCompletion Ih M)
    (Y := (ModuleCat.restrictScalars ADII.completedBaseAug).obj N)
    { toFun := fun x ↦ pb (x.val 1)
      map_add' := fun x y ↦ map_add pb _ _
      map_smul' := fun c x ↦ ?_ }, fun x ↦ rfl⟩
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val 1)
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (c.val 1)
  have h1 : (c • x).val 1 = Submodule.Quotient.mk (s • y) := by
    rw [AdicCompletion.smul_eval, ← hy, ← hs]; rfl
  rw [RingHom.id_apply, h1, ← hy]
  refine (rf2A_semilinear p hp s y).trans ?_
  rw [← rf2A_aug c s hs.symm]
  refine (int_smul_eq_zsmul N.isModule (ADII.completedBaseAug c) (p y)).symm.trans ?_
  exact (ModuleCat.restrictScalars.smul_def ADII.completedBaseAug c (M := N) (p y)).symm

/-- A map out of the completion into an `h`-killed module is determined on uncompleted elements. -/
private theorem rf2A_hat_ext {M : ModuleCat.{0} S} {N : ModuleCat.{0} ℤ}
    (f f' : ADII.ToricPresentation.hCompletion.obj M ⟶ (ModuleCat.restrictScalars ADII.completedBaseAug).obj N)
    (hf : ∀ x : M, f (AdicCompletion.of Ih M x) = f' (AdicCompletion.of Ih M x)) : f = f' := by
  suffices hk : ∀ g : AdicCompletion Ih M →ₗ[Sh] (ModuleCat.restrictScalars ADII.completedBaseAug).obj N,
      (∀ x : M, g (AdicCompletion.of Ih M x) = 0) → ∀ z, g z = 0 by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact sub_eq_zero.mp (hk (f.hom - f'.hom) (fun x ↦ sub_eq_zero.mpr (hf x)) z)
  intro g hg z
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (z.val 1)
  have hz : z - AdicCompletion.of Ih M m ∈ (Ih ^ 1 • ⊤ : Submodule S (AdicCompletion Ih M)) := by
    have hI : (Ih).FG := Submodule.fg_span_singleton h
    refine (AdicCompletion.pow_smul_top_eq_ker_eval (I := Ih) (M := M) (n := 1) hI).ge ?_
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hm.symm)
  have h0 : g (z - AdicCompletion.of Ih M m) = 0 := by
    rw [pow_one] at hz
    refine Submodule.smul_induction_on hz (fun r hr n _ ↦ ?_) (fun x y hx hy ↦ ?_)
    · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [← algebraMap_smul Sh (t * h) n, map_smul]
      have ha : ADII.completedBaseAug (algebraMap S Sh (t * h)) = 0 := by
        refine (rf2A_aug _ (t * h) rfl).trans ?_
        simp [h]
      refine (ModuleCat.restrictScalars.smul_def ADII.completedBaseAug _ (M := N) (g n)).trans ?_
      rw [ha]
      exact N.isModule.zero_smul _
    · rw [map_add, hx, hy, add_zero]
  rwa [map_sub, hg, sub_zero] at h0

/-- A map out of the de Rham complex is determined on the forms `b da₁ ∧ … ∧ da_r`. -/
private theorem rf2A_deRham_ext {T : Type} [CommRing T] (r : ℕ) {N : Type} [AddCommGroup N]
    (f f' : ⋀[T]^r (Ω[T⁄ℤ]) →+ N)
    (hf : ∀ (b : T) (a : Fin r → T),
      f (b • exteriorPower.ιMulti T r fun j ↦ KaehlerDifferential.D ℤ T (a j)) =
        f' (b • exteriorPower.ιMulti T r fun j ↦ KaehlerDifferential.D ℤ T (a j))) : f = f' := by
  have hs := exteriorPower.ιMulti_span_of_span T r (Ω[T⁄ℤ])
    (KaehlerDifferential.span_range_derivation ℤ T)
  apply AddMonoidHom.ext
  intro x
  have hx : x ∈ Submodule.span T ((exteriorPower.ιMulti T r) ''
      {a : Fin r → Ω[T⁄ℤ] | Set.range a ⊆ Set.range (KaehlerDifferential.D ℤ T)}) := hs ▸ Submodule.mem_top
  suffices h : ∀ b : T, f (b • x) = f' (b • x) by simpa only [one_smul] using h 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩ b
    choose c hc using fun j ↦ ha (Set.mem_range_self j)
    obtain rfl : (fun j ↦ KaehlerDifferential.D ℤ T (c j)) = a := funext hc
    exact hf b c
  · intro b
    rw [smul_zero, map_zero, map_zero]
  · intro x y _ _ h1 h2 b
    rw [smul_add, map_add, map_add, h1, h2]
  · intro t x _ h1 b
    rw [smul_smul, h1]

end SpecialReductionHelpers

/-- Paper: Complete Lemma A.2.2.5, p. 460; used as the "usual identification" in
Proposition A.3.4.3, p. 486. There is exactly one cochain map from the termwise reduction at `q = 1`
of the completed complex of a chart to the ordinary de Rham complex of `R₀ = R/hR` which sends the
class of `b·dt_J` to `b̄·dt̄_J`. -/
theorem existsUnique_specialReduction (X : AffineChart) :
    let T := X.ring ⧸ hIdeal X.ring
    ∃! p : ((ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex) ⟶
        KaehlerDifferential.deRhamComplex ℤ T,
      ∀ r (J : Fin r ↪o Fin X.dim) (b : AdicCompletion (hIdeal X.ring) X.ring),
        p.f r ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app _ (AdicCompletion.of Ih (X.chart.complex.X r) (fun J' ↦ if J' = J then b else 0))) =
          (AdicCompletion.evalOneₐ (hIdeal X.ring) b • exteriorPower.ιMulti T r fun j ↦
            KaehlerDifferential.D ℤ T (Ideal.Quotient.mk _ (X.chart.map (MvPolynomial.X (J j))))) := by
  intro T
  let A := ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug
  let K := X.chart.complex
  let L := KaehlerDifferential.deRhamComplex ℤ T
  obtain ⟨φ, -, hk, hf, hd⟩ := X.chart.special_fibre_termwise
  have hf' (r : ℕ) (J : Fin r ↪o Fin X.dim) (b : AdicCompletion (hIdeal X.ring) X.ring) :
      φ r (fun J' ↦ if J' = J then b else 0) =
        (AdicCompletion.evalOneₐ (hIdeal X.ring) b • exteriorPower.ιMulti T r fun j ↦
          KaehlerDifferential.D ℤ T (Ideal.Quotient.mk _ (X.chart.map (MvPolynomial.X (J j))))) := by
    refine Eq.trans (congrArg (φ r) ?_) (hf r J b)
    funext J'
    by_cases hJ : J' = J <;> simp [hJ]
  have hh (r : ℕ) (x : K.X r) : φ r (h • x) = 0 := (hk r _).mpr ⟨x, by
    funext j; exact (Algebra.smul_def h (x j)).trans rfl⟩
  have hKd (r : ℕ) (x : K.X r) : K.d r (r + 1) x = X.chart.differential r x := by
    simp only [K, Chart.complex, CochainComplex.of, CochainComplex.of_d]; rfl
  have hLd (r : ℕ) (x : L.X r) : L.d r (r + 1) x =
      KaehlerDifferential.deRhamDifferential (A := ℤ) (B := T) r x := by
    rw [KaehlerDifferential.deRhamComplex_d]; rfl
  choose f hfe using fun r ↦ rf2A_exists_hat (M := K.X r) (N := L.X r) (φ r) (hh r)
  have hu (r : ℕ) (z : ADII.ToricPresentation.hCompletion.obj (K.X r)) :
      (A.homEquiv _ _).symm (f r) (A.unit.app _ z) = f r z := by
    have h1 := (A.homEquiv_unit _ _ ((A.homEquiv _ _).symm (f r))).symm.trans
      ((A.homEquiv _ _).apply_symm_apply (f r))
    exact congrArg (fun k ↦ k.hom z) h1
  refine ⟨⟨fun r ↦ (A.homEquiv _ _).symm (f r), ?_⟩, fun r J b ↦ ?_, fun p' hp' ↦ ?_⟩
  · rintro i j hij
    obtain rfl : i + 1 = j := hij
    have w : ADII.ToricPresentation.hCompletion.map (K.d i (i + 1)) ≫ f (i + 1) =
        f i ≫ (ModuleCat.restrictScalars ADII.completedBaseAug).map (L.d i (i + 1)) := by
      apply rf2A_hat_ext
      intro x
      have h1 : ADII.ToricPresentation.hCompletion.map (K.d i (i + 1)) (AdicCompletion.of Ih _ x) =
          AdicCompletion.of Ih (K.X (i + 1)) (K.d i (i + 1) x) := rfl
      refine (congrArg (f (i + 1)) h1).trans ((hfe _ _).trans ?_)
      refine Eq.trans ?_ (congrArg (L.d i (i + 1)) (hfe i x)).symm
      rw [hKd, hLd]
      exact hd i x
    exact (A.homEquiv_naturality_right_square _ _ _ _ w).symm
  · exact (hu r _).trans ((hfe r _).trans (hf' r J b))
  · apply HomologicalComplex.hom_ext
    intro r
    apply (A.homEquiv _ _).injective
    apply rf2A_hat_ext
    intro x
    let a (k : ((ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug).obj
        (ADII.ToricPresentation.hCompletion.obj (K.X r))) ⟶ L.X r) : K.X r →+ L.X r :=
      k.hom.toAddMonoidHom.comp ((A.unit.app (ADII.ToricPresentation.hCompletion.obj (K.X r))).hom.toAddMonoidHom.comp
        (AdicCompletion.of Ih (K.X r)).toAddMonoidHom)
    have hs (J : Fin r ↪o Fin X.dim) (b : AdicCompletion (hIdeal X.ring) X.ring) :
        a (p'.f r) (Pi.single J b) = φ r (Pi.single J b) := by
      have hb : (Pi.single J b : (Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring) =
          fun J' ↦ if J' = J then b else 0 := by
        funext J'; by_cases hJ : J' = J <;> simp [hJ]
      rw [hb]
      exact (hp' r J b).trans (hf' r J b).symm
    have hx : a (p'.f r) x = φ r x := by
      rw [← Finset.univ_sum_single (show (Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring from x)]
      exact (map_sum (a (p'.f r)) _ _).trans
        ((Finset.sum_congr rfl fun J _ ↦ hs J _).trans (map_sum (φ r) _ _).symm)
    have h2 := (hu r (AdicCompletion.of Ih (K.X r) x)).trans (hfe r x)
    exact hx.trans h2.symm
/-- Paper: Complete Lemma A.2.2.5, p. 460; the "usual identification" of Proposition A.3.4.3, p. 486.
The named cochain map `q-Ω̂_{R,g} ⊗_{Ŝ} ℤ → Ω^•_{R₀/ℤ}`, `1 ⊗ b·dt_J ↦ b̄·dt̄_J`. -/
def specialReduction (X : AffineChart) :
    ((ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug).mapHomologicalComplex (.up ℕ)).obj
        ((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex) ⟶
        KaehlerDifferential.deRhamComplex ℤ (X.ring ⧸ hIdeal X.ring) :=
  (existsUnique_specialReduction X).exists.choose

/-- Paper: Complete Lemma A.2.2.5, p. 460. The defining formula of `specialReduction` on `1 ⊗ b·dt_J`. -/
theorem specialReduction_apply (X : AffineChart) (r : ℕ) (J : Fin r ↪o Fin X.dim)
    (b : AdicCompletion (hIdeal X.ring) X.ring) :
    (specialReduction X).f r ((ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug).unit.app _
      (AdicCompletion.of Ih (X.chart.complex.X r) (fun J' ↦ if J' = J then b else 0))) =
      (AdicCompletion.evalOneₐ (hIdeal X.ring) b • exteriorPower.ιMulti (X.ring ⧸ hIdeal X.ring) r fun j ↦
        KaehlerDifferential.D ℤ _ (Ideal.Quotient.mk (hIdeal X.ring) (X.chart.map (MvPolynomial.X (J j))))) :=
  (existsUnique_specialReduction X).exists.choose_spec r J b

/-- Paper: Complete Proposition A.3.4.3, p. 486 ("the usual identifications"), and Proposition A.3.4.6,
p. 488. The usual identification of the derived special fibre of a chart object with the ordinary
de Rham complex of `R₀ = R/hR`: the derived extension of scalars along `q ↦ 1` is compared with the
termwise one, which is then mapped to `Ω^•_{R₀/ℤ}` by `b·dt_J ↦ b̄·dt̄_J` (`specialReduction`).
No choice of isomorphism enters. For a framed presentation `T` of the chart, the same cochain map is
the composite `F(T.j) ≫ f` of `FramedPresentation.special_restriction`; see
`FramedPresentation.specialReduction_eq_section` in
`Masullo.AppendixA.CoordinateChange.SpecialFibreResiduals`. -/
@[expose] def specialFibre (X : AffineChart) :
    (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).functor.obj X.object ⟶
      DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex ℤ (X.ring ⧸ hIdeal X.ring)).extend
        ComplexShape.embeddingUpNat) :=
  let C := (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex
  (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).comparison.app
      (C.extend ComplexShape.embeddingUpNat) ≫
    DerivedCategory.Q.map
      ((HomologicalComplex.mapHomologicalComplexExtendIso
        (ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug) C ComplexShape.embeddingUpNat).inv ≫
        HomologicalComplex.extendMap (specialReduction X) ComplexShape.embeddingUpNat)

/-- Paper: Complete Proposition A.3.4.6, p. 488. Unfolding of `specialFibre`. -/
theorem specialFibre_def (X : AffineChart) :
    let C := (ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj X.chart.complex
    specialFibre X =
      (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).comparison.app
          (C.extend ComplexShape.embeddingUpNat) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.mapHomologicalComplexExtendIso
            (ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug) C ComplexShape.embeddingUpNat).inv ≫
            HomologicalComplex.extendMap (specialReduction X) ComplexShape.embeddingUpNat) := rfl

section SpecialFibreIso

open scoped Pointwise TensorProduct
open HomologicalComplex CochainComplex.DerivedExtensionScalars

/-- Multiplication by `t` stays injective on the `t`-adic completion of a `t`-regular module. -/
private theorem acf314_regular_completion {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {t : A} (ht : IsSMulRegular M t) : IsSMulRegular (AdicCompletion (Ideal.span {t}) M) t := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx ↦ ?_
  apply AdicCompletion.ext
  intro n
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  have h1 : (Submodule.Quotient.mk (t • m) :
      M ⧸ (Ideal.span {t} ^ (n + 1) • ⊤ : Submodule A M)) = 0 := by
    rw [Submodule.Quotient.mk_smul, hm]
    exact congrArg (fun y : AdicCompletion (Ideal.span {t}) M ↦ y.val (n + 1)) hx
  rw [Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨u, -, hu⟩ := h1
  have h2 : t ^ n • u = m := ht (by
    change t • t ^ n • u = t • m
    rw [smul_smul, ← pow_succ', hu])
  have h3 : AdicCompletion.transitionMap (Ideal.span {t}) M (Nat.le_succ n) (x.val (n + 1)) =
      x.val n := x.property (Nat.le_succ n)
  rw [← h3, ← hm]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, ← h2]
  exact Submodule.smul_mem_pointwise_smul u (t ^ n) ⊤ trivial

private theorem acf314_completedBaseAug_fiber :
    Function.Surjective ADII.completedBaseAug ∧
      RingHom.ker ADII.completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span {h}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker : RingHom.ker ev = I := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.symm
  let L : (S ⧸ I) →+* ℤ := Ideal.Quotient.lift I ev
    (fun p hp => RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hL : Function.Injective L := by
    apply (RingHom.injective_iff_ker_eq_bot L).2
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    show ev p = 0 ↔ p ∈ I
    exact Iff.of_eq (congrArg (fun J : Ideal S => p ∈ J) hker)
  have haug : ADII.completedBaseAug = L.comp (AdicCompletion.evalOneₐ I).toRingHom := rfl
  rw [haug]
  constructor
  · refine fun z => ⟨algebraMap S Sh (Polynomial.C z), ?_⟩
    exact ((congrArg L ((AdicCompletion.evalOneₐ I).commutes (Polynomial.C z))).trans
      (Polynomial.eval_C (x := (1 : ℤ))))
  · rw [RingHom.ker_comp_of_injective _ hL,
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton]
    rfl

private theorem acf314_completed_parameter_regular : IsRegular (algebraMap S Sh h) := by
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  have hm : IsSMulRegular Sh h := acf314_regular_completion (M := S) hh.left
  have hm' : Function.Injective (algebraMap S Sh h * ·) := by
    simpa only [IsSMulRegular, Algebra.smul_def] using hm
  exact ⟨hm', fun x y hxy => hm' ((mul_comm _ x).trans (hxy.trans (mul_comm y _)))⟩

private def acf314_quotientKerScalarsEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of T T) ≃ₗ[R] R ⧸ RingHom.ker f :=
  let e := (RingHom.quotientKerEquivOfSurjective hf).symm
  { e.toAddEquiv with
    map_smul' := fun r x => by
      let y : T := x
      show e (f r * y) = r • e y
      rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
      rfl }

private def acf314_scalarReductionEquiv {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[R]
      M ⧸ (RingHom.ker f • (⊤ : Submodule R M)) :=
  (TensorProduct.congr (acf314_quotientKerScalarsEquiv f hf) (LinearEquiv.refl R M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))

private theorem acf314_scalarReductionEquiv_unit {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Surjective f) (M : ModuleCat.{0} R) (m : M) :
    acf314_scalarReductionEquiv f hf M ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m) =
      Submodule.Quotient.mk m := by
  let X := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let one : X := (1 : T)
  let e : X ≃ₗ[R] R ⧸ RingHom.ker f := acf314_quotientKerScalarsEquiv f hf
  have h₁ : e one = 1 := map_one (RingHom.quotientKerEquivOfSurjective hf).symm
  have he := TensorProduct.congr_tmul e (LinearEquiv.refl R M) one m
  rw [h₁, LinearEquiv.refl_apply] at he
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  show (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f))
    (TensorProduct.congr e (LinearEquiv.refl R M) (one ⊗ₜ[R] m)) = _
  exact (congrArg (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)) he).trans
    (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) m)

private def acf314_scalarReductionSequence {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) (P : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  let unit := (ModuleCat.extendRestrictScalarsAdj f).unit
  let π : P ⟶ (((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℤ))).obj P :=
    { f := fun n => unit.app (P.X n)
      comm' := fun i j _ => (unit.naturality (P.d i j)).symm }
  ShortComplex.mk (r • 𝟙 P) π (by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (acf314_scalarReductionEquiv f hf (P.X n)).injective
    show acf314_scalarReductionEquiv f hf (P.X n) (unit.app (P.X n) (r • x)) =
      acf314_scalarReductionEquiv f hf (P.X n) 0
    rw [map_zero, acf314_scalarReductionEquiv_unit, Submodule.Quotient.mk_eq_zero,
      hk, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul x r ⊤ trivial)

private theorem acf314_scalarReductionSequence_exact {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) (P : CochainComplex (ModuleCat.{0} R) ℤ)
    (hP : ∀ n, IsSMulRegular (P.X n) r) : (acf314_scalarReductionSequence f r hf hk P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let M := P.X n
  let unit := (ModuleCat.extendRestrictScalarsAdj f).unit.app M
  let e := acf314_scalarReductionEquiv f hf M
  let s := (acf314_scalarReductionSequence f r hf hk P).map (HomologicalComplex.eval _ _ n)
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hunit : unit x = 0 := hx
    have hx' : (x : M) ∈ RingHom.ker f • (⊤ : Submodule R M) :=
      (Submodule.Quotient.mk_eq_zero _).mp
        ((acf314_scalarReductionEquiv_unit f hf M x).symm.trans ((congrArg e hunit).trans (map_zero e)))
    rw [hk, Submodule.ideal_span_singleton_smul] at hx'
    obtain ⟨y, -, hy⟩ := hx'
    exact ⟨y, hy⟩
  · exact (ModuleCat.mono_iff_injective s.f).2 (hP n)
  · refine (ModuleCat.epi_iff_surjective s.g).2 fun y => ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
    exact ⟨x, e.injective ((acf314_scalarReductionEquiv_unit f hf M x).trans hx)⟩

private theorem acf314_extendScalars_quasiIso_of_regular {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (r : R) (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {r}) {P Q : CochainComplex (ModuleCat.{0} R) ℤ}
    (q : P ⟶ Q) [QuasiIso q] (hP : ∀ n, IsSMulRegular (P.X n) r)
    (hQ : ∀ n, IsSMulRegular (Q.X n) r) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map q) := by
  let P' := acf314_scalarReductionSequence f r hf hk P
  let Q' := acf314_scalarReductionSequence f r hf hk Q
  let E := (ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let φ : P' ⟶ Q' :=
    { τ₁ := q
      τ₂ := q
      τ₃ := E.map q
      comm₁₂ := by
        show q ≫ (r • 𝟙 Q) = (r • 𝟙 P) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext n : 1
        exact ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality (q.f n)).symm }
  let hp := acf314_scalarReductionSequence_exact f r hf hk P hP
  let hq := acf314_scalarReductionSequence_exact f r hf hk Q hQ
  have hι : IsIso (DerivedCategory.Q.map q) := inferInstance
  have he : QuasiIso (E.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map hp hq φ)
      (DerivedCategory.triangleOfSES_distinguished hp)
      (DerivedCategory.triangleOfSES_distinguished hq) hι hι)
  let b := Functor.mapHomologicalComplexCompIso
    (Iso.refl (ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f)) (ComplexShape.up ℤ)
  let H := (ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  let B := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
  have hconj : QuasiIso (b.hom.app P ≫ E.map q) := inferInstance
  rw [← b.hom.naturality] at hconj
  have hmap : QuasiIso (H.map (B.map q)) := (quasiIso_iff_comp_right _ _).mp hconj
  exact (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)).mp hmap

private theorem acf314_comparison_app_isIso_of_regular
    (Q : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (hQ : ∀ n, IsSMulRegular (Q.X n) (algebraMap S Sh h)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).comparison.app Q) := by
  let D := totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug
  let t := algebraMap S Sh h
  obtain ⟨P, q, hK, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution Q
  have hP (n : ℤ) : IsSMulRegular (P.X n) t :=
    let := hflat n
    Module.Flat.isSMulRegular_of_isRegular acf314_completed_parameter_regular
  let := hq
  let := D.comparison_isIso_of_kFlat P hK
  have hbase := acf314_completedBaseAug_fiber
  have hred := acf314_extendScalars_quasiIso_of_regular ADII.completedBaseAug t hbase.1 hbase.2 q hP hQ
  have hmap : IsIso ((extensionOfScalarsComplexGeneral ADII.completedBaseAug).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hred
  have hQmap : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    D.functor.map_isIso (DerivedCategory.Q.map q)
  have hcomp : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ D.comparison.app Q) := by
    rw [D.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

/-- `h` is regular on every term of the Jackson complex of a chart. -/
private theorem acf314_chart_regular (X : AffineChart) (r : ℕ) :
    IsSMulRegular (X.chart.complex.X r) h := by
  have := X.chart.smooth
  have hB : IsSMulRegular X.ring (h : S) :=
    Module.Flat.isSMulRegular_of_isRegular (Polynomial.monic_X_sub_C 1).isRegular
  have hB' : IsSMulRegular X.ring (algebraMap S X.ring h) :=
    (isSMulRegular_algebraMap_iff X.ring).mpr hB
  have hH : IsSMulRegular (AdicCompletion (hIdeal X.ring) X.ring) (algebraMap S X.ring h) :=
    acf314_regular_completion hB'
  have hH' : IsSMulRegular (AdicCompletion (hIdeal X.ring) X.ring) (h : S) :=
    (isSMulRegular_algebraMap_iff X.ring).mp hH
  change IsSMulRegular ((Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring) (h : S)
  exact IsSMulRegular.pi fun _ ↦ hH'

/-- The terms stay `h`-regular after completion and extension by zero. -/
private theorem acf314_extend_regular (X : AffineChart) (n : ℤ) :
    IsSMulRegular ((((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
      X.chart.complex).extend ComplexShape.embeddingUpNat).X n) (algebraMap S Sh h) := by
  by_cases hn : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, hk⟩ := hn
    refine ((HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
      hk).toLinearEquiv.isSMulRegular_congr _).mpr ?_
    change IsSMulRegular (AdicCompletion Ih (X.chart.complex.X k)) (algebraMap S Sh h)
    exact (isSMulRegular_algebraMap_iff Sh).mpr
      (acf314_regular_completion (acf314_chart_regular X k))
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (((ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
        X.chart.complex).isZero_extend_X ComplexShape.embeddingUpNat n (fun k hk ↦ hn ⟨k, hk⟩))
    exact fun _ _ _ ↦ Subsingleton.elim _ _

/-- Each component of the termwise reduction is bijective. -/
private theorem acf314_specialReduction_bijective (X : AffineChart) (r : ℕ) :
    Function.Bijective ((specialReduction X).f r) := by
  let A := ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug
  let K := X.chart.complex
  let M := ADII.ToricPresentation.hCompletion.obj (K.X r)
  obtain ⟨φ, hs, hk, hf, -⟩ := X.chart.special_fibre_termwise
  have hbase := acf314_completedBaseAug_fiber
  let E := acf314_scalarReductionEquiv ADII.completedBaseAug hbase.1 M
  have hE (y : M) : E (A.unit.app M y) = Submodule.Quotient.mk y :=
    acf314_scalarReductionEquiv_unit _ hbase.1 M y
  have hu0 (y : M) : A.unit.app M (algebraMap S Sh h • y) = 0 := by
    apply E.injective
    rw [hE, map_zero, Submodule.Quotient.mk_eq_zero, hbase.2, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul y _ ⊤ trivial
  have hsing (J : Fin r ↪o Fin X.dim) (b : AdicCompletion (hIdeal X.ring) X.ring) :
      (Pi.single J b : (Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring) =
        fun J' ↦ if J' = J then b else 0 := by
    funext J'; by_cases hJ : J' = J <;> simp [hJ]
  let a : K.X r →+ (KaehlerDifferential.deRhamComplex ℤ (X.ring ⧸ hIdeal X.ring)).X r :=
    ((specialReduction X).f r).hom.toAddMonoidHom.comp
      ((A.unit.app M).hom.toAddMonoidHom.comp (AdicCompletion.of Ih (K.X r)).toAddMonoidHom)
  have ha (x : K.X r) : a x = φ r x := by
    rw [← Finset.univ_sum_single
      (show (Fin r ↪o Fin X.dim) → AdicCompletion (hIdeal X.ring) X.ring from x)]
    refine (map_sum a _ _).trans ((Finset.sum_congr rfl fun J _ ↦ ?_).trans
      (map_sum (φ r) _ _).symm)
    rw [hsing]
    refine (specialReduction_apply X r J _).trans (Eq.trans ?_ (hf r J _).symm)
    rfl
  -- Every class comes from an element of the uncompleted term.
  have hrep (z : ((ModuleCat.extendScalars.{0,0,0} ADII.completedBaseAug).obj M)) :
      ∃ x : K.X r, A.unit.app M (AdicCompletion.of Ih (K.X r) x) = z := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (E z)
    have hyz : A.unit.app M y = z := E.injective ((hE y).trans hy)
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
    have hz : (show AdicCompletion Ih (K.X r) from y) - AdicCompletion.of Ih (K.X r) m ∈
        (Ih ^ 1 • ⊤ : Submodule S (AdicCompletion Ih (K.X r))) := by
      refine (AdicCompletion.pow_smul_top_eq_ker_eval (I := Ih) (M := K.X r) (n := 1)
        (Submodule.fg_span_singleton h)).ge ?_
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hm.symm)
    rw [pow_one] at hz
    obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((Submodule.ideal_span_singleton_smul h (⊤ : Submodule S (AdicCompletion Ih (K.X r)))).le hz)
    refine ⟨m, ?_⟩
    have h1 : A.unit.app M ((show AdicCompletion Ih (K.X r) from y) - AdicCompletion.of Ih (K.X r) m) = 0 := by
      rw [← hw, ← algebraMap_smul Sh h w]
      exact hu0 w
    rw [← hyz]
    exact (sub_eq_zero.mp ((map_sub (A.unit.app M).hom _ _).symm.trans h1)).symm
  constructor
  · refine (injective_iff_map_eq_zero ((specialReduction X).f r).hom).mpr fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := hrep z
    obtain ⟨η, hη⟩ := (hk r x).mp ((ha x).symm.trans hz)
    have hx : x = (h : S) • (show K.X r from η) := hη.trans (by
      funext j; exact (Algebra.smul_def h (η j)).symm)
    rw [hx, map_smul, ← algebraMap_smul Sh h]
    exact hu0 _
  · intro y
    obtain ⟨x, hx⟩ := hs r y
    exact ⟨_, (ha x).trans hx⟩

private theorem acf314_specialReduction_isIso (X : AffineChart) : IsIso (specialReduction X) := by
  have (r : ℕ) : IsIso ((specialReduction X).f r) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (acf314_specialReduction_bijective X r)
  exact HomologicalComplex.Hom.isIso_of_components _

end SpecialFibreIso

/-- Paper: Complete Lemma A.2.2.5, p. 460. The usual identification of the derived special fibre is
an isomorphism in `D(ℤ)`. -/
theorem specialFibre_isIso (X : AffineChart) : IsIso (specialFibre X) := by
  have h1 := acf314_comparison_app_isIso_of_regular _ (acf314_extend_regular X)
  have h2 := acf314_specialReduction_isIso X
  rw [specialFibre_def]
  have h3 : IsIso (HomologicalComplex.extendMap (specialReduction X) ComplexShape.embeddingUpNat) :=
    inferInstanceAs (IsIso
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).map (specialReduction X)))
  exact IsIso.comp_isIso' h1 (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Q _
    (IsIso.comp_isIso' (Iso.isIso_inv _) h3))

/-- Paper: Complete Proposition A.3.4.6, p. 488. Derived reduction of the affine functor at `q = 1`
is the ordinary de Rham diagram, under the usual identifications `specialFibre` of its vertices
(isomorphisms by `specialFibre_isIso`). The ordinary cochain map `p` is the pullback of forms along
the reduction of `φ`; the second clause gives it on all the forms `b̄ dā₁ ∧ … ∧ dā_r`, which
determine it. The identification at a vertex is the one fixed by that vertex's own chart, so the
theorem also compares two charts on one algebra; see `special_fibre_change`. -/
theorem special_fibre_natural (X Y : AffineChart) (φ : X.ring →ₐ[S] Y.ring) :
    let F := (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).functor
    let dr := fun X : AffineChart ↦ KaehlerDifferential.deRhamComplex ℤ (X.ring ⧸ hIdeal X.ring)
    ∃ p : dr X ⟶ dr Y,
      F.map (map (X := X) (Y := Y) φ) ≫ specialFibre Y =
        specialFibre X ≫ DerivedCategory.Q.map
          (HomologicalComplex.extendMap p ComplexShape.embeddingUpNat) ∧
      ∀ r (b : X.ring) (a : Fin r → X.ring),
        let red := Ideal.Quotient.mk (hIdeal X.ring)
        let red' := Ideal.Quotient.mk (hIdeal Y.ring)
        p.f r (red b • exteriorPower.ιMulti (X.ring ⧸ hIdeal X.ring) r
            (fun j ↦ KaehlerDifferential.D ℤ _ (red (a j)))) =
          red' (φ b) • exteriorPower.ιMulti (Y.ring ⧸ hIdeal Y.ring) r
            (fun j ↦ KaehlerDifferential.D ℤ _ (red' (φ (a j)))) := by sorry

/-- Paper: Complete Proposition A.3.4.3, p. 486 (last sentence). On the derived special fibre the
coordinate transport between two charts of one algebra is the identity of `Ω^•_{R₀/ℤ}`, under the
usual identifications: `F(T_{g,g'})` followed by the identification for `g'` is the identification
for `g`. -/
theorem special_fibre_change {R : CommAlgCat.{0} S} {d e : ℕ} (g : Chart S R d) (g' : Chart S R e) :
    (DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0} ADII.completedBaseAug).functor.map
      (change g g') ≫ specialFibre ⟨R,e,g'⟩ = specialFibre ⟨R,d,g⟩ := by
  obtain ⟨p, hp, hf⟩ := special_fibre_natural ⟨R,d,g⟩ ⟨R,e,g'⟩ (AlgHom.id S R)
  have h1 : p = 𝟙 (KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R)) := by
    apply HomologicalComplex.hom_ext
    intro r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine DFunLike.congr_fun (rf2A_deRham_ext r (p.f r).hom.toAddMonoidHom (AddMonoidHom.id _) ?_) x
    intro b a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    choose a' ha using fun j ↦ Ideal.Quotient.mk_surjective (a j)
    obtain rfl : (fun j ↦ Ideal.Quotient.mk (hIdeal R) (a' j)) = a := funext ha
    exact hf r b a'
  refine hp.trans ?_
  rw [h1]
  refine Eq.trans ?_ (Category.comp_id _)
  congr 1
  exact (congrArg DerivedCategory.Q.map (HomologicalComplex.extendMap_id _ _)).trans
    (DerivedCategory.Q.map_id _)

/-- Paper: Complete Proposition A.3.4.3, p. 486. Two polynomial frames on the line, differing by a
translation, give a nonzero transport and a nonzero functor value. -/
theorem translation_witness :
    let B := CommAlgCat.of S P[1]
    ∃ (g g' : Chart S B 1), g.map = AlgHom.id S B ∧ g'.map (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧
      IsIso (change g g') ∧ change g g' ≠ 0 ∧ ¬ Limits.IsZero (functor.obj ⟨B,1,g⟩) := by
  intro B
  obtain ⟨σ, hσ⟩ := sw_translation_equiv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnz⟩ := FramedPresentation.permutation_witness
  let g : Chart S B 1 := Graph.identityChart 1
  let g' : Chart S B 1 :=
    { tower := g.tower, flatBase := g.flatBase, smooth := g.smooth, map := σ.toAlgHom
      etale := RingHom.Etale.of_bijective σ.bijective }
  -- Two cheap kernel steps; the direct defeq check takes several seconds.
  have e : functor.obj ⟨B,1,g⟩ = overHat.obj (Graph.identityChart 1).complex :=
    (sw_object_eq _).trans (congrArg overHat.obj sw_line_complex)
  have hnz' : ¬ Limits.IsZero (functor.obj ⟨B,1,g⟩) :=
    (congrArg (fun Z ↦ ¬ Limits.IsZero Z) e).mpr hnz
  have hiso := change_isIso g g'
  refine ⟨g, g', Graph.identityChart_map 1, hσ, hiso, fun h0 ↦ hnz' ?_, hnz'⟩
  exact (Limits.IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id (change g g')).symm.trans
    ((congrArg (· ≫ inv (change g g')) h0).trans Limits.zero_comp))

end AffineChart
end Masullo.ADI
