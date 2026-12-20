module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SymbolProducts_Imports

/-! Complete Theorem I.3.1.4.1, pp. 79–80. The product of symbols is the symbol
of the product. The proof on representatives takes place on the common nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols

open AlgebraicTopology
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "B[" A "]" => common habiroData A
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

local notation "W[" p "," A "]" => bockstein t[Subtype.val p] E[A]
  (habiro_nerve_regular A (Nat.Prime.one_lt (Subtype.property p))
    (isCyclOrQInt_cycl (Subtype.val p)))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

section Differential

variable (A : SmoothZ)
local notation "C[" m "]" => (Functor.obj (B[A]) (SimplexCategory.mk m) : CommAlgCat Habiro)
local notation "δ[" m "]" => diagonalDifferential (B[A]) m

private def identify (m : ℕ) : E[A].X m ≃ₗ[Habiro] C[m] := (J[A,m]).toLinearEquiv

private def forgetAlgebra : CommAlgCat.{0} Habiro ⥤ ModuleCat.{0} Habiro :=
  (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro))

private theorem alt_apply (X : CosimplicialObject (ModuleCat.{0} Habiro))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n+1)).hom x =
      ∑ k : Fin (n+2), (-1 : ℤ) ^ k.val • (X.δ k).hom x := by
  have hd : ((alternatingCofaceMapComplex _).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  rw [hd]
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]

private theorem differential (m : ℕ) (x : E[A].X m) :
    identify A (m+1) (E[A].d m (↑(m+1 : ℕ) : ℤ) x) = (δ[m]) (identify A m x) := by
  have h : (J[A,m+1]).hom (E[A].d m (↑(m+1 : ℕ) : ℤ) x) =
      (totalComplex habiroData A).d m (m+1) ((J[A,m]).hom x) := by
    rw [← ModuleCat.comp_apply, extend_d_eq _ upN (ComplexShape.embeddingUpNat_f m)
      (ComplexShape.embeddingUpNat_f (m+1)), Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  refine h.trans ?_
  rw [diagonalDifferential_apply]
  exact alt_apply (B[A] ⋙ forgetAlgebra) m _

variable (t : Habiro)

private def Closed (m : ℕ) (x : C[m]) : Prop := ∃ y : C[m+1], t • y = δ[m] x

private theorem closed_iff {m : ℕ} (x : E[A].X m) :
    Closed A t m (identify A m x) ↔ x ∈ decalageCycles t E[A] m := by
  rw [mem_decalageCycles_iff]
  have h : (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) := by omega
  rw [h]
  unfold Closed
  rw [← differential]
  exact ⟨fun ⟨y, hy⟩ => ⟨(identify A (m+1)).symm y, (identify A (m+1)).injective
    (by rw [map_smul, LinearEquiv.apply_symm_apply, hy])⟩,
    fun ⟨y, hy⟩ => ⟨identify A (m+1) y, by rw [← map_smul, hy]⟩⟩

private inductive Boundary : (m : ℕ) → C[m] → Prop where
  | zero (m : ℕ) : Boundary m 0
  | image (m : ℕ) (x : C[m]) : Boundary (m+1) (δ[m] x)

private def Null (m : ℕ) (x : C[m]) : Prop :=
  ∃ y z : C[m], Boundary A m z ∧ x = t • y + z

private theorem null_iff {m : ℕ} (x : decalageCycles t E[A] m) :
    Null A t m (identify A m x.val) ↔ x ∈ bocksteinRel t E[A] m := by
  rw [bocksteinRel, Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨y, z, hz, h⟩
    refine ⟨_, ⟨(identify A m).symm y, rfl⟩, (identify A m).symm z, ?_, ?_⟩
    · cases hz with
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | image r w =>
        refine Submodule.mem_iSup_of_mem (r : ℤ) ⟨(identify A r).symm w, ?_⟩
        apply (identify A (r+1)).injective
        exact (differential A r _).trans (by rw [LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply])
    · apply (identify A m).injective
      change identify A m (t • _ + _) = identify A m x.val
      rw [map_add, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]
  · have hd : (⨆ j, LinearMap.range (E[A].d j m).hom) ≤
        LinearMap.range (E[A].d (m-1) m).hom := by
      refine iSup_le fun j => ?_
      by_cases hj : j + 1 = m
      · obtain rfl : j = (m : ℤ) - 1 := by omega
        exact le_rfl
      rw [E[A].shape _ _ hj]
      rintro _ ⟨u, rfl⟩
      exact Submodule.zero_mem _
    rintro ⟨_, ⟨y, rfl⟩, z, hz, h⟩
    refine ⟨identify A m y, identify A m z, ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := hd hz
      cases m with
      | zero =>
        have h0 := ModuleCat.subsingleton_of_isZero (isZero_extend_X
          (totalComplex habiroData A) upN ((0 : ℕ) - 1 : ℤ) (fun j hj => by
          rw [ComplexShape.embeddingUpNat_f] at hj; omega))
        rw [Subsingleton.elim w 0, map_zero, map_zero]
        exact Boundary.zero _
      | succ r =>
        have he : ((r+1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
        revert w
        rw [he]
        intro w _ _
        change Boundary A _ (identify A (r+1) (E[A].d r (↑(r+1 : ℕ) : ℤ) w))
        rw [differential]
        exact Boundary.image r _
    · change t • y + z = x.val at h
      rw [← h, map_add, map_smul]

variable {i j n : ℕ}

private theorem aw_closed (h : i + j = n) {x : C[i]} {y : C[j]}
    (hx : Closed A t i x) (hy : Closed A t j y) : Closed A t n (aw B[A] h x y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨aw B[A] (by omega : i+1+j = n+1) u y +
      (-1 : ℤ)^i • aw B[A] (by omega : i+(j+1) = n+1) x v, by
    rw [aw_leibniz, ← hu, ← hv, aw_smul_left, aw_smul_right, smul_add, smul_comm t]⟩

private theorem aw_left (h : i + j = n) {x : C[i]} {y : C[j]}
    (hx : Null A t i x) (hy : Closed A t j y) : Null A t n (aw B[A] h x y) := by
  obtain ⟨w, z, hz, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hy
  rw [aw_add_left, aw_smul_left]
  cases hz with
  | zero =>
    exact ⟨aw B[A] h w y, 0, Boundary.zero n, by simp only [aw, map_zero, zero_mul]⟩
  | image r z =>
    obtain rfl : n = r+j+1 := by omega
    refine ⟨aw B[A] h w y - (-1 : ℤ)^r • aw B[A] (by omega : r+(j+1) = r+j+1) z v,
      _, Boundary.image (r+j) (aw B[A] rfl z y), ?_⟩
    rw [aw_leibniz, ← hv, aw_smul_right, smul_sub, smul_comm t]
    abel

private theorem aw_right (h : i + j = n) {x : C[i]} {y : C[j]}
    (hx : Closed A t i x) (hy : Null A t j y) : Null A t n (aw B[A] h x y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨w, z, hz, rfl⟩ := hy
  rw [aw_add_right, aw_smul_right]
  cases hz with
  | zero =>
    exact ⟨aw B[A] h x w, 0, Boundary.zero n, by simp only [aw, map_zero, mul_zero]⟩
  | image r z =>
    obtain rfl : n = i+r+1 := by omega
    refine ⟨aw B[A] h x w - (-1 : ℤ)^i • aw B[A] (by omega : i+1+r = i+r+1) u z,
      _, Boundary.image (i+r) ((-1 : ℤ)^i • aw B[A] rfl x z), ?_⟩
    rw [map_zsmul, aw_leibniz, ← hu, aw_smul_left, smul_add, smul_sub,
      smul_comm t, smul_smul ((-1 : ℤ)^i) ((-1 : ℤ)^i), ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_smul]
    abel

local notation "Z[" m "]" => decalageCycles t E[A] (Int.ofNat m)

private def pair (x : Z[i]) (y : Z[j]) : Z[i+j] :=
  let z := aw B[A] (rfl : i+j = i+j) (identify A i x.val) (identify A j y.val)
  ⟨(identify A (i+j)).symm z, (closed_iff A t _).mp (by
    rw [LinearEquiv.apply_symm_apply]
    exact aw_closed A t rfl ((closed_iff A t _).mpr x.2) ((closed_iff A t _).mpr y.2))⟩

private theorem pair_val (x : Z[i]) (y : Z[j]) :
    identify A (i+j) (pair A t (i := i) (j := j) x y).val =
      aw B[A] (rfl : i+j = i+j) (identify A i x.val) (identify A j y.val) :=
  LinearEquiv.apply_symm_apply _ _

private def pairing (i j : ℕ) : Z[i] →ₗ[Habiro] Z[j] →ₗ[Habiro] Z[i+j] where
  toFun x := {
    toFun := pair A t (i := i) (j := j) x
    map_add' y z := by
      apply Subtype.ext
      apply (identify A (i+j)).injective
      rw [Submodule.coe_add, map_add, pair_val, pair_val, pair_val, Submodule.coe_add,
        map_add, aw_add_right]
    map_smul' r y := by
      apply Subtype.ext
      apply (identify A (i+j)).injective
      rw [Submodule.coe_smul_of_tower, map_smul, pair_val, pair_val, Submodule.coe_smul_of_tower,
        map_smul, aw_smul_right]
      rfl }
  map_add' x w := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply (identify A (i+j)).injective
    change identify A (i+j) (pair A t (i := i) (j := j) (x+w) y).val =
      identify A (i+j) (pair A t (i := i) (j := j) x y + pair A t (i := i) (j := j) w y).val
    rw [Submodule.coe_add, map_add, pair_val, pair_val, pair_val, Submodule.coe_add,
      map_add, aw_add_left]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    apply (identify A (i+j)).injective
    change identify A (i+j) (pair A t (i := i) (j := j) (r • x) y).val =
      identify A (i+j) (r • pair A t (i := i) (j := j) x y).val
    rw [Submodule.coe_smul_of_tower, map_smul, pair_val, pair_val, Submodule.coe_smul_of_tower,
      map_smul, aw_smul_left]

private theorem pairing_left (x : Z[i]) (y : Z[j]) (hx : x ∈ bocksteinRel t E[A] i) :
    pairing A t i j x y ∈ bocksteinRel t E[A] (↑(i+j : ℕ) : ℤ) := by
  apply (null_iff A t _).mp
  rw [show pairing A t i j x y = pair A t (i := i) (j := j) x y from rfl, pair_val]
  exact aw_left A t rfl ((null_iff A t x).mpr hx) ((closed_iff A t _).mpr y.2)

private theorem pairing_right (x : Z[i]) (y : Z[j]) (hy : y ∈ bocksteinRel t E[A] j) :
    pairing A t i j x y ∈ bocksteinRel t E[A] (↑(i+j : ℕ) : ℤ) := by
  apply (null_iff A t _).mp
  rw [show pairing A t i j x y = pair A t (i := i) (j := j) x y from rfl, pair_val]
  exact aw_right A t rfl ((closed_iff A t _).mpr x.2) ((null_iff A t y).mpr hy)

end Differential

section Concatenation

variable (A : SmoothZ) (p : Nat.Primes) {i j m : ℕ}

local notation "C[" m "]" => (Functor.obj (B[A]) (SimplexCategory.mk m) : CommAlgCat Habiro)
local notation "Z[" m "]" => decalageCycles t[Subtype.val p] E[A] (Int.ofNat m)

private def edges (m : ℕ) (x : Fin m → A.obj) : C[m] :=
  ∏ k, (coord A (m := m) k.succ (x k) ^ p.val - coord A (m := m) k.castSucc (x k) ^ p.val)

private theorem edges_dvd (m : ℕ) (x : Fin m → A.obj) :
    ∃ z : C[m], (t[p.val] ^ m) • z = edges A p m x := by
  choose v hv using fun i : Fin m => coord_difference p A i.castSucc i.succ (x i)
  refine ⟨∏ i, v i, ?_⟩
  unfold edges
  simp only [← hv, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

private theorem first (a : A.obj) :
    ∃ z : Z[0], identify A 0 z.val = coord A (m := 0) 0 a ^ p.val := by
  let u := coord A (m := 0) 0 a ^ p.val
  refine ⟨⟨(identify A 0).symm u, (closed_iff A t[p.val] _).mp ?_⟩,
    (identify A 0).apply_symm_apply u⟩
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := coord_difference p A (m := 1) 0 1 a
  refine ⟨v, ?_⟩
  rw [diagonalDifferential_apply, Fin.sum_univ_two, hv]
  simp only [u, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    map_pow, coord_map, sub_eq_add_neg]
  rfl

private theorem edge (x : Fin 1 → A.obj) :
    ∃ z : Z[1], t[p.val] • identify A 1 z.val = edges A p 1 x := by
  obtain ⟨u, hu⟩ := first A p (x 0)
  have hreg := habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)
  refine ⟨decalageD t[p.val] E[A] hreg 0 u, ?_⟩
  have h : t[p.val] • (decalageD t[p.val] E[A] hreg 0 u).val = E[A].d 0 1 u.val :=
    smul_decalageDiv _ _ _ _ _
  rw [← map_smul, h, show identify A 1 (E[A].d 0 1 u.val) = _ from differential A 0 u.val,
    hu, diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [edges, Fin.prod_univ_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, map_pow, coord_map, sub_eq_add_neg]
  rfl

private theorem append_edges (a : A.obj) (x : Fin i → A.obj) (y : Fin j → A.obj) :
    aw B[A] (rfl : i+j = i+j) (numerator p A i a x) (edges A p j y) =
      numerator p A (i+j) a (Fin.append x y) := by
  let l : ⦋i⦌ ⟶ ⦋i+j⦌ := SimplexCategory.subinterval 0 i (by omega)
  let r : ⦋j⦌ ⟶ ⦋i+j⦌ := SimplexCategory.subinterval i j le_rfl
  have hl₀ : l.toOrderHom 0 = 0 := rfl
  have hls (u : Fin i) : l.toOrderHom u.succ = (Fin.castAdd j u).succ := rfl
  have hlc (u : Fin i) : l.toOrderHom u.castSucc = (Fin.castAdd j u).castSucc := rfl
  have hrs (u : Fin j) : r.toOrderHom u.succ = (Fin.natAdd i u).succ := by
    apply Fin.ext
    change u.val + 1 + i = i + u.val + 1
    omega
  have hrc (u : Fin j) : r.toOrderHom u.castSucc = (Fin.natAdd i u).castSucc := by
    apply Fin.ext
    change u.val + i = i + u.val
    omega
  change ((B[A]).map l).hom (numerator p A i a x) *
    ((B[A]).map r).hom (edges A p j y) = _
  unfold numerator edges
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_mul, map_prod, map_pow, map_sub,
    coord_map, hl₀, hls, hlc, hrs, hrc]
  exact mul_assoc _ _ _

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Integral representative of an
elementary symbol. Appending the last divided difference preserves the cycle
condition by the Alexander–Whitney differential formula. -/
theorem symbol_exists (m : ℕ) (a : A.obj) (x : Fin m → A.obj) :
    ∃ y : Z[m], t[p.val] ^ m • (J[A,m]).hom y.val = numerator p A m a x := by
  suffices ∃ y : Z[m], t[p.val] ^ m • identify A m y.val = numerator p A m a x from this
  induction m with
  | zero =>
    obtain ⟨y, hy⟩ := first A p a
    exact ⟨y, by simp only [pow_zero, one_smul, hy, numerator, Fin.prod_univ_zero, mul_one]⟩
  | succ m ih =>
    let b : Fin 1 → A.obj := fun _ => x (Fin.last m)
    obtain ⟨u, hu⟩ := ih (Fin.init x)
    obtain ⟨v, hv⟩ := edge A p b
    refine ⟨pair A t[p.val] (i := m) (j := 1) u v, ?_⟩
    rw [pair_val, pow_succ, mul_smul, ← aw_smul_right, ← aw_smul_left, hu, hv, append_edges,
      Fin.append_right_eq_snoc, show b 0 = x (Fin.last m) from rfl, Fin.snoc_init_self]

private theorem numerator_aw (a b : A.obj) (x : Fin i → A.obj) (y : Fin j → A.obj) :
    aw B[A] (rfl : i+j = i+j) (numerator p A i a x) (numerator p A j b y) =
      (coord A (m := i+j) 0 a ^ p.val *
        coord A (m := i+j) (Fin.natAdd i (0 : Fin (j+1))) b ^ p.val) *
        edges A p (i+j) (Fin.append x y) := by
  let l : ⦋i⦌ ⟶ ⦋i+j⦌ := SimplexCategory.subinterval 0 i (by omega)
  let r : ⦋j⦌ ⟶ ⦋i+j⦌ := SimplexCategory.subinterval i j le_rfl
  have hr₀ : r.toOrderHom 0 = Fin.natAdd i (0 : Fin (j+1)) := by
    apply Fin.ext
    change 0 + i = i + 0
    omega
  let u := coord A (m := i+j) (Fin.natAdd i (0 : Fin (j+1))) b ^ p.val
  calc
    _ = aw B[A] (rfl : i+j = i+j) (numerator p A i a x) (edges A p j y) * u := by
      change ((B[A]).map l).hom (numerator p A i a x) *
          ((B[A]).map r).hom (coord A 0 b ^ p.val * edges A p j y) =
        (((B[A]).map l).hom (numerator p A i a x) * ((B[A]).map r).hom (edges A p j y)) * u
      rw [map_mul, map_pow, coord_map, hr₀, mul_comm (coord A _ _ ^ _), ← mul_assoc]
    _ = _ := by
      rw [append_edges]
      exact mul_right_comm (coord A (m := i+j) 0 a ^ p.val) (edges A p (i+j) (Fin.append x y)) u

private theorem pairing_symbol (a b : A.obj) (x : Fin i → A.obj) (y : Fin j → A.obj)
    (u : Z[i]) (v : Z[j]) (w : Z[i+j])
    (hu : t[p.val] ^ i • identify A i u.val = numerator p A i a x)
    (hv : t[p.val] ^ j • identify A j v.val = numerator p A j b y)
    (hw : t[p.val] ^ (i+j) • identify A (i+j) w.val =
      numerator p A (i+j) (a*b) (Fin.append x y)) :
    pairing A t[p.val] i j u v - w ∈ bocksteinRel t[p.val] E[A] (↑(i+j : ℕ) : ℤ) := by
  apply (null_iff A t[p.val] _).mp
  obtain ⟨d, hd⟩ := coord_mul p A (m := i+j) 0 (Fin.natAdd i (0 : Fin (j+1))) a b
  obtain ⟨z, hz⟩ := edges_dvd A p (i+j) (Fin.append x y)
  refine ⟨d*z, 0, Boundary.zero _, ?_⟩
  rw [add_zero, Submodule.coe_sub, map_sub, show pairing A t[p.val] i j u v =
    pair A t[p.val] (i := i) (j := j) u v from rfl, pair_val]
  apply regular p A (i+j)
  change t[p.val] ^ (i+j) • (_ - _) = t[p.val] ^ (i+j) • (t[p.val] • (d*z))
  rw [smul_sub, hw, pow_add, mul_smul, ← aw_smul_right, ← aw_smul_left, hu, hv,
    numerator_aw, ← pow_add, ← smul_mul_assoc, hd, ← mul_smul_comm, hz, sub_mul]
  rfl

private theorem form_mul (O : Type) [CommRing O] (a b : A.obj)
    (x : Fin i → A.obj) (y : Fin j → A.obj) :
    (form O A (i+j) (a*b) (Fin.append x y)).val =
      (form O A i a x).val * (form O A j b y).val := by
  let T := O ⊗[ℤ] A.obj
  let g (c : A.obj) := KaehlerDifferential.D O T ((1 : O) ⊗ₜ[ℤ] c)
  have he : (fun k => g (Fin.append x y k)) = Fin.append (fun k => g (x k)) (fun k => g (y k)) := by
    funext k
    refine Fin.addCases (fun u => ?_) (fun v => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
  change ((1 : O) ⊗ₜ[ℤ] (a*b)) • ExteriorAlgebra.ιMulti T (i+j) (fun k => g (Fin.append x y k)) =
    (((1 : O) ⊗ₜ[ℤ] a) • ExteriorAlgebra.ιMulti T i (fun k => g (x k))) *
      (((1 : O) ⊗ₜ[ℤ] b) • ExteriorAlgebra.ιMulti T j (fun k => g (y k)))
  rw [he, ← ExteriorAlgebra.ιMulti_mul_ιMulti, smul_mul_assoc, mul_smul_comm, ← mul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

end Concatenation

section Descent

variable (A : SmoothZ) (p : Nat.Primes) {O : Type} [CommRing O] (f : Habiro →+* O)
    (θ : (deRhamComplexOver O A).extend upN ≅ G[f].obj (W[p,A]))

local notation "Z[" m "]" => decalageCycles t[Subtype.val p] E[A] (Int.ofNat m)
local notation "R[" m "]" => bocksteinRel t[Subtype.val p] E[A] (Int.ofNat m)
local notation "T" => (O ⊗[ℤ] A.obj)
local notation "Λ" => ExteriorAlgebra T (KaehlerDifferential O T)

private def unitClass (m : ℕ) : Z[m] →ₗ[Habiro]
    (ModuleCat.restrictScalars f).obj ((G[f].obj (W[p,A])).X m) :=
  ((ModuleCat.extendRestrictScalarsAdj f).unit.app ((W[p,A]).X m)).hom.comp (R[m]).mkQ

private def unravel (m : ℕ) : (G[f].obj (W[p,A])).X m ≃ₗ[O] (deRhamComplexOver O A).X m :=
  (((HomologicalComplex.eval _ _ (Int.ofNat m)).mapIso θ.symm) ≪≫ (F[O,A,m])).toLinearEquiv

private def value (m : ℕ) (x : Z[m]) : Λ :=
  (unravel A p f θ m (unitClass A p f m x)).val

private theorem value_add {m : ℕ} (x y : Z[m]) :
    value A p f θ m (x+y) = value A p f θ m x + value A p f θ m y := by
  unfold value
  rw [map_add]
  exact congrArg Subtype.val ((unravel A p f θ m).map_add _ _)

private theorem value_smul {m : ℕ} (r : Habiro) (x : Z[m]) :
    value A p f θ m (r • x) = f r • value A p f θ m x := by
  unfold value
  rw [map_smul]
  exact congrArg Subtype.val ((unravel A p f θ m).map_smul (f r) _)

private theorem value_null {m : ℕ} (x : Z[m]) (hx : x ∈ R[m]) :
    value A p f θ m x = 0 := by
  have h : unitClass A p f m x = 0 :=
    (congrArg ((ModuleCat.extendRestrictScalarsAdj f).unit.app ((W[p,A]).X m))
      (show Submodule.Quotient.mk (p := R[m]) x = 0 by rw [Submodule.Quotient.mk_eq_zero]; exact hx)).trans (map_zero _)
  unfold value
  rw [h]
  exact congrArg Subtype.val ((unravel A p f θ m).map_zero)

private theorem symbol_value (hθ : Represents p f A θ) (m : ℕ) (a : A.obj) (x : Fin m → A.obj) :
    ∃ y : Z[m], t[p.val] ^ m • identify A m y.val = numerator p A m a x ∧
      value A p f θ m y = (form O A m a x).val := by
  obtain ⟨y, hy, he⟩ := hθ m a x
  refine ⟨y, hy, congrArg Subtype.val ?_⟩
  exact (unravel A p f θ m).eq_symm_apply.mp he.symm

private theorem vanishes (hθ : Represents p f A θ) (m : ℕ)
    (g : Z[m] → Λ) (hadd : ∀ x y, g (x+y) = g x + g y)
    (hsmul : ∀ (r : Habiro) x, g (r • x) = f r • g x)
    (hrel : ∀ x ∈ R[m], g x = 0)
    (hgen : ∀ (a : A.obj) (x : Fin m → A.obj) (y : Z[m]),
      t[p.val] ^ m • identify A m y.val = numerator p A m a x →
      value A p f θ m y = (form O A m a x).val → g y = 0) (x : Z[m]) : g x = 0 := by
  let N := ModuleCat.of O Λ
  let b : Z[m] →ₗ[Habiro] (ModuleCat.restrictScalars f).obj N :=
    { toFun := g, map_add' := hadd, map_smul' := hsmul }
  have ker : R[m] ≤ LinearMap.ker b := hrel
  let v := ModuleCat.ofHom ((R[m]).liftQ b ker)
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv ((W[p,A]).X m) N
  let u := (e.symm v).hom
  have he (z : Z[m]) : u (unitClass A p f m z) = g z :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (e.symm v)
      (Submodule.Quotient.mk (p := R[m]) z)).symm.trans
        (ConcreteCategory.congr_hom (e.apply_symm_apply v) _)
  let l := unravel A p f θ m
  have hu : u.comp l.symm.toLinearMap = 0 := by
    refine form_ext (A := A) (m := m) _ _ ?_
    intro a s
    obtain ⟨y, hy, h⟩ := symbol_value A p f θ hθ m a s
    have hel : l.symm (form O A m a s) = unitClass A p f m y :=
      l.symm_apply_eq.mpr (Subtype.ext h.symm)
    change u (l.symm (form O A m a s)) = 0
    rw [hel]
    exact (he y).trans (hgen a s y hy h)
  refine (he x).symm.trans ?_
  have hv := DFunLike.congr_fun hu (l (unitClass A p f m x))
  exact (congrArg u (l.symm_apply_apply _)).symm.trans hv

private theorem value_mul (hθ : Represents p f A θ) (i j : ℕ) (x : Z[i]) (y : Z[j]) :
    value A p f θ (i+j) (pairing A t[p.val] i j x y) =
      value A p f θ i x * value A p f θ j y := by
  let q := pairing A t[p.val] i j
  let b := value A p f θ
  have add (m : ℕ) (u v : Z[m]) : b m (u+v) = b m u + b m v :=
    value_add A p f θ u v
  have scale (m : ℕ) (r : Habiro) (u : Z[m]) : b m (r • u) = f r • b m u :=
    value_smul A p f θ r u
  have zero (m : ℕ) (u : Z[m]) (h : u ∈ R[m]) : b m u = 0 := value_null A p f θ u h
  apply sub_eq_zero.mp
  refine vanishes A p f θ hθ i (fun v => b (i+j) (q v y) - b i v * b j y) ?_ ?_ ?_ ?_ x
  · intro v w
    rw [map_add, LinearMap.add_apply, add, add, add_mul]
    abel
  · intro r v
    rw [map_smul, LinearMap.smul_apply, scale, scale, smul_mul_assoc, smul_sub]
  · intro v hv
    rw [zero _ _ (pairing_left A t[p.val] v y hv), zero _ _ hv, zero_mul, sub_zero]
  intro a s v hv hv'
  refine vanishes A p f θ hθ j (fun w => b (i+j) (q v w) - b i v * b j w) ?_ ?_ ?_ ?_ y
  · intro v w
    rw [map_add, add, add, mul_add]
    abel
  · intro r w
    rw [map_smul, scale, scale, mul_smul_comm, smul_sub]
  · intro w hw
    rw [zero _ _ (pairing_right A t[p.val] v w hw), zero _ _ hw, mul_zero, sub_zero]
  intro c u w hw hw'
  obtain ⟨z, hz, hz'⟩ := symbol_value A p f θ hθ (i+j) (a*c) (Fin.append s u)
  have h : b (i+j) (q v w) = b (i+j) z := by
    have h0 := zero _ _ (pairing_symbol A p a c s u v w z hv hw hz)
    exact (congrArg (b (i+j)) (sub_add_cancel (q v w) z).symm).trans
      ((add _ _ _).trans (by rw [h0, zero_add]))
  apply sub_eq_zero.mpr
  exact h.trans (hz'.trans ((form_mul A O a c s u).trans (congrArg₂ (· * ·) hv' hw').symm))

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. Any comparison normalized on the
elementary forms intertwines the Alexander–Whitney product on arbitrary representatives
with multiplication in the exterior algebra. -/
theorem multiplicative (hθ : Represents p f A θ) (i j : ℕ) (x : Z[i]) (y : Z[j]) :
    let l : ⦋i⦌ ⟶ ⦋i+j⦌ := SimplexCategory.mkHom
      (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right i j))).toOrderHom
    let r : ⦋j⦌ ⟶ ⦋i+j⦌ := SimplexCategory.mkHom (Fin.natAddOrderEmb i).toOrderHom
    let φ := fun (m : ℕ) (v : Z[m]) =>
      (F[O,A,m]).hom (θ.inv.f m ((1 : O) ⊗ₜ[Habiro,f] (Submodule.Quotient.mk (p := R[m]) v)))
    ∃ z : Z[i+j],
      z.val = (J[A,i+j]).inv (((B[A]).map l).hom ((J[A,i]).hom x.val) *
        ((B[A]).map r).hom ((J[A,j]).hom y.val)) ∧
      (φ (i+j) z).val = (φ i x).val * (φ j y).val := by
  intro l r φ
  refine ⟨pairing A t[p.val] i j x y, ?_, value_mul A p f θ hθ i j x y⟩
  have hl : l = SimplexCategory.subinterval 0 i (by omega : 0+i ≤ i+j) := by
    ext v : 3
    rfl
  have hr : r = SimplexCategory.subinterval i j le_rfl := by
    ext v : 3
    apply Fin.ext
    change i + v.val = v.val + i
    omega
  rw [hl, hr]
  rfl

end Descent

end Masullo.ADII.Hab.PrimePower.Symbols
