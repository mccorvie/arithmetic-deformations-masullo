module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Signs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Barratt–Eccles operations on normalized cochains

The degree-zero operations cut the simplex into intervals ordered by
the permutation vertex. All formulas use input-to-position permutations,
as in `BarrattEccles.substitute`. The input degrees may vanish, as may
the arity and any of the block sizes.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory SimplexCategory Equiv BarrattEccles
open Masullo.Foundations.ChartSite
open scoped Simplicial

variable {R : Type} [CommRing R] {r m n : ℕ} {k : Fin r → ℕ}

section Intervals

variable (σ : Perm (Fin r)) (p : Fin r → ℕ)

/-- The initial vertex of the interval assigned to input `i`. -/
@[expose] def offset (i : Fin r) : ℕ := ∑ j, if σ j < σ i then p j else 0

section

private def before (d : ℕ) := ∑ j, if (σ j).val < d then p j else 0

private theorem before_succ (i : Fin r) :
    before σ p ((σ i).val+1) = offset σ p i + p i := by
  have step (j : Fin r) :
      (if (σ j).val < (σ i).val + 1 then p j else 0) =
      (if σ j < σ i then p j else 0) + (if i = j then p j else 0) := by
    by_cases h : i = j
    · subst i
      simp
    · have he := Fin.val_ne_of_ne (σ.injective.ne h)
      simp only [Fin.lt_def, h, ite_false, add_zero]
      split_ifs <;> omega
  simp only [before, step, Finset.sum_add_distrib, Fintype.sum_ite_eq, offset]

private theorem before_all : before σ p r = ∑ i, p i := by
  simp only [before, Fin.isLt, ite_true]

private theorem cover_prefix (d : ℕ) (hd : d ≤ r) (t : ℕ) (ht : t < before σ p d) :
    ∃ i, offset σ p i ≤ t ∧ t < offset σ p i + p i := by
  induction d with
  | zero => simp [before] at ht
  | succ d ih =>
    let i := σ.symm ⟨d, hd⟩
    have he : (σ i).val = d := by simp [i]
    rw [← he, before_succ] at ht
    rcases le_or_gt (offset σ p i) t with h | h
    · exact ⟨i, h, ht⟩
    · apply ih (by omega)
      rw [← he]
      exact h

end

theorem offset_bound (e : ∑ i, p i = n) (i : Fin r) : offset σ p i + p i ≤ n := by
  rw [← before_succ, ← e]
  exact Finset.sum_le_sum fun j _ ↦ by split <;> omega

theorem offset_cover (e : ∑ i, p i = n) (t : ℕ) (ht : t < n) :
    ∃ i, offset σ p i ≤ t ∧ t < offset σ p i + p i :=
  cover_prefix σ p r le_rfl t (by rwa [before_all, e])

/-- The face selected for a homogeneous input of degree `p i`. -/
@[expose] def interval (e : ∑ i, p i = n) (i : Fin r) : ⦋p i⦌ ⟶ ⦋n⦌ :=
  subinterval (offset σ p i) (p i) (offset_bound σ p e i)

theorem offset_mul (g : Perm (Fin r)) (i : Fin r) :
    offset (σ * g) p i = offset σ (p ∘ g.symm) (g i) := by
  refine Fintype.sum_equiv g _ _ ?_
  intro j
  simp only [Function.comp_apply, Perm.mul_apply, symm_apply_apply]
  rfl

end Intervals

section Blocks

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (σ : Perm (Fin r))
  (τ : ∀ i, Perm (Fin (k i))) (p : Fin m → ℕ)

theorem blockDegree_sum (e : ∑ i, p i = n) : ∑ i, blockDegree b p i = n := by
  rw [← e, ← Equiv.sum_comp b p, Fintype.sum_sigma]
  rfl

/-- Subdivision inside a block adds the two starting positions. -/
theorem offset_substitute (i : Fin r) (u : Fin (k i)) :
    offset (substitute b σ τ) p (b ⟨i,u⟩) =
    offset (τ i) (fun v ↦ p (b ⟨i,v⟩)) u + offset σ (blockDegree b p) i := by
  have step (j : Fin r) :
      (∑ v : Fin (k j), if substitute b σ τ (b ⟨j,v⟩) < substitute b σ τ (b ⟨i,u⟩)
        then p (b ⟨j,v⟩) else 0) =
      (if i = j then offset (τ i) (fun v ↦ p (b ⟨i,v⟩)) u else 0) +
      (if σ j < σ i then blockDegree b p j else 0) := by
    by_cases h : i = j
    · subst j
      simp only [substitute_same, ite_true, lt_self_iff_false, ite_false, add_zero, offset]
    · simp only [substitute_diff b σ τ (Ne.symm h), h, ite_false, zero_add,
        Finset.sum_ite_irrel, Finset.sum_const_zero, blockDegree]
  rw [offset, ← Equiv.sum_comp b (fun j ↦ if substitute b σ τ j < substitute b σ τ (b ⟨i,u⟩)
    then p j else 0), Fintype.sum_sigma]
  simp only [step, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  rfl

theorem interval_substitute (e : ∑ i, p i = n) (i : Fin r) (u : Fin (k i)) :
    interval (τ i) (fun v ↦ p (b ⟨i,v⟩)) (rfl : _ = blockDegree b p i) u ≫
      interval σ (blockDegree b p) (blockDegree_sum b p e) i =
    interval (substitute b σ τ) p e (b ⟨i,u⟩) :=
  interval_comp _ _ _ (offset_substitute b σ τ p i u).symm

end Blocks

variable (A : CosimplicialObject (CommAlgCat.{0} R)) {B : CosimplicialObject (CommAlgCat.{0} R)}
  (σ : Perm (Fin r)) (p : Fin r → ℕ)

/-- A single term of the interval formula before multiplying in the target algebra. -/
@[expose] def factor (e : ∑ i, p i = n) (i : Fin r) :
    normalized A (p i) →ₗ[R] A.obj ⦋n⦌ :=
  (A.map (interval σ p e i)).hom.toLinearMap.comp (normalized A (p i)).subtype

section

theorem factors_mem (e : ∑ i, p i = n) (x : ∀ i, normalized A (p i)) :
    ∏ i, factor A σ p e i (x i) ∈ normalized A n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_cosimplicialNormSubmodule_succ (modules A) n _).mpr fun t ↦ ?_
    change (A.map (SimplexCategory.σ t)).hom (∏ i, factor A σ p e i (x i)) = 0
    rw [map_prod]
    obtain ⟨i, hlo, hhi⟩ := offset_cover σ p e t.val t.isLt
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (ConcreteCategory.congr_hom (A.map_comp (interval σ p e i)
      (SimplexCategory.σ t)).symm (x i).val).trans
        (collapse_interval A (offset_bound σ p e i) t hlo hhi (x i))

end

/-- The operation of a permutation vertex of the Barratt–Eccles operad.
Each cochain is placed on its own interval, with the Koszul sign. -/
@[expose] def vertexOp (e : ∑ i, p i = n) :
    (Π i, normalized A (p i)) →ₘₗ[R] normalized A n :=
  koszul σ p • (((MultilinearMap.mkPiAlgebra R (Fin r) (A.obj ⦋n⦌)).compLinearMap
    (factor A σ p e)).codRestrict (normalized A n) (factors_mem A σ p e))

theorem vertexOp_val (e : ∑ i, p i = n) (x : ∀ i, normalized A (p i)) :
    (vertexOp A σ p e x).val =
      koszul σ p • ∏ i, (A.map (interval σ p e i)).hom (x i).val := rfl

/-- Every cosimplicial algebra homomorphism commutes strictly with the vertex operations. -/
theorem vertexOp_natural (f : A ⟶ B) (e : ∑ i, p i = n) (x : ∀ i, normalized A (p i)) :
    normMap f n (vertexOp A σ p e x) = vertexOp B σ p e (fun i ↦ normMap f (p i) (x i)) := by
  apply Subtype.ext
  simp only [normMap_val, vertexOp_val, map_zsmul, map_prod]
  refine congrArg (_ • ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact ConcreteCategory.congr_hom (f.naturality (interval σ p e i)) (x i).val

/-- The right action permutes the arguments, including their degrees. -/
theorem vertexOp_equivariant (g : Perm (Fin r)) (e : ∑ i, p i = n)
    (x : ∀ i, normalized A (p i)) :
    vertexOp A (σ * g) p e x =
      koszul g p • vertexOp A σ (p ∘ g.symm) ((Equiv.sum_comp g.symm p).trans e)
        (fun i ↦ x (g.symm i)) := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, vertexOp_val, vertexOp_val, koszul_mul, mul_smul]
  congr 2
  refine Fintype.prod_equiv g _ _ ?_
  intro i
  have he := offset_mul σ p g i
  generalize h : g i = j at he ⊢
  have h' : g.symm j = i := by rw [← h, symm_apply_apply]
  subst i
  unfold interval
  simp only [he]
  rfl

/-- The identity in arity one acts as the identity map. -/
theorem vertexOp_unit (i : ℕ) (x : normalized A i) :
    vertexOp A 1 (fun _ : Fin 1 ↦ i) (by simp : ∑ _ : Fin 1, i = i) (fun _ ↦ x) = x := by
  apply Subtype.ext
  rw [vertexOp_val, koszul_one, one_zsmul, Fintype.prod_unique]
  have h : interval 1 (fun _ : Fin 1 ↦ i) (by simp : ∑ _ : Fin 1, i = i) default = 𝟙 ⦋i⦌ := by
    ext v : 3
    apply Fin.ext
    change v.val + offset 1 (fun _ : Fin 1 ↦ i) default = v.val
    simp [offset]
  rw [h, A.map_id]
  rfl

/-- Arity zero supplies the multiplicative unit. -/
theorem vertexOp_empty (x : ∀ _ : Fin 0, normalized A 0) :
    vertexOp A 1 (fun _ : Fin 0 ↦ 0) (by simp : ∑ _ : Fin 0, 0 = (0 : ℕ)) x = one A := by
  apply Subtype.ext
  rw [vertexOp_val, koszul_one, one_zsmul, Fintype.prod_empty]
  rfl

section

private theorem mapped_factor {u v w : SimplexCategory} (f : u ⟶ v) (g : v ⟶ w) (x : A.obj u) :
    (A.map g).hom ((A.map f).hom x) = (A.map (f ≫ g)).hom x :=
  ConcreteCategory.congr_hom (A.map_comp f g).symm x

end

/-- Operadic substitution for arbitrary block sizes and all numberings of the leaves. -/
theorem vertexOp_substitute (b : (Σ i, Fin (k i)) ≃ Fin m)
    (τ : ∀ i, Perm (Fin (k i))) (q : Fin m → ℕ) (e : ∑ i, q i = n)
    (x : ∀ i, normalized A (q i)) :
    vertexOp A (substitute b σ τ) q e x =
      koszul (blockOrder b) q •
      vertexOp A σ (blockDegree b q) (blockDegree_sum b q e) (fun i ↦
        vertexOp A (τ i) (fun v ↦ q (b ⟨i,v⟩)) (rfl : _ = blockDegree b q i)
          (fun v ↦ x (b ⟨i,v⟩))) := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, vertexOp_val, vertexOp_val, koszul_substitute]
  have step (i : Fin r) := vertexOp_val A (τ i) (fun v ↦ q (b ⟨i,v⟩))
    (rfl : _ = blockDegree b q i) (fun v ↦ x (b ⟨i,v⟩))
  simp only [step, map_zsmul, map_prod, mapped_factor, interval_substitute b σ τ q e]
  simp only [zsmul_eq_mul, Finset.prod_mul_distrib, Int.cast_mul, Int.cast_prod, mul_assoc]
  rw [← Equiv.prod_comp b (fun i ↦ (A.map (interval (substitute b σ τ) q e i)).hom (x i).val),
    Fintype.prod_sigma]

/-- Linear extension over the entire degree-zero module of the dg operad. -/
@[expose] def actionZero (e : ∑ i, p i = n) :
    (BE R r).X 0 →ₗ[R] ((Π i, normalized A (p i)) →ₘₗ[R] normalized A n) :=
  (Finsupp.linearCombination R (fun t ↦ vertexOp A (first t) p e)).comp
    (simplexCoordinates R r 0).toLinearMap

theorem actionZero_generator (e : ∑ i, p i = n) (t : («EΣ» r).nonDegenerate 0) (c : R) :
    actionZero A p e (generator R t c) = c • vertexOp A (first t) p e := by
  rw [actionZero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, simplexCoordinates_generator,
    Finsupp.linearCombination_single]

theorem actionZero_vertex (e : ∑ i, p i = n) :
    actionZero A p e (vertex R σ 1) = vertexOp A σ p e := by
  let t : («EΣ» r).nonDegenerate 0 :=
    ⟨(word _ _).symm (fun _ ↦ σ), by rw [SSet.nonDegenerate_zero]; trivial⟩
  exact (actionZero_generator A p e t 1).trans (one_smul _ _)

section

private theorem induction_vertex {P : (BE R r).X 0 → Prop}
    (hz : P 0) (hadd : ∀ a b, P a → P b → P (a+b))
    (hv : ∀ (t : («EΣ» r).nonDegenerate 0) (c : R), P (generator R t c))
    (a : (BE R r).X 0) : P a := by
  obtain ⟨a, rfl⟩ := (simplexCoordinates R r 0).symm.surjective a
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact hz
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | single t c =>
    rw [← simplexCoordinates_generator, LinearEquiv.symm_apply_apply]
    exact hv t c

end

theorem actionZero_natural (f : A ⟶ B) (e : ∑ i, p i = n) (a : (BE R r).X 0)
    (x : ∀ i, normalized A (p i)) :
    normMap f n (actionZero A p e a x) =
      actionZero B p e a (fun i ↦ normMap f (p i) (x i)) := by
  induction a using induction_vertex with
  | hz => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hv t c => rw [actionZero_generator, actionZero_generator, smul_apply,
      smul_apply, map_smul, vertexOp_natural]

theorem actionZero_equivariant (e : ∑ i, p i = n) (g : Perm (Fin r)) (a : (BE R r).X 0)
    (x : ∀ i, normalized A (p i)) :
    actionZero A p e ((dgAct R g).f 0 a) x =
      koszul g p • actionZero A (p ∘ g.symm) ((Equiv.sum_comp g.symm p).trans e) a
        (fun i ↦ x (g.symm i)) := by
  induction a using induction_vertex with
  | hz => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb, smul_add]
  | hv t c =>
    rw [generator_act, actionZero_generator, actionZero_generator, first_act,
      smul_apply, smul_apply, vertexOp_equivariant,
      smul_comm c]

section Composition

open MonoidalCategory

variable (S : LaxSymmetricShuffle R) (b : (Σ i, Fin (k i)) ≃ Fin m)
  (τ : ∀ i, Perm (Fin (k i)))

/-- Insert vertices at all inner nodes of the dg substitution. -/
@[expose] def insertVertices : BE R r ⟶ BE R m :=
  (ρ_ _).inv ≫
    (𝟙 _ ⊗ₘ (collapse (ChainComplex (ModuleCat.{0} R) ℕ) r).inv) ≫
    (𝟙 _ ⊗ₘ manyMap (fun i ↦ includeVertex R (τ i))) ≫ dgGamma S b

section

private theorem compose_inner (P : SetOperad) (y : ∀ i, P.obj (k i)) :
    (𝟙 (N R (P.obj r)) ⊗ₘ manyMap (fun i ↦ includeVertex R (y i))) ≫
      SetOperad.compose S P b =
    (𝟙 _ ⊗ₘ (collapse _ r).hom) ≫ (ρ_ _).hom ≫ push R (fun a ↦ P.sub b (a, y)) := by
  rw [SetOperad.compose, ← Category.assoc, S.right_unit, Category.assoc, Category.assoc, push_comp]
  rfl

private theorem insert_inner (P : SetOperad) (y : ∀ i, P.obj (k i)) :
    (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ (collapse (ChainComplex (ModuleCat.{0} R) ℕ) r).inv) ≫
      (𝟙 (N R (P.obj r)) ⊗ₘ manyMap (fun i ↦ includeVertex R (y i))) ≫
      SetOperad.compose S P b = push R (fun a ↦ P.sub b (a, y)) := by
  rw [compose_inner, ← Category.assoc (𝟙 _ ⊗ₘ (collapse _ r).inv), tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Category.id_comp, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id_assoc]

end

/-- The shuffle with vertices is determined by the unit law even for roots
of positive homological degree. -/
theorem insertVertices_eq : insertVertices S b τ = push R (fun a ↦ substitute b a τ) :=
  insert_inner S b permutationOperad τ

theorem insertVertices_vertex :
    (insertVertices S b τ).f 0 (vertex R σ 1) = vertex R (substitute b σ τ) 1 := by
  rw [insertVertices_eq]
  exact ConcreteCategory.congr_hom (vertex_push R σ (fun a ↦ substitute b a τ)) 1

/-- Action associativity evaluated on the generating tensors of degree zero. -/
theorem actionZero_substitute (q : Fin m → ℕ) (e : ∑ i, q i = n)
    (x : ∀ i, normalized A (q i)) :
    actionZero A q e ((insertVertices S b τ).f 0 (vertex R σ 1)) x =
      koszul (blockOrder b) q •
      actionZero A (blockDegree b q) (blockDegree_sum b q e) (vertex R σ 1) (fun i ↦
        actionZero A (fun v ↦ q (b ⟨i,v⟩)) (rfl : _ = blockDegree b q i) (vertex R (τ i) 1)
          (fun v ↦ x (b ⟨i,v⟩))) := by
  rw [insertVertices_vertex, actionZero_vertex, actionZero_vertex, vertexOp_substitute]
  have step (i : Fin r) := actionZero_vertex A (τ i) (fun v ↦ q (b ⟨i,v⟩))
    (rfl : _ = blockDegree b q i)
  simp only [step]

end Composition

/-- The identity vertex of arity two is the Alexander–Whitney product
on the nose, before taking cohomology. -/
theorem actionZero_binary (q : Fin 2 → ℕ) (e : q 0 + q 1 = n)
    (x : ∀ i, normalized A (q i)) :
    actionZero A q ((Fin.sum_univ_two q).trans e) (vertex R 1 1) x =
      product A e (x 0) (x 1) := by
  rw [actionZero_vertex]
  apply Subtype.ext
  rw [vertexOp_val, koszul_one, one_zsmul, Fin.prod_univ_two, product_val,
    Masullo.ADIV.PrimeComparison.HodgeTateCup.aw]
  have h₀ : offset 1 q 0 = 0 := by simp [offset]
  have h₁ : offset 1 q 1 = q 0 := by simp [offset]
  simp only [interval, h₀, h₁]

/-- The identity vertex in arity two represents the cup product for every
pair of cohomology classes and every choice of representatives. -/
theorem actionZero_cup (q : Fin 2 → ℕ) (e : q 0 + q 1 = n)
    (x : ∀ i, normalized A (q i))
    (a : ((totalization R).obj A).homology (q 0 : ℤ))
    (b : ((totalization R).obj A).homology (q 1 : ℤ))
    (ha : classInclusion A (q 0) a = residue A (q 0) (x 0))
    (hb : classInclusion A (q 1) b = residue A (q 1) (x 1)) :
    classInclusion A n (cup A e a b) =
      residue A n (actionZero A q ((Fin.sum_univ_two q).trans e) (vertex R 1 1) x) := by
  rw [actionZero_binary, cup_apply A e a b _ _ ha hb]

end Masullo.Complete.EInfinity
