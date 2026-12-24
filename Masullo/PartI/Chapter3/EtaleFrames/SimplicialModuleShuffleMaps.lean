module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShufflePaths
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.Algebra.Homology.ComplexShape.Signs

/-!
# Shuffle maps and descent through the Dold–Kan projector

The argument works in an abelian monoidal category with additive tensor.
This allows the very same construction with modules or with chain complexes
as coefficients. Only the free chains on the standard simplices are used
in the boundary calculation.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Simplicial
  AlgebraicTopology AlgebraicTopology.DoldKan
open scoped DoldKan

namespace Masullo.Complete.SimplicialShuffle

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

/-- Tensor of nonnegative complexes. Its diagonals are finite. -/
scoped instance chainMonoidal {D : Type*} [Category* D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] :
    MonoidalCategory (ChainComplex D ℕ) :=
  HomologicalComplex.monoidalCategory D (ComplexShape.down ℕ)

variable (A B : SimplicialObject C)

section Evaluation
open SSet SSet.stdSimplex
variable {p q n : ℕ}

private def evaluate (p q n : ℕ) :
    (((Δ[p] : SSet.{0}) ⊗ Δ[q]).chainComplex (A _⦋p⦌ ⊗ B _⦋q⦌)).X n ⟶ (A ⊗ B) _⦋n⦌ :=
  Cofan.IsColimit.desc (isColimitChainComplexXCofan _ _ _) fun z =>
    A.map (objEquiv z.1).op ⊗ₘ B.map (objEquiv z.2).op

@[reassoc]
private lemma ι_evaluate (z : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌) :
    ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex z ≫ evaluate A B p q n =
      A.map (objEquiv z.1).op ⊗ₘ B.map (objEquiv z.2).op :=
  Cofan.IsColimit.fac _ _ z

private lemma evaluate_d (p q n : ℕ) :
    evaluate A B p q (n+1) ≫ K[A ⊗ B].d (n+1) n =
      (((Δ[p] : SSet.{0}) ⊗ Δ[q]).chainComplex (A _⦋p⦌ ⊗ B _⦋q⦌)).d (n+1) n ≫
        evaluate A B p q n := by
  apply chainComplex_hom_ext
  intro z
  rw [ι_evaluate_assoc, AlternatingFaceMapComplex.obj_d_eq, ιChainComplex_d_assoc,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ι_evaluate,
    SimplicialObject.δ_def, Monoidal.tensorObj_map, tensorHom_comp_tensorHom,
    ← A.map_comp, ← B.map_comp]
  rfl

private def component (p q n : ℕ) (e : p+q = n) : A _⦋p⦌ ⊗ B _⦋q⦌ ⟶ (A ⊗ B) _⦋n⦌ :=
  shuffleChain.{0} _ p q n e ≫ evaluate A B p q n

private lemma component_eq (p q n : ℕ) (e : p+q = n) :
    component A B p q n e =
      ∑ s : Path p q n, s.sign • (A.map s.fst.op ⊗ₘ B.map s.snd.op) := by
  rw [component, Path.expansion, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_evaluate, Path.simplex, Equiv.apply_symm_apply]

private lemma xFaces (p q n : ℕ) (e : p+q = n) :
    shuffleChain.{0} (A _⦋p+1⦌ ⊗ B _⦋q⦌) p q n e ≫
        (∑ i : Fin (p+2), (-1 : ℤ)^i.val •
          (chainComplexMap (stdSimplex.δ i ▷ (Δ[q] : SSet.{0})) _).f n) ≫
        evaluate A B (p+1) q n =
      (K[A].d (p+1) p ▷ B _⦋q⦌) ≫ component A B p q n e := by
  rw [AlternatingFaceMapComplex.obj_d_eq, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.sum_comp, Preadditive.comp_sum, component_eq, Path.expansion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, zsmul_whiskerRight,
    Preadditive.zsmul_comp, Preadditive.sum_comp, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ι_chainComplexMap_f_assoc,
    ι_evaluate, whiskerRight_comp_tensorHom]
  rw [SimplicialObject.δ_def, ← A.map_comp]
  rfl

private lemma yFaces (p q n : ℕ) (e : p+q = n) :
    shuffleChain.{0} (A _⦋p⦌ ⊗ B _⦋q+1⦌) p q n e ≫
        (∑ i : Fin (q+2), (-1 : ℤ)^i.val •
          (chainComplexMap ((Δ[p] : SSet.{0}) ◁ stdSimplex.δ i) _).f n) ≫
        evaluate A B p (q+1) n =
      (A _⦋p⦌ ◁ K[B].d (q+1) q) ≫ component A B p q n e := by
  rw [AlternatingFaceMapComplex.obj_d_eq, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.sum_comp, Preadditive.comp_sum, component_eq, Path.expansion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, whiskerLeft_zsmul,
    Preadditive.zsmul_comp, Preadditive.sum_comp, Preadditive.comp_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ι_chainComplexMap_f_assoc,
    ι_evaluate, whiskerLeft_comp_tensorHom, SimplicialObject.δ_def, ← B.map_comp]
  rfl

private def shuffleX (n : ℕ) : (K[A] ⊗ K[B]).X n ⟶ K[A ⊗ B].X n :=
  mapBifunctorDesc fun p q e => component A B p q n e

@[reassoc]
private lemma ι_shuffleX (p q n : ℕ) (e : p+q = n) :
    ιTensorObj K[A] K[B] p q n e ≫ shuffleX A B n = component A B p q n e :=
  ι_mapBifunctorDesc _ _ _ _

private lemma boundary (p q n : ℕ) (e : p+q = n+1) :
    ιTensorObj K[A] K[B] p q (n+1) e ≫ shuffleX A B (n+1) ≫ K[A ⊗ B].d (n+1) n =
    ιTensorObj K[A] K[B] p q (n+1) e ≫ (K[A] ⊗ K[B]).d (n+1) n ≫ shuffleX A B n := by
  have hd : (K[A] ⊗ K[B]).d (n+1) n =
      mapBifunctor.D₁ _ _ (curriedTensor C) (ComplexShape.down ℕ) (n+1) n +
      mapBifunctor.D₂ _ _ (curriedTensor C) (ComplexShape.down ℕ) (n+1) n :=
    mapBifunctor.d_eq _ _ _ _ _ _
  rw [ι_shuffleX_assoc, component, Category.assoc, evaluate_d, ← Category.assoc,
    hd, Preadditive.add_comp, Preadditive.comp_add]
  rcases p with _ | p <;> rcases q with _ | q
  · omega
  · obtain rfl : n = q := by omega
    erw [shuffleChain_d_zero_succ, Category.assoc, yFaces, ChainComplex.ιTensorObj_D₁_zero_assoc,
      zero_comp, zero_add, ChainComplex.ιTensorObj_D₂_succ_assoc, pow_zero, one_smul, Category.assoc, ι_shuffleX]
    rfl
  · obtain rfl : n = p := by omega
    erw [shuffleChain_d_succ_zero, Category.assoc, xFaces, ChainComplex.ιTensorObj_D₂_zero_assoc,
      zero_comp, add_zero, ChainComplex.ιTensorObj_D₁_succ_assoc, ι_shuffleX]
    rfl
  · erw [shuffleChain_d_succ_succ, Preadditive.add_comp, Category.assoc, xFaces,
      Preadditive.zsmul_comp, Category.assoc, yFaces, ChainComplex.ιTensorObj_D₁_succ_assoc,
      ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc, ι_shuffleX, ι_shuffleX]
    rfl

end Evaluation

/-- Paper: RS Proposition 2.16, p. 9. The shuffle on alternating face complexes,
with the tensor differential and the sign of each path. -/
def modShuffle : K[A] ⊗ K[B] ⟶ K[A ⊗ B] where
  f := shuffleX A B
  comm' := by
    rintro _ n rfl
    exact mapBifunctor.hom_ext fun p q e => boundary A B p q n e

/-- Paper: RS Proposition 2.16, p. 9. Formula on each homogeneous summand. -/
@[reassoc]
theorem ι_modShuffle (p q n : ℕ) (e : p+q = n) :
    ιTensorObj K[A] K[B] p q n e ≫ (modShuffle A B).f n =
      ∑ s : Path p q n, s.sign • (A.map s.fst.op ⊗ₘ B.map s.snd.op) :=
  (ι_shuffleX A B p q n e).trans (component_eq A B p q n e)

section Descent

private lemma repeated {p q n : ℕ} (a : ⦋n+1⦌ ⟶ ⦋p⦌) (b : ⦋n+1⦌ ⟶ ⦋q⦌)
    (h : p+q < n+1) :
    ∃ (i : Fin (n+1)) (a' : ⦋n⦌ ⟶ ⦋p⦌) (b' : ⦋n⦌ ⟶ ⦋q⦌),
      a = SimplexCategory.σ i ≫ a' ∧ b = SimplexCategory.σ i ≫ b' := by
  let f : Fin (n+2) → Fin (p+q+1) := fun i =>
    ⟨(a.toOrderHom i).val + (b.toOrderHom i).val, by
      have ha : (a.toOrderHom i).val < p+1 := (a.toOrderHom i).isLt
      have hb : (b.toOrderHom i).val < q+1 := (b.toOrderHom i).isLt
      omega⟩
  have hf : ¬ StrictMono f := by
    intro H
    have := Fintype.card_le_of_injective _ H.injective
    simp only [Fintype.card_fin] at this
    omega
  rw [Fin.strictMono_iff_lt_succ] at hf
  obtain ⟨i, hi⟩ := not_forall.mp hf
  have ha := a.toOrderHom.monotone (Fin.castSucc_le_succ i)
  have hb := b.toOrderHom.monotone (Fin.castSucc_le_succ i)
  simp only [f, Fin.lt_def] at hi
  obtain ⟨a', ea⟩ := SimplexCategory.eq_σ_comp_of_not_injective' a i (by omega)
  obtain ⟨b', eb⟩ := SimplexCategory.eq_σ_comp_of_not_injective' b i (by omega)
  exact ⟨i, a', b', ea, eb⟩

private lemma kill {p q n : ℕ} (a : ⦋n⦌ ⟶ ⦋p⦌) (b : ⦋n⦌ ⟶ ⦋q⦌) (h : p+q < n) :
    (A.map a.op ⊗ₘ B.map b.op) ≫ (PInfty (X := A ⊗ B)).f n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, a', b', rfl, rfl⟩ := repeated a b h
    rw [op_comp, op_comp, A.map_comp, B.map_comp, ← tensorHom_comp_tensorHom,
      Category.assoc, ← Monoidal.tensorObj_map, ← SimplicialObject.σ_def,
      σ_comp_PInfty, comp_zero]

/-- Shuffling a degenerate first argument gives a degenerate chain.
The two projections must repeat a vertex at a common position. -/
@[reassoc]
theorem σ_modShuffle_left {p q n : ℕ} (i : Fin (p+1)) (e : p+1+q = n) :
    (A.σ i ▷ B _⦋q⦌) ≫ ιTensorObj K[A] K[B] (p+1) q n e ≫
      (modShuffle A B).f n ≫ (PInfty (X := A ⊗ B)).f n = 0 := by
  rw [ι_modShuffle_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, whiskerRight_comp_tensorHom_assoc,
    SimplicialObject.σ_def, ← A.map_comp, ← op_comp, kill A B _ _ (by omega), smul_zero]

/-- Shuffling a degenerate second argument gives a degenerate chain. -/
@[reassoc]
theorem σ_modShuffle_right {p q n : ℕ} (i : Fin (q+1)) (e : p+(q+1) = n) :
    (A _⦋p⦌ ◁ B.σ i) ≫ ιTensorObj K[A] K[B] p (q+1) n e ≫
      (modShuffle A B).f n ≫ (PInfty (X := A ⊗ B)).f n = 0 := by
  rw [ι_modShuffle_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, whiskerLeft_comp_tensorHom_assoc,
    SimplicialObject.σ_def, ← B.map_comp, ← op_comp, kill A B _ _ (by omega), smul_zero]

private theorem Q_left :
    (QInfty (X := A) ▷ K[B]) ≫ modShuffle A B ≫ PInfty = 0 := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q e => ?_
  change ιTensorObj K[A] K[B] p q n e ≫ _ = _ ≫ _
  rw [comp_f, comp_f, ι_whiskerRight_assoc, zero_f_apply, comp_zero]
  cases p with
  | zero => rw [QInfty_f_0, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  | succ p =>
    rw [QInfty_f, decomposition_Q, sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    erw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      σ_modShuffle_left, comp_zero, comp_zero]

private theorem Q_right :
    (K[A] ◁ QInfty (X := B)) ≫ modShuffle A B ≫ PInfty = 0 := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q e => ?_
  change ιTensorObj K[A] K[B] p q n e ≫ _ = _ ≫ _
  rw [comp_f, comp_f, ι_whiskerLeft_assoc, zero_f_apply, comp_zero]
  cases q with
  | zero => rw [QInfty_f_0, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  | succ q =>
    rw [QInfty_f, decomposition_Q, whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    erw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      σ_modShuffle_right, comp_zero, comp_zero]

theorem modShuffle_project :
    (PInfty (X := A) ⊗ₘ PInfty (X := B)) ≫ modShuffle A B ≫ PInfty =
      modShuffle A B ≫ PInfty := by
  have l := congrArg (fun f : K[A] ⟶ K[A] => (f ▷ K[B]) ≫ modShuffle A B ≫ PInfty)
    PInfty_add_QInfty
  have r := congrArg (fun f : K[B] ⟶ K[B] => (K[A] ◁ f) ≫ modShuffle A B ≫ PInfty)
    PInfty_add_QInfty
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Q_left, Q_right,
    add_zero, id_whiskerRight, whiskerLeft_id, Category.id_comp] at l r
  rw [tensorHom_def, Category.assoc, r, l]

/-- The canonical projection onto the normalized Moore summand is split. -/
@[reassoc]
theorem inclusion_projection :
    inclusionOfMooreComplexMap A ≫ PInftyToNormalizedMooreComplex A = 𝟙 _ :=
  (splitMonoInclusionOfMooreComplexMap A).id

/-- Paper: RS Proposition 2.16, p. 9. Shuffle on the normalized Moore summands. -/
def normShuffle : N[A] ⊗ N[B] ⟶ N[A ⊗ B] :=
  (inclusionOfMooreComplexMap A ⊗ₘ inclusionOfMooreComplexMap B) ≫
    modShuffle A B ≫ PInftyToNormalizedMooreComplex (A ⊗ B)

/-- The shuffle on normalized chains is induced by the shuffle before normalization. -/
@[reassoc]
theorem normShuffle_desc :
    (PInftyToNormalizedMooreComplex A ⊗ₘ PInftyToNormalizedMooreComplex B) ≫ normShuffle A B =
      modShuffle A B ≫ PInftyToNormalizedMooreComplex (A ⊗ B) := by
  apply (cancel_mono (inclusionOfMooreComplexMap (A ⊗ B))).mp
  erw [normShuffle, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
    PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
  erw [Category.assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
    modShuffle_project]

end Descent

section Laws

variable {A B} {A' B' : SimplicialObject C}

/-- Paper: RS Proposition 2.16, p. 9. Naturality in both arguments. -/
@[reassoc]
theorem modShuffle_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (AlternatingFaceMapComplex.map f ⊗ₘ AlternatingFaceMapComplex.map g) ≫ modShuffle A' B' =
      modShuffle A B ≫ AlternatingFaceMapComplex.map (f ⊗ₘ g) := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q e => ?_
  change ιTensorObj K[A] K[B] p q n e ≫ _ = ιTensorObj K[A] K[B] p q n e ≫ _
  rw [comp_f, comp_f, ι_tensorHom_f_assoc, ι_modShuffle, ι_modShuffle_assoc,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, AlternatingFaceMapComplex.map_f,
    AlternatingFaceMapComplex.map_f, AlternatingFaceMapComplex.map_f, Monoidal.tensorHom_app,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.naturality, g.naturality]

variable (A B) (D : SimplicialObject C)

private lemma assoc_sums {p q r m k n : ℕ} (e : p+q = m) (d : q+r = k) (l : m+r = n)
    (t : p+k = n) :
    ((ιTensorObj K[A] K[B] p q m e ≫ (modShuffle A B).f m) ▷ D _⦋r⦌) ≫
      ιTensorObj K[A ⊗ B] K[D] m r n l ≫ (modShuffle (A ⊗ B) D).f n ≫
        (α_ A B D).hom.app (Opposite.op ⦋n⦌) =
    (α_ (A _⦋p⦌) (B _⦋q⦌) (D _⦋r⦌)).hom ≫
      (A _⦋p⦌ ◁ (ιTensorObj K[B] K[D] q r k d ≫ (modShuffle B D).f k)) ≫
        ιTensorObj K[A] K[B ⊗ D] p k n t ≫ (modShuffle A (B ⊗ D)).f n := by
  rw [ι_modShuffle, ι_modShuffle_assoc, ι_modShuffle, ι_modShuffle,
    sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp,
    Preadditive.comp_sum]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Path.Three.reindex (n := n) e d
  intro s
  obtain ⟨a, b, c⟩ := s.coordinates e d
  simp only [zsmul_whiskerRight, whiskerLeft_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, Monoidal.tensorObj_map,
    Monoidal.associator_hom_app]
  erw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← A.map_comp, ← B.map_comp, ← B.map_comp, ← D.map_comp,
    ← op_comp, ← op_comp, ← op_comp, ← op_comp, a, b, c, associator_naturality]
  rw [mul_comm, s.signs e d, mul_comm]

/-- Paper: RS Proposition 2.16, p. 9. Associativity via the two decompositions
of each ordered three-block shuffle. -/
theorem modShuffle_assoc :
    (modShuffle A B ▷ K[D]) ≫ modShuffle (A ⊗ B) D ≫
        AlternatingFaceMapComplex.map (α_ A B D).hom =
      (α_ K[A] K[B] K[D]).hom ≫ (K[A] ◁ modShuffle B D) ≫ modShuffle A (B ⊗ D) := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro p q r e
  change p + q + r = n at e
  have t : p + (q+r) = n := by omega
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ p q r (p+q) n rfl e]
  simp only [comp_f, Category.assoc]
  erw [ι_ι_associator_hom_assoc _ _ _ p q r _ _ _ rfl rfl e t,
    ι_whiskerRight_assoc, ι_whiskerLeft_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc]
  exact assoc_sums A B D rfl rfl e t

/-- Paper: RS Proposition 2.16, p. 9. The unit includes the constant tensor unit in degree zero. -/
def modUnit (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] :
    𝟙_ (ChainComplex C ℕ) ⟶ K[𝟙_ (SimplicialObject C)] :=
  HomologicalComplex.mkHomFromSingle (𝟙 (𝟙_ C)) (fun i h => by simp at h)

private lemma modUnit_zero :
    (singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ C)).inv ≫ (modUnit C).f 0 = 𝟙 _ := by
  rw [modUnit, mkHomFromSingle_f, Category.comp_id, Iso.inv_hom_id]

theorem modShuffle_left_unit :
    (λ_ K[A]).hom = (modUnit C ▷ K[A]) ≫ modShuffle (𝟙_ _) A ≫
      AlternatingFaceMapComplex.map (λ_ A).hom := by
  apply (cancel_epi (λ_ K[A]).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  simp only [id_f, comp_f, leftUnitor_inv_f, Category.assoc]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, modUnit_zero, id_whiskerRight,
    Category.id_comp, ι_modShuffle_assoc, Fintype.sum_eq_single (Path.col n),
    Path.col_sign, one_smul, Path.col_snd, A.map_id, Monoidal.tensorUnit_map,
    tensorHom_id, id_whiskerRight, Category.id_comp, AlternatingFaceMapComplex.map_f,
    Monoidal.leftUnitor_hom_app, Iso.inv_hom_id]
  exact fun s hs => (hs (Path.eq_col s rfl)).elim

theorem modShuffle_right_unit :
    (ρ_ K[A]).hom = (K[A] ◁ modUnit C) ≫ modShuffle A (𝟙_ _) ≫
      AlternatingFaceMapComplex.map (ρ_ A).hom := by
  apply (cancel_epi (ρ_ K[A]).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  simp only [id_f, comp_f, rightUnitor_inv_f, Category.assoc]
  erw [ι_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, modUnit_zero, whiskerLeft_id,
    Category.id_comp, ι_modShuffle_assoc, Fintype.sum_eq_single (Path.row n),
    Path.row_sign, one_smul, Path.row_fst, A.map_id, Monoidal.tensorUnit_map,
    tensorHom_id, id_whiskerRight, Category.id_comp, AlternatingFaceMapComplex.map_f,
    Monoidal.rightUnitor_hom_app, Iso.inv_hom_id]
  exact fun s hs => (hs (Path.eq_row s rfl)).elim

variable [BraidedCategory C]

/-- Paper: RS (2.5), p. 9. The signed interchange of complexes is precisely
the permutation of the two shuffle blocks with sign `(-1)^(p*q)`. -/
theorem modShuffle_symmetry :
    (tensorBraiding K[A] K[B]).hom ≫ modShuffle B A =
      modShuffle A B ≫ AlternatingFaceMapComplex.map (β_ A B).hom := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q e => ?_
  change ιTensorObj K[A] K[B] p q n e ≫ _ = ιTensorObj K[A] K[B] p q n e ≫ _
  erw [comp_f, comp_f, ιTensorObj_tensorBraiding_hom_f_assoc, Units.smul_def,
    ComplexShape.val_σ_down_ℕ, Preadditive.zsmul_comp, Category.assoc,
    ι_modShuffle, ι_modShuffle_assoc, Preadditive.comp_sum, Preadditive.sum_comp,
    Finset.smul_sum, ← Equiv.sum_comp (Path.swapEquiv (p := p) (q := q) (n := n))]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (-1 : ℤ)^(p*q) • ((β_ (A _⦋p⦌) (B _⦋q⦌)).hom ≫
    (s.swap.sign • (B.map s.swap.fst.op ⊗ₘ A.map s.swap.snd.op))) = _
  erw [Path.swap_fst, Path.swap_snd, Preadditive.comp_zsmul, smul_smul,
    Preadditive.zsmul_comp, ← s.swap_sign, BraidedCategory.braiding_naturality]

end Laws

section NormalizedLaws

local notation "πₙ" => PInftyToNormalizedMooreComplex
local notation "Kmap" => AlternatingFaceMapComplex.map
local notation "Nmap" => NormalizedMooreComplex.map

private lemma cancelSplit {X Y Z : ChainComplex C ℕ} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : g ≫ f = 𝟙 Y) {a b : Y ⟶ Z} (e : f ≫ a = f ≫ b) : a = b := by
  simpa only [← Category.assoc, h, Category.id_comp] using congrArg (g ≫ ·) e

private lemma cancelPair {Z : ChainComplex C ℕ} {f g : N[A] ⊗ N[B] ⟶ Z}
    (e : (πₙ A ⊗ₘ πₙ B) ≫ f = (πₙ A ⊗ₘ πₙ B) ≫ g) : f = g := by
  refine cancelSplit _ (inclusionOfMooreComplexMap A ⊗ₘ inclusionOfMooreComplexMap B) ?_ e
  erw [tensorHom_comp_tensorHom, inclusion_projection, inclusion_projection, id_tensorHom,
    whiskerLeft_id]

/-- Paper: RS Proposition 2.16, p. 9. The induced unit for normalized chains. -/
def normUnit (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] :
    𝟙_ (ChainComplex C ℕ) ⟶ N[𝟙_ (SimplicialObject C)] := modUnit C ≫ πₙ _

variable {A B} {A' B' : SimplicialObject C}

theorem normShuffle_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (Nmap f ⊗ₘ Nmap g) ≫ normShuffle A' B' = normShuffle A B ≫ Nmap (f ⊗ₘ g) := by
  apply cancelPair
  erw [tensorHom_comp_tensorHom_assoc, ← PInftyToNormalizedMooreComplex_naturality,
    ← PInftyToNormalizedMooreComplex_naturality, ← tensorHom_comp_tensorHom_assoc,
    normShuffle_desc, modShuffle_naturality_assoc, normShuffle_desc_assoc,
    PInftyToNormalizedMooreComplex_naturality]

variable (A B) (D : SimplicialObject C)

@[reassoc]
private lemma tensor_proj_left :
    ((πₙ A ⊗ₘ πₙ B) ⊗ₘ πₙ D) ≫ (normShuffle A B ▷ N[D]) ≫ normShuffle (A ⊗ B) D =
      (modShuffle A B ▷ K[D]) ≫ modShuffle (A ⊗ B) D ≫ πₙ _ := by
  rw [tensorHom_comp_whiskerRight_assoc, normShuffle_desc,
    ← normShuffle_desc (A ⊗ B) D, whiskerRight_comp_tensorHom_assoc]

@[reassoc]
private lemma tensor_proj_right :
    (πₙ A ⊗ₘ (πₙ B ⊗ₘ πₙ D)) ≫ (N[A] ◁ normShuffle B D) ≫ normShuffle A (B ⊗ D) =
      (K[A] ◁ modShuffle B D) ≫ modShuffle A (B ⊗ D) ≫ πₙ _ := by
  rw [tensorHom_comp_whiskerLeft_assoc, normShuffle_desc,
    ← normShuffle_desc A (B ⊗ D), whiskerLeft_comp_tensorHom_assoc]

theorem normShuffle_assoc :
    (normShuffle A B ▷ N[D]) ≫ normShuffle (A ⊗ B) D ≫ Nmap (α_ A B D).hom =
      (α_ N[A] N[B] N[D]).hom ≫ (N[A] ◁ normShuffle B D) ≫ normShuffle A (B ⊗ D) := by
  refine cancelSplit ((πₙ A ⊗ₘ πₙ B) ⊗ₘ πₙ D)
    ((inclusionOfMooreComplexMap A ⊗ₘ inclusionOfMooreComplexMap B) ⊗ₘ
      inclusionOfMooreComplexMap D) ?_ ?_
  · erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, inclusion_projection,
      inclusion_projection, inclusion_projection, id_tensorHom, whiskerLeft_id,
      id_tensorHom, whiskerLeft_id]
  · rw [tensor_proj_left_assoc, associator_naturality_assoc, tensor_proj_right,
      ← PInftyToNormalizedMooreComplex_naturality, reassoc_of% modShuffle_assoc A B D]

theorem normShuffle_left_unit :
    (λ_ N[A]).hom = (normUnit C ▷ N[A]) ≫ normShuffle (𝟙_ _) A ≫ Nmap (λ_ A).hom := by
  refine cancelSplit (𝟙_ _ ◁ πₙ A) (𝟙_ _ ◁ inclusionOfMooreComplexMap A) ?_ ?_
  · erw [← whiskerLeft_comp, inclusion_projection, whiskerLeft_id]
  · rw [leftUnitor_naturality, modShuffle_left_unit, Category.assoc, Category.assoc,
      PInftyToNormalizedMooreComplex_naturality, normUnit, comp_whiskerRight,
      Category.assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc (πₙ _) (πₙ A), normShuffle_desc_assoc]

theorem normShuffle_right_unit :
    (ρ_ N[A]).hom = (N[A] ◁ normUnit C) ≫ normShuffle A (𝟙_ _) ≫ Nmap (ρ_ A).hom := by
  refine cancelSplit (πₙ A ▷ 𝟙_ _) (inclusionOfMooreComplexMap A ▷ 𝟙_ _) ?_ ?_
  · erw [← comp_whiskerRight, inclusion_projection, id_whiskerRight]; rfl
  · rw [rightUnitor_naturality, modShuffle_right_unit, Category.assoc, Category.assoc,
      PInftyToNormalizedMooreComplex_naturality, normUnit, whiskerLeft_comp,
      Category.assoc, ← whisker_exchange_assoc, ← tensorHom_def_assoc (πₙ A) (πₙ _), normShuffle_desc_assoc]

theorem normShuffle_symmetry [BraidedCategory C] :
    (tensorBraiding N[A] N[B]).hom ≫ normShuffle B A =
      normShuffle A B ≫ Nmap (β_ A B).hom := by
  apply cancelPair
  erw [tensorBraiding_hom_naturality_assoc, normShuffle_desc, ← Category.assoc,
    modShuffle_symmetry, Category.assoc, PInftyToNormalizedMooreComplex_naturality,
    normShuffle_desc_assoc]

end NormalizedLaws

end Masullo.Complete.SimplicialShuffle
