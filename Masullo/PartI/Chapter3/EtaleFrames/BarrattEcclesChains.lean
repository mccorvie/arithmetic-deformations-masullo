module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesSimplicial
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Basis.Defs
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesChains_Imports

/-!
# Normalized chains, the regular representation and the augmentation

RS Definition 2.11 and Remark 2.19, pp. 8–9. We use the normalized complex
in Mathlib. Its quotient map kills degenerate simplices. In each degree the
basis with first vertex 1 gives coordinates in a sum of right group rings.
-/

public section
noncomputable section
namespace Masullo.Complete.BarrattEccles

open CategoryTheory Limits Equiv
open scoped Simplicial

variable (R : Type) [CommRing R] {A B C : Type} {r n : ℕ}

/-- Normalized free chains of the nerve of the translation category on `A`. -/
@[expose] def N (A : Type) : ChainComplex (ModuleCat R) ℕ :=
  (E A).normalizedChainComplex (ModuleCat.of R R)

/-- The induced map of normalized complexes. -/
@[expose] def push (f : A → B) : N R A ⟶ N R B :=
  SSet.normalizedChainComplexMap (EMap f) (ModuleCat.of R R)

theorem push_comp (f : A → B) (g : B → C) :
    push R f ≫ push R g = push R (g ∘ f) :=
  ((SSet.normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_comp (EMap f) (EMap g)).symm

theorem push_id : push R (id : A → A) = 𝟙 _ := by
  rw [push, EMap_id]
  exact (SSet.normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_id (E A)

/-- Paper: RS Definition 2.11, p. 8, with Remark 2.19, p. 9.
The arity complex consists of normalized free chains on the permutation nerve. -/
@[expose] def BE (r : ℕ) := N R (Perm (Fin r))

/-- The action commutes with the differential. -/
@[expose] def dgAct (g : Perm (Fin r)) : BE R r ⟶ BE R r :=
  push R (· * g)

theorem dgAct_one : dgAct R (1 : Perm (Fin r)) = 𝟙 _ :=
  (congrArg (push R) (show (· * (1 : Perm (Fin r))) = id from funext mul_one)).trans
    (push_id R)

theorem dgAct_mul (g h : Perm (Fin r)) : dgAct R g ≫ dgAct R h = dgAct R (g * h) :=
  (push_comp R (· * g) (· * h)).trans (congrArg (push R) (funext fun _ ↦ mul_assoc _ _ _))

/-- Coefficient `a` on a single nondegenerate simplex. -/
@[expose] def generator (x : («EΣ» r).nonDegenerate n) (a : R) : (BE R r).X n :=
  («EΣ» r).ιNormalizedChainComplex (R := ModuleCat.of R R) x.val a

theorem generator_act (x : («EΣ» r).nonDegenerate n) (a : R) (g : Perm (Fin r)) :
    (dgAct R g).f n (generator R x a) = generator R (actND g x) a :=
  congrArg (fun f : ModuleCat.of R R ⟶ (BE R r).X n ↦ f a)
    (SSet.ι_normalizedChainComplexMap_f (act g) (ModuleCat.of R R) x.val)

/-- The normalized basis before grouping by orbits. -/
def simplexCoordinates (r n : ℕ) :
    (BE R r).X n ≃ₗ[R] ((«EΣ» r).nonDegenerate n →₀ R) :=
  (((«EΣ» r).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit R R _)).toLinearEquiv

theorem simplexCoordinates_generator (x : («EΣ» r).nonDegenerate n) (a : R) :
    simplexCoordinates R r n (generator R x a) = Finsupp.single x a :=
  congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R ((«EΣ» r).nonDegenerate n →₀ R) ↦ f a)
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      ((«EΣ» r).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n)
      (ModuleCat.finsuppCoconeIsColimit R R _) ⟨x⟩)

/-- Paper: RS Definition 2.11, p. 8. Coordinates for a free right
`R[Σᵣ]`-basis indexed by words starting at 1. See `coordinates_act`. -/
def coordinates (r n : ℕ) :
    (BE R r).X n ≃ₗ[R] (Reps r n →₀ MonoidAlgebra R (Perm (Fin r))) :=
  (simplexCoordinates R r n).trans <|
    (Finsupp.mapDomain.linearEquiv R R (orbitEquiv r n).symm).trans <|
      (Finsupp.curryLinearEquiv R).trans
        (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv R).symm)

theorem coordinates_generator (x : Reps r n) (g : Perm (Fin r)) (a : R) :
    coordinates R r n (generator R (orbitEquiv r n (x, g)) a) =
      Finsupp.single x (MonoidAlgebra.single g a) := by
  simp only [coordinates, LinearEquiv.trans_apply, simplexCoordinates_generator,
    Finsupp.mapDomain.coe_linearEquiv, Finsupp.mapDomain_single, Equiv.symm_apply_apply]
  change Finsupp.mapRange _ (map_zero _) (Finsupp.single (x, g) a).curry = _
  rw [Finsupp.curry_single, Finsupp.mapRange_single]
  rfl

/-- Right translation becomes right multiplication in each copy of the group ring. -/
theorem coordinates_act (v : (BE R r).X n) (h : Perm (Fin r)) (t : Reps r n) :
    coordinates R r n ((dgAct R h).f n v) t =
      coordinates R r n v t * MonoidAlgebra.single h 1 := by
  classical
  obtain ⟨v, rfl⟩ := (simplexCoordinates R r n).symm.surjective v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_mul]
  | single s a =>
    obtain ⟨⟨x, g⟩, rfl⟩ := (orbitEquiv r n).surjective s
    rw [← simplexCoordinates_generator, LinearEquiv.symm_apply_apply, generator_act,
      orbitEquiv_act, coordinates_generator, coordinates_generator]
    by_cases ht : x = t
    · subst t; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm ht)]

section

open MulOpposite

/-- Right group ring coordinates, in the convention of Mathlib's left modules. -/
def rightCoordinates (r n : ℕ) :
    (BE R r).X n ≃ₗ[R] (Reps r n →₀ (MonoidAlgebra R (Perm (Fin r)))ᵐᵒᵖ) :=
  (coordinates R r n).trans (Finsupp.mapRange.linearEquiv (opLinearEquiv R))

/-- The module structure transported from the right regular representation.
It is scoped to avoid changing instance search on other normalized complexes. -/
scoped instance rightModule (r n : ℕ) :
    Module (MonoidAlgebra R (Perm (Fin r)))ᵐᵒᵖ ((BE R r).X n) :=
  (rightCoordinates R r n).toAddEquiv.module _

scoped instance rightScalarTower (r n : ℕ) :
    IsScalarTower R (MonoidAlgebra R (Perm (Fin r)))ᵐᵒᵖ ((BE R r).X n) :=
  LinearEquiv.isScalarTower _ (rightCoordinates R r n)

/-- Paper: RS Definition 2.11, p. 8. The right group ring basis in degree `n`. -/
def groupRingBasis (r n : ℕ) :
    Module.Basis (Reps r n) (MonoidAlgebra R (Perm (Fin r)))ᵐᵒᵖ ((BE R r).X n) :=
  Module.Basis.ofRepr ((rightCoordinates R r n).toAddEquiv.linearEquiv _)

theorem groupRingBasis_repr (v : (BE R r).X n) (t : Reps r n) :
    (groupRingBasis R r n).repr v t = op (coordinates R r n v t) := by rfl

theorem groupRingBasis_apply (t : Reps r n) :
    groupRingBasis R r n t = generator R t.val 1 := by
  classical
  have ht : orbitEquiv r n (t, 1) = t.val := (orbitEquiv_apply t 1).trans (actND_one t.val)
  apply (groupRingBasis R r n).repr.injective
  rw [Module.Basis.repr_self, ← ht]
  ext s : 1
  rw [groupRingBasis_repr, coordinates_generator]
  by_cases h : s = t
  · subst s; simp; rfl
  · simp [Finsupp.single_eq_of_ne h]

/-- The group ring action on the normalized complex extends the simplicial action. -/
theorem groupRing_act (h : Perm (Fin r)) (v : (BE R r).X n) :
    op (MonoidAlgebra.of R _ h) • v = (dgAct R h).f n v := by
  apply (groupRingBasis R r n).repr.injective
  ext t : 1
  rw [map_smul, Finsupp.smul_apply, groupRingBasis_repr, groupRingBasis_repr,
    coordinates_act, op_mul, MonoidAlgebra.of_apply]
  rfl

/-- The boundary is right group ring linear. -/
theorem d_groupRing (a : MonoidAlgebra R (Perm (Fin r))) (v : (BE R r).X n) (m : ℕ) :
    (BE R r).d n m (op a • v) = op a • (BE R r).d n m v := by
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    rw [groupRing_act, groupRing_act]
    exact congrArg (fun f : (BE R r).X n ⟶ (BE R r).X m ↦ f v) ((dgAct R h).comm n m)
  | add a b ha hb => rw [MulOpposite.op_add, add_smul, map_add, ha, hb, add_smul]
  | smul c a ha => rw [op_smul, smul_assoc, map_smul, ha, smul_assoc]

end

/-- The point model of the commutativity operad, independent of arity.
`comIso` identifies it with a single copy of `R` in degree zero. -/
@[expose] def Com := N R Unit

/-- The vertex on a given element. -/
@[expose] def vertex (a : A) : ModuleCat.of R R ⟶ (N R A).X 0 :=
  (E A).ιNormalizedChainComplex ((word _ _).symm (fun _ ↦ a))

theorem vertex_push (a : A) (f : A → B) :
    vertex R a ≫ (push R f).f 0 = vertex R (f a) :=
  SSet.ι_normalizedChainComplexMap_f (EMap f) (ModuleCat.of R R)
    ((word _ _).symm (fun _ ↦ a))

/-- The unit chain map determined by a vertex. -/
@[expose] def includeVertex (a : A) :
    (ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R R) ⟶ N R A :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (vertex R a)

theorem includeVertex_push (a : A) (f : A → B) :
    includeVertex R a ≫ push R f = includeVertex R (f a) := by
  apply (ChainComplex.fromSingle₀Equiv _ _).injective
  simp only [ChainComplex.fromSingle₀Equiv_apply, HomologicalComplex.comp_f,
    includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, vertex_push]

theorem com_succ_zero (n : ℕ) : IsZero ((Com R).X (n + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  apply SSet.normalizedChainComplex_hom_ext (X := E Unit) (R := ModuleCat.of R R)
  intro x hx
  exfalso
  apply ((E Unit).mem_nonDegenerate_iff_notMem_degenerate x).mp hx
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact Set.mem_iUnion.mpr ⟨0, (word Unit _).symm (fun _ ↦ ()),
    (word Unit _).injective (Subsingleton.elim _ _)⟩

section

private theorem vertex_isIso : IsIso (vertex R ()) := by
  let hc := (E Unit).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) 0
  let f := fun _ : (E Unit).nonDegenerate 0 ↦ 𝟙 (ModuleCat.of R R)
  have h (x : (E Unit).nonDegenerate 0) :
      (E Unit).ιNormalizedChainComplex x.val ≫ Cofan.IsColimit.desc hc f = 𝟙 _ :=
    Cofan.IsColimit.fac hc f x
  refine ⟨Cofan.IsColimit.desc hc f, h ⟨_, by rw [SSet.nonDegenerate_zero]; trivial⟩, ?_⟩
  apply SSet.normalizedChainComplex_hom_ext (X := E Unit) (R := ModuleCat.of R R)
  intro x hx
  erw [← Category.assoc, h ⟨x, hx⟩, Category.id_comp]

end

/-- The unique vertex identifies the tensor unit with normalized chains on a point. -/
def comIso : (ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R R) ≅ Com R := by
  have hi : ∀ n, IsIso ((includeVertex R ()).f n) := by
    rintro (_ | n)
    · rw [includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      exact vertex_isIso R
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ _ (Nat.succ_ne_zero n)).isIso
        (com_succ_zero R n) _
  letI := HomologicalComplex.Hom.isIso_of_components (includeVertex R ())
  exact (asIso (includeVertex R ()) : _ ≅ N R Unit)

theorem comIso_hom : (comIso R).hom = includeVertex R () := by rfl

/-- Augmentation induced by the unique map to the point. -/
@[expose] def ε (r : ℕ) : BE R r ⟶ Com R := push R (fun _ ↦ ())

theorem ε_act (g : Perm (Fin r)) : dgAct R g ≫ ε R r = ε R r :=
  push_comp R (· * g) (fun _ ↦ ())

theorem ε_vertex (g : Perm (Fin r)) : includeVertex R g ≫ ε R r = includeVertex R () :=
  includeVertex_push R g (fun _ ↦ ())

theorem ε_unit : includeVertex R (1 : Perm (Fin 1)) ≫ ε R 1 = includeVertex R () :=
  ε_vertex R _

/-- Restrict a simplicial contraction to the normalized direct summand. -/
def normalizedContraction (a : A) :
    Homotopy (push R (fun _ : A ↦ a)) (𝟙 (N R A)) := by
  let M := ModuleCat.of R R
  have h := (((contract a).chainComplexMap M).symm.compRight
    ((E A).toNormalizedChainComplex M)).compLeft ((E A).fromNormalizedChainComplex M)
  refine h.trans (.ofEq ?_)
  have hi : SSet.chainComplexMap (𝟙 (E A)) M = 𝟙 _ :=
    ((SSet.chainComplexFunctor _).obj M).map_id _
  rw [hi, Category.id_comp, SSet.fromNormalizedChainComplex_toNormalizedChainComplex]
  rfl

/-- Paper: RS Definition 2.11, p. 8. The augmentation is an aritywise
chain homotopy equivalence, with section given by the identity permutation. -/
def augmentationEquiv (r : ℕ) : HomotopyEquiv (BE R r) (Com R) where
  hom := ε R r
  inv := push R (fun _ : Unit ↦ (1 : Perm (Fin r)))
  homotopyHomInvId := (Homotopy.ofEq (push_comp R (fun _ ↦ ()) (fun _ ↦ 1))).trans
    (normalizedContraction R 1)
  homotopyInvHomId := Homotopy.ofEq <|
    (push_comp R (fun _ : Unit ↦ (1 : Perm (Fin r))) (fun _ ↦ ())).trans (push_id R)

theorem augmentationEquiv_hom (r : ℕ) : (augmentationEquiv R r).hom = ε R r := by rfl

theorem augmentationEquiv_inv (r : ℕ) :
    (augmentationEquiv R r).inv = push R (fun _ : Unit ↦ (1 : Perm (Fin r))) := by rfl

theorem ε_quasiIso (r : ℕ) : QuasiIso (ε R r) :=
  (augmentationEquiv R r).quasiIso_hom

end Masullo.Complete.BarrattEccles
