module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_CupOne
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_External
public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapter

/-!
# Algebras over the normalized Barratt–Eccles operad

Paper: Complete I.1.6.4.3, p. 46. We use multilinear operations on
homogeneous elements, regarding chain degree n as cochain degree -n.
The variables of substitution are ordered first by parent, then by slot.
The formulas include both the permutation of the leaves and the movement
of the inner operations past the preceding blocks of leaves.

We record the nullary and binary identity vertices in coordinates.
Substitution into consecutive blocks gives both units and associativity.
The differential at the binary vertex and edge gives the Leibniz rule
and the commutativity homotopy.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory HomologicalComplex BarrattEccles Equiv External

variable {R : CommRingCat.{0}}

/-- The operations, linear in the chain and multilinear in its arguments.
The binary and nullary coordinates are identified with evaluations below. -/
structure BEOperations (R : CommRingCat.{0}) where
  X : CochainComplex (ModuleCat.{0} R) ℤ
  act {r n : ℕ} (p : Fin r → ℤ) :
    ((BE R).obj r).X n →ₗ[R] ((Π i, X.X (p i)) →ₘₗ[R] X.X ((∑ i, p i) - n))
  mul (p q : ℤ) : X.X p →ₗ[R] X.X q →ₗ[R] X.X (p+q)
  one : X.X 0

namespace BEOperations
variable (A : BEOperations R) {r m : ℕ}
local notation "op" r => Homogeneous (DGOperad.obj (BE R) r)

/-- Evaluate on a list of homogeneous inputs. -/
@[expose] def run (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) : (Σ i : ℤ, ↥(A.X.X i)) :=
  ⟨_, A.act (fun i ↦ (x i).1) a.val (fun i ↦ (x i).2)⟩

/-- The identity permutation in arity r. -/
@[expose] def identityVertex (R : CommRingCat.{0}) (r : ℕ) : Homogeneous ((BE R).obj r) :=
  ⟨0, vertex R (1 : Perm (Fin r)) 1⟩

/-- Transport a homogeneous result to an explicitly specified degree. -/
@[expose] def term (n : ℤ) (x : (Σ i : ℤ, ↥(A.X.X i))) : A.X.X n :=
  if h : x.1 = n then (A.X.XIsoOfEq h).hom x.2 else 0

/-- Differential of the operad factor, zero on vertices. -/
@[expose] def firstTerm (n : ℤ) (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) : A.X.X n :=
  if a.deg = 0 then 0 else
    A.term n (A.run ⟨a.deg-1, ((BE R).obj r).d _ _ a.val⟩ x)

/-- Differentiate one argument, including the sign from the chain factor. -/
@[expose] def inputTerm (n : ℤ) (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) (i : Fin r) : A.X.X n :=
  let y : (Σ i : ℤ, ↥(A.X.X i)) := ⟨(x i).1 + 1, A.X.d _ _ (x i).2⟩
  let d : ℤ := (∑ j, if j < i then (x j).1 else 0) - a.deg
  d.negOnePow • A.term n (A.run a (Function.update x i y))

/-- The full signed action identities on homogeneous pure tensors. -/
structure Laws : Prop where
  unit (x : (Σ i : ℤ, ↥(A.X.X i))) : A.run (r := 1) ⟨0, (BE R).unit.f 0 (1 : R)⟩ (fun _ ↦ x) = x
  equivariant {r : ℕ} (g : Perm (Fin r)) (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) :
    let y := A.run a (x ∘ g.symm)
    A.run (Homogeneous.map ((BE R).action g) a) x =
      ⟨y.1, (-1 : R) ^ inversions g.symm (fun i ↦ (x i).1.natAbs) • y.2⟩
  substitute {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (a : op r) (d : ∀ i, op (k i)) (x : Fin m → (Σ i : ℤ, ↥(A.X.X i))) :
    let y := A.run a (fun i ↦ A.run (d i) (fun j ↦ x (b ⟨i,j⟩)))
    let e := crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)
    A.run (Homogeneous.map ((BE R).sub b) (a.pair (Homogeneous.pack d))) x =
      ⟨y.1, (-1 : R)^e • y.2⟩
  differential {r : ℕ} (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) :
    let y := A.run a x
    A.X.d y.1 (y.1+1) y.2 = A.firstTerm (y.1+1) a x + ∑ i, A.inputTerm (y.1+1) a x i
  nullary : A.run (identityVertex R 0) Fin.elim0 = ⟨0, A.one⟩
  binary (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    A.run (identityVertex R 2) ![⟨p,x⟩,⟨q,y⟩] = ⟨p+q, A.mul p q x y⟩

section Substitution
variable {A : BEOperations R}
open MonoidalCategory Homogeneous
open scoped TensorProduct
local notation "D[" R "]" => ChainComplex (ModuleCat R : Type 1) ℕ
variable {U V W Z : ChainComplex (ModuleCat.{0} R) ℕ}

private theorem map_pair (f : U ⟶ W) (g : V ⟶ Z) (x : Homogeneous U) (y : Homogeneous V) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y) :=
  congrArg (Homogeneous.mk (x.deg+y.deg))
    (ConcreteCategory.congr_hom (ι_tensorHom f g x.deg y.deg _ rfl) (x.val ⊗ₜ[R] y.val))

private def scalar (R : CommRingCat.{0}) :
    Homogeneous (𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ)) := ⟨0, (1 : R)⟩

private theorem undo (e : U ≅ V) (x : Homogeneous U) (y : Homogeneous V)
    (h : map e.hom x = y) : map e.inv y = x := by
  subst y
  change map (e.hom ≫ e.inv) x = _
  rw [Iso.hom_inv_id]
  rfl

private theorem right (x : Homogeneous U) :
    map (ρ_ U).inv x = pair x (scalar R) := by
  apply undo
  exact congrArg (Homogeneous.mk x.deg) ((ConcreteCategory.congr_hom
    (ι_rightUnitor_hom_f U x.deg) (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

private theorem left (x : Homogeneous U) :
    map (λ_ U).inv x = pair (scalar R) x := by
  apply undo
  have he (i : ℕ) (hi : (scalar R).deg + x.deg = i) :
      pair (scalar R) x =
        ⟨i, ιTensorObj _ U _ _ i hi ((scalar R).val ⊗ₜ[R] x.val)⟩ := by subst i; rfl
  rw [he x.deg (Nat.zero_add _)]
  exact congrArg (Homogeneous.mk x.deg) ((ConcreteCategory.congr_hom
    (ι_leftUnitor_hom_f U x.deg) ((1 : R) ⊗ₜ[R] x.val)).trans (one_smul R x.val))

private theorem vertex_value (R : CommRingCat.{0}) (r : ℕ) :
    map (includeVertex R (1 : Perm (Fin r))) (scalar R) = identityVertex R r := by
  unfold Homogeneous.map scalar includeVertex
  simp only [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  rfl

private theorem fill (R : CommRingCat.{0}) {r : ℕ} (k : Fin r → ℕ) :
    map (manyMap (fun i ↦ includeVertex R (1 : Perm (Fin (k i)))))
      (map (collapse D[R] r).inv (scalar R)) =
      pack (fun i ↦ identityVertex R (k i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let M := many (fun _ : Fin r ↦ 𝟙_ D[R])
    let V := fun i ↦ includeVertex R (1 : Perm (Fin (k i)))
    change map (V 0 ⊗ₘ manyMap (fun i : Fin r ↦ V i.succ))
      (map (λ_ M).inv (map (collapse D[R] r).inv (scalar R))) = _
    rw [left, map_pair]
    unfold V
    rw [vertex_value, ih (fun i ↦ k i.succ)]
    rfl

variable {s t : ℕ} {k : Fin s → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin t)

private theorem insert_id (R : CommRingCat.{0}) (hb : Consecutive b) :
    map ((BE R).sub b) ((identityVertex R s).pair (pack (fun i ↦ identityVertex R (k i)))) =
      identityVertex R t := by
  let V := fun i ↦ includeVertex R (1 : Perm (Fin (k i)))
  let a := identityVertex R s
  have he : map (insertVertices (canonicalLaxSymmetricShuffle R) b (fun _ ↦ 1)) a =
      identityVertex R t := by
    have hi := insertVertices_vertex (1 : Perm (Fin s)) (canonicalLaxSymmetricShuffle R) b
      (fun _ ↦ 1)
    rw [(consecutive_iff b).mp hb] at hi
    exact congrArg (Homogeneous.mk (X := (BE R).obj t) 0) hi
  change map ((BE R).sub b) (map (𝟙 _ ⊗ₘ manyMap V)
    (map (𝟙 _ ⊗ₘ (collapse D[R] s).inv) (map (ρ_ _).inv a))) = _ at he
  rw [right, map_pair, map_pair] at he
  unfold V at he
  erw [fill R k] at he
  exact he

private theorem ordered (hb : Consecutive b) (q : Fin t → ℕ) :
    crossings b (fun _ ↦ 0) q = 0 := by
  have he (a a' : Fin t) : slots k (b.symm a') < slots k (b.symm a) ↔ a' < a := by
    obtain ⟨⟨i,u⟩,rfl⟩ := b.surjective a
    obtain ⟨⟨j,v⟩,rfl⟩ := b.surjective a'
    rw [symm_apply_apply, symm_apply_apply, slots_lt, hb]
  simp only [crossings, zero_mul, ite_self, Finset.sum_const_zero, zero_add, he]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right (fun h ↦ (lt_asymm h.1 h.2))

private theorem Laws.concatenate (h : A.Laws) (hb : Consecutive b)
    (x : Fin t → (Σ i : ℤ, ↥(A.X.X i))) :
    A.run (identityVertex R t) x = A.run (identityVertex R s)
      (fun i ↦ A.run (identityVertex R (k i)) (fun j ↦ x (b ⟨i,j⟩))) := by
  have he := h.substitute b (identityVertex R s) (fun i ↦ identityVertex R (k i)) x
  dsimp only at he
  erw [insert_id b R hb, ordered b hb, pow_zero, one_smul] at he
  exact he

private def index (m n : ℕ) : ∀ i, Fin (![m,n] i) → Fin (m+n) :=
  Fin.cons (Fin.castAdd n) (Fin.cons (Fin.natAdd m) (fun i ↦ Fin.elim0 i))

private theorem index_lt (m n : ℕ) (i j : Fin 2) (a : Fin (![m,n] i)) (b : Fin (![m,n] j)) :
    index m n i a < index m n j b ↔ i < j ∨ i = j ∧ a.val < b.val := by
  fin_cases i <;> fin_cases j
  · change a.val < b.val ↔ _
    simp
  · change a.val < m + b.val ↔ _
    have h : a.val < m := a.isLt
    simp
    omega
  · change m + a.val < b.val ↔ _
    have h : b.val < m := b.isLt
    simp
    omega
  · change m + a.val < m + b.val ↔ _
    simp

private def blocks (m n : ℕ) : (Σ i, Fin (![m,n] i)) ≃ Fin (m+n) :=
  Equiv.ofBijective (fun z ↦ index m n z.1 z.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_sigma, Fin.sum_univ_two]⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have h₁ := (index_lt m n i j a b).not.mp (not_lt.mpr (le_of_eq h.symm))
    have h₂ := (index_lt m n j i b a).not.mp (not_lt.mpr (le_of_eq h))
    have he : i = j := le_antisymm (not_lt.mp fun h ↦ h₂ (.inl h)) (not_lt.mp fun h ↦ h₁ (.inl h))
    subst j
    have he : a = b := Fin.ext (le_antisymm (not_lt.mp fun h ↦ h₂ (.inr ⟨rfl,h⟩))
      (not_lt.mp fun h ↦ h₁ (.inr ⟨rfl,h⟩)))
    rw [he])

private theorem Laws.join (h : A.Laws) (m n : ℕ)
    (x : Fin (m+n) → (Σ i : ℤ, ↥(A.X.X i))) :
    A.run (identityVertex R (m+n)) x = A.run (identityVertex R 2)
      ![A.run (identityVertex R m) (x ∘ Fin.castAdd n),
        A.run (identityVertex R n) (x ∘ Fin.natAdd m)] := by
  rw [h.concatenate (blocks m n) (index_lt m n)]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem Laws.unary (h : A.Laws) (x : Fin 1 → (Σ i : ℤ, ↥(A.X.X i))) :
    A.run (identityVertex R 1) x = x 0 := by
  rw [← vertex_value]
  have hx : x = fun _ ↦ x 0 := by funext i; rw [Subsingleton.elim i 0]
  exact (congrArg (A.run _) hx).trans (h.unit (x 0))

private theorem Laws.empty (h : A.Laws) (x : Fin 0 → (Σ i : ℤ, ↥(A.X.X i))) :
    A.run (identityVertex R 0) x = ⟨0,A.one⟩ :=
  (congrArg (A.run _) (show x = Fin.elim0 from funext (fun i ↦ Fin.elim0 i))).trans h.nullary

/-- Insert the empty block on the left. -/
theorem Laws.left (h : A.Laws) (p : ℤ) (x : A.X.X p) : HEq (A.mul 0 p A.one x) x := by
  have he := h.join 0 1 (fun _ ↦ ⟨p,x⟩)
  rw [h.empty, h.unary, h.unary] at he
  exact (Sigma.mk.inj ((h.binary 0 p A.one x).symm.trans he.symm)).2

/-- Insert the empty block on the right. -/
theorem Laws.right (h : A.Laws) (p : ℤ) (x : A.X.X p) : HEq (A.mul p 0 x A.one) x := by
  have he := h.join 1 0 (fun _ ↦ ⟨p,x⟩)
  rw [h.empty, h.unary, h.unary] at he
  exact (Sigma.mk.inj ((h.binary p 0 x A.one).symm.trans he.symm)).2

private theorem Laws.two (h : A.Laws) (v : Fin 2 → (Σ i : ℤ, ↥(A.X.X i))) :
    A.run (identityVertex R 2) v =
      ⟨(v 0).1+(v 1).1, A.mul _ _ (v 0).2 (v 1).2⟩ := by
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  exact (congrArg (A.run _) hv).trans (h.binary _ _ (v 0).2 (v 1).2)

/-- Both parenthesizations are the identity vertex of arity three. -/
theorem Laws.assoc (h : A.Laws) (p q t : ℤ) (x : A.X.X p) (y : A.X.X q) (z : A.X.X t) :
    HEq (A.mul (p+q) t (A.mul p q x y) z) (A.mul p (q+t) x (A.mul q t y z)) := by
  let v : Fin 3 → (Σ i : ℤ, ↥(A.X.X i)) := ![⟨p,x⟩,⟨q,y⟩,⟨t,z⟩]
  have he := (h.join 2 1 v).symm.trans (h.join 1 2 v)
  rw [h.unary, h.unary, h.two (v ∘ Fin.castAdd 1), h.two (v ∘ Fin.natAdd 1),
    h.two, h.two] at he
  exact (Sigma.mk.inj he).2

end Substitution

section Differential
variable {A : BEOperations R}

private theorem term_same (z : Σ i : ℤ, ↥(A.X.X i)) : A.term z.1 z = z.2 := by
  rw [term, dite_eq_left rfl]
  rfl

private theorem Laws.d_at (h : A.Laws) (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i)))
    (j n : ℤ) (hj : (A.run a x).1 = j) (hn : j + 1 = n) :
    A.X.d j n (A.term j (A.run a x)) = A.firstTerm n a x + ∑ i, A.inputTerm n a x i := by
  subst n j
  rw [term_same]
  exact h.differential a x

/-- The nullary operation is a cycle. -/
theorem Laws.closed (h : A.Laws) : A.X.d 0 1 A.one = 0 := by
  have hd := h.d_at (identityVertex R 0) Fin.elim0 0 1 (congrArg Sigma.fst h.nullary) rfl
  rw [h.nullary, firstTerm, ite_eq_left (show (identityVertex R 0).deg = 0 from rfl), Fintype.sum_empty, zero_add] at hd
  exact (congrArg (A.X.d 0 1) (term_same (A := A) ⟨0,A.one⟩).symm).trans hd

private theorem input_zero (a : op r) (x : Fin r → (Σ i : ℤ, ↥(A.X.X i))) (n : ℤ)
    (i : Fin r) (hx : A.X.d (x i).1 ((x i).1+1) (x i).2 = 0) : A.inputTerm n a x i = 0 := by
  let v : Σ j : ℤ, ↥(A.X.X j) := ⟨(x i).1+1,0⟩
  let u := Function.update x i v
  have hu : (u i).2 = 0 := by
    unfold u
    rw [Function.update_self]
  have hz : (A.run a u).2 = 0 := (A.act _ a.val).map_coord_zero i hu
  have ht : A.term n (A.run a u) = 0 := by
    rw [term, hz]
    split
    · exact map_zero _
    · rfl
  unfold inputTerm
  rw [hx]
  exact (congrArg (_ • ·) ht).trans (smul_zero _)

private theorem term_sub (z : Fin 2 → (Σ i : ℤ, ↥(A.X.X i)))
    (n : ℤ) (a b : ((BE R).obj 2).X 0) :
    A.term n (A.run (r := 2) ⟨0,a-b⟩ z) =
      A.term n (A.run (r := 2) ⟨0,a⟩ z) - A.term n (A.run (r := 2) ⟨0,b⟩ z) := by
  let p := fun i ↦ (z i).1
  let F : A.X.X ((∑ i, p i) - (↑(0:ℕ) : ℤ)) →ₗ[R] A.X.X n :=
    if e : (∑ i, p i) - (↑(0:ℕ) : ℤ) = n then (A.X.XIsoOfEq e).hom.hom else 0
  have h (v : ((BE R).obj 2).X 0) :
      A.term n (A.run (r := 2) ⟨0,v⟩ z) = F (A.act p v (fun i ↦ (z i).2)) := by
    unfold F
    split
    · rename_i e
      rw [term, dite_eq_left (show (A.run (r := 2) ⟨0,v⟩ z).1 = n from e)]
      rfl
    · rename_i e
      rw [term, dite_eq_right (show (A.run (r := 2) ⟨0,v⟩ z).1 ≠ n from e)]
      rfl
  rw [h, h, h, map_sub, _root_.sub_apply, map_sub]

local notation "τ" => Equiv.swap (0 : Fin 2) 1

private theorem Laws.reverse (h : A.Laws) (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    A.run (r := 2) ⟨0,vertex R τ 1⟩ ![⟨p,x⟩,⟨q,y⟩] =
      ⟨q+p, (if Even (p*q) then (1:ℤ) else -1) • A.mul q p y x⟩ := by
  let z : Fin 2 → (Σ i : ℤ, ↥(A.X.X i)) := ![⟨p,x⟩,⟨q,y⟩]
  have hv : Homogeneous.map ((BE R).action τ) (identityVertex R 2) =
      ⟨0,vertex R τ 1⟩ := by
    have hτ : (dgAct R τ).f 0 (vertex R (1 : Perm (Fin 2)) 1) = vertex R (1 * τ) 1 :=
      ConcreteCategory.congr_hom (vertex_push R (1 : Perm (Fin 2)) (· * τ)) 1
    rw [one_mul] at hτ
    rw [BE_action]
    exact congrArg (fun v ↦ Homogeneous.mk (X := (BE R).obj 2) 0 v) hτ
  have hz : z ∘ (τ).symm = ![⟨q,y⟩,⟨p,x⟩] := by
    funext i
    fin_cases i <;> simp [z]
  have hs : inversions (τ).symm (fun i ↦ (z i).1.natAbs) = (p*q).natAbs := by
    simp [inversions, Fin.sum_univ_two, z, Int.natAbs_mul, mul_comm]
  have he := h.equivariant τ (identityVertex R 2) z
  dsimp only at he
  rw [hv, hz, h.binary, hs, neg_one_pow_eq_ite] at he
  refine he.trans ?_
  by_cases hp : Even (p*q) <;> simp [Int.natAbs_even, hp]

private theorem term_eq {i j : ℤ} (e : i = j) (x : A.X.X i) :
    A.term j ⟨i,x⟩ = (A.X.XIsoOfEq e).hom x := by
  subst j
  exact term_same (A := A) ⟨i,x⟩

/-- The normalized binary edge on closed inputs witnesses signed commutativity. -/
theorem Laws.edge (h : A.Laws) (p q : ℤ) (x : A.X.X p) (y : A.X.X q)
    (hx : A.X.d p (p+1) x = 0) (hy : A.X.d q (q+1) y = 0) :
    A.X.d (p+q-1) (p+q)
      (A.term _ (A.run (r := 2) ⟨1, binaryEdge R⟩ ![⟨p,x⟩,⟨q,y⟩])) =
      (A.X.XIsoOfEq (add_comm q p)).hom
        ((if Even (p*q) then (1:ℤ) else -1) • A.mul q p y x) - A.mul p q x y := by
  let z : Fin 2 → (Σ i : ℤ, ↥(A.X.X i)) := ![⟨p,x⟩,⟨q,y⟩]
  let a : op 2 := ⟨1, binaryEdge R⟩
  have hd := h.d_at a z (p+q-1) (p+q) (by simp [run, z, a, Fin.sum_univ_two]) (by omega)
  rw [Fin.sum_univ_two, input_zero a z _ 0 hx, input_zero a z _ 1 hy, add_zero, add_zero] at hd
  refine hd.trans ?_
  change A.term (p+q) (A.run (r := 2) ⟨0, (BarrattEccles.BE R 2).d 1 0 (binaryEdge R)⟩ z) = _
  erw [binaryEdge_boundary, term_sub]
  change A.term (p+q) _ - A.term (p+q) (A.run (identityVertex R 2) _) = _
  unfold z
  erw [h.reverse, h.binary, term_eq (add_comm q p), term_eq (Eq.refl (p+q))]
  rfl

/-- The Leibniz rule at the identity vertex of arity two. -/
theorem Laws.leibniz (h : A.Laws) (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    A.X.d (p+q) (p+q+1) (A.mul p q x y) =
      (A.X.XIsoOfEq (show p+1+q = p+q+1 by omega)).hom
        (A.mul (p+1) q (A.X.d p (p+1) x) y) +
      (if Even p then (1:ℤ) else -1) •
        (A.X.XIsoOfEq (show p+(q+1) = p+q+1 by omega)).hom
          (A.mul p (q+1) x (A.X.d q (q+1) y)) := by
  let z : Fin 2 → (Σ i : ℤ, ↥(A.X.X i)) := ![⟨p,x⟩,⟨q,y⟩]
  let a := identityVertex R 2
  have hd := h.d_at a z (p+q) (p+q+1) (congrArg Sigma.fst (h.binary p q x y)) rfl
  have h0 : Function.update z 0 ⟨(z 0).1+1,A.X.d _ _ (z 0).2⟩ =
      ![⟨p+1,A.X.d _ _ x⟩,⟨q,y⟩] := by
    funext i
    fin_cases i <;> rfl
  have h1 : Function.update z 1 ⟨(z 1).1+1,A.X.d _ _ (z 1).2⟩ =
      ![⟨p,x⟩,⟨q+1,A.X.d _ _ y⟩] := by
    funext i
    fin_cases i <;> rfl
  have hz : A.run a z = ⟨p+q,A.mul p q x y⟩ := h.binary p q x y
  rw [hz, term_eq (Eq.refl (p+q)), firstTerm, ite_eq_left (show a.deg = 0 from rfl),
    zero_add, Fin.sum_univ_two] at hd
  refine hd.trans ?_
  dsimp only [inputTerm]
  rw [h0, h1, show a.deg = 0 from rfl]
  unfold a
  rw [h.binary, h.binary, term_eq (show p+1+q = p+q+1 by omega),
    term_eq (show p+(q+1) = p+q+1 by omega)]
  by_cases hp : Even p
  · simp [z, hp, Int.negOnePow_even p hp]
  · simp [z, hp, Int.negOnePow_odd p (Int.not_even_iff_odd.mp hp)]

end Differential

end BEOperations

/-- A dg algebra over the concrete augmented operad `BE R`. -/
structure BEAlgebra (R : CommRingCat.{0}) extends BEOperations R where
  laws : toBEOperations.Laws

namespace BEAlgebra

/-- Strict morphisms intertwine the operations in every degree and arity. -/
@[ext] structure Hom (A B : BEAlgebra R) where
  map : A.X ⟶ B.X
  action {r n : ℕ} (p : Fin r → ℤ) (a : ((BE R).obj r).X n) (x : ∀ i, A.X.X (p i)) :
    map.f _ (A.act p a x) = B.act p a (fun i ↦ map.f _ (x i))

section
variable {A B : BEAlgebra R} (f : Hom A B)

private def Hom.onElement (z : Σ i : ℤ, ↥(A.X.X i)) : Σ i : ℤ, ↥(B.X.X i) :=
  ⟨z.1, f.map.f z.1 z.2⟩

private theorem Hom.run {r : ℕ} (a : Homogeneous ((BE R).obj r))
    (z : Fin r → (Σ i : ℤ, ↥(A.X.X i))) :
    f.onElement (A.run a z) = B.run a (f.onElement ∘ z) :=
  congrArg (Sigma.mk (β := fun i ↦ ↥(B.X.X i)) _)
    (f.action (fun i ↦ (z i).1) a.val (fun i ↦ (z i).2))

theorem Hom.one : f.map.f 0 A.one = B.one := by
  have h := f.run (BEOperations.identityVertex R 0) Fin.elim0
  have he : f.onElement ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → _) := funext (fun i ↦ Fin.elim0 i)
  rw [A.laws.nullary, he, B.laws.nullary] at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem Hom.mul (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    f.map.f _ (A.mul p q x y) = B.mul p q (f.map.f p x) (f.map.f q y) := by
  have h := f.run (BEOperations.identityVertex R 2) ![⟨p,x⟩,⟨q,y⟩]
  have he : f.onElement ∘ ![⟨p,x⟩,⟨q,y⟩] =
      ![⟨p,f.map.f p x⟩,⟨q,f.map.f q y⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [A.laws.binary, he, B.laws.binary] at h
  exact eq_of_heq (Sigma.mk.inj h).2

end

instance category : Category (BEAlgebra R) where
  Hom := Hom
  id A := { map := 𝟙 _, action := fun _ _ _ ↦ rfl }
  comp f g := {
    map := f.map ≫ g.map
    action p a x := (congrArg (g.map.f _) (f.action p a x)).trans (g.action _ _ _) }

/-- Forget just the operations. -/
@[expose] def forget (R : CommRingCat.{0}) :
    BEAlgebra R ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := A.X
  map f := f.map

end BEAlgebra

/-- Weak equivalences are detected on the underlying cochains. -/
@[expose] def BEQuasiIso (R : CommRingCat.{0}) : MorphismProperty (BEAlgebra R) :=
  fun _ _ f ↦ QuasiIso ((BEAlgebra.forget R).map f)

/-- Arbitrary finite zigzags of strict quasi-isomorphisms. -/
@[expose] def BEZigzag {R : CommRingCat.{0}} : BEAlgebra R → BEAlgebra R → Prop :=
  Relation.EqvGen (fun A B ↦ ∃ f : A ⟶ B, BEQuasiIso R f)

namespace BEAlgebra

section Representatives
variable {X : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ}

private theorem boundary (x : X.X (i+1)) (hx : X.pOpcycles (i+1) x = 0) :
    ∃ y : X.X i, X.d i (i+1) y = x := by
  let t := ShortComplex.mk _ _ (X.d_pOpcycles i (i+1))
  have ht : t.Exact := t.exact_of_g_is_cokernel
    (X.opcyclesIsCokernel i (i+1) (ComplexShape.prev_eq' _ rfl))
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp ht x).mp hx

private theorem cast_boundary {j : ℤ} (h : i = j) (x : X.X i)
    (hx : X.pOpcycles j ((X.XIsoOfEq h).hom x) = 0) : X.pOpcycles i x = 0 := by
  subst j
  exact hx

end Representatives

variable (A : BEAlgebra R) (p q : ℤ)
local notation "K" => BEOperations.X (BEAlgebra.toBEOperations A)

section
private theorem left_zero (x : (K).X p) (y : (K).X q) (hx : (K).pOpcycles p x = 0)
    (hy : (K).d q (q+1) y = 0) : (K).pOpcycles (p+q) (A.mul p q x y) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p-1, by omega⟩
  obtain ⟨u,rfl⟩ := boundary x hx
  apply cast_boundary (X := K) (show i+1+q = i+q+1 by omega)
  have hl := A.laws.leibniz i q u y
  rw [hy, map_zero, map_zero, smul_zero, add_zero] at hl
  rw [← hl, ← ModuleCat.comp_apply, d_pOpcycles]
  rfl

private theorem right_zero (x : (K).X p) (y : (K).X q) (hx : (K).d p (p+1) x = 0)
    (hy : (K).pOpcycles q y = 0) : (K).pOpcycles (p+q) (A.mul p q x y) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q-1, by omega⟩
  obtain ⟨v,rfl⟩ := boundary y hy
  apply cast_boundary (X := K) (show p+(j+1) = p+j+1 by omega)
  have hl := A.laws.leibniz p j x v
  rw [hx, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hl
  have e := ConcreteCategory.congr_hom ((K).d_pOpcycles (p+j) (p+j+1)) (A.mul p j x v)
  rw [ModuleCat.comp_apply, hl, map_zsmul] at e
  split at e <;> simpa using e

private theorem exists_mul (a : (K).homology p) (b : (K).homology q) :
    ∃ c : (K).homology (p+q), ∀ x y, Represents (X := K) a x → Represents (X := K) b y →
      Represents (X := K) c (A.mul p q x y) := by
  obtain ⟨x, hx⟩ := exists_rep a
  obtain ⟨y, hy⟩ := exists_rep b
  have hc : (K).d (p+q) (p+q+1) (A.mul p q x y) = 0 := by
    rw [A.laws.leibniz, hx.closed, hy.closed]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  obtain ⟨c, h⟩ := (rep_iff _).mpr hc
  refine ⟨c, fun z w hz hw ↦ Eq.trans h ?_⟩
  have l := left_zero A p q (x-z) w
    (by rw [map_sub, ← show _ = _ from hx, ← show _ = _ from hz, sub_self]) hw.closed
  have r := right_zero A p q x (y-w) hx.closed
    (by rw [map_sub, ← show _ = _ from hy, ← show _ = _ from hw, sub_self])
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at l r
  exact r.trans l

end

/-- The bilinear multiplication on cohomology induced by the identity vertex. -/
def product : (K).homology p →ₗ[R] (K).homology q →ₗ[R] (K).homology (p+q) := by
  let f := fun a b ↦ (exists_mul A p q a b).choose
  have hf (a : (K).homology p) (b : (K).homology q)
      {x y} (hx : Represents (X := K) a x) (hy : Represents (X := K) b y) :
      Represents (X := K) (f a b) (A.mul p q x y) :=
    (exists_mul A p q a b).choose_spec x y hx hy
  refine LinearMap.mk₂ R f ?_ ?_ ?_ ?_
  · intro a a' b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨x',hx'⟩ := exists_rep a'
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ (hx.add hx') hy).unique
    rw [map_add, LinearMap.add_apply]
    exact (hf _ _ hx hy).add (hf _ _ hx' hy)
  · intro c a b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ (hx.smul c) hy).unique
    rw [map_smul, LinearMap.smul_apply]
    exact (hf _ _ hx hy).smul c
  · intro a b b'
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    obtain ⟨y',hy'⟩ := exists_rep b'
    apply (hf _ _ hx (hy.add hy')).unique
    rw [map_add]
    exact (hf _ _ hx hy).add (hf _ _ hx hy')
  · intro c a b
    obtain ⟨x,hx⟩ := exists_rep a
    obtain ⟨y,hy⟩ := exists_rep b
    apply (hf _ _ hx (hy.smul c)).unique
    rw [map_smul]
    exact (hf _ _ hx hy).smul c

theorem product_rep {a : (K).homology p} {b : (K).homology q} {x y}
    (hx : Represents (X := K) a x) (hy : Represents (X := K) b y) :
    Represents (X := K) (product A p q a b) (A.mul p q x y) :=
  (exists_mul A p q a b).choose_spec x y hx hy

/-- Cohomology class of the nullary operation. -/
def unit : (K).homology 0 := ((rep_iff A.one).mpr A.laws.closed).choose

theorem unit_rep : Represents (X := K) (unit A) A.one :=
  ((rep_iff A.one).mpr A.laws.closed).choose_spec

private theorem same_class {i j : ℤ} (e : i = j)
    {a : (K).homology i} {b : (K).homology j} {x y}
    (hx : Represents (X := K) a x) (hy : Represents (X := K) b y) (h : HEq x y) :
    HEq a b := by
  subst j
  rw [eq_of_heq h] at hx
  exact heq_of_eq (hx.unique hy)

theorem unit_product (a : (K).homology p) : HEq (product A 0 p (unit A) a) a := by
  obtain ⟨x,hx⟩ := exists_rep a
  exact same_class A (zero_add p) (product_rep A _ _ (unit_rep A) hx) hx (A.laws.left p x)

theorem product_unit (a : (K).homology p) : HEq (product A p 0 a (unit A)) a := by
  obtain ⟨x,hx⟩ := exists_rep a
  exact same_class A (add_zero p) (product_rep A _ _ hx (unit_rep A)) hx (A.laws.right p x)

theorem product_assoc (t : ℤ) (a : (K).homology p) (b : (K).homology q) (c : (K).homology t) :
    HEq (product A (p+q) t (product A p q a b) c)
      (product A p (q+t) a (product A q t b c)) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  obtain ⟨z,hz⟩ := exists_rep c
  exact same_class A (add_assoc p q t)
    (product_rep A _ _ (product_rep A _ _ hx hy) hz)
    (product_rep A _ _ hx (product_rep A _ _ hy hz)) (A.laws.assoc p q t x y z)

private theorem same_residue {i j : ℤ} (e : j = i)
    {a : (K).homology i} {b : (K).homology j} {x y}
    (hx : Represents (X := K) a x) (hy : Represents (X := K) b y)
    (h : (K).pOpcycles i (((K).XIsoOfEq e).hom y) = (K).pOpcycles i x) :
    HEq a b := by
  subst j
  exact heq_of_eq (hx.unique (Eq.trans hy h))

/-- The transposition acts by the Koszul sign on cohomology, by the edge differential. -/
theorem product_comm (a : (K).homology p) (b : (K).homology q) :
    HEq (product A p q a b) ((if Even (p*q) then (1:ℤ) else -1) • product A q p b a) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  have h := product_rep A q p hy hx
  let s := if Even (p*q) then (1:ℤ) else -1
  have h' : Represents (X := K) (s • product A q p b a) (s • A.mul q p y x) := by
    unfold Represents at *
    rw [map_zsmul, map_zsmul, h]
  apply same_residue A (add_comm q p) (product_rep A p q hx hy) h'
  have hd := congrArg ((K).pOpcycles (p+q)) (A.laws.edge p q x y hx.closed hy.closed)
  rw [← ModuleCat.comp_apply, d_pOpcycles, map_sub] at hd
  exact sub_eq_zero.mp hd.symm

variable {A B : BEAlgebra R}

theorem map_product (f : A ⟶ B) (a : A.X.homology p) (b : A.X.homology q) :
    homologyMap f.map (p+q) (product A p q a b) =
      product B p q (homologyMap f.map p a) (homologyMap f.map q b) := by
  obtain ⟨x,hx⟩ := exists_rep a
  obtain ⟨y,hy⟩ := exists_rep b
  apply ((product_rep A p q hx hy).map f.map).unique
  rw [f.mul]
  exact product_rep B p q (hx.map f.map) (hy.map f.map)

theorem map_unit (f : A ⟶ B) : homologyMap f.map 0 (unit A) = unit B := by
  apply ((unit_rep A).map f.map).unique
  rw [f.one]
  exact unit_rep B

end BEAlgebra

section Normalized

variable (B : CosimplicialObject (CommAlgCat.{0} R)) (A : BEAlgebra R)
  (f : (totalization R).obj B ⟶ A.X)

/-- Agreement on the degree-zero part of the operad in all arities.
This is the restriction test for a dg action extending the normalized operations. -/
@[expose] def PreservesVertices : Prop :=
  ∀ {r n : ℕ} (p : Fin r → ℕ) (e : ∑ i, p i = n) (a : (BarrattEccles.BE R r).X 0)
    (x : ∀ i, normalized B (p i)),
    A.run (r := r) ⟨0,a⟩ (fun i ↦ ⟨p i, f.f _ (cochain B (p i) (x i))⟩) =
      ⟨n, f.f _ (cochain B n (actionZero B p e a x))⟩

private theorem cochain_rep (n : ℕ) {a : ((totalization R).obj B).homology n}
    {x : normalized B n} (h : classInclusion B n a = residue B n x) :
    Represents (X := (totalization R).obj B) a (cochain B n x) := by
  let L := normComplex B
  let u := ComplexShape.embeddingUpNat
  let e := ComplexShape.embeddingUpNat_f n
  have he := congrArg (L.extendOpcyclesIso u e).inv.hom h
  change (((L.extendHomologyIso u e).hom ≫ L.homologyι n) ≫
      (L.extendOpcyclesIso u e).inv) a =
    (L.pOpcycles n ≫ (L.extendOpcyclesIso u e).inv) x at he
  rw [extendHomologyIso_hom_homologyι, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, pOpcycles_extendOpcyclesIso_inv] at he
  exact he

theorem PreservesVertices.cupUnit_eq (h : PreservesVertices B A f) :
    homologyMap f 0 (cupUnit B) = A.unit := by
  have t := h (fun _ : Fin 0 ↦ 0) (by simp : ∑ _ : Fin 0, 0 = (0 : ℕ))
    (vertex R 1 1) (fun i ↦ Fin.elim0 i)
  rw [actionZero_vertex, vertexOp_empty] at t
  have he : (fun i : Fin 0 ↦ (⟨(0 : ℕ), f.f _ (cochain B 0 (Fin.elim0 i))⟩ :
      Σ j : ℤ, ↥(A.X.X j))) = Fin.elim0 := funext (fun i ↦ Fin.elim0 i)
  rw [he] at t
  have hu := eq_of_heq (Sigma.mk.inj (t.symm.trans A.laws.nullary)).2
  apply ((cochain_rep B 0 (cupUnit_rep B)).map f).unique
  rw [hu]
  exact A.unit_rep

theorem PreservesVertices.cup_eq (h : PreservesVertices B A f) {n : ℕ}
    (p : Fin 2 → ℕ) (e : p 0 + p 1 = n)
    (a : ((totalization R).obj B).homology (p 0 : ℤ))
    (b : ((totalization R).obj B).homology (p 1 : ℤ)) :
    HEq (homologyMap f n (cup B e a b))
      (A.product (p 0) (p 1) (homologyMap f _ a) (homologyMap f _ b)) := by
  obtain ⟨x,hx⟩ := representative B (p 0) a
  obtain ⟨y,hy⟩ := representative B (p 1) b
  let z : ∀ i, normalized B (p i) := Fin.cons x (Fin.cons y (fun i ↦ Fin.elim0 i))
  have hc := actionZero_cup B p e z a b hx hy
  refine BEAlgebra.same_class A (by omega) ((cochain_rep B n hc).map f)
    (A.product_rep _ _ ((cochain_rep B _ hx).map f) ((cochain_rep B _ hy).map f)) ?_
  have t := h p ((Fin.sum_univ_two p).trans e) (vertex R 1 1) z
  have he : (fun i ↦ (⟨p i, f.f _ (cochain B (p i) (z i))⟩ : Σ j : ℤ, ↥(A.X.X j))) =
      ![⟨p 0, f.f _ (cochain B _ x)⟩, ⟨p 1, f.f _ (cochain B _ y)⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at t
  exact (Sigma.mk.inj (t.symm.trans (A.laws.binary _ _ _ _))).2

end Normalized

section Graded

/-- A commutative monoid on a graded module with the Koszul symmetry.
The heterogeneous equalities identify the target degrees by the usual
integer equalities for addition. -/
structure GradedProduct (H : ℤ → ModuleCat.{0} R) where
  mul (i j : ℤ) : H i →ₗ[R] H j →ₗ[R] H (i+j)
  one : H 0
  left (i : ℤ) (a : H i) : HEq (mul 0 i one a) a
  right (i : ℤ) (a : H i) : HEq (mul i 0 a one) a
  assoc (i j k : ℤ) (a : H i) (b : H j) (c : H k) :
    HEq (mul (i+j) k (mul i j a b) c) (mul i (j+k) a (mul j k b c))
  comm (i j : ℤ) (a : H i) (b : H j) :
    HEq (mul i j a b) ((if Even (i*j) then (1 : ℤ) else -1) • mul j i b a)

/-- Cohomology as a graded commutative monoid. -/
@[expose] def BEAlgebra.graded (A : BEAlgebra R) : GradedProduct (R := R) (fun i ↦ A.X.homology i) where
  mul := A.product
  one := A.unit
  left := A.unit_product
  right := A.product_unit
  assoc := A.product_assoc
  comm := A.product_comm

/-- The same structure on the positive level of an injection algebra. -/
@[expose] def singletonGraded (A : Masullo.ADII.Higher.ChainAlgebra R) :
    GradedProduct (R := R) (fun i ↦ (A.level (FintypeCat.of (Fin 1))).homology i) where
  mul := singletonProduct A
  one := singletonUnit A
  left := singletonProduct_left A
  right := singletonProduct_right A
  assoc := singletonProduct_assoc A
  comm := singletonProduct_comm A

namespace GradedProduct
variable {H K L : ℤ → ModuleCat.{0} R}

/-- Degreewise isomorphisms preserving both operations. -/
structure Equivalence (P : GradedProduct H) (Q : GradedProduct K) where
  iso (i : ℤ) : H i ≅ K i
  one : (iso 0).hom P.one = Q.one
  mul (i j : ℤ) (x : H i) (y : H j) :
    (iso (i+j)).hom (P.mul i j x y) = Q.mul i j ((iso i).hom x) ((iso j).hom y)

variable {P : GradedProduct H} {Q : GradedProduct K} {S : GradedProduct L}

@[expose] def Equivalence.symm (e : Equivalence P Q) : Equivalence Q P where
  iso i := (e.iso i).symm
  one := by
    change (e.iso 0).inv Q.one = _
    rw [← e.one, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  mul i j x y := by
    apply (ModuleCat.mono_iff_injective (e.iso (i+j)).hom).mp inferInstance
    dsimp only [Iso.symm_hom]
    rw [e.mul, ← ModuleCat.comp_apply, Iso.inv_hom_id, ← ModuleCat.comp_apply,
      Iso.inv_hom_id, ← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl

@[expose] def Equivalence.trans (e : Equivalence P Q) (d : Equivalence Q S) : Equivalence P S where
  iso i := e.iso i ≪≫ d.iso i
  one := (congrArg (d.iso 0).hom e.one).trans d.one
  mul i j x y := (congrArg (d.iso (i+j)).hom (e.mul i j x y)).trans (d.mul _ _ _ _)

end GradedProduct

/-- An arbitrary zigzag induces an isomorphism of graded commutative monoids. -/
theorem BEZigzag.graded {A B : BEAlgebra R} (h : BEZigzag A B) :
    Nonempty (GradedProduct.Equivalence A.graded B.graded) := by
  induction h with
  | rel A B h =>
    obtain ⟨f,hf⟩ := h
    have : QuasiIso f.map := hf
    exact ⟨⟨fun i ↦ asIso (homologyMap f.map i), BEAlgebra.map_unit f,
      fun i j ↦ BEAlgebra.map_product i j f⟩⟩
  | refl A => exact ⟨⟨fun _ ↦ Iso.refl _, rfl, fun _ _ _ _ ↦ rfl⟩⟩
  | symm _ _ _ h => exact h.map GradedProduct.Equivalence.symm
  | trans _ _ _ _ _ h k => exact ⟨h.some.trans k.some⟩

end Graded
end Masullo.Complete.EInfinity
