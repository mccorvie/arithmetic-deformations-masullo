module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesBlocks
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The simplicial Barratt–Eccles operad

We use right multiplication throughout. The nerve of an indiscrete category
on a product is itself a product, as witnessed by `inputsEquiv`. Writing the
laws on maps out of an arbitrary simplicial set avoids choices of associators.
-/

public section
noncomputable section
namespace Masullo.Complete.BarrattEccles

open CategoryTheory MonoidalCategory Equiv Opposite
open scoped Simplicial

/-- The category with object set `A` and one arrow between any two objects. -/
@[expose] def Translation (A : Type) := A

instance translationCategory (A : Type) : SmallCategory (Translation A) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

instance translationUnique {A : Type} (a b : Translation A) : Unique (a ⟶ b) :=
  inferInstanceAs (Unique Unit)

/-- Paper: RS (2.4), p. 7. Translation category of the symmetric group. -/
@[expose] def PermCat (r : ℕ) := Translation (Perm (Fin r))

instance permCategory (r : ℕ) : SmallCategory (PermCat r) :=
  inferInstanceAs (SmallCategory (Translation (Perm (Fin r))))

instance permUnique {r : ℕ} (a b : PermCat r) : Unique (a ⟶ b) :=
  inferInstanceAs (Unique Unit)

/-- The nerve of the indiscrete category. -/
@[expose] def E (A : Type) : SSet.{0} := nerve (Translation A)

/-- Paper: RS Definition 2.11, p. 8. The simplicial Barratt–Eccles space in arity `r`. -/
@[expose] def «EΣ» (r : ℕ) : SSet.{0} := nerve (PermCat r)

variable {A B C : Type} {r m n : ℕ} {X : SSet.{0}}

/-- A simplex is precisely a word of vertices. -/
@[expose] def word (A : Type) (t : SimplexCategoryᵒᵖ) :
    (E A).obj t ≃ (Fin (t.unop.len + 1) → A) where
  toFun x := x.obj
  invFun x := { obj := x, map := fun _ ↦ () }
  left_inv _ := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  right_inv _ := rfl

/-- Apply a function at every vertex. -/
@[expose] def EMap (f : A → B) : E A ⟶ E B :=
  nerveMap (C := Translation A) (D := Translation B) { obj := f, map := fun _ ↦ () }

theorem EMap_comp (f : A → B) (g : B → C) : EMap f ≫ EMap g = EMap (g ∘ f) := rfl

theorem EMap_id : EMap (id : A → A) = 𝟙 (E A) := by
  ext t x : 4
  exact (word A t).injective rfl

/-- Right action by simultaneous multiplication of every vertex. -/
@[expose] def act (g : Perm (Fin r)) : «EΣ» r ⟶ «EΣ» r := EMap (· * g)

theorem act_one : act (1 : Perm (Fin r)) = 𝟙 («EΣ» r) := by
  change EMap (· * (1 : Perm (Fin r))) = 𝟙 (E (Perm (Fin r)))
  rw [show (· * (1 : Perm (Fin r))) = id from funext mul_one, EMap_id]

theorem act_mul (g h : Perm (Fin r)) : act g ≫ act h = act (g * h) := by
  refine (EMap_comp (· * g) (· * h)).trans ?_
  exact congrArg EMap (funext fun _ ↦ mul_assoc _ _ _)

/-- Action on the nondegenerate basis. -/
@[expose] def actND (g : Perm (Fin r)) : («EΣ» r).nonDegenerate n ≃ («EΣ» r).nonDegenerate n :=
  SSet.nonDegenerateEquivOfIso
    ⟨act g, act g⁻¹, by rw [act_mul, mul_inv_cancel, act_one],
      by rw [act_mul, inv_mul_cancel, act_one]⟩

/-- Read the first permutation of a nondegenerate simplex. -/
@[expose] def first (x : («EΣ» r).nonDegenerate n) : Perm (Fin r) :=
  word _ _ x.val 0

theorem first_act (g : Perm (Fin r)) (x : («EΣ» r).nonDegenerate n) :
    first (actND g x) = first x * g := by rfl

theorem actND_one (x : («EΣ» r).nonDegenerate n) : actND 1 x = x :=
  Subtype.ext (congrArg (fun f : «EΣ» r ⟶ «EΣ» r ↦ f.app _ x.val) act_one)

theorem actND_mul (x : («EΣ» r).nonDegenerate n) (g h : Perm (Fin r)) :
    actND h (actND g x) = actND (g * h) x :=
  Subtype.ext (congrArg (fun f : «EΣ» r ⟶ «EΣ» r ↦ f.app _ x.val) (act_mul g h))

/-- Paper: RS Definition 2.11, p. 8. The action on nondegenerate simplices is free. -/
theorem free_action (x : («EΣ» r).nonDegenerate n) : Function.Injective (fun g ↦ actND g x) :=
  fun _ _ h ↦ mul_left_cancel (show first x * _ = first x * _ from congrArg first h)

/-- Orbit representatives with first vertex the identity. -/
@[expose] def Reps (r n : ℕ) := {x : («EΣ» r).nonDegenerate n // first x = 1}

/-- Trivialization of the free right set in each degree. -/
def orbitEquiv (r n : ℕ) : Reps r n × Perm (Fin r) ≃ («EΣ» r).nonDegenerate n where
  toFun z := actND z.2 z.1.val
  invFun x := (⟨actND (first x)⁻¹ x, by rw [first_act, mul_inv_cancel]⟩, first x)
  left_inv := by
    rintro ⟨⟨x, hx⟩, g⟩
    apply Prod.ext
    · apply Subtype.ext
      change actND (first (actND g x))⁻¹ (actND g x) = x
      rw [first_act, hx, one_mul, actND_mul, mul_inv_cancel, actND_one]
    · exact (first_act g x).trans (by rw [hx, one_mul])
  right_inv x := by
    change actND (first x) (actND (first x)⁻¹ x) = x
    rw [actND_mul, inv_mul_cancel, actND_one]

theorem orbitEquiv_apply (x : Reps r n) (g : Perm (Fin r)) :
    orbitEquiv r n (x, g) = actND g x.val := by rfl

theorem orbitEquiv_act (x : Reps r n) (g h : Perm (Fin r)) :
    actND h (orbitEquiv r n (x, g)) = orbitEquiv r n (x, g * h) :=
  actND_mul _ _ _

/-- Explicit contraction. Keep a vertex at time zero and replace it by
`a` at time one. This commutes with precomposition by every ordinal map. -/
def contract (a : A) : SSet.Homotopy (𝟙 (E A)) (EMap (fun _ : A ↦ a)) where
  h :=
    { app t := ↾fun z ↦ (word A t).symm fun i ↦
        if SSet.stdSimplex.asOrderHom z.2 i = 0 then word A t z.1 i else a
      naturality := by
        intro t t' f
        ext z : 3
        exact (word A t').injective rfl }
  h₀ := by
    ext t x : 4
    apply (word A t).injective
    funext i
    rfl
  h₁ := by
    ext t x : 4
    apply (word A t).injective
    funext i
    rfl
  rel := by
    ext t z : 4
    exact False.elim z.1.property

/-- Paper: RS Definition 2.11, p. 8. Contract to the identity permutation,
also for the trivial group on the empty ordinal. -/
def contraction (r : ℕ) :
    SSet.Homotopy (𝟙 («EΣ» r)) (EMap (fun _ : Perm (Fin r) ↦ (1 : Perm (Fin r)))) :=
  contract 1

/-- Formula for the simplicial homotopy on the cylinder. -/
theorem contraction_apply (r : ℕ) (t : SimplexCategoryᵒᵖ) (x : («EΣ» r).obj t)
    (s : (Δ[1] : SSet.{0}).obj t) (i : Fin (t.unop.len + 1)) :
    word _ t ((contraction r).h.app t (x, s)) i =
      if SSet.stdSimplex.asOrderHom s i = 0 then word _ t x i else 1 := by rfl

variable {k : Fin r → ℕ}

/-- Pair the outer and inner maps vertexwise. -/
@[expose] def inputs (x : X ⟶ «EΣ» r) (y : ∀ i, X ⟶ «EΣ» (k i)) :
    X ⟶ E (Perm (Fin r) × (∀ i, Perm (Fin (k i)))) where
  app t := ↾fun z ↦ (word _ t).symm fun a ↦
    (word _ t (x.app t z) a, fun i ↦ word _ t ((y i).app t z) a)
  naturality := by
    intro t t' f
    ext z : 3
    apply (word _ t').injective
    funext a
    change (word _ _ (x.app _ (X.map f z)) a, fun i ↦ word _ _ ((y i).app _ (X.map f z)) a) = _
    rw [x.naturality_apply]
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg (fun u ↦ word _ t' u a) ((y i).naturality_apply f z)

/-- Product universal property of the source of substitution. -/
@[expose] def inputsEquiv (X : SSet.{0}) (k : Fin r → ℕ) :
    ((X ⟶ «EΣ» r) × (∀ i, X ⟶ «EΣ» (k i))) ≃
      (X ⟶ E (Perm (Fin r) × (∀ i, Perm (Fin (k i))))) where
  toFun p := inputs p.1 p.2
  invFun f := (f ≫ EMap Prod.fst, fun i ↦ f ≫ EMap (fun z ↦ z.2 i))
  left_inv p := by
    apply Prod.ext
    · ext t z : 4
      exact (word _ t).injective rfl
    · funext i
      ext t z : 4
      exact (word _ t).injective rfl
  right_inv f := by
    ext t z : 4
    exact (word _ t).injective rfl

/-- Simplicial substitution with any numbering of the concatenated inputs. -/
@[expose] def gammaWith (b : (Σ i, Fin (k i)) ≃ Fin m) :
    E (Perm (Fin r) × (∀ i, Perm (Fin (k i)))) ⟶ «EΣ» m :=
  EMap (Function.uncurry (substitute b))

/-- Paper: RS (2.4), p. 7. Simplicial substitution in the standard order. -/
@[expose] def γ (k : Fin r → ℕ) :
    E (Perm (Fin r) × (∀ i, Perm (Fin (k i)))) ⟶ «EΣ» (∑ i, k i) :=
  gammaWith (slots k)

/-- Substitution on generalized simplices. -/
@[expose] def gammaAt (b : (Σ i, Fin (k i)) ≃ Fin m) (x : X ⟶ «EΣ» r)
    (y : ∀ i, X ⟶ «EΣ» (k i)) : X ⟶ «EΣ» m :=
  inputs x y ≫ gammaWith b

/-- The unit generalized simplex. -/
@[expose] def unitAt (X : SSet.{0}) : X ⟶ «EΣ» 1 :=
  SSet.const (Y := «EΣ» 1) ((word _ _).symm (fun _ ↦ 1))

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (x : X ⟶ «EΣ» r)
variable (y : (i : Fin r) → X ⟶ «EΣ» (k i))

theorem gammaAt_apply (t : SimplexCategoryᵒᵖ) (z : X.obj t) (a : Fin (t.unop.len + 1)) :
    word _ t ((gammaAt b x y).app t z) a =
      substitute b (word _ t (x.app t z) a) (fun i ↦ word _ t ((y i).app t z) a) := rfl

theorem gamma_unit_left : gammaAt (singleBlock r) (unitAt X) (fun _ ↦ x) = x := by
  ext t z : 4
  apply (word _ t).injective
  funext a
  exact substitute_unit_left (word _ t (x.app _ z) a)

theorem gamma_unit_right : gammaAt (singleSlots r) x (fun _ ↦ unitAt X) = x := by
  ext t z : 4
  apply (word _ t).injective
  funext a
  exact substitute_unit_right (word _ t (x.app _ z) a)

theorem gamma_equivariant (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
    (u : ∀ i, Perm (Fin (k (ρ i)))) :
    gammaAt b' (x ≫ act ρ) (fun i ↦ y (ρ i) ≫ act (u i)) =
      gammaAt b x y ≫ act (inputPerm b ρ b' u) := by
  ext t z : 4
  apply (word _ t).injective
  funext a
  exact substitute_equivariant b (word _ t (x.app _ z) a)
    (fun i ↦ word _ t ((y i).app _ z) a) ρ b' u

theorem gamma_assoc {l : Fin m → ℕ} {p : Fin r → ℕ}
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) (z : ∀ a, X ⟶ «EΣ» (l a)) :
    gammaAt d (gammaAt b x y) z =
      gammaAt (flatten b c d) x (fun i ↦ gammaAt (c i) (y i) (fun j ↦ z (b ⟨i, j⟩))) := by
  ext t w : 4
  apply (word _ t).injective
  funext a
  exact substitute_assoc b (word _ t (x.app _ w) a)
    (fun i ↦ word _ t ((y i).app _ w) a) c d (fun i ↦ word _ t ((z i).app _ w) a)

end Masullo.Complete.BarrattEccles
