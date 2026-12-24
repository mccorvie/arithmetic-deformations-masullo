module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesShuffle

/-!
# The augmented Barratt–Eccles dg operad

RS (2.4) and Definition 2.11, pp. 7–8, using the normalized version
of Remark 2.19, p. 9. We first lift operations on sets through translation
nerves and normalized chains with a supplied symmetric shuffle. This gives
both operads and the morphism between them. No positivity hypothesis on
an arity or on a block length is needed.
-/

public section
noncomputable section
namespace Masullo.Complete.BarrattEccles

open CategoryTheory MonoidalCategory Equiv

/-- A symmetric operad on sets in the convention of RS (2.4).
The bijection `b` numbers the input slots. This lets one use literally the
same finite set of slots in both composites of the associativity law. -/
structure SetOperad where
  obj : ℕ → Type
  unit : obj 1
  action {r : ℕ} : Perm (Fin r) → obj r → obj r
  sub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    obj r × (∀ i, obj (k i)) → obj m
  action_one {r : ℕ} : action (1 : Perm (Fin r)) = id
  action_mul {r : ℕ} (g h : Perm (Fin r)) : action h ∘ action g = action (g * h)
  unit_left {r : ℕ} (x : obj r) : sub (singleBlock r) (unit, fun _ ↦ x) = x
  unit_right {r : ℕ} (x : obj r) : sub (singleSlots r) (x, fun _ ↦ unit) = x
  equivariant {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
      (u : ∀ i, Perm (Fin (k (ρ i)))) (x : obj r) (y : ∀ i, obj (k i)) :
    sub b' (action ρ x, fun i ↦ action (u i) (y (ρ i))) =
      action (inputPerm b ρ b' u) (sub b (x, y))
  assoc {r m n : ℕ} {k : Fin r → ℕ} {l : Fin m → ℕ} {p : Fin r → ℕ}
      (b : (Σ i, Fin (k i)) ≃ Fin m)
      (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
      (d : (Σ a, Fin (l a)) ≃ Fin n) (x : obj r) (y : ∀ i, obj (k i)) (z : ∀ a, obj (l a)) :
    sub d (sub b (x, y), z) =
      sub (flatten b c d) (x, fun i ↦ sub (c i) (y i, fun j ↦ z (b ⟨i, j⟩)))

/-- Paper: RS (2.4), p. 7. The operad on the objects of the permutation categories. -/
@[expose] def permutationOperad : SetOperad where
  obj r := Perm (Fin r)
  unit := 1
  action g x := x * g
  sub b := Function.uncurry (substitute b)
  action_one := funext mul_one
  action_mul g h := funext fun x ↦ mul_assoc x g h
  unit_left := substitute_unit_left
  unit_right := substitute_unit_right
  equivariant b ρ b' u x y := substitute_equivariant b x y ρ b' u
  assoc b c d x y z := substitute_assoc b x y c d z

/-- The terminal operad. -/
@[expose] def pointOperad : SetOperad where
  obj _ := Unit
  unit := ()
  action _ := id
  sub _ _ := ()
  action_one := rfl
  action_mul _ _ := rfl
  unit_left _ := rfl
  unit_right _ := rfl
  equivariant _ _ _ _ _ _ := rfl
  assoc _ _ _ _ _ _ := rfl

variable {R : Type} [CommRing R]

/-- Symmetric operad in chain complexes. The isomorphisms of `T` include
the Koszul signs for permuting and regrouping homogeneous inputs. -/
structure DGOperad (T : TensorSymmetry R) where
  obj : ℕ → ChainComplex (ModuleCat.{0} R) ℕ
  unit : 𝟙_ _ ⟶ obj 1
  action {r : ℕ} : Perm (Fin r) → (obj r ⟶ obj r)
  sub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    obj r ⊗ many (fun i ↦ obj (k i)) ⟶ obj m
  action_one {r : ℕ} : action (1 : Perm (Fin r)) = 𝟙 _
  action_mul {r : ℕ} (g h : Perm (Fin r)) : action g ≫ action h = action (g * h)
  unit_left (r : ℕ) :
    (unit ⊗ₘ 𝟙 _) ≫ sub (singleBlock r) = (λ_ _).hom ≫ (ρ_ (obj r)).hom
  unit_right (r : ℕ) :
    (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r ↦ unit)) ≫ sub (singleSlots r) =
      (𝟙 _ ⊗ₘ (collapse _ r).hom) ≫ (ρ_ _).hom
  equivariant {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
      (u : ∀ i, Perm (Fin (k (ρ i)))) :
    (𝟙 _ ⊗ₘ (T.reindex ρ (fun i ↦ obj (k i))).hom) ≫
      (action ρ ⊗ₘ manyMap (fun i ↦ action (u i))) ≫ sub b' =
        sub b ≫ action (inputPerm b ρ b' u)
  assoc {r m n : ℕ} {k : Fin r → ℕ} {l : Fin m → ℕ} {p : Fin r → ℕ}
      (b : (Σ i, Fin (k i)) ≃ Fin m)
      (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
      (d : (Σ a, Fin (l a)) ≃ Fin n) :
    (sub b ⊗ₘ 𝟙 _) ≫ sub d =
      (T.regroup b (obj r) (fun i ↦ obj (k i)) (fun a ↦ obj (l a))).hom ≫
        (𝟙 _ ⊗ₘ manyMap (fun i ↦ sub (c i))) ≫ sub (flatten b c d)

/-- A morphism preserves the unit and commutes with actions and substitutions. -/
structure DGOperad.Hom {T : TensorSymmetry R} (P Q : DGOperad T) where
  app (r : ℕ) : P.obj r ⟶ Q.obj r
  unit : P.unit ≫ app 1 = Q.unit
  action {r : ℕ} (g : Perm (Fin r)) : P.action g ≫ app r = app r ≫ Q.action g
  sub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    P.sub b ≫ app m = (app r ⊗ₘ manyMap (fun i ↦ app (k i))) ≫ Q.sub b

variable (S : LaxSymmetricShuffle R) (P : SetOperad)
variable {r m n : ℕ} {k : Fin r → ℕ} {l : Fin m → ℕ} {p : Fin r → ℕ}

namespace SetOperad

/-- Shuffle the inputs and then apply the nerve of substitution. -/
@[expose] def compose (b : (Σ i, Fin (k i)) ≃ Fin m) :
    N R (P.obj r) ⊗ many (fun i ↦ N R (P.obj (k i))) ⟶ N R (P.obj m) :=
  S.μ (P.obj r) (fun i ↦ P.obj (k i)) ≫ push R (P.sub b)

theorem compose_unit_left (r : ℕ) :
    (includeVertex R P.unit ⊗ₘ 𝟙 _) ≫ compose S P (singleBlock r) =
      (λ_ _).hom ≫ (ρ_ (N R (P.obj r))).hom := by
  rw [compose, ← Category.assoc, S.left_unit]
  erw [Category.assoc, Category.assoc, push_comp]
  rw [show P.sub (singleBlock r) ∘ _ = id from funext P.unit_left, push_id, Category.comp_id]
  rfl

theorem compose_unit_right (r : ℕ) :
    (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r ↦ includeVertex R P.unit)) ≫ compose S P (singleSlots r) =
      (𝟙 _ ⊗ₘ (collapse _ r).hom) ≫ (ρ_ _).hom := by
  rw [compose, ← Category.assoc, S.right_unit, Category.assoc, Category.assoc, push_comp]
  rw [show P.sub (singleSlots r) ∘ _ = id from funext P.unit_right, push_id, Category.comp_id]

theorem compose_equivariant (b : (Σ i, Fin (k i)) ≃ Fin m)
    (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m) (u : ∀ i, Perm (Fin (k (ρ i)))) :
    (𝟙 _ ⊗ₘ (S.reindex ρ (fun i ↦ N R (P.obj (k i)))).hom) ≫
      (push R (P.action ρ) ⊗ₘ manyMap (fun i ↦ push R (P.action (u i)))) ≫ compose S P b' =
        compose S P b ≫ push R (P.action (inputPerm b ρ b' u)) := by
  rw [compose, compose, ← Category.assoc _ (S.μ _ _), S.naturality, Category.assoc,
    ← Category.assoc, S.symmetry, Category.assoc, Category.assoc, push_comp, push_comp, push_comp]
  exact congrArg (fun f ↦ S.μ _ _ ≫ push R f) (funext fun x ↦ P.equivariant b ρ b' u x.1 x.2)

section

private theorem naturality_root {A A' : Type} (B : Fin r → Type) (f : A → A') :
    (push R f ⊗ₘ 𝟙 _) ≫ S.μ A' B =
      S.μ A B ≫ push R (productMap f (fun i ↦ id (α := B i))) := by
  simpa only [push_id, manyMap_id] using S.naturality f (fun i ↦ id (α := B i))

private theorem naturality_family (A : Type) {B B' : Fin r → Type} (g : ∀ i, B i → B' i) :
    (𝟙 _ ⊗ₘ manyMap (fun i ↦ push R (g i))) ≫ S.μ A B' =
      S.μ A B ≫ push R (productMap (id (α := A)) g) := by
  simpa only [push_id] using S.naturality (id (α := A)) g

end

/-- The two ways of composing three layers agree after the signed
regrouping of the input tensors. -/
theorem compose_assoc (b : (Σ i, Fin (k i)) ≃ Fin m)
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) :
    (compose S P b ⊗ₘ 𝟙 _) ≫ compose S P d =
      (S.regroup b (N R (P.obj r)) (fun i ↦ N R (P.obj (k i)))
        (fun a ↦ N R (P.obj (l a)))).hom ≫
          (𝟙 _ ⊗ₘ manyMap (fun i ↦ compose S P (c i))) ≫ compose S P (flatten b c d) := by
  let A := P.obj r
  let B := fun i ↦ P.obj (k i)
  let C := fun a ↦ P.obj (l a)
  let F := P.sub (flatten b c d) ∘ productMap (id (α := A)) (fun i ↦ P.sub (c i))
  have he : P.sub d ∘ productMap (P.sub b) (fun a ↦ id (α := C a)) =
      F ∘ groupProduct (A := A) (B := B) (C := C) b :=
    funext fun x ↦ P.assoc b c d x.1.1 x.1.2 x.2
  simp only [compose]
  rw [comp_tensor_id, Category.assoc, ← Category.assoc _ (S.μ _ _),
    naturality_root, Category.assoc, push_comp, he, ← push_comp,
    ← Category.assoc (S.μ _ _), ← Category.assoc, S.associativity]
  rw [← manyMap_comp, id_tensor_comp]
  simp only [Category.assoc]
  rw [← Category.assoc _ (S.μ _ (fun i ↦ P.obj (p i))), naturality_family,
    Category.assoc, push_comp]

/-- Apply the symmetric shuffle to a translation operad. -/
@[expose] def chains : DGOperad S.toTensorSymmetry where
  obj r := N R (P.obj r)
  unit := includeVertex R P.unit
  action g := push R (P.action g)
  sub b := compose S P b
  action_one := by intro t; rw [P.action_one, push_id]
  action_mul g h := by rw [push_comp, P.action_mul]
  unit_left := compose_unit_left S P
  unit_right := compose_unit_right S P
  equivariant := compose_equivariant S P
  assoc := compose_assoc S P

end SetOperad

/-- Paper: RS Definition 2.11, p. 8. The normalized Barratt–Eccles dg
operad, including the right action, both unit laws, equivariance and associativity. -/
@[expose] def operad : DGOperad S.toTensorSymmetry :=
  SetOperad.chains S permutationOperad

/-- Paper: RS Definition 2.11, p. 8. The commutativity dg operad.
The isomorphism `comIso` identifies each arity with `R[0]`. -/
@[expose] def comOperad : DGOperad S.toTensorSymmetry :=
  SetOperad.chains S pointOperad

/-- Chain-level substitution with the given numbering of slots. -/
@[expose] def dgGamma (b : (Σ i, Fin (k i)) ≃ Fin m) :
    BE R r ⊗ many (fun i ↦ BE R (k i)) ⟶ BE R m :=
  (operad S).sub b

/-- In standard order the map is the shuffle followed by normalized chains of `γ`. -/
theorem dgGamma_slots (k : Fin r → ℕ) :
    dgGamma S (slots k) = S.μ (Perm (Fin r)) (fun i ↦ Perm (Fin (k i))) ≫
      SSet.normalizedChainComplexMap (γ k) (ModuleCat.of R R) := rfl

/-- The action on the assembled operad is the action of `coordinates_act`. -/
theorem operad_action (g : Perm (Fin r)) : (operad S).action g = dgAct R g := rfl

/-- Multiplication in the point model. -/
@[expose] def comGamma (b : (Σ i, Fin (k i)) ≃ Fin m) :
    Com R ⊗ many (fun _ : Fin r ↦ Com R) ⟶ Com R :=
  (comOperad S).sub b

/-- Inserting the generator of each point factor is the canonical unit
constraint. Since each generator is an isomorphism, this characterizes
the ordinary multiplication in `Com`, including the empty product. -/
theorem comGamma_units (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (𝟙 (Com R) ⊗ₘ manyMap (fun _ : Fin r ↦ includeVertex R ())) ≫ comGamma S b =
      (𝟙 _ ⊗ₘ (collapse _ r).hom) ≫ (ρ_ _).hom :=
  (comOperad S).unit_right r

/-- The shuffle is natural for the map to a point. -/
theorem ε_sub (b : (Σ i, Fin (k i)) ≃ Fin m) :
    dgGamma S b ≫ ε R m =
      (ε R r ⊗ₘ manyMap (fun i ↦ ε R (k i))) ≫ comGamma S b := by
  change (S.μ _ _ ≫ push R (permutationOperad.sub b)) ≫
    push R (fun _ ↦ ()) =
    (push R (fun _ : Perm (Fin r) ↦ ()) ⊗ₘ
      manyMap (fun i ↦ push R (fun _ : Perm (Fin (k i)) ↦ ()))) ≫
        S.μ Unit (fun _ : Fin r ↦ Unit) ≫ push R (fun _ ↦ ())
  rw [Category.assoc, push_comp, ← Category.assoc _ (S.μ _ _),
    S.naturality, Category.assoc, push_comp]
  rfl

/-- Paper: RS Definition 2.11, p. 8. The augmentation as a morphism of
symmetric dg operads. Its components are chain homotopy equivalences. -/
@[expose] def augmentation : DGOperad.Hom (operad S) (comOperad S) where
  app r := ε R r
  unit := ε_unit R
  action {r} g := by
    change dgAct R g ≫ ε R r = ε R r ≫ push R (id (α := Unit))
    rw [ε_act, push_id]
    exact (Category.comp_id _).symm
  sub := ε_sub S

theorem augmentation_quasiIso (r : ℕ) : QuasiIso ((augmentation S).app r) :=
  ε_quasiIso R r

end Masullo.Complete.BarrattEccles
