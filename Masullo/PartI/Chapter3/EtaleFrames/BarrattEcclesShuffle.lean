module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesChains
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Finite tensor form of the symmetric shuffle interface

RS Proposition 2.16 and Remark 2.19, p. 9, restricted to normalized free
chains on nerves of translation categories. A finite product is presented
as a distinguished factor followed by a family. This permits the empty
family and keeps all coherence equations between actual chain maps.

The structural isomorphisms on the source tensors are specified on pure
homogeneous tensors, including the Koszul signs. They involve no simplicial
data. The shuffle axioms compare maps into chains of products for arbitrary
sets, independently of any operad.
-/

public section
noncomputable section
namespace Masullo.Complete.BarrattEccles

open CategoryTheory MonoidalCategory Equiv
open scoped TensorProduct

variable {r m : ℕ}

section
variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- Right-associated tensor with the empty tensor as the final factor. -/
@[expose] def many : {r : ℕ} → (Fin r → D) → D
  | 0, _ => 𝟙_ D
  | _ + 1, F => F 0 ⊗ many (fun i ↦ F i.succ)

/-- Apply maps in all factors. -/
@[expose] def manyMap : {r : ℕ} → {F G : Fin r → D} →
    (∀ i, F i ⟶ G i) → (many F ⟶ many G)
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f => f 0 ⊗ₘ manyMap (fun i ↦ f i.succ)

theorem manyMap_id (F : Fin r → D) : manyMap (fun i ↦ 𝟙 (F i)) = 𝟙 _ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change 𝟙 (F 0) ⊗ₘ manyMap (fun i : Fin r ↦ 𝟙 (F i.succ)) = _
    rw [ih (fun i ↦ F i.succ), id_tensorHom_id]
    rfl

theorem manyMap_comp {F G H : Fin r → D} (f : ∀ i, F i ⟶ G i) (g : ∀ i, G i ⟶ H i) :
    manyMap f ≫ manyMap g = manyMap (fun i ↦ f i ≫ g i) := by
  induction r with
  | zero => exact Category.id_comp _
  | succ r ih =>
    change (f 0 ⊗ₘ manyMap (fun i : Fin r ↦ f i.succ)) ≫
      (g 0 ⊗ₘ manyMap (fun i : Fin r ↦ g i.succ)) = _
    rw [tensorHom_comp_tensorHom, ih]
    rfl

/-- Remove a family of tensor units. -/
@[expose] def collapse (D : Type*) [Category* D] [MonoidalCategory D] :
    (r : ℕ) → many (fun _ : Fin r ↦ 𝟙_ D) ≅ 𝟙_ D
  | 0 => Iso.refl _
  | r + 1 => (λ_ (many (fun _ : Fin r ↦ 𝟙_ D))) ≪≫ collapse D r

end

variable {R : Type} [CommRing R]

/-- A homogeneous element, retaining its degree to avoid arithmetic casts. -/
structure Homogeneous (X : ChainComplex (ModuleCat.{0} R) ℕ) where
  deg : ℕ
  val : X.X deg

namespace Homogeneous

variable {X Y : ChainComplex (ModuleCat.{0} R) ℕ}

/-- Action of a chain map. -/
@[expose] def map (f : X ⟶ Y) (x : Homogeneous X) : Homogeneous Y :=
  ⟨x.deg, f.f x.deg x.val⟩

/-- Multiplication by a Koszul sign. -/
@[expose] def signed (p : ℕ) (x : Homogeneous X) : Homogeneous X :=
  ⟨x.deg, (-1 : R) ^ p • x.val⟩

/-- Homogeneous pure tensor in the ordinary tensor product of complexes. -/
@[expose] def pair (x : Homogeneous X) (y : Homogeneous Y) : Homogeneous (X ⊗ Y) :=
  ⟨x.deg + y.deg, HomologicalComplex.ιTensorObj X Y _ _ _ rfl (x.val ⊗ₜ[R] y.val)⟩

/-- Pure tensor of an ordered family. -/
@[expose] def pack : {r : ℕ} → {F : Fin r → ChainComplex (ModuleCat.{0} R) ℕ} →
    (∀ i, Homogeneous (F i)) → Homogeneous (many F)
  | 0, _, _ => ⟨0, (1 : R)⟩
  | _ + 1, _, x => pair (x 0) (pack (fun i ↦ x i.succ))

end Homogeneous

/-- Inversions when reading the old factors in the order given by `ρ`. -/
@[expose] def inversions (ρ : Perm (Fin r)) (p : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ ρ j < ρ i then p (ρ i) * p (ρ j) else 0

/-- When regrouping `(x, y₁,…,yᵣ), z₁,…,zₘ` under `x`, a leaf crosses
all later parents and the leaves whose relative order is reversed by `b`. -/
@[expose] def crossings {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    (p : Fin r → ℕ) (q : Fin m → ℕ) : ℕ :=
  (∑ i, ∑ a, if (b.symm a).1 < i then p i * q a else 0) +
    ∑ a, ∑ a', if a < a' ∧ slots k (b.symm a') < slots k (b.symm a)
      then q a * q a' else 0

open Homogeneous

/-- The finite permutations of chain tensors needed for the coherence diagrams.
Both families are specified on arbitrary pure homogeneous tensors. -/
structure TensorSymmetry (R : Type) [CommRing R] where
  reindex {r : ℕ} (ρ : Perm (Fin r)) (Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ) :
    many Y ≅ many (fun i ↦ Y (ρ i))
  reindex_pure {r : ℕ} (ρ : Perm (Fin r)) {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ}
      (y : ∀ i, Homogeneous (Y i)) :
    map (reindex ρ Y).hom (pack y) =
      signed (inversions ρ (fun i ↦ (y i).deg)) (pack (fun i ↦ y (ρ i)))
  regroup {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (X : ChainComplex (ModuleCat.{0} R) ℕ) (Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ)
      (Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ) :
    (X ⊗ many Y) ⊗ many Z ≅ X ⊗ many (fun i ↦ Y i ⊗ many (fun j ↦ Z (b ⟨i, j⟩)))
  regroup_pure {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      {X : ChainComplex (ModuleCat.{0} R) ℕ} {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ}
      {Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ}
      (x : Homogeneous X) (y : ∀ i, Homogeneous (Y i)) (z : ∀ a, Homogeneous (Z a)) :
    map (regroup b X Y Z).hom (pair (pair x (pack y)) (pack z)) =
      signed (crossings b (fun i ↦ (y i).deg) (fun a ↦ (z a).deg))
        (pair x (pack (fun i ↦ pair (y i) (pack (fun j ↦ z (b ⟨i, j⟩))))))

/-- Coordinatewise map on products with a distinguished first factor. -/
@[expose] def productMap {A A' : Type} {B B' : Fin r → Type}
    (f : A → A') (g : ∀ i, B i → B' i) (x : A × (∀ i, B i)) : A' × (∀ i, B' i) :=
  (f x.1, fun i ↦ g i (x.2 i))

/-- Rebracket a product and bring each leaf next to its parent. -/
@[expose] def groupProduct {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    {A : Type} {B : Fin r → Type} {C : Fin m → Type} (x : (A × (∀ i, B i)) × (∀ a, C a)) :
    A × (∀ i, B i × (∀ j, C (b ⟨i, j⟩))) :=
  (x.1.1, fun i ↦ (x.1.2 i, fun j ↦ x.2 (b ⟨i, j⟩)))

/-- Paper: RS Proposition 2.16 and Remark 2.19, p. 9. Unbiased finite
shuffle on normalized free chains, restricted to translation nerves.
`μ` has one distinguished factor and `r` further factors. The last two
axioms express symmetry and associativity for these finite products. -/
structure LaxSymmetricShuffle (R : Type) [CommRing R] extends TensorSymmetry R where
  μ {r : ℕ} (A : Type) (B : Fin r → Type) :
    N R A ⊗ many (fun i ↦ N R (B i)) ⟶ N R (A × (∀ i, B i))
  naturality {r : ℕ} {A A' : Type} {B B' : Fin r → Type}
      (f : A → A') (g : ∀ i, B i → B' i) :
    (push R f ⊗ₘ manyMap (fun i ↦ push R (g i))) ≫ μ A' B' =
      μ A B ≫ push R (productMap f g)
  left_unit {A B : Type} (a : A) :
    (includeVertex R a ⊗ₘ 𝟙 _) ≫ μ A (fun _ : Fin 1 ↦ B) =
      (λ_ _).hom ≫ (ρ_ (N R B)).hom ≫ push R (fun y ↦ (a, fun _ : Fin 1 ↦ y))
  right_unit {r : ℕ} (A : Type) {B : Fin r → Type} (b : ∀ i, B i) :
    (𝟙 (N R A) ⊗ₘ manyMap (fun i ↦ includeVertex R (b i))) ≫ μ A B =
      (𝟙 _ ⊗ₘ (collapse (ChainComplex (ModuleCat.{0} R) ℕ) r).hom) ≫
        (ρ_ _).hom ≫ push R (fun x ↦ (x, b))
  symmetry {r : ℕ} (A : Type) (B : Fin r → Type) (ρ : Perm (Fin r)) :
    (𝟙 _ ⊗ₘ (reindex ρ (fun i ↦ N R (B i))).hom) ≫ μ A (fun i ↦ B (ρ i)) =
      μ A B ≫ push R (fun x ↦ (x.1, fun i ↦ x.2 (ρ i)))
  associativity {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
      (A : Type) (B : Fin r → Type) (C : Fin m → Type) :
    (μ A B ⊗ₘ 𝟙 _) ≫ μ (A × (∀ i, B i)) C ≫ push R (groupProduct b) =
      (regroup b (N R A) (fun i ↦ N R (B i)) (fun a ↦ N R (C a))).hom ≫
        (𝟙 _ ⊗ₘ manyMap (fun i ↦ μ (B i) (fun j ↦ C (b ⟨i, j⟩)))) ≫
          μ A (fun i ↦ B i × (∀ j, C (b ⟨i, j⟩)))

end Masullo.Complete.BarrattEccles
