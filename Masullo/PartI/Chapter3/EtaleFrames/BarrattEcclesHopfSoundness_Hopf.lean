module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Interchange

/-!
# The strict Hopf diagrams for Barratt–Eccles chains

The Hopf compatibility is stated using the actual tensor powers in the
source of each substitution. The map on the paired inputs first gathers
the two copies, with the Koszul braiding, then substitutes separately.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory MonoidalCategory BarrattEccles SimplicialShuffle
  HomologicalComplex ShuffleCut

namespace Hopf
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {W X Y Z : C}

/-- Tensor product comultiplication. -/
@[expose] def tensor (d : W ⟶ W ⊗ W) (e : X ⟶ X ⊗ X) :
    W ⊗ X ⟶ (W ⊗ X) ⊗ (W ⊗ X) := (d ⊗ₘ e) ≫ tensorμ W W X X

/-- Move the two copies of a family of tensor factors into separate blocks. -/
@[expose] def gather : {r : ℕ} → (F : Fin r → C) →
    many (fun i => F i ⊗ F i) ⟶ many F ⊗ many F
  | 0, _ => (λ_ (𝟙_ C)).inv
  | _+1, F => (𝟙 _ ⊗ₘ gather (fun i => F i.succ)) ≫ tensorμ _ _ _ _

/-- Comultiplication on a right-associated tensor power. -/
@[expose] def family {r : ℕ} {F : Fin r → C} (d : ∀ i, F i ⟶ F i ⊗ F i) :
    many F ⟶ many F ⊗ many F :=
  manyMap d ≫ gather F

private theorem family_succ {r : ℕ} {F : Fin (r+1) → C} (d : ∀ i, F i ⟶ F i ⊗ F i) :
    family d = tensor (d 0) (family (fun i : Fin r => d i.succ)) := by
  erw [family, gather, manyMap, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

variable {c : W ⟶ W ⊗ W} {d : X ⟶ X ⊗ X} {e : Y ⟶ Y ⊗ Y} {k : Z ⟶ Z ⊗ Z}

private theorem comp {f : W ⟶ X} {g : X ⟶ Y}
    (hf : f ≫ d = c ≫ (f ⊗ₘ f)) (hg : g ≫ e = d ≫ (g ⊗ₘ g)) :
    (f ≫ g) ≫ e = c ≫ ((f ≫ g) ⊗ₘ (f ≫ g)) := by
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, tensorHom_comp_tensorHom]

private theorem first (d : X ⟶ X ⊗ X) {g : Y ⟶ Z} (hg : g ≫ k = e ≫ (g ⊗ₘ g)) :
    (𝟙 X ⊗ₘ g) ≫ tensor d k = tensor d e ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ (𝟙 X ⊗ₘ g)) := by
  rw [tensor, tensor, tensorHom_comp_tensorHom_assoc, Category.id_comp, hg, Category.assoc,
    ← tensorμ_natural, tensorHom_comp_tensorHom_assoc, tensorHom_id, id_whiskerRight,
    Category.comp_id]

end

variable (R : CommRingCat.{0})
local notation "Ch" => ChainComplex (ModuleCat R : Type 1) ℕ
local notation "M" => ModuleCat.of R R
local notation "N₀" A:max => BarrattEccles.N R A
local notation "tr" => translationChains R
local notation "I" => (𝟙_ Ch)

open scoped TensorProduct

private theorem left_one :
    (λ_ I).inv.f 0 (1 : R) = box (X := I) (Y := I) (p := 0) (q := 0) rfl (1 : R) (1 : R) := by
  have h : (λ_ I).hom.f 0 (box (X := I) (Y := I) (p := 0) (q := 0) rfl (1 : R) (1 : R)) =
      (1 : R) := (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ι_leftUnitor_hom_f I 0))
      ((1 : R) ⊗ₜ[R] (1 : R))).trans (one_mul (1 : R))
  exact (congrArg (fun x => (λ_ I).inv.f 0 x) h.symm).trans (by
    rw [← ModuleCat.comp_apply, ← comp_f, Iso.hom_inv_id]; rfl)

private theorem group_like {X : Ch} (f : I ⟶ X) (d : X ⟶ X ⊗ X)
    (h : d.f 0 (f.f 0 (1 : R)) = box (p := 0) (q := 0) rfl
      (f.f 0 (1 : R)) (f.f 0 (1 : R))) :
    f ≫ d = (λ_ I).inv ≫ (f ⊗ₘ f) := by
  apply (ChainComplex.fromSingle₀Equiv _ _).injective
  erw [ChainComplex.fromSingle₀Equiv_apply, ChainComplex.fromSingle₀Equiv_apply, comp_f, comp_f]
  ext : 2
  refine h.trans ?_
  change _ = (f ⊗ₘ f).f 0 ((λ_ I).inv.f 0 (1 : R))
  rw [left_one R, box_map]

/-- Every vertex is group-like, including the nullary and unary operations. -/
theorem vertex {A : Type} (a : A) :
    includeVertex R a ≫ diag R A = (λ_ I).inv ≫ (includeVertex R a ⊗ₘ includeVertex R a) := by
  apply group_like R
  erw [includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  have h := diagonal_gen R (n := 0) (fun _ => a)
  rw [Fin.sum_univ_one] at h
  exact h

private theorem push_diag {A B : Type} (f : A → B) :
    push R f ≫ diag R B = diag R A ≫ (push R f ⊗ₘ push R f) :=
  AlexanderWhitney.natural R (EMap f)

section
open Functor.LaxMonoidal
variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
  (F : Type ⥤ D) [F.LaxMonoidal] (d : ∀ A, F.obj A ⟶ F.obj A ⊗ F.obj A)

private theorem family_shuffle
    (h₀ : ∀ B : Fin 0 → Type, shuffleFamily F B ≫ d _ =
      (λ_ (𝟙_ D)).inv ≫ (shuffleFamily F B ⊗ₘ shuffleFamily F B))
    (h₁ : ∀ {A B : Type} (f : A ⟶ B), F.map f ≫ d B = d A ≫ (F.map f ⊗ₘ F.map f))
    (h₂ : ∀ A B, μ F A B ≫ d (A ⊗ B) = tensor (d A) (d B) ≫ (μ F A B ⊗ₘ μ F A B))
    {r : ℕ} (B : Fin r → Type) :
    shuffleFamily F B ≫ d _ =
      family (fun i => d (B i)) ≫ (shuffleFamily F B ⊗ₘ shuffleFamily F B) := by
  induction r with
  | zero =>
    erw [family, manyMap, Category.id_comp]
    exact h₀ B
  | succ r ih =>
    erw [shuffleFamily, family_succ]
    exact comp (first (d (B 0)) (ih (fun i => B i.succ)))
      (comp (h₂ _ _) (h₁ (↾Fin.consEquiv B)))

end

private theorem empty_shuffle (B : Fin 0 → Type) :
    letI := translationLax R
    shuffleFamily tr B ≫ diag R (∀ i, B i) =
      (λ_ I).inv ≫ (shuffleFamily tr B ⊗ₘ shuffleFamily tr B) := by
  let inst := translationLax R
  let b : ∀ i, B i := (Equiv.equivPUnit (∀ i, B i)).symm PUnit.unit.{1}
  have h : shuffleFamily tr B = includeVertex R b := by
    erw [shuffleFamily, ← translation_unit R _ b]
    rfl
  erw [h]
  exact vertex R b

private theorem binary (A B : Type) :
    letI := translationLax R
    let f := Functor.LaxMonoidal.μ tr A B
    f ≫ diag R (A ⊗ B) = tensor (diag R A) (diag R B) ≫ (f ⊗ₘ f) :=
  by
    dsimp only
    erw [tensor, Category.assoc]
    exact interchange R A B

private theorem shuffle {r : ℕ} (B : Fin r → Type) :
    letI := translationLax R
    shuffleFamily tr B ≫ diag R (∀ i, B i) =
      family (fun i => diag R (B i)) ≫ (shuffleFamily tr B ⊗ₘ shuffleFamily tr B) := by
  let inst := translationLax R
  apply family_shuffle tr (diag R) (empty_shuffle R) _ (binary R)
  intro A B f
  exact push_diag R f

theorem finite {r : ℕ} (A : Type) (B : Fin r → Type) :
    (canonicalLaxSymmetricShuffle R).μ A B ≫ diag R (A × (∀ i, B i)) =
      tensor (diag R A) (family (fun i => diag R (B i))) ≫
        ((canonicalLaxSymmetricShuffle R).μ A B ⊗ₘ (canonicalLaxSymmetricShuffle R).μ A B) := by
  let inst := translationLax R
  erw [canonicalLaxSymmetricShuffle_μ R A B]
  exact comp (first (diag R A) (shuffle R B)) (binary R A (∀ i, B i))

/-- The chain map after gathering the copies of the inner operations. -/
@[expose] def pairedSub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    ((BE R).obj r ⊗ (BE R).obj r) ⊗ many (fun i => (BE R).obj (k i) ⊗ (BE R).obj (k i)) ⟶
      (BE R).obj m ⊗ (BE R).obj m :=
  (𝟙 _ ⊗ₘ gather (fun i => (BE R).obj (k i))) ≫ tensorμ _ _ _ _ ≫
    ((BE R).sub b ⊗ₘ (BE R).sub b)

theorem sub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (BE R).sub b ≫ BE_diagonal R m =
      tensor (BE_diagonal R r) (family (fun i => BE_diagonal R (k i))) ≫
        ((BE R).sub b ⊗ₘ (BE R).sub b) :=
  comp (finite R (permutationOperad.obj r) (fun i => permutationOperad.obj (k i)))
    (push_diag R (permutationOperad.sub b))

end Hopf

variable (R : CommRingCat.{0})

/-- The diagonal preserves the operadic unit. -/
theorem BE_diagonal_unit :
    (BE R).unit ≫ BE_diagonal R 1 =
      (λ_ (𝟙_ (ChainComplex (ModuleCat R) ℕ))).inv ≫ ((BE R).unit ⊗ₘ (BE R).unit) :=
  Hopf.vertex R permutationOperad.unit

/-- Strict compatibility with simultaneous substitution, including empty
blocks and arbitrary numberings of the input slots. -/
theorem BE_diagonal_sub {r m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (BE R).sub b ≫ BE_diagonal R m =
      (BE_diagonal R r ⊗ₘ manyMap (fun i => BE_diagonal R (k i))) ≫ Hopf.pairedSub R b := by
  rw [Hopf.sub, Hopf.tensor, Hopf.family, Hopf.pairedSub, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Masullo.Complete.EInfinity
