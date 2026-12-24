module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Middle
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Diagonal

/-!
# The two chain maps on words

The normalization comparison identifies the tensorator with the signed
shuffle, including on degenerate words. The diagonal uses the same quotient
and is given by cutting a word at each of its vertices.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.ShuffleCut

open CategoryTheory MonoidalCategory Limits AlgebraicTopology DoldKan SimplicialShuffle
  HomologicalComplex BarrattEccles Opposite AlexanderWhitney
open scoped Simplicial DoldKan TensorProduct

variable (R : CommRingCat.{0}) {p q n : ℕ} {A B : Type}

local notation "M" => ModuleCat.of R R
local notation "F" A:max => FreeModule R (E A)
local notation "proj" A:max => SSet.toNormalizedChainComplex (E A) M
local notation "N₀" A:max => BarrattEccles.N R A
local notation "μ" => Functor.LaxMonoidal.μ
local notation "tr" => translationChains R

/-- Normalized generator represented by a tuple of vertices. -/
@[expose] def gen (x : Fin (n+1) → A) : (N₀ A).X n :=
  (E A).ιNormalizedChainComplex (R := M) ((word _ _).symm x) (1 : R)

@[expose] def frontWord (x : Fin (n+1) → A) (i : Fin (n+1)) : Fin (i.val+1) → A :=
  fun a => x ⟨a.val, by omega⟩

@[expose] def backWord (x : Fin (n+1) → A) (i : Fin (n+1)) : Fin (n-i.val+1) → A :=
  fun a => x ⟨a.val+i.val, by omega⟩

@[expose] def mix (x : Fin (p+1) → A) (y : Fin (q+1) → B) (s : Path p q n) :
    Fin (n+1) → A × B :=
  fun a => (x (s.fst.toOrderHom a), y (s.snd.toOrderHom a))

@[expose] def cut (x : Fin (n+1) → A) (i : Fin (n+1)) : (N₀ A ⊗ N₀ A).X n :=
  box (by omega : i.val+(n-i.val) = n) (gen R (frontWord x i)) (gen R (backWord x i))

section
variable (A B)
private lemma translation_project :
    letI := translationLax R
    ((proj A) ⊗ₘ (proj B)) ≫ μ tr A B =
      modShuffle (F A) (F B) ≫ AlternatingFaceMapComplex.map (pairWords R A B) ≫
        proj (A × B) := by
  have := translationLax R
  apply (cancel_mono (normalizedChainIso R (E (A × B))).hom).mp
  erw [Category.assoc, translation_μ R A B, tensorHom_comp_tensorHom_assoc,
    toNormalized_iso, toNormalized_iso, normShuffle_desc_assoc, Category.assoc, Category.assoc,
    toNormalized_iso, PInftyToNormalizedMooreComplex_naturality]
  rfl

private lemma translation_project_f (p q : ℕ) :
    letI := translationLax R
    ((proj A).f p ⊗ₘ (proj B).f q) ≫
      ιTensorObj (N₀ A) (N₀ B) p q (p+q) rfl ≫ (μ tr A B).f (p+q) =
      ιTensorObj K[F A] K[F B] p q (p+q) rfl ≫ (modShuffle (F A) (F B)).f (p+q) ≫
        (pairWords R A B).app (op ⦋p+q⦌) ≫ (proj (A × B)).f (p+q) := by
  have := translationLax R
  have h := congrArg (fun f : (E A).chainComplex M ⊗ (E B).chainComplex M ⟶ N₀ (A × B) ↦
    ιTensorObj _ _ p q (p+q) rfl ≫ f.f (p+q)) (translation_project R A B)
  erw [comp_f, ι_tensorHom_f_assoc, comp_f, comp_f] at h
  exact h

end

private theorem ι_map (x : (E A) _⦋p⦌) (f : ⦋n⦌ ⟶ ⦋p⦌) :
    (E A).ιChainComplex (R := M) x ≫ (F A).map f.op =
      (E A).ιChainComplex ((E A).map f.op x) := by
  dsimp only [FreeModule, Functor.comp_map, sigmaConst_obj_map]
  erw [Sigma.ι_comp_map', Category.id_comp]
  rfl

private theorem ι_apply (x : (E A) _⦋p⦌) (f : ⦋n⦌ ⟶ ⦋p⦌) :
    (F A).map f.op ((E A).ιChainComplex (R := M) x (1 : R)) =
      (E A).ιChainComplex (R := M) ((E A).map f.op x) (1 : R) := by
  erw [← ModuleCat.comp_apply, ι_map]
  rfl

private theorem project (x : (E A) _⦋p⦌) :
    (proj A).f p ((E A).ιChainComplex (R := M) x (1 : R)) =
      (E A).ιNormalizedChainComplex (R := M) x (1 : R) := by
  rw [← ModuleCat.comp_apply, SSet.ιChainComplex_toNormalizedChainComplex_f]

theorem shuffle_gen (x : Fin (p+1) → A) (y : Fin (q+1) → B) :
    letI := translationLax R
    (μ tr A B).f (p+q) (box rfl (gen R x) (gen R y)) =
    ∑ s : Path p q (p+q), s.sign • gen R (mix x y s) := by
  have := translationLax R
  let a := (word A (op ⦋p⦌)).symm x
  let b := (word B (op ⦋q⦌)).symm y
  have h := congrArg (fun l : ((E A).chainComplex M).X p ⊗ ((E B).chainComplex M).X q ⟶
      (N₀ (A × B)).X (p+q) => l ((E A).ιChainComplex (R := M) a (1 : R) ⊗ₜ[R]
        (E B).ιChainComplex (R := M) b (1 : R))) (translation_project_f R A B p q)
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, project, project] at h
  have k := modShuffle_tmul (F A) (F B) rfl ((E A).ιChainComplex (R := M) a (1 : R))
    ((E B).ιChainComplex (R := M) b (1 : R))
  refine h.trans ?_
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, k, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  erw [map_zsmul, map_zsmul, ι_apply, ι_apply, pairWords_ι, project]
  rfl

private theorem ι_raw (x : (E A) _⦋n⦌) :
    (E A).ιChainComplex (R := M) x ≫ (raw R (E A)).f n =
    ∑ i : Fin (n+1), (λ_ M).inv ≫
      ((E A).ιChainComplex (R := M) ((E A).map (SimplexCategory.subinterval 0 i (by omega)).op x) ⊗ₘ
        (E A).ιChainComplex ((E A).map (SimplexCategory.subinterval i (n-i) (by omega)).op x)) ≫
        ιTensorObj ((E A).chainComplex M) ((E A).chainComplex M) i (n-i) n (by omega) := by
  erw [raw, comp_f, SimplicialObject.alexanderWhitney_f, ← Category.assoc]
  erw [ι_diagonal, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Category.assoc, tensorHom_comp_tensorHom_assoc, ι_map, ι_map]
  rfl

theorem diagonal_gen (x : Fin (n+1) → A) :
    (normalized R (E A)).f n (gen R x) = ∑ i : Fin (n+1), cut R x i := by
  let a := (word A (op ⦋n⦌)).symm x
  have h : (E A).ιNormalizedChainComplex (R := M) a ≫ (normalized R (E A)).f n =
      ∑ i : Fin (n+1), (λ_ M).inv ≫
        ((E A).ιNormalizedChainComplex (R := M) ((word A _).symm (frontWord x i)) ⊗ₘ
          (E A).ιNormalizedChainComplex ((word A _).symm (backWord x i))) ≫
        ιTensorObj (N₀ A) (N₀ A) i (n-i) n (by omega) := by
    rw [← SSet.ιChainComplex_toNormalizedChainComplex_f, Category.assoc, ← comp_f,
      project_normalized, comp_f, ← Category.assoc, ι_raw, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [Category.assoc, Category.assoc, ι_tensorHom_f, tensorHom_comp_tensorHom_assoc,
      SSet.ιChainComplex_toNormalizedChainComplex_f, SSet.ιChainComplex_toNormalizedChainComplex_f]
    rfl
  have g := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)
  erw [ModuleCat.hom_sum, LinearMap.sum_apply] at g
  exact g

end Masullo.Complete.EInfinity.ShuffleCut
