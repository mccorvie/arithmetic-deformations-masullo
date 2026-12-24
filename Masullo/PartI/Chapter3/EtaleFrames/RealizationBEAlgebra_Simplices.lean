module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Entry

/-! # Action of a permutation simplex on singleton inputs -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "T" => simplicialTotal R
local notation "πₙ" => PInftyToNormalizedMooreComplex
local notation "El" X:max => Element (R := R) X

section
variable (X Y : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)) (m : ℕ)

/-- Place an element in a specified simplicial row by Moore projection. -/
@[expose] def lower (x : El (X _⦋m⦌)) : El ((T).obj X) :=
  ⟨x.deg - m, (((πₙ X).f m).f x.deg ≫ summand X m _ _ rfl) x.val⟩

private theorem lower_eq (x : El (X _⦋m⦌)) (n : ℤ) (e : x.deg - ↑m = n) :
    lower X m x = ⟨n, (((πₙ X).f m).f x.deg ≫ summand X m _ n e) x.val⟩ := by
  subst n
  rfl

private theorem lower_map {X Y : SimplicialObject C} (f : X ⟶ Y) (x : El (X _⦋m⦌)) :
    (lower X m x).map ((T).map f) = lower Y m (x.map (f.app (op ⦋m⦌))) := by
  have h := congrArg (fun u ↦ Hom.f u m) (PInftyToNormalizedMooreComplex_naturality f)
  rw [comp_f, comp_f] at h
  apply congrArg (Element.mk (x.deg - m))
  change ((((πₙ X).f m).f x.deg ≫ summand X m _ _ rfl) ≫ ((T).map f).f _) x.val =
    ((f.app (op ⦋m⦌)).f x.deg ≫ ((πₙ Y).f m).f x.deg ≫ summand Y m _ _ rfl) x.val
  erw [Category.assoc, summand_natural, ← Category.assoc, ← comp_f, ← h, comp_f, Category.assoc]

private theorem shuffle_row :
    ((πₙ X).f m ⊗ₘ (πₙ Y).f 0) ≫ ιTensorObj N[X] N[Y] m 0 m rfl ≫
      (normShuffle X Y).f m = (𝟙 _ ⊗ₘ Y.map (Path.row m).snd.op) ≫ (πₙ (X ⊗ Y)).f m := by
  have h := congrArg (fun f ↦ ιTensorObj K[X] K[Y] m 0 m rfl ≫ f.f m) (normShuffle_desc X Y)
  rw [comp_f, ι_tensorHom_f_assoc, comp_f, ι_modShuffle_assoc,
    Fintype.sum_eq_single (Path.row m) (fun s hs ↦ (hs (Path.eq_row s rfl)).elim),
    Path.row_sign, one_smul, Path.row_fst, op_id, X.map_id] at h
  exact h

private theorem tensor_row (p q : ℤ) :
    ((((πₙ X).f m).f p ≫ summand X m p (p-m) rfl) ⊗ₘ (includeZero Y).f q) ≫
      ιTensorObj ((T).obj X) ((T).obj Y) (p-m) q (p+q-m) (by omega) ≫
        (realizationShuffle X Y).f (p+q-m) =
    (𝟙 _ ⊗ₘ (Y.map (Path.row m).snd.op).f q) ≫
      ιTensorObj (X _⦋m⦌) (Y _⦋m⦌) p q (p+q) rfl ≫
      ((πₙ (X ⊗ Y)).f m).f (p+q) ≫ summand (X ⊗ Y) m (p+q) _ rfl := by
  erw [includeZero_f, ← tensorHom_comp_tensorHom, Category.assoc, realizationShuffle_summand,
    Nat.cast_zero, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    ← ι_tensorHom_f_assoc, ← comp_f_assoc, ← comp_f_assoc, shuffle_row, comp_f,
    Category.assoc, ι_tensorHom_f_assoc, id_f]
  rfl

private theorem mix_lower (x : El (X _⦋m⦌)) (y : El (Y _⦋0⦌)) :
    mix T (lower X m x) (y.map (includeZero Y)) =
      lower (X ⊗ Y) m (x.pair (y.map (Y.map (Path.row m).snd.op))) := by
  rw [mix, Element.pair_eq _ _ (show (lower X m x).deg + (y.map (includeZero Y)).deg =
    x.deg + y.deg - m by change x.deg - m + y.deg = _; omega)]
  have h := ConcreteCategory.congr_hom (tensor_row X Y m x.deg y.deg) (x.val ⊗ₜ[R] y.val)
  erw [ModuleCat.comp_apply (_ ⊗ₘ _), ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.comp_apply (𝟙 _ ⊗ₘ _), ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h
  exact congrArg (Element.mk (x.deg+y.deg-m)) h

end

section
variable (R : CommRingCat.{0}) {m r : ℕ} (a : («EΣ» r) _⦋m⦌)
local notation "S" => «EΣ» r
local notation "P" => parameters R S
local notation "M" => ModuleCat.of R R

private theorem simplex :
    realizeWord R (A := Perm (Fin r)) ⟨m,(S).ιNormalizedChainComplex (R := M) a 1⟩ =
      lower (R := R) P m (atom R S a) := by
  have h : (S).ιNormalizedChainComplex (R := M) a ≫ embedParameter R S m =
      (InjectionBar.parameter R S a).f 0 ≫ ((πₙ P).f m).f 0 ≫ summand P m 0 (-↑m) (by omega) := by
    erw [← SSet.ιChainComplex_toNormalizedChainComplex_f, Category.assoc,
      embedParameter_projection, ι_atZero_assoc]
    rfl
  rw [lower_eq _ _ _ (-↑m) (zero_sub _)]
  exact congrArg (Element.mk (-↑m)) (ConcreteCategory.congr_hom h (1 : R))

end

section
variable (A : ChainAlgebra R) {m r : ℕ}
local notation "X" => replacement A
local notation "F" s:max => constantFlag 1 s
local notation "pt" => FintypeCat.of (Fin 1)
local notation "M" => ModuleCat.of R R

/-- On vertex inputs there is only one shuffle with a simplex of any
dimension. It repeats the input flags along the parameter simplex. -/
theorem evaluate_simplex (a : («EΣ» r) _⦋m⦌) (x : Fin r → El (row A ⦋0⦌)) :
    evaluate A (n := r) ⟨m,(«EΣ» r).ιNormalizedChainComplex (R := M) a 1⟩
      (fun i ↦ (x i).map (includeZero X)) =
      lower X m ((Element.pack (fun i ↦ (x i).map ((X).map (Path.row m).snd.op))).map
        (rowAction A a)) := by
  have hp : (Element.pack x).map ((power X r).map (Path.row m).snd.op) =
      Element.pack (fun i ↦ (x i).map ((X).map (Path.row m).snd.op)) :=
    Element.pack_map (fun _ ↦ (X).map (Path.row m).snd.op) x
  erw [evaluate, simplex R a, batch_zero, mix_lower, lower_map, hp, atom_action]
  rfl

private theorem repeat_singleton (x : Coeff A pt) :
    (insert A (F ⦋0⦌) x).map ((X).map (Path.row m).snd.op) = insert A (F ⦋m⦌) x := by
  have he : ι A (F ⦋0⦌) ≫ (X).map (Path.row m).snd.op = ι A (F ⦋m⦌) := by
    refine (ι_restrict A (F ⦋0⦌) (Path.row m).snd).trans ?_
    change A.rename (I := pt) (J := pt) (Function.Embedding.refl _) ≫ ι A (F ⦋m⦌) = _
    erw [A.rename_id, Category.id_comp]
  unfold InjectionBar.insert
  erw [← Element.map_comp, he]
  rfl

/-- The all-arity action on singleton inputs gives the original binary
entry, in every simplicial degree. -/
theorem singleton_simplex (a : («EΣ» 2) _⦋m⦌) (p q : ℤ)
    (x : (A.level pt).X p) (y : (A.level pt).X q) :
    elem (K := (realization R).obj A) ((realizationBEAlgebra A).run (r := 2)
      ⟨m,(«EΣ» 2).ιNormalizedChainComplex (R := M) a 1⟩
        ![⟨p,(singleton A).f p x⟩,⟨q,(singleton A).f q y⟩]) =
      lower X m ⟨p+q,entry (F ⦋m⦌) (F ⦋m⦌) A a p q x y⟩ := by
  let z := fun i : Fin 2 ↦ insert A (F ⦋0⦌) (![⟨p,x⟩,⟨q,y⟩] i)
  let t := (![⟨p,(singleton A).f p x⟩,⟨q,(singleton A).f q y⟩] :
    Fin 2 → (Σ n : ℤ, ↥(((realization R).obj A).X n)))
  have he : (fun i ↦ elem (K := (realization R).obj A) (t i)) =
      fun i ↦ (z i).map (includeZero X) := by
    funext i
    fin_cases i <;> rfl
  have hz : (fun i ↦ (z i).map ((X).map (Path.row m).snd.op)) =
      fun i ↦ insert A (F ⦋m⦌) (![⟨p,x⟩,⟨q,y⟩] i) := funext fun _ ↦ repeat_singleton A _
  refine (run A (r := 2) ⟨m,(«EΣ» 2).ιNormalizedChainComplex (R := M) a 1⟩ t).trans ?_
  erw [he, evaluate_simplex A a z, hz, row_entry A _ p q x y]
  rfl

/-- The forward edge of the binary action evaluated before taking cohomology. -/
theorem singleton_edge (p q : ℤ) (x : (A.level pt).X p) (y : (A.level pt).X q) :
    elem (K := (realization R).obj A) ((realizationBEAlgebra A).run (r := 2)
      ⟨1,binaryEdge R⟩ ![⟨p,(singleton A).f p x⟩,⟨q,(singleton A).f q y⟩]) =
      lower X 1 ⟨p+q,entry (F ⦋1⦌) (F ⦋1⦌) A
        ((word _ _).symm (fun i ↦ if i = 0 then 1 else swap 0 1)) p q x y⟩ :=
  singleton_simplex A (m := 1) ((word _ _).symm (fun i ↦ if i = 0 then 1 else swap 0 1)) p q x y

end

end RealizationBE
end Masullo.Complete.EInfinity
