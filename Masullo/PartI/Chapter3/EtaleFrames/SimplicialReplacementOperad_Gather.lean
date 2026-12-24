module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Pairing
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Mix

/-! # Finite normalized word parameters and operadic substitution -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite SimplicialShuffle
  BarrattEccles Equiv Element
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "C" => CochainComplex (ModuleCat R) ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "T" => simplicialTotal R
local notation "P" A:max => parameters R (E A)
local notation "H" A:max => Homogeneous (BarrattEccles.N R A)
local notation "tr" => translationChains R
local notation "μ" => Functor.LaxMonoidal.μ

variable {A B : Type} {r m : ℕ}

/-- A normalized word chain, with its degree negated, in the mixed total. -/
@[expose] def realizeWord (x : H A) : Element (R := R) ((T).obj (P A)) :=
  ⟨-↑x.deg,embedParameter R (E A) x.deg x.val⟩

theorem realizeWord_map (f : A → B) (x : H A) :
    realizeWord R (x.map (push R f)) =
      (realizeWord R x).map ((T).map (parameterMap R (EMap f))) := by
  have h := congrArg (fun g ↦ Hom.f g (-↑x.deg)) (parameterChain_natural R (EMap f))
  erw [comp_f, comp_f, extendMap_f _ dn (ComplexShape.embeddingDownNat_f x.deg)] at h
  have t := congrArg (fun g ↦ ((BarrattEccles.N R A).extendXIso dn
    (ComplexShape.embeddingDownNat_f x.deg)).inv ≫ g) h
  erw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc] at t
  exact congrArg (Element.mk (-↑x.deg)) (ConcreteCategory.congr_hom t x.val)

theorem realizeWord_pair (x : H A) (y : H B) :
    letI := translationLax R
    realizeWord R ((x.pair y).map (μ tr A B)) =
      (mix T (realizeWord R x) (realizeWord R y)).map ((T).map (zipParameter R A B)) := by
  let _ := translationLax R
  have h := ConcreteCategory.congr_hom (embedParameter_pair R A B x.deg y.deg)
    (x.val ⊗ₜ[R] y.val)
  erw [ModuleCat.comp_apply (embedParameter R (E A) x.deg ⊗ₘ embedParameter R (E B) y.deg),
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  rw [mix, Element.pair_eq _ _ (show (realizeWord R x).deg + (realizeWord R y).deg =
    -↑(x.deg+y.deg) by change -(x.deg : ℤ) + -(y.deg : ℤ) = _; omega)]
  exact congrArg (Element.mk (-↑(x.deg+y.deg))) h

/-- A constant word in the parameter object. -/
@[expose] def pointWord (a : A) : 𝟙_ (SimplicialObject C) ⟶ P A :=
  simplicialUnit R ≫ parameterMap R (EMap fun _ : Perm (Fin 1) ↦ a)

theorem pointWord_app (a : A) (s : SimplexCategoryᵒᵖ) :
    (pointWord R a).app s = parameter R (E A) ((word _ _).symm (fun _ ↦ a)) := by
  erw [pointWord, NatTrans.comp_app, simplicialUnit, parameter_parameterMap]
  rfl

theorem realizeWord_vertex (a : A) :
    realizeWord R (Homogeneous.mk 0 (vertex R a (1 : R))) =
      (Element.empty T).map ((T).map (pointWord R a)) := by
  let v : H (Perm (Fin 1)) := ⟨0,vertex R (1 : Perm (Fin 1)) (1 : R)⟩
  have hv : realizeWord R v =
      (Element.empty T).map ((T).map (simplicialUnit R)) := by
    have t := congrArg (fun f ↦ Hom.f f 0) (beUnit_parameter R)
    erw [comp_f, comp_f, beUnit, mkHomFromSingle_f, Category.id_comp] at t
    have e : (EInfinity.BE R).unit.f 0 = vertex R (1 : Perm (Fin 1)) :=
      ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _
    erw [e] at t
    exact congrArg (Element.mk 0) (ConcreteCategory.congr_hom t (1 : R))
  have e : v.map (push R (fun _ ↦ a)) = Homogeneous.mk 0 (vertex R a (1 : R)) :=
    congrArg (Homogeneous.mk 0)
      (ConcreteCategory.congr_hom (vertex_push R (1 : Perm (Fin 1)) (fun _ ↦ a)) (1 : R))
  rw [← e, realizeWord_map, hv, pointWord, (T).map_comp, Element.map_comp]
  rfl

/-- Parameter of a family of words in the finite shuffle of the concrete operad. -/
def gather {B : Fin r → Type} (y : ∀ i, H (B i)) : H (∀ i, B i) :=
  letI := translationLax R
  (Homogeneous.pack y).map (shuffleFamily tr B)

theorem gather_nil {B : Fin 0 → Type} (y : ∀ i, H (B i)) :
    realizeWord R (gather R y) =
      (Element.empty T).map ((T).map (pointWord R (A := ∀ i, B i) (fun i ↦ Fin.elim0 i))) := by
  let _ := translationLax R
  let b : ∀ i, B i := fun i ↦ Fin.elim0 i
  have e : ↾(Equiv.equivPUnit (∀ i, B i)).symm = (↾fun _ : PUnit ↦ b) := by
    ext x
    exact Fin.elim0 (by assumption)
  have h : gather R y = Homogeneous.mk 0 (vertex R b (1 : R)) := by
    erw [gather, shuffleFamily, e, translation_unit R _ b]
    exact congrArg (Homogeneous.mk 0) (ConcreteCategory.congr_hom
      (ChainComplex.fromSingle₀Equiv_symm_apply_f_zero (vertex R b)) (1 : R))
  rw [h, realizeWord_vertex]

private theorem homogeneous_tensor {X Y X' Y' : ChainComplex (ModuleCat.{0} R) ℕ}
    (x : Homogeneous X) (y : Homogeneous Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    (x.pair y).map (f ⊗ₘ g) = (x.map f).pair (y.map g) :=
  congrArg (Homogeneous.mk (x.deg+y.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_tensorHom f g x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

private theorem homogeneous_comp {X Y Z : ChainComplex (ModuleCat.{0} R) ℕ}
    (x : Homogeneous X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.map (f ≫ g) = (x.map f).map g := rfl

/-- Pair words and apply a map to their vertices. -/
@[expose] def joinWord {D : Type} (f : A × B → D) : P A ⊗ P B ⟶ P D :=
  zipParameter R A B ≫ parameterMap R (EMap f)

theorem joinWord_ι {D : Type} (f : A × B → D) {s : SimplexCategoryᵒᵖ}
    (x : (E A).obj s) (y : (E B).obj s) :
    (parameter R (E A) x ⊗ₘ parameter R (E B) y) ≫ (joinWord R f).app s =
      (λ_ (𝟙_ C)).hom ≫ parameter R _ ((EMap f).app s (zipWord A B x y)) := by
  rw [joinWord, NatTrans.comp_app, ← Category.assoc, zipParameter_ι, Category.assoc,
    parameter_parameterMap]

private theorem realize_join {D : Type} (f : A × B → D) (x : H A) (y : H B) :
    letI := translationLax R
    realizeWord R (((x.pair y).map (μ tr A B)).map (push R f)) =
      (mix T (realizeWord R x) (realizeWord R y)).map ((T).map (joinWord R f)) := by
  let _ := translationLax R
  erw [realizeWord_map, realizeWord_pair R x y]
  rw [joinWord, (T).map_comp (zipParameter R A B), Element.map_comp]

theorem gather_cons {B : Fin (r+1) → Type} (y : ∀ i, H (B i)) :
    realizeWord R (gather R y) =
      (mix T (realizeWord R (y 0)) (realizeWord R (gather R (fun i : Fin r ↦ y i.succ)))).map
        ((T).map (joinWord R (Fin.consEquiv B))) := by
  let _ := translationLax R
  have h : gather R y =
      (((y 0).pair (gather R fun i : Fin r ↦ y i.succ)).map (μ tr _ _)).map
        (push R (Fin.consEquiv B)) := by
    erw [gather, shuffleFamily, Homogeneous.pack, homogeneous_comp R, homogeneous_tensor R,
      homogeneous_comp R]
  rw [h]
  exact realize_join R (Fin.consEquiv B) _ _

local notation "G" n:max => Perm (Fin n)

/-- Substitution in the given dg operad evaluated on a homogeneous pure tensor. -/
@[expose] def composeWord {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    (x : H (G r)) (y : ∀ i, H (G (k i))) : H (G m) :=
  (x.pair (Homogeneous.pack y)).map ((EInfinity.BE R).sub b)

theorem composeWord_realize {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    (x : H (G r)) (y : ∀ i, H (G (k i))) :
    realizeWord R (composeWord R b x y) =
      (mix T (realizeWord R x) (realizeWord R (gather R y))).map
        ((T).map (joinWord R (Function.uncurry (substitute b)))) := by
  let _ := translationLax R
  have h : composeWord R b x y =
      ((x.pair (gather R y)).map (μ tr _ _)).map (push R (Function.uncurry (substitute b))) := by
    change (x.pair (Homogeneous.pack y)).map
      ((canonicalLaxSymmetricShuffle R).μ (G r) (fun i ↦ G (k i)) ≫
        push R (Function.uncurry (substitute b))) = _
    erw [canonicalLaxSymmetricShuffle_μ, homogeneous_comp R (x.pair (Homogeneous.pack y)),
      homogeneous_comp R (x.pair (Homogeneous.pack y)), homogeneous_tensor R]
    rfl
  rw [h]
  exact realize_join R (Function.uncurry (substitute b)) _ _

end Masullo.Complete.EInfinity.InjectionBar
