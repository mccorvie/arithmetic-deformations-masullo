module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Tensor
import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapterFinite

/-! # Generation of finite tensor powers by homogeneous tensors -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar.Element
open CategoryTheory Limits MonoidalCategory HomologicalComplex BarrattEccles
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}
  {D E : Type} {r : ℕ}

/-- Homogeneous generators detect equality of graded maps in all degrees. -/
@[expose] def Generates (x : D → Element (R := R) X) : Prop :=
  ∀ (M : ℤ → ModuleCat.{0} R) (f g : ∀ n, X.X n ⟶ M n),
    (∀ i, f (x i).deg (x i).val = g (x i).deg (x i).val) → ∀ n, f n = g n

theorem Generates.ext {x : D → Element (R := R) X} (h : Generates x) {f g : X ⟶ Y}
    (e : ∀ i, map f (x i) = map g (x i)) : f = g := by
  ext n : 1
  exact h Y.X f.f g.f (fun i ↦ eq_of_heq (Element.mk.inj (e i)).2) n

theorem Generates.unit (R : CommRingCat.{0}) : Generates (fun _ : Unit ↦ one R) := by
  intro M f g h n
  by_cases hn : n = 0
  · subst n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let a : R := x
    have he : a • (one R).val = x := mul_one a
    change f 0 x = g 0 x
    erw [← he, map_smul, map_smul]
    exact congrArg (a • ·) (h ())
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R)) n hn).eq_of_src _ _

theorem Generates.pair {x : D → Element (R := R) X} {y : E → Element (R := R) Y}
    (hx : Generates x) (hy : Generates y) :
    Generates (fun i : D × E ↦ (x i.1).pair (y i.2)) := by
  intro M f g h n
  let u := fun (a : Element X) (q : ℤ) ↦
    ModuleCat.ofHom (TensorProduct.mk R (X.X a.deg) (Y.X q) a.val) ≫
      ιTensorObj X Y a.deg q _ rfl
  have he (i : D) (b : Element Y) :
      f ((x i).deg + b.deg) ((x i).pair b).val =
        g ((x i).deg + b.deg) ((x i).pair b).val := by
    have hh := hy (fun q ↦ M ((x i).deg + q)) (fun q ↦ u (x i) q ≫ f _)
      (fun q ↦ u (x i) q ≫ g _) (fun j ↦ h (i,j))
    exact ConcreteCategory.congr_hom (hh b.deg) b.val
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  let v := fun (p : ℤ) ↦ ModuleCat.ofHom ((TensorProduct.mk R (X.X p) (Y.X q)).flip b) ≫
    ιTensorObj X Y p q _ rfl
  have hv := hx (fun p ↦ M (p+q)) (fun p ↦ v p ≫ f _) (fun p ↦ v p ≫ g _)
    (fun i ↦ he i ⟨q,b⟩)
  exact ConcreteCategory.congr_hom (hv p) a

variable {K L : Fin r → CochainComplex (ModuleCat.{0} R) ℤ}

/-- Pure tensor with a final unit, matching the operad's parenthesization. -/
@[expose] def pack : {n : ℕ} → {K : Fin n → CochainComplex (ModuleCat.{0} R) ℤ} →
    (∀ i, Element (R := R) (K i)) → Element (R := R) (many K)
  | 0, _, _ => one R
  | _+1, _, x => pair (x 0) (pack (fun i ↦ x i.succ))

theorem pack_map (f : ∀ i, K i ⟶ L i) (x : ∀ i, Element (K i)) :
    map (manyMap f) (pack x) = pack (fun i ↦ map (f i) (x i)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    erw [manyMap, pack, tensor, ih]
    rfl

theorem pack_generates : Generates (R := R) (X := many K)
    (fun x : ∀ i, Element (K i) ↦ pack x) := by
  induction r with
  | zero =>
    intro M f g h
    exact Generates.unit R M f g (fun _ ↦ h (fun i ↦ Fin.elim0 i))
  | succ r ih =>
    have h₀ : Generates (R := R) (id (α := Element (K 0))) := by
      intro M f g h n
      ext a
      exact h ⟨n,a⟩
    intro M f g h
    refine (h₀.pair (ih (K := fun i ↦ K i.succ))) M f g ?_
    rintro ⟨a,b⟩
    exact h (Fin.cons a b)

end Masullo.Complete.EInfinity.InjectionBar.Element
