module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Shuffle
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Action

/-! # External multiplication as a morphism of unbounded complexes -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Masullo.ADII.Higher
open scoped TensorProduct Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

/-- Homogeneous elements of a cochain complex. -/
structure Element (X : CochainComplex (ModuleCat.{0} R) ℤ) where
  deg : ℤ
  val : X.X deg

namespace Element

variable {X Y Z W : CochainComplex (ModuleCat.{0} R) ℤ}

@[expose] def map (f : X ⟶ Y) (x : Element X) : Element Y :=
  ⟨x.deg, f.f x.deg x.val⟩

@[expose] def pair (x : Element X) (y : Element Y) : Element (X ⊗ Y) :=
  ⟨x.deg+y.deg, ιTensorObj X Y _ _ _ rfl (x.val ⊗ₜ[R] y.val)⟩

@[expose] def one (R : CommRingCat.{0}) :
    Element (R := R) (𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ)) := ⟨0, (1 : R)⟩

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Element X) :
    map (f ≫ g) x = map g (map f x) := rfl

theorem tensor (f : X ⟶ Z) (g : Y ⟶ W) (x : Element X) (y : Element Y) :
    map (f ⊗ₘ g) (pair x y) = pair (map f x) (map g y) :=
  congrArg (Element.mk (x.deg+y.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_tensorHom f g x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x : Element X, x.map f = x.map g) : f = g := by
  ext n x
  exact eq_of_heq (Element.mk.inj (h ⟨n,x⟩)).2

theorem tensor_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : Element X) (y : Element Y), (pair x y).map f = (pair x y).map g) : f = g := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  exact ModuleCat.MonoidalCategory.tensor_ext fun x y ↦
    eq_of_heq (Element.mk.inj (h ⟨p,x⟩ ⟨q,y⟩)).2

end Element

variable (A : ChainAlgebra R) (I J : FintypeCat.{0})
local notation "IJ" => FintypeCat.of (Sum I J)

@[expose] def Coeff.elem {A : ChainAlgebra R} {I : FintypeCat.{0}} (x : Coeff A I) :
    Element (R := R) (A.level I) := ⟨x.deg,x.val⟩

section

private def mulComponent (p q n : ℤ) (e : p+q = n) :
    (A.level I).X p ⊗ (A.level J).X q ⟶ (A.level IJ).X n :=
  ModuleCat.ofHom (TensorProduct.lift (A.mul I J p q)) ≫ ((A.level IJ).XIsoOfEq e).hom

private def mulX (n : ℤ) : (A.level I ⊗ A.level J).X n ⟶ (A.level IJ).X n :=
  mapBifunctorDesc fun p q (e : p+q = n) ↦ mulComponent A I J p q n e

@[reassoc]
private theorem ι_mulX (p q n : ℤ) (e : p+q = n) :
    ιTensorObj (A.level I) (A.level J) p q n e ≫ mulX A I J n =
      mulComponent A I J p q n e :=
  ι_mapBifunctorDesc _ _ _ _

private theorem mulX_comm (n : ℤ) :
    mulX A I J n ≫ (A.level IJ).d n (n+1) =
      (A.level I ⊗ A.level J).d n (n+1) ≫ mulX A I J (n+1) := by
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  rw [ι_mulX_assoc, ιTensorObj_tensor_d_assoc, Preadditive.add_comp, Units.smul_def,
    Preadditive.zsmul_comp, Category.assoc, Category.assoc, ι_mulX, ι_mulX]
  have h : (p.negOnePow : ℤ) = if Even p then 1 else -1 := by
    split
    · next h => rw [Int.negOnePow_even _ h]; rfl
    · next h => rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp h)]; rfl
  rw [h]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact A.laws.leibniz I J p q x y

end

/-- External multiplication on the direct-sum cochain tensor product. -/
def mulChain : A.level I ⊗ A.level J ⟶ A.level IJ where
  f := mulX A I J
  comm' := by rintro n _ rfl; exact mulX_comm A I J n

theorem mulChain_pair (x : Coeff A I) (y : Coeff A J) :
    (x.elem.pair y.elem).map (mulChain A I J) = (x.mul y).elem :=
  congrArg (Element.mk (x.deg+y.deg)) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_mulX A I J x.deg y.deg _ rfl)) (x.val ⊗ₜ[R] y.val))

/-- The unit as a map from the tensor unit complex. -/
def unitChain : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ A.level (FintypeCat.of (Fin 0)) :=
  mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ A.unit)) (by
    rintro _ rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (A.level _).d 0 1 (x • A.unit) = 0
    rw [map_smul, A.laws.unit_closed, smul_zero])

theorem unitChain_one : (Element.one R).map (unitChain A) =
    (Coeff.mk (A := A) (I := FintypeCat.of (Fin 0)) 0 A.unit).elem := by
  unfold unitChain Element.map Element.one
  rw [mkHomFromSingle_f]
  exact congrArg (Element.mk 0) (one_smul R A.unit)

end Masullo.Complete.EInfinity.InjectionBar
