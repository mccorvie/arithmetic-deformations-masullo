module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Graded
public import Masullo.AppendixA.Relative.Construction.StrictComparison

/-! # Singleton comparison and strict maps across the augmentation

For a coefficient map A → R we apply the realization functor over A to the
restriction of the R-algebra. This gives an actual morphism in one dg
algebra category. Its target and the realization over R have the same
underlying derived A-complex via the singleton. -/

public section
noncomputable section
namespace Masullo.Complete.Relative.BERealization

open CategoryTheory HomologicalComplex CochainComplex
open Masullo.ADII Hab Higher Scholze RelativeTotal RelativeNerve
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction
open Masullo.Complete.EInfinity
open DerivedCategory (Q)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Comparison

variable (k : CommRingCat.{0})

/-- The inclusion used for the dg algebra's cohomological product and unit. -/
@[expose] def singletonLeg : ChainAlgebra.evaluation k ⟶
    realizationBEFunctor k ⋙ BEAlgebra.forget k where
  app X := RealizationBE.singleton X
  naturality X _ f := (RealizationBE.singleton_natural X f).symm

/-- The canonical comparison in the derived category. -/
@[expose] def singletonIso : ChainAlgebra.evaluation k ⋙ Q ≅
    realizationBEFunctor k ⋙ BEAlgebra.forget k ⋙ Q := by
  let u := Functor.whiskerRight (singletonLeg k) Q
  have h (X) : IsIso (u.app X) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (RealizationBE.singleton_quasiIso X)
  letI := NatIso.isIso_of_isIso_app u
  exact asIso u

/-- The same comparison after restricting scalars. -/
@[expose] def restrictedIso {T : Type} [CommRing T] (φ : T →+* k) :
    ChainAlgebra.evaluation k ⋙ (ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ) ⋙ Q ≅
      realizationBEFunctor k ⋙ BEAlgebra.forget k ⋙
        (ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ) ⋙ Q := by
  let u := Functor.whiskerRight (singletonLeg k)
    ((ModuleCat.restrictScalars φ).mapHomologicalComplex (.up ℤ) ⋙ Q)
  have h (X) : IsIso (u.app X) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars φ)).mpr
        (RealizationBE.singleton_quasiIso X))
  letI := NatIso.isIso_of_isIso_app u
  exact asIso u

end Comparison

section Restrict

-- The scalar restriction construction of QOmegaAlgebra.restrictTaylor,
-- with a variable base and coefficient homomorphism.
variable {k l : CommRingCat.{0}} (φ : k →+* l)
local notation "U" => ModuleCat.restrictScalars φ
local notation "V" => Functor.mapHomologicalComplex (U) (ComplexShape.up ℤ)

@[expose] def bilinear {X Y Z : ModuleCat.{0} l} (b : X →ₗ[l] Y →ₗ[l] Z) :
    (U).obj X →ₗ[k] (U).obj Y →ₗ[k] (U).obj Z :=
  LinearMap.mk₂ k (fun x y => b x y)
    (fun x y z => LinearMap.congr_fun (map_add b x y) z)
    (fun a x y => LinearMap.congr_fun (b.map_smul (φ a) x) y)
    (fun x y z => map_add (b x) y z)
    (fun a x y => (b x).map_smul (φ a) y)

theorem cast_restrict (C : CochainComplex (ModuleCat.{0} l) ℤ)
    {m n : ℤ} (e : m = n) (x : C.X m) :
    (((V).obj C).XIsoOfEq e).hom x = (C.XIsoOfEq e).hom x := by
  subst n
  rfl

/-- Restrict scalars at every finite set, keeping the external products. -/
@[expose] def restrictObject (X : ChainAlgebra l) : ChainAlgebra k where
  level I := (V).obj (X.level I)
  rename u := (V).map (X.rename u)
  rename_id I := by rw [X.rename_id, (V).map_id]
  rename_comp u v := by rw [X.rename_comp, (V).map_comp]
  positive u hi := by
    have := X.positive u hi
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  unit := X.unit
  mul I J p q := bilinear φ (X.mul I J p q)
  laws :=
    { unit_closed := X.laws.unit_closed
      natural := fun u v p q x y => X.laws.natural u v p q x y
      left_unit := fun I p x => X.laws.left_unit I p x
      right_unit := fun I p x => X.laws.right_unit I p x
      assoc := fun I J K p q r x y z => X.laws.assoc I J K p q r x y z
      comm := fun I J p q x y => X.laws.comm I J p q x y
      leibniz := fun I J p q x y =>
        (X.laws.leibniz I J p q x y).trans
          (congrArg₂ (· + ·) (cast_restrict φ _ _ _).symm
            (congrArg ((if Even p then (1 : ℤ) else -1) • ·) (cast_restrict φ _ _ _).symm)) }

/-- Functorial scalar restriction before realization. -/
@[expose] def restrict : ChainAlgebra l ⥤ ChainAlgebra k where
  obj := restrictObject φ
  map f :=
    { app := fun I => (V).map (f.app I)
      natural := fun u => by
        erw [← (V).map_comp, f.natural, (V).map_comp]
        rfl
      unit := f.unit
      mul := fun I J p q x y => f.mul I J p q x y }
  map_id X := ChainAlgebra.Hom.ext (funext fun I => (V).map_id (X.level I))
  map_comp f g := ChainAlgebra.Hom.ext (funext fun I => (V).map_comp (f.app I) (g.app I))

end Restrict

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "k" => CommRingCat.of (A)
local notation "l" => CommRingCat.of R
local notation "res" => restrict («k» := k) («l» := l) (constAug R)
local notation "V" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (constAug R))
  (ComplexShape.up ℤ)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The strict coefficient map
is the extension unit at every finite set. -/
@[expose] def quotient : chainModel F ⟶ reduced F ⋙ (res) where
  app E :=
    { app := fun I => ((ModuleCat.extendRestrictScalarsAdj (constAug R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).unit.app (((chainModel F).obj E).level I)
      natural := fun u => by
        apply HomologicalComplex.hom_ext
        intro n
        exact ModuleCat.hom_ext (LinearMap.ext fun x =>
          ((reduction_preserves F E).2.2.1 u n x).symm)
      unit := (reduction_preserves F E).2.2.2.1
      mul := (reduction_preserves F E).2.2.2.2 }
  naturality E E' f := by
    apply ChainAlgebra.Hom.ext
    funext I
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (reduction_natural F f I n x).symm)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Relative dg Barratt–Eccles
algebra on smooth R-algebras over the Taylor base. -/
@[expose] def qOmega : Sm ⥤ BEAlgebra (k) := chainModel F ⋙ realizationBEFunctor (k)

/-- The strict special fibre with its action over R. -/
@[expose] def fibre : Sm ⥤ BEAlgebra (l) := reduced F ⋙ realizationBEFunctor (l)

/-- The strict special fibre regarded over the Taylor base before realization. -/
@[expose] def restrictedFibre : Sm ⥤ BEAlgebra (k) :=
  reduced F ⋙ (res) ⋙ realizationBEFunctor (k)

/-- The coefficient reduction is a strict dg map in every arity over the Taylor base. -/
@[expose] def specialize : qOmega F ⟶ restrictedFibre F :=
  Functor.whiskerRight (quotient F) (realizationBEFunctor (k))

/-- The actual coefficient reduction gives the square on underlying complexes. -/
theorem specialize_square (E : Sm) :
    RealizationBE.singleton ((chainModel F).obj E) ≫ ((specialize F).app E).map =
      ((ModuleCat.extendRestrictScalarsAdj (constAug R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).unit.app (((chainModel F).obj E).level (FintypeCat.of (Fin 1))) ≫
        RealizationBE.singleton (((reduced F ⋙ (res)).obj E)) :=
  RealizationBE.singleton_natural _ ((quotient F).app E)

/-- The derived comparison between the two coefficient conventions for the target. -/
@[expose] def fibreRestriction : restrictedFibre F ⋙ BEAlgebra.forget (k) ⋙ Q ≅
    fibre F ⋙ BEAlgebra.forget (l) ⋙ (V) ⋙ Q :=
  (Functor.isoWhiskerLeft (reduced F ⋙ (res)) (singletonIso (k))).symm ≪≫
    Functor.isoWhiskerLeft (reduced F) (restrictedIso (l) (constAug R))

end Masullo.Complete.Relative.BERealization
