module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization

/-!
# Ordinary commutative algebras in the derived category of algebras

Paper: Complete I.1.6.4.3, p. 46.
The strict resolutions give a functor on the entire nerve of ordinary commutative
algebras, with no flatness condition.

* `toCAlg`: the functor of quasicategories.
* `toCAlgUnderlying`: forgetting the product recovers the algebra as a module in
  degree zero, naturally.
* `flatAgreement`, `flatAgreement_isEquivalence`: on flat algebras this is the
  functor `flatToCAlg`, by an equivalence of coherent diagrams.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.DiscreteResolution

open CategoryTheory TauCeti SSet.HomotopyCategory MonoidalCategory HomologicalComplex
open InjectionBar SSet CAlgEndpoint
open Masullo.ADII.Affine.DerivedPilot (marking)
open scoped TensorProduct MonObj Mixed Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
attribute [local instance] HasDerivedCategory.standard

variable (R : CommRingCat.{0})
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

attribute [local instance high] resolutionFlatBraided

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. Ordinary commutative algebras,
regarded as discrete commutative algebra objects of the derived category. The
functor is defined on all algebras and all homomorphisms. -/
@[expose] def toCAlg : nerve (CommAlgCat.{0} R) ⟶ (TotalLoc.derivedAlgebras R).obj :=
  nerveMap (resolution R) ≫
    strictToCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2

section Comparison
variable {R} (A : (flatAlgebras R).FullSubcategory)

private def toStrict : ((discrete R).obj A.obj).X ⟶ ((discreteStrict R).obj A).X.obj :=
  eqToHom (discreteStrict_X R A).symm

private theorem toStrict_basis (a : A.obj) :
    (basis (R := R) (M := ModuleCat.of R A.obj) a).map (toStrict A) = ⟨0, scalar R A a⟩ :=
  congrArg (Element.mk 0) (scalar_def R A a).symm

private theorem toStrict_one :
    η[((discrete R).obj A.obj).X] ≫ toStrict A = η[((discreteStrict R).obj A).X].hom := by
  apply (Element.Generates.unit R).ext
  intro _
  rw [Element.map_comp, discrete_one]
  refine (toStrict_basis A 1).trans ?_
  exact congrArg (Element.mk 0) ((scalar_one R A).symm.trans (strictToBE_one R _))

private theorem toStrict_mul :
    μ[((discrete R).obj A.obj).X] ≫ toStrict A =
      (toStrict A ⊗ₘ toStrict A) ≫ μ[((discreteStrict R).obj A).X].hom := by
  apply ((basis_generates (M := ModuleCat.of R A.obj)).pair
    (basis_generates (M := ModuleCat.of R A.obj))).ext
  rintro ⟨a, b⟩
  refine (congrArg (Element.map (toStrict A)) (discrete_mul (A := A.obj) a b)).trans ?_
  refine (toStrict_basis A (a * b)).trans ?_
  refine Eq.trans ?_ (congrArg (Element.map μ[((discreteStrict R).obj A).X].hom)
    (Element.tensor (toStrict A) (toStrict A) (basis (R := R) (M := ModuleCat.of R A.obj) a)
      (basis (R := R) (M := ModuleCat.of R A.obj) b))).symm
  refine Eq.trans ?_ (congrArg₂ (fun x y ↦ (Element.pair x y).map
    μ[((discreteStrict R).obj A).X].hom) (toStrict_basis A a) (toStrict_basis A b)).symm
  exact congrArg (Element.mk 0) ((scalar_mul R A a b).symm.trans (strictToBE_mul R _ 0 0 _ _))

private theorem toStrict_natural {A B : (flatAlgebras R).FullSubcategory} (f : A ⟶ B) :
    ((discrete R).map f.hom).hom.hom ≫ toStrict B =
      toStrict A ≫ ((discreteStrict R).map f).hom.hom.hom := by
  apply (basis_generates (M := ModuleCat.of R A.obj)).ext
  intro a
  refine (toStrict_basis B (f.hom a)).trans ?_
  refine Eq.trans ?_ (congrArg (Element.map ((discreteStrict R).map f).hom.hom.hom)
    (toStrict_basis A a)).symm
  exact congrArg (Element.mk 0) (scalar_map R f a).symm

private def comparisonMap :
    ((resolution R).obj A.obj).X.obj ⟶ ((discreteStrict R).obj A).X.obj :=
  (augmentation R).app A.obj ≫ toStrict A

private theorem comparison_one :
    η[((resolution R).obj A.obj).X].hom ≫ comparisonMap A =
      η[((discreteStrict R).obj A).X].hom := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toStrict A) (augmentation_one A.obj)).trans (toStrict_one A))

private theorem comparison_mul :
    μ[((resolution R).obj A.obj).X].hom ≫ comparisonMap A =
      (comparisonMap A ⊗ₘ comparisonMap A) ≫ μ[((discreteStrict R).obj A).X].hom := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toStrict A) (augmentation_mul A.obj)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toStrict_mul A)).trans ?_)
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

variable (R) in
/-- On flat algebras the resolution maps to the discrete algebra. -/
def flatComparison : (flatAlgebras R).ι ⋙ resolution R ⟶ discreteStrict R where
  app A := CommMon.homMk (Mon.Hom.mk (ObjectProperty.homMk (comparisonMap A)) (isMonHom_hom :=
    { one_hom := InducedCategory.hom_ext (comparison_one A)
      mul_hom := InducedCategory.hom_ext (comparison_mul A) }))
  naturality A B f := by
    apply CommMon.hom_ext
    apply InducedCategory.hom_ext
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toStrict B)
      ((augmentation R).naturality f.hom))).trans ?_).trans (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).trans (congrArg ((augmentation R).app A.obj ≫ ·)
      (toStrict_natural f))

theorem flatComparison_underlying :
    ((flatComparison R).app A).hom.hom.hom =
      (augmentation R).app A.obj ≫ eqToHom (discreteStrict_X R A).symm := by rfl

theorem flatComparison_quasiIso : strictQuasiIso R ((flatComparison R).app A) := by
  have he : QuasiIso (toStrict A) :=
    quasiIso_of_isIso (eqToHom (discreteStrict_X R A).symm)
  exact quasiIso_comp (hφ := augmentation_quasiIso A.obj) (hφ' := he)
    ((augmentation R).app A.obj) (toStrict A)

end Comparison

/-- The coherent natural transformation comparing the two constructions on flat algebras. -/
def flatAgreement :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap (flatAlgebras R).ι ≫ toCAlg R))
      ((ihomObj₀Equiv _ _).symm
        (flatToCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2)) :=
  mapTransformation (strictToCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2)
    (flatComparison R)

/-- The two functors agree wherever the earlier one is defined. -/
theorem flatAgreement_isEquivalence : (flatAgreement R).IsEquivalence := by
  have : Quasicategory (derivedCAlg R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2).obj :=
    (TotalLoc.derivedAlgebras R).property
  exact mapTransformation_equivalence _ _ fun A ↦ (Edge.isEquivalence_iff_of_edge_eq
    (e := (Edge.mk' (nerve.edgeMk ((flatComparison R).app A)).edge).map _)
    (e' := (nerve.edgeMk ((flatComparison R).app A)).map _) rfl).mp
      (strictToCAlg_inverts R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 _
        ⟨_, _, _, flatComparison_quasiIso A, rfl⟩)

section Underlying

/-- The K-flat complex underlying a strict algebra. -/
@[expose] def strictForget : CommMon Flat ⥤ Flat where
  obj A := A.X
  map f := f.hom.hom

private theorem strictTuple_one :
    nerveMap (strictTuple R (FinPointed.mk 1)) ≫ onTuples R (FinPointed.mk 1) =
      nerveMap (strictForget R) ≫ onSingleton R := by
  have e : nerveMap (strictTuple R (FinPointed.mk 1)) ≫
      (CategoryOfOperators.nerveFiberIso Flat (FinPointed.mk 1)).hom =
        nerveMap (strictForget R) ≫ (CategoryOfOperators.nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (CategoryOfOperators.nerveFiberOneIso Flat).hom, Category.assoc,
      Category.assoc, Iso.inv_hom_id, CategoryOfOperators.nerveFiberOneIso_hom,
      CategoryOfOperators.nerveFiberIso_hom_eval]
    rfl
  erw [onTuples, onSingleton, ← Category.assoc, e, Category.assoc]

/-- Forgetting the coherent product of a strict algebra gives its original complex. -/
theorem strictToCAlg_forget (h : PreservesOperators R) (hl : LocalizesTuples R) :
    strictToCAlg R h hl ≫ forget R h hl = nerveMap (strictForget R) ≫ onSingleton R := by
  rw [← cancel_mono (fiber (derivedArity R) (FinPointed.mk 1).vertex).ι, ← strictTuple_one,
    Category.assoc, Category.assoc, ← strictToCAlg_eval R h hl]
  exact congrArg (strictToCAlg R h hl ≫ ·) (atArity_eval (derivedArity R) (FinPointed.mk 1))

private def replaceFlat : (flatCochains R).ι ⋙ flatReplacement R ⟶ 𝟭 Flat where
  app X := ObjectProperty.homMk ((flatAugmentation R).app X.obj)
  naturality _ _ f := InducedCategory.hom_ext ((flatAugmentation R).naturality f.hom)

private def replacementIso :
    diagram (nerveMap (flatCochains R).ι ≫ toSingleton R) ≅ diagram (onSingleton R) :=
  diagramIso (mapTransformation (onSingleton R) (replaceFlat R))
    (mapTransformation_equivalence _ _ fun X ↦ (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' (nerve.edgeMk ((replaceFlat R).app X)).edge).map _)
      (e' := (nerve.edgeMk ((replaceFlat R).app X)).map _) rfl).mp
        (onSingleton_inverts R _ ⟨_, _, _, flatAugmentation_quasiIso R X.obj, rfl⟩))

/-- A K-flat complex is recovered in the ordinary derived category. -/
def onSingletonIso (hl : LocalizesTuples R) :
    diagram (onSingleton R) ⋙ (singletonEquivalence R hl).functor ≅
      (flatCochains R).ι ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight ((replacementIso R).symm ≪≫ eqToIso (diagram_pre _ _)) _ ≪≫
    Functor.isoWhiskerLeft (flatCochains R).ι (singletonIso R hl)

private theorem toCAlg_forget :
    toCAlg R ≫ forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 =
      nerveMap (resolution R ⋙ strictForget R) ≫ onSingleton R := by
  exact (Category.assoc _ _ _).trans (congrArg (nerveMap (resolution R) ≫ ·)
    (strictToCAlg_forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2))

private def augmentationIso : (resolution R ⋙ flatUnderlying R) ⋙ DerivedCategory.Q ≅
    (underlying R ⋙ degreeZero R) ⋙ DerivedCategory.Q :=
  have : ∀ A, IsIso ((Functor.whiskerRight (augmentation R) DerivedCategory.Q).app A) := fun A ↦
    have := augmentation_quasiIso A
    inferInstanceAs (IsIso (DerivedCategory.Q.map ((augmentation R).app A)))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (augmentation R) DerivedCategory.Q)
  asIso (Functor.whiskerRight (augmentation R) DerivedCategory.Q)

private def toCAlgDiagram :
    diagram (toCAlg R) ⋙ mapHomotopyCategory
        (forget R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2) ≅
      (resolution R ⋙ strictForget R) ⋙ diagram (onSingleton R) :=
  eqToIso ((diagram_post _ _).symm.trans
    ((congrArg diagram (toCAlg_forget R)).trans (diagram_pre _ _)))

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46.
The coherent algebra attached to `A` has the module `A`, in degree zero, as
its underlying object. This holds for every algebra and every algebra map. -/
def toCAlgUnderlying :
    diagram (toCAlg R) ⋙ forgetDerived R (TotalLoc.endpoint R).1 (TotalLoc.endpoint R).2 ≅
      (underlying R ⋙ degreeZero R) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (toCAlgDiagram R)
      (singletonEquivalence R (TotalLoc.endpoint R).2).functor ≪≫
    Functor.isoWhiskerLeft (resolution R ⋙ strictForget R)
      (onSingletonIso R (TotalLoc.endpoint R).2) ≪≫
    augmentationIso R

end Underlying

end Masullo.Complete.EInfinity.DiscreteResolution
