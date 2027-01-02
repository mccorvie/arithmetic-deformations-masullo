module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Comparison

/-!
# Action by the relative base and functoriality

Paper: Complete I.3.5.4.1, p. 106. The action is induced by the same functor on the
structural map of smooth algebras. It is coherent for every map of smooth R-algebras.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "k" => CommRingCat.of B
local notation "S" => Polynomial ℤ
local notation "H(" n ")" => algebraMap S Habiro (Hab.a n)
local notation "t₀(" n ")" => habiroBase d H(n)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "AC" => (affineCochains B ⋙ EC)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "L" => (AC ⋙ RC ⋙ Q)
local notation "X" E:max => Functor.obj (overBase F) E
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => universal B

local notation "Res" => CategoryTheory.Functor.mapDerivedCategory Rc
local notation "realize" => diagram (TotalFamily.functor U) ⋙ forgetA
local notation "t" => factorial d
local notation "Y" E:max => Functor.obj (completedNerve F) E
local notation "v" E:max => completionMap t (X E)

local notation "base" => baseObject R
local notation "A₀" => Functor.obj (completedNerve F) (baseObject R)
local notation "f" E:max => CategoryTheory.Functor.map (completedNerve F) (fromBase E)
local notation "res" g:max => homMk (arrow g)

/-- The base map is a natural transformation already on the completed nerves. -/
@[expose] def baseMaps : (Functor.const Sm).obj A₀ ⟶ completedNerve F where
  app E := f E
  naturality E E' g := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, ← (completedNerve F).map_comp, fromBase_comp]

/-- The map from the constant algebra at R to the coherent relative functor. -/
def coherentAction :=
  mapTransformation (U).functor (baseMaps F)

theorem coherentAction_at (E : Sm) :
    ((coherentAction F).map (evalAt (nerveEquiv.symm E) (D).obj)).edge =
      (arrow (f E)).edge :=
  mapTransformation_at (U).functor (baseMaps F) E

/-- The base arrow maps to the published base action on the relative complex. -/
theorem coherentAction_underlying (E : Sm) :
    (Res).map ((forgetA).map (res (f E))) ≫ (relativeUnderlying F).hom.app E =
      (relativeUnderlying F).hom.app base ≫ (crystalline F).map (fromBase E) :=
  (relativeUnderlying F).hom.naturality (fromBase E)

/-- Paper: Complete I.3.5.4.1, p. 106, c1 and c2. A coherent functor to
derived commutative algebras over the inverse limit of the base rings.
The algebra at E is the indicated limit of the factorial quotients and
the marking recovers the prescribed cyclotomic completion unit. -/
theorem relative_algebra_comparison :
    relativeFunctor F = nerveMap (completedNerve F) ≫ (U).functor ∧
    Nonempty (diagram (relativeFunctor F) ⋙ forgetA ⋙ Res ≅ crystalline F) ∧
    ∀ E : Sm,
      tip (precisionCone t (X E)) = algebra (Y E) ∧
      IsLimitCone (precisionCone t (X E)) ∧
      (L).map (v E) ≫ (restrictedComplex d).inv.app (Y E) ≫
        (relativeUnderlying F).hom.app E =
          (beforeIso F).hom.app E ≫ (cyclotomicUnit F).app E ∧
      ∀ r : ℕ, IsIso ((derivedReduction H(r)).map ((L).map (v E))) :=
  ⟨rfl, relativeFunctor_underlying F, fun E =>
    ⟨precisionCone_tip t (X E), precisionCone_limit t (X E), relativeUnderlying_unit F E,
      (relative_complete F E).2⟩⟩

/-- Paper: Complete I.3.5.4.1, p. 106, c3. The action of C_ℋ(R/A₀)
is precisely the morphism of algebras induced by R → E. -/
theorem relative_base_action (E : Sm) :
    ((coherentAction F).map (evalAt (nerveEquiv.symm E) (D).obj)).edge =
      (arrow (f E)).edge ∧
    (Res).map ((forgetA).map (res (f E))) ≫ (relativeUnderlying F).hom.app E =
      (relativeUnderlying F).hom.app base ≫ (crystalline F).map (fromBase E) :=
  ⟨coherentAction_at F E, coherentAction_underlying F E⟩

end Masullo.Complete.EInfinity.RelativeTower
