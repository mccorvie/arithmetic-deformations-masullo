module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeMarkedProduct_Transport

/-!
# The reduction with target the marked special algebra

Paper: Complete I.3.5.5.1, pp. 107–108. Use the ordinary object underlying the actual coherent special algebra on the right side of the adjunction. Its normalized coordinates give the published reduction.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor.Ordered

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
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

open CochainComplex.DerivedExtensionScalars
open Masullo.Complete.Relative.BERealization
open SpecialComparison
local notation "Sp" => specialNerve F
local notation "res₀" => restrictAlgebras (constAug R)
local notation "res₁" => (ModuleCat.restrictScalars (constAug R))
local notation "RN" => CategoryTheory.Functor.mapHomologicalComplex res₁ (ComplexShape.up ℕ)
local notation "RZ" => CategoryTheory.Functor.mapHomologicalComplex res₁ (ComplexShape.up ℤ)
local notation "DR" => CategoryTheory.Functor.mapDerivedCategory res₁
local notation "G" => totalDerivedExtensionScalars (constAug R)
local notation "L" => ModuleCat.extendScalars (constAug R)
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "KR" => (CommRingCat.of R)
local notation "forR" => algebraToDerived KR
local notation "Ns" => (specialModules F ⋙ RelativeTotal.normalization R)
local notation "NsD" => Ns ⋙ ι ⋙ Q
local notation "Nₜ" => RelativeAlgebra.cochains Sh
local notation "Nᵣ" => RelativeAlgebra.cochains R
local notation "red" => RelativeTotal.specialization F

local notation "σ" => constAug R
local notation "fN" => Functor.whiskerLeft Sp (Iso.hom (restrictNormalization σ))
local notation "Xᵣ(" E ")" => (Functor.obj Sp E)
local notation "X₀(" E ")" => (Functor.obj (restrictedSpecial F) E)
local notation "Xₛ(" E ")" => (Functor.obj (relativeComplex F) E)
local notation "Yₛ(" E ")" => (Functor.obj Ns E)
local notation "eₛ" => ModuleCat.extendRestrictScalarsAdj σ
local notation "a" => RelativeTotal.relativeNormalizationIso F
local notation "β" => relativeReduction F

local notation "v(" E ")" => (homMk (arrow (NatTrans.app red E)))
local notation "Xₐ(" E ")" => (Functor.obj qΩ E)
local notation "Yₐ(" E ")" => (Functor.obj (NsD) E)

open Holim.OrdinalResolution
local notation "M" => (diagram (realize Sh) ⋙ forgetA)
local notation "Aᵣ" => (diagram (realize R) ⋙ forR)
local notation "Yᵣ(" E ")" => (Functor.obj (Aᵣ) Xᵣ(E))


private theorem transpose_comp {C D₁ : Type*} [Category* C] [Category* D₁]
    {P : C ⥤ D₁} {H : D₁ ⥤ C} (adj : P ⊣ H) {x y z : C} {u v : D₁}
    (f : x ⟶ y) (g : y ⟶ z) (t : z ⟶ H.obj u) (j : u ⟶ v) :
    (adj.homEquiv x v).symm (f ≫ g ≫ t ≫ H.map j) =
      (adj.homEquiv x u).symm (f ≫ g ≫ t) ≫ j := by
  rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, Category.assoc]

/-- Restrict the marked underlying special algebra along the constant term. -/
@[expose] def markedRestriction (E : Sm) :
    (M).obj X₀(E) ≅ (DR).obj Yᵣ(E) :=
  markedTarget F E ≪≫ (DR).mapIso ((normalizedMark R).app Xᵣ(E)).symm

/-- The transpose of the actual underlying Taylor arrow with the marked
underlying special algebra as its target. -/
@[expose] def markedReduction (E : Sm) :=
  ((G).adjunction.homEquiv Xₐ(E) Yᵣ(E)).symm
    ((markedTaylor F).inv.app E ≫ (forgetA).map v(E) ≫ (markedRestriction F E).hom)

theorem markedReduction_eq (E : Sm) :
    markedReduction F E = (relativeDerivedReduction F).hom.app E ≫
      (normalizedMark R).inv.app Xᵣ(E) := by
  rw [← marked_adjunct]
  exact transpose_comp (G).adjunction ((markedTaylor F).inv.app E) ((forgetA).map v(E))
    (markedTarget F E).hom ((normalizedMark R).inv.app Xᵣ(E))

theorem markedReduction_normalized (E : Sm) :
    markedReduction F E ≫ (normalizedMark R).hom.app Xᵣ(E) =
      (relativeDerivedReduction F).hom.app E := by
  erw [markedReduction_eq, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

theorem markedReduction_inclusion (E : Sm) :
    markedReduction F E ≫ (realizationMark R).hom.app Xᵣ(E) =
      (relativeDerivedReduction F).hom.app E ≫
        (ι ⋙ Q).map ((RelativeTotal.inclusion R).app ((specialModules F).obj E)) := by
  erw [← normalizedMark_inclusion, ← Category.assoc, markedReduction_normalized]
  rfl

/-- The same realization coordinates that compute the folds recover c3. -/
theorem markedReduction_specialFibre (E : Sm) :
    markedReduction F E ≫ (realizationMark R).hom.app Xᵣ(E) ≫ (formsIso F).hom.app E =
      (specialFibre F).hom.app E := by
  erw [← Category.assoc, markedReduction_inclusion]
  exact (Category.assoc _ _ _).trans (formsIso_specialFibre F E)

end Masullo.Complete.EInfinity.RelativeTaylor.Ordered
