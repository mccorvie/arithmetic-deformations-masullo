module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_SpecialMaps

/-!
# Specialization and the named comparison to forms

Paper: Complete I.3.5.5.1, p. 107. The adjunct of the coherent specialization on normalized
cochains is the chapter's particular derived reduction, before taking forms.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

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

theorem specialization_adjunct (E : Sm) :
    ((G).adjunction.homEquiv Xₐ(E) Yₐ(E)).symm
      ((taylorUnderlying F).inv.app E ≫ (forgetA).map v(E) ≫ (specialTarget F E).hom) =
        (relativeDerivedReduction F).hom.app E := by
  apply ((G).adjunction.homEquiv Xₐ(E) Yₐ(E)).injective
  erw [Equiv.apply_symm_apply, realized_specialization F E, Iso.inv_hom_id_app_assoc]
  exact (Adjunction.homEquiv_unit (G).adjunction _ _ _).symm

theorem canonical_forms (E : Sm) :
    (relativeDerivedReduction F).hom.app E ≫ (ι ⋙ Q).map ((specialToForms F).app E) =
      (specialFibre F).hom.app E := by
  change _ = (normalizedReduction F).hom.app E ≫ (ι ⋙ Q).map ((specialToForms F).app E)
  rw [relativeDerivedReduction_hom, normalizedReduction_hom]
  exact Eq.refl _

/-- Paper: Complete I.3.5.5.1, p. 107. The exact derived comparison of c3
is obtained from the reduction of the coherent Taylor algebra followed by
the given normalized map to differential forms. -/
theorem specialization_to_forms (E : Sm) :
    ((coherentReduction F).map (evalAt (nerveEquiv.symm E) (D).obj)).edge =
      (arrow ((red).app E)).edge ∧
    ((G).adjunction.homEquiv Xₐ(E) Yₐ(E)).symm
      ((taylorUnderlying F).inv.app E ≫ (forgetA).map v(E) ≫ (specialTarget F E).hom) ≫
        (ι ⋙ Q).map ((specialToForms F).app E) = (specialFibre F).hom.app E := by
  refine ⟨coherentReduction_at F E, ?_⟩
  rw [specialization_adjunct]
  exact canonical_forms F E

end Masullo.Complete.EInfinity.RelativeTaylor
