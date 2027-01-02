module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_DerivedAdjoint
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_RestrictNormalization

/-!
# The normalized specialization map

Paper: Complete I.3.5.5.1, p. 107. Compute the specialization of a normalized coefficient by
the extension-of-scalars unit. This pins down the derived adjoint.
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

/-- Reduction of the actual Taylor cochains via specialization of their algebra. -/
@[expose] def specialMap : relativeComplex F ⟶ Ns ⋙ RN :=
  (a).inv ≫ Functor.whiskerRight red Nₜ ≫ fN

theorem specialMap_term (E : Sm) (n : ℕ) :
    ((specialMap F).app E).f n =
      (eₛ).unit.app (Xₛ(E).X n) ≫ (res₁).map (((β).hom.app E).f n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let y := ((a).inv.app E).f n x
  let z := ((Nₜ).map ((red).app E)).f n y
  refine (restrictNormalization_val σ Xᵣ(E) n z).trans ?_
  refine (normalization_map_val ((RelativeAlgebra.modules Sh).map ((red).app E)) n y).trans ?_
  refine (specialization_apply F E ⦋n⦌ y.val).trans ?_
  exact (congrArg (specializeAt F E ⦋n⦌) (relativeNormalizationIso_inv_val F E n x)).trans
    (relativeReduction_unit F E n x).symm

theorem specialMap_adjoint (E : Sm) :
    (G).adjunction.unit.app (Q.obj (Xₛ(E).extend upN)) ≫
      (DR).map ((relativeDerivedReduction F).hom.app E) =
    Q.map (extendMap ((specialMap F).app E) upN ≫
      (mapHomologicalComplexExtendIso res₁ Yₛ(E) upN).hom) ≫
      (res₁).mapDerivedCategoryFactors.inv.app (Yₛ(E).extend upN) := by
  rw [relativeDerivedReduction_hom]
  exact Masullo.Complete.EInfinity.RelativeTaylor.derived_adjoint σ Xₛ(E) Yₛ(E) ((specialMap F).app E) ((β).hom.app E)
    (specialMap_term F E)

end Masullo.Complete.EInfinity.RelativeTaylor
