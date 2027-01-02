module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorComparison
public import Masullo.PartI.Chapter3.Relative.RelativeBERealization
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# The relative special algebra and its coherent reduction

Paper: Complete I.3.5.5.1, p. 107. Apply realization to the actual special nerve and
specialize by the strict expansion map in every cosimplicial degree.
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

/-- The strict special algebra over R. -/
@[expose] def specialFunctor : nerve Sm ⟶ (TotalLoc.derivedAlgebras KR).obj :=
  nerveMap Sp ≫ realize R

/-- The same algebra restricted along the constant term map. -/
@[expose] def restrictedSpecial :=
  Sp ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj res₀

/-- A map of algebra diagrams, already prior to taking cochains. -/
@[expose] def coherentReduction :=
  mapTransformation (realize Sh) (RelativeTotal.specialization F)

theorem coherentReduction_at (E : Sm) :
    ((coherentReduction F).map (evalAt (nerveEquiv.symm E) (D).obj)).edge =
      (arrow ((red).app E)).edge :=
  mapTransformation_at (realize Sh) red E

/-- The underlying diagram of an arbitrary strict algebra nerve. -/
def realizedNormalization (T : Type) [CommRing T] :
    diagram (realize T) ⋙ algebraToDerived (CommRingCat.of T) ≅
      RelativeAlgebra.cochains T ⋙
        (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1) ⋙ Q) :=
  realizeIso T ≪≫ Functor.isoWhiskerRight (normalizedCoordinates T).symm _

/-- The target has the existing complex of normalized special coefficients. -/
def specialUnderlying : Sp ⋙ diagram (realize R) ⋙ forR ≅ NsD :=
  Functor.isoWhiskerLeft Sp (realizedNormalization R)

theorem specialFunctor_underlying :
    Nonempty (diagram (specialFunctor F) ⋙ forR ≅ NsD) := by
  rw [specialFunctor, diagram_pre]
  exact ⟨specialUnderlying F⟩

theorem realizedNormalization_hom (T : Type) [CommRing T]
    (Z : SimplexCategory ⥤ (CommAlgCat T : Type 1)) :
    (realizedNormalization T).hom.app Z =
      (realizeIso T).hom.app Z ≫
        (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1) ⋙ Q).map
          ((normalizedCoordinates T).inv.app Z) := by exact Eq.refl _

theorem taylorUnderlying_normalized (E : Sm) :
    (taylorUnderlying F).hom.app E =
      (realizedNormalization Sh).hom.app X(E) ≫
        (Qℕ).map ((relativeNormalizationIso F).hom.app E) := by
  erw [taylorUnderlying_hom, cochainIso_hom, realizedNormalization_hom, (Qℕ).map_comp,
    Category.assoc]

end Masullo.Complete.EInfinity.RelativeTaylor
