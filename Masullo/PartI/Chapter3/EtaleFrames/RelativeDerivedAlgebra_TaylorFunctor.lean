module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Action
public import Masullo.PartI.Chapter3.Relative.RelativeBridge

/-!
# The relative Taylor functor of commutative algebras

Paper: Complete I.3.5.5.1, p. 107. Use the actual expanded nerve and the given
normalization isomorphism over the ring of formal power series.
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

section

/-- A single coherent realization over the specified coefficient ring. -/
@[expose] def realize (T : Type) [CommRing T] :
    nerve (SimplexCategory ⥤ (CommAlgCat T : Type 1)) ⟶
      (TotalLoc.derivedAlgebras (CommRingCat.of T)).obj :=
  (RelativeTower.universal T).functor

/-- Its underlying normalized cochains. -/
def realizeIso (T : Type) [CommRing T] :
    diagram (realize T) ⋙ algebraToDerived (CommRingCat.of T) ≅
      EInfinity.normalization T ⋙
        (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1) ⋙ Q) :=
  (RelativeTower.universal T).comparison (normalizedFamily T)

end

/-- The entire coherent diagram, with one Taylor algebra over R⟦h⟧ at each E. -/
@[expose] def taylorFunctor : nerve Sm ⟶ (D).obj :=
  nerveMap (relativeNerve F) ≫ realize Sh

/-- The two normalizations agree over R⟦h⟧. -/
def cochainIso :
    relativeNerve F ⋙ EInfinity.normalization Sh ≅ relativeComplex F :=
  Functor.isoWhiskerLeft (relativeNerve F) (normalizedCoordinates Sh).symm ≪≫
    relativeNormalizationIso F

/-- The underlying diagram is the named relative complex. -/
def taylorUnderlying :
    relativeNerve F ⋙ diagram (realize Sh) ⋙ forgetA ≅ qΩ :=
  Functor.isoWhiskerLeft (relativeNerve F) (realizeIso Sh) ≪≫
    Functor.isoWhiskerRight (cochainIso F) Qℕ

theorem taylorUnderlying_hom (E : Sm) :
    (taylorUnderlying F).hom.app E =
      (realizeIso Sh).hom.app X(E) ≫
        (Qℕ).map ((cochainIso F).hom.app E) := by rfl

theorem taylorFunctor_underlying :
    Nonempty (diagram (taylorFunctor F) ⋙ forgetA ≅ qΩ) := by
  rw [taylorFunctor, diagram_pre]
  exact ⟨taylorUnderlying F⟩

theorem cochainIso_hom (E : Sm) :
    (cochainIso F).hom.app E =
      (normalizedCoordinates Sh).inv.app X(E) ≫
        (relativeNormalizationIso F).hom.app E := by exact Eq.refl _

end Masullo.Complete.EInfinity.RelativeTaylor
