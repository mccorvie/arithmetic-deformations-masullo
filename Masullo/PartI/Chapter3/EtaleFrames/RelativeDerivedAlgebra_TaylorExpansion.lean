module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorComparison
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_QuotientIdentification

/-!
# Expansion of the relative algebra over its original base

Paper: Complete I.3.5.5.1, p. 107. The strict expansion of the filtered nerve carries the base
action to its specified Taylor expansion even before normalization.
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

local notation "B" => Masullo.System.limit (baseSystem d)
local notation "U₀" => restrictAlgebras (baseTaylor F)
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (U₀)
local notation "H₀" => algebraMap S Habiro h
local notation "H₁" => habiroBase d H₀
local notation "Z(" E ")" => (Functor.obj (overBase F) E)
local notation "Y(" E ")" => (Functor.obj (expandedNerve F) E)
local notation "J(" E ")" => (Functor.obj (completedNerve F) E)

/-- View the Taylor algebras over the common completed polynomial block. -/
@[expose] def restrictedNerve := relativeNerve F ⋙ W₀

/-- Expansion on the uncompleted nerve, as a map of algebras over the base. -/
@[expose] def strictExpansion : overBase F ⟶ restrictedNerve F where
  app E :=
    { app := fun a => overMap (nerveBase F E a) ((scalars F E a).comp (baseTaylor F))
        (RelativeTotal.expand.app ((RelativeNerve.nerve F E).obj a))
        (fun r => (scalars_base F E a r).symm)
      naturality := fun _ _ g => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        ConcreteCategory.congr_hom (RelativeTotal.expand.naturality
          ((RelativeNerve.nerve F E).map g)) x) }
  naturality := fun _ _ f => NatTrans.ext (funext fun a =>
    CommAlgCat.hom_ext (AlgHom.ext fun x => ConcreteCategory.congr_hom
      (RelativeTotal.expand.naturality (((nerveFunctor F).map f).app a)) x))

theorem strictExpansion_apply (E : Sm) (a : SimplexCategory) (x : Z(E).obj a) :
    ((strictExpansion F).app E).app a x =
      RelativeTotal.expand.app ((RelativeNerve.nerve F E).obj a) x := rfl

theorem source_scalar (E : Sm) (a : SimplexCategory) (r : Habiro) (x : Z(E).obj a) :
    (habiroBase d r) • x = r • (show (RelativeNerve.nerve F E).obj a from x) := by
  rw [Algebra.smul_def]
  change nerveBase F E a (habiroBase d r) * _ = _
  rw [nerveBase_habiro, Algebra.smul_def]

theorem target_scalar (E : Sm) (a : SimplexCategory) (r : Habiro)
    (x : ((restrictedNerve F).obj E).obj a) :
    (habiroBase d r) • x = r • (show Y(E).obj a from x) := by
  rw [Algebra.smul_def]
  change scalars F E a (baseTaylor F (habiroBase d r)) * _ = _
  rw [scalars_base, nerveBase_habiro, Algebra.smul_def]
  exact congrArg (· * x) ((RelativeTotal.expand.app
      ((RelativeNerve.nerve F E).obj a)).hom.commutes r)

end Masullo.Complete.EInfinity.RelativeTaylor
