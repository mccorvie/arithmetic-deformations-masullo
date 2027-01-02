module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorNormalization

/-!
# The Taylor comparison on normalized cochains

Paper: Complete I.3.5.5.1, p. 107. The restriction map is induced by the normalization
projection in every degree, before derived localization.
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

local notation "T" => restrictedNerve F
local notation "P" => powerPrecision H₁
local notation "C" => RelativeTower.complete P
local notation "u" => RelativeTower.structureUnit F
local notation "e" => strictExpansion F
local notation "V" => algebraModules B
local notation "Vt" => RelativeTower.family P
local notation "w" => Functor.whiskerLeft (T) (RelativeTower.completionUnit P)

open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open PrimePower TaylorNatural
local notation "EB" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "AB" => (affineCochains B ⋙ EB)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "G" => (AB ⋙ RC)
local notation "L" => (AB ⋙ RC ⋙ Q)
local notation "K" => (completedNerve F ⋙ L)
local notation "M" => (completedTaylor F ⋙ L)
local notation "v" => Functor.whiskerRight (toTaylor F) L

local notation "RN" => (CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℕ))
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (algebraModules Habiro)
local notation "B₁" => (T ⋙ RelativeAlgebra.modules B)
local notation "H₂" => (expandedNerve F ⋙ W₁)
local notation "Z₁(" E ")" => (Functor.obj B₁ E)
local notation "Z₂(" E ")" => (Functor.obj H₂ E)
local notation "N₁" => (T ⋙ RelativeAlgebra.cochains B)
local notation "N₀" => (overBase F ⋙ RelativeAlgebra.cochains B)

local notation "NB" => RelativeAlgebra.cochains B
local notation "F₀" => (NB ⋙ RN ⋙ EH)

section

variable (d)

/-- Restrict the alternating complex, and apply its normalization projection. -/
def projectAll : G ⟶ F₀ :=
  let a : affineCochains B ⟶ NB := Functor.whiskerLeft
    (RelativeAlgebra.modules B) (RelativeTotal.projection B)
  let z : ((NB) ⋙ EB) ⋙ RC ≅ NB ⋙ RN ⋙ EH :=
    NatIso.ofComponents (fun E => (mapHomologicalComplexExtendIso Rc ((NB).obj E) upN).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality Rc _ ((NB).map f) upN)
  Functor.whiskerRight (Functor.whiskerRight a (EB)) (RC) ≫ z.hom

theorem projection_all_quasiIso (X : SimplexCategory ⥤ CommAlgCat.{0} B) :
    QuasiIso ((projectAll d).app X) := by
  let a : (affineCochains B).obj X ⟶ (NB).obj X :=
    (RelativeTotal.projection B).app ((RelativeAlgebra.modules B).obj X)
  have h : QuasiIso a := RelativeTotal.projection_quasiIso ((RelativeAlgebra.modules B).obj X)
  have : QuasiIso ((EB).map a) := (quasiIso_extendMap_iff _ upN).mpr h
  change QuasiIso ((RC).map ((EB).map a) ≫
    (mapHomologicalComplexExtendIso Rc ((NB).obj X) upN).inv)
  infer_instance

end

/-- Restriction of the expanded Taylor algebra, computed by the actual cochains. -/
def expandedMark : T ⋙ G ⟶ strict F ⋙ EH :=
  Functor.whiskerLeft T (projectAll d) ≫ Functor.whiskerRight (expandedRestriction F).hom EH

private theorem expandedMark_iso :
    IsIso (Functor.whiskerRight (expandedMark F) Q) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  have := projection_all_quasiIso d ((T).obj E)
  change QuasiIso ((projectAll d).app ((T).obj E) ≫ (EH).map ((expandedRestriction F).hom.app E))
  infer_instance

/-- Restriction to the original derived category is realized by the strict model. -/
def expandedIso : T ⋙ L ≅ model F :=
  @asIso _ _ _ _ _ (expandedMark_iso F)

theorem expandedIso_hom (E : Sm) :
    (expandedIso F).hom.app E = Q.map
      ((projectAll d).app ((T).obj E) ≫ (EH).map ((expandedRestriction F).hom.app E)) := by
  exact Eq.refl _

theorem beforeIso_proj (E : Sm) :
    (beforeIso F).hom.app E = Q.map
      ((projectAll d).app Z(E) ≫ (EH).map ((normalizedRestriction F).hom.app E)) := by
  rw [beforeIso_hom]
  exact congrArg Q.map (Category.assoc _ _ _).symm

end Masullo.Complete.EInfinity.RelativeTaylor
