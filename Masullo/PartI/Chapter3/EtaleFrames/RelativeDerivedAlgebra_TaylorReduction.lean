module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_PowerLimit

/-!
# The Taylor test on the factorial limit

Paper: Complete I.3.5.5.1, p. 107. Regularity on the completed source identifies the strict
power tower after realization with the derived Taylor tower over ℋ.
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

theorem taylor_regular (E : Sm) (i : ℤ) :
    IsSMulRegular (((G).obj J(E)).X i) H₀ :=
  PrincipalTower.regular H₁ J(E) (fun a => (firstReduction F E a).right) i

theorem taylor_quotient (E : Sm) (n : ℕ) (i : ℤ) :
    let p := ((G).map ((toTaylor F).app E) ≫
      (G).map (limit.π (RelativeTower.stages P J(E)) (op n))).f i
    Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, H₀ ^ n • y = x := by
  have eq : (G).map ((toTaylor F).app E) ≫
      (G).map (limit.π (RelativeTower.stages P J(E)) (op n)) =
      (G).map (projectAt P J(E) n) :=
    ((G).map_comp _ _).symm.trans (congrArg (G).map (completionMap_π P J(E) (op n)))
  rw [eq]
  have hq := stage_quotient P J(E) n i
  change let p := (Amap (projectAt P J(E) n)).f i
         Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, H₁ ^ n • y = x at hq
  rw [← map_pow] at hq
  exact hq

theorem taylor_test (E : Sm) :
    IsDerivedCompleteAt ((M).obj E) H₀ ∧
      IsIso ((derivedReduction H₀).map ((v).app E)) := by
  have := RelativeTower.preserveAC (R := B) (J := ℕᵒᵖ)
  let D₁ := RelativeTower.stages P J(E)
  let f := (G).map ((toTaylor F).app E)
  have r := TaylorQuotients.strictCompletion ((G).mapCone (limit.cone D₁))
    (isLimitOfPreserves (G) (limit.isLimit _)) f (taylor_regular F E) (taylor_quotient F E)
  exact ⟨r.1, (isIso_derivedReduction_map_iff
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr r.2⟩

end Masullo.Complete.EInfinity.RelativeTaylor
