module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_ExpansionReduction

/-!
# The factorial completion preserves the quotients

Paper: Complete I.3.5.5.1, p. 107. Evaluate the strict limit at each simplex and use regular
division there. In particular the first nontrivial stage is reduction modulo h.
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

open PrincipalTower

section

variable {T : Type} [CommRing T]

private theorem preserves_algebraModules : PreservesLimits (algebraModules T) := by
  have : PreservesLimits (forget (CommAlgCat.{0} T)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of T)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : PreservesLimits (algebraModules T ⋙ forget (ModuleCat.{0} T)) :=
    inferInstanceAs (PreservesLimits (forget (CommAlgCat.{0} T)))
  exact preservesLimits_of_reflects_of_preserves (algebraModules T) (forget (ModuleCat.{0} T))

end

local notation "u(" E ")" => NatTrans.app (RelativeTower.structureUnit F) E
local notation "t" => factorial d
local notation "V" => algebraModules B

theorem factorialReduction (E : Sm) (a : SimplexCategory) (r : ℕ) :
    Reduction ((factorial d).step r) ((V).map ((u(E)).app a)) := by
  let W := (evaluation SimplexCategory (CommAlgCat.{0} B)).obj a ⋙ V
  have := preserves_algebraModules (T := B)
  let J := RelativeTower.stages t Z(E)
  refine regular_limit_reduction (W.mapCone (limit.cone J)) (W.map (u(E)))
    ((habiroBase d).comp (algebraMap S Habiro)) (isLimitOfPreserves W (limit.isLimit J))
    ?_ r (overBase_regular F E r a)
  intro n
  have e : W.map (u(E)) ≫ W.map (limit.π J (op n)) = W.map (projectAt t Z(E) n) :=
    (W.map_comp _ _).symm.trans (congrArg W.map (completionMap_π t Z(E) (op n)))
  constructor
  · change Function.Surjective (W.map (u(E)) ≫ W.map (limit.π J (op n)))
    rw [e]
    exact project_surj ((factorial d).step n) 1 (Z(E).obj a)
  · intro x
    change (W.map (u(E)) ≫ W.map (limit.π J (op n))) x = 0 ↔ _
    rw [e]
    have hq := project_zero ((factorial d).step n) 1 (Z(E).obj a) x
    rw [pow_one] at hq
    exact hq

theorem firstReduction (E : Sm) (a : SimplexCategory) :
    Reduction H₁ ((V).map ((u(E)).app a)) := by
  apply changeSign
  rw [← precision_one]
  exact factorialReduction F E a 1

end Masullo.Complete.EInfinity.RelativeTaylor
