module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Limit
public import Masullo.PartI.Chapter3.Relative.HabiroRelativeComplex

/-!
# The actual cyclotomic completion of the relative total

Paper: Complete I.3.5.4.1, p. 106. At every stage use the image in the relative base
of the generator defining the corresponding Habiro quotient.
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

/-- The sequence in the base lim A₀[q]/(aᵣ). -/
@[expose] def factorial (d : ℕ) : Precision (Masullo.System.limit (baseSystem d)) where
  step n := habiroBase d (algebraMap S Habiro (Hab.a n))
  dvd {m n} h := map_dvd (habiroBase d) (map_dvd (algebraMap S Habiro)
    (Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti h)))

local notation "t" => factorial d
local notation "JT" E:max => stages t (X E)
local notation "u" E:max => completionMap t (X E)

/-- The relative construction as a strict diagram of cosimplicial algebras. -/
@[expose] def completedNerve := overBase F ⋙ complete t

theorem relative_regular (E : Sm) (r : ℕ) (i : ℤ) :
    IsSMulRegular ((A (X E)).X i) t₀(r) :=
  PrincipalTower.regular _ _ (overBase_regular F E r) i

theorem relative_complete (E : Sm) :
    IsCyclotomicallyComplete ((L).obj ((completedNerve F).obj E)) ∧
      ∀ r : ℕ, IsIso ((derivedReduction H(r)).map ((L).map (u E))) := by
  have := preserveAC (R := B) (J := ℕᵒᵖ)
  let G := AC ⋙ RC
  refine strict_cyclotomic_limit (G.mapCone (limit.cone (JT E)))
    (isLimitOfPreserves G (limit.isLimit _)) (G.map (u E))
    (fun r i => relative_regular F E r i) ?_
  intro r i
  have e : G.map (u E) ≫ G.map (limit.π (JT E) (op r)) =
      G.map (projectAt t (X E) r) :=
    (G.map_comp _ _).symm.trans (congrArg G.map (completionMap_π _ _ _))
  change let p := (G.map (u E) ≫ G.map (limit.π (JT E) (op r))).f i
         Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, H(r) • y = x
  rw [e]
  exact stage_quotient t (X E) r i

end Masullo.Complete.EInfinity.RelativeTower
