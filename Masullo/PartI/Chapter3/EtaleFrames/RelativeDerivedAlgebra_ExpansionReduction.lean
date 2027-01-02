module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorExpansion

/-!
# Regular reduction of the strict expansion

Paper: Complete I.3.5.5.1, p. 107. Identify the ordinary quotient algebras over the common base
using regularity of the parameter on each side.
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

local notation "V₀" => algebraModules B

theorem strictReduction (E : Sm) (a : SimplexCategory) :
    Reduction H₁ ((V₀).map (((strictExpansion F).app E).app a)) := by
  have e := expand_reduction _ (RelativeTotal.nerve_regular F E a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply e.left
    exact (source_scalar F E a H₀ x).symm.trans (hxy.trans (source_scalar F E a H₀ y))
  · intro x y hxy
    apply e.right
    exact (target_scalar F E a H₀ x).symm.trans (hxy.trans (target_scalar F E a H₀ y))
  · intro y
    obtain ⟨x, z, hz⟩ := e.lift y
    exact ⟨x, z, hz.trans (target_scalar F E a H₀ z).symm⟩
  · intro x y hy
    obtain ⟨z, hz⟩ := e.kernel x y (hy.trans (target_scalar F E a H₀ y))
    exact ⟨z, hz.trans (source_scalar F E a H₀ z).symm⟩

theorem changeSign {T : Type} [CommRing T] {M N : ModuleCat.{0} T} {r : T}
    {f : M ⟶ N} (hr : Reduction (-r) f) : Reduction r f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hr.left
    change (-r) • x = (-r) • y
    rw [neg_smul, neg_smul]
    exact congrArg Neg.neg hxy
  · intro x y hxy
    apply hr.right
    change (-r) • x = (-r) • y
    rw [neg_smul, neg_smul]
    exact congrArg Neg.neg hxy
  · intro y
    obtain ⟨x, z, hz⟩ := hr.lift y
    exact ⟨x, -z, by rw [hz, neg_smul, smul_neg]⟩
  · intro x y hy
    obtain ⟨z, hz⟩ := hr.kernel x (-y) (by rw [neg_smul, smul_neg, neg_neg, hy])
    exact ⟨-z, by rw [hz, neg_smul, smul_neg]⟩

theorem precision_one (d : ℕ) :
    (factorial d).step 1 = -(habiroBase d (algebraMap S Habiro h)) := by
  change habiroBase d (algebraMap S Habiro (Hab.a (0+1))) = _
  have e : Hab.a 0 = 1 := Finset.prod_range_zero _
  rw [Hab.a_succ, e, one_mul, zero_add, pow_one, ← neg_sub, map_neg, map_neg]
  rfl

end Masullo.Complete.EInfinity.RelativeTaylor
