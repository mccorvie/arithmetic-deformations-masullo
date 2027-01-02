module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeTensor

/-!
# Derived p-power quotients of the named affine theory

Paper: Complete I.3.5.2.2, p. 101. The unit and the naturality formula use the same affine identification
as the Frobenius comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
local notation "C" => Affine.commonFunctor
local notation "U" => AbsoluteTaylor.universal
local notation "res" g:max => homMk (arrow g)
local notation "wh" => Functor.whiskeringRight SimplexCategory (CommAlgCat Sh) (CommAlgCat Sh)

open PrincipalTower
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "pt" p:max => ((p : ℕ) : Sh)


open CochainComplex.DerivedTensor
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Sh) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Sh
local notation "X" Y:max => Affine.commonFunctor.obj Y

variable (p : Nat.Primes) (Y : SmoothZ)

local notation "power" s:max => (pt p) ^ s

/-- The p-power derived tensor tower on qΩ and the algebra reductions. -/
def qOmegaPowers : (tensorPowers p).obj (qOmegaSh.obj Y) ≅ primePowers p (X Y) :=
  (tensorPowers p).mapIso (affineCochainIso Y).symm ≪≫ tensorPowersIso p (common_p Y p)

theorem qOmegaPowers_hom (n : ℕᵒᵖ) :
    (qOmegaPowers p Y).hom.app n =
      ((tensorPowers p).map (affineCochainIso Y).inv).app n ≫
        (tensorPowersIso p (common_p Y p)).hom.app n := by
  rw [qOmegaPowers, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, NatTrans.comp_app]

theorem qOmegaPowers_natural {Y Z : SmoothZ} (f : Y ⟶ Z) (n : ℕᵒᵖ) :
    ((tensorPowers p).map (qOmegaSh.map f)).app n ≫ (qOmegaPowers p Z).hom.app n =
      (qOmegaPowers p Y).hom.app n ≫
        Q.map (Amap ((changeTower (pt p) ((C).map f)).app n)) := by
  have e : qOmegaSh.map f ≫ (affineCochainIso Z).inv =
      (affineCochainIso Y).inv ≫ Q.map (Amap ((C).map f)) := by
    rw [Iso.comp_inv_eq, Category.assoc, affineCochainIso_natural, Iso.inv_hom_id_assoc]
  have h := congrArg (tensorPowers p).map e
  rw [Functor.map_comp, Functor.map_comp] at h
  have ht := NatTrans.congr_app h n
  rw [NatTrans.comp_app, NatTrans.comp_app] at ht
  rw [qOmegaPowers_hom, qOmegaPowers_hom, ← Category.assoc, ht,
    Category.assoc, tensorPowersIso_natural p (common_p Y p) (common_p Z p)]
  exact (Category.assoc _ _ _).symm

theorem qOmegaPowers_unit (n : ℕᵒᵖ) :
    ((τ).obj (qOmegaSh.obj Y)).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (qOmegaPowers p Y).hom.app n =
      ((τ).map (affineCochainIso Y).inv).app ((ι₀).obj (ModuleCat.of Sh Sh)) ≫
        (derivedTensorProductRightUnitorIso (Q.obj (A (X Y)))).hom ≫
          Q.map (Amap ((reductions (pt p) (X Y)).π.app n)) := by
  have h := ((τ).map (affineCochainIso Y).inv).naturality
    ((ι₀).map (PrincipalTensor.quotient (power n.unop)))
  erw [qOmegaPowers_hom, ← Category.assoc, h, Category.assoc, tensorPowersIso_unit]
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
