module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Identification

/-!
# The affine Taylor equivalence over the completed base

Paper: Complete I.3.5.1.1, p. 98. The cone and the natural
transformation are formed in commutative algebras. We record their
values under the comparison with the named complexes, including the
specified projections to derived quotients.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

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
open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "hs" => algebraMap S Sh h
local notation "U" => universal

local notation "valA" X:max => HomotopyCategory.mk (algebra X)
local notation "res" f:max => homMk (arrow f)

open Masullo.ADII.Hab.TaylorBaseChange TaylorNatural
open CochainComplex.DerivedTensor
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro
local notation "pT" => Hab.quotientTower (h ^ ·) h_pow_dvd_succ
local notation "power" s:max => algebraMap (Polynomial ℤ) Habiro (h ^ s)


local notation "R₀" => ModuleCat.restrictScalars taylor
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex R₀ (ComplexShape.up ℤ)
local notation "Res" => CategoryTheory.Functor.mapDerivedCategory R₀

local notation "C" => Affine.commonFunctor
local notation "K(" Y ")" => Functor.obj Q (Functor.obj RC (A (Functor.obj C Y)))
local notation "CH" => habiroCohomology


local notation "X" Y:max => Functor.obj C Y
local notation "P" Y:max => powerCone hs (X Y)

/-- The algebra comparison is given by the completion unit, including
its projections in the localization. -/
theorem affine_projection (Y : SmoothZ) (n : ℕ) :
    res (unit hs (X Y)) ≫ eqToHom (congrArg HomotopyCategory.mk (powerCone_tip hs (X Y)).symm) ≫
        leg (U).functor (P Y) (powerCone_base hs (X Y)) (ULift.up (op n)) =
      res ((reductions hs (X Y)).π.app (op n)) := by
  rw [powerCone_leg]
  exact affine_unit_projection Y _

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The first equivalence,
natural in smooth rings. The simultaneous algebra comparison is
induced by the units of the tower. The two underlying identifications
are `affineUnderlying` and `habiroPowers`. The latter is an isomorphism
of diagrams of derived modules and respects the maps from the original
Habiro cohomology at every precision. -/
theorem absolute_algebra_comparison :
    Alike (nerveMap C ≫ (U).functor) (nerveMap (C ⋙ complete hs) ≫ (U).functor) ∧
    (∀ Y : SmoothZ, (arrow (unit hs (X Y))).IsEquivalence ∧
      IsLimitCone (P Y) ∧
      (barIso (X Y)).hom ≫ affineUnderlying.hom.app Y = (affineCochainIso Y).hom ∧
      (∀ n : ℕ, res (unit hs (X Y)) ≫
        eqToHom (congrArg HomotopyCategory.mk (powerCone_tip hs (X Y)).symm) ≫
        leg (U).functor (P Y) (powerCone_base hs (X Y)) (ULift.up (op n)) =
        res ((reductions hs (X Y)).π.app (op n))) ∧
      (∀ n : ℕᵒᵖ, ((τ).obj ((CH).obj Y)).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
          (habiroPowers Y).hom.app n =
        ((τ).map (toAbsolute Y)).app ((ι₀).obj H₀) ≫
          (derivedTensorProductRightUnitorIso K(Y)).hom ≫
            Q.map ((RC).map (Amap ((reductions hs (X Y)).π.app n))))) ∧
    (∀ {Y Z : SmoothZ} (f : Y ⟶ Z) (n : ℕᵒᵖ),
      (taylorTower.map ((CH).map f)).app n ≫ (habiroPowers Z).hom.app n =
        (habiroPowers Y).hom.app n ≫
          Q.map ((RC).map (Amap ((changeTower hs ((C).map f)).app n)))) :=
  ⟨affine_family_equivalence, fun Y => ⟨affine_unit_equivalence Y, powerCone_limit hs (X Y),
    bar_affine Y, affine_projection Y, habiroPowers_unit Y⟩, fun f n => habiroPowers_natural f n⟩

end Masullo.Complete.EInfinity.AbsoluteTaylor
