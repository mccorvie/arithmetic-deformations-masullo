module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Powers

/-!
# Naturality of the completed algebra and of the Taylor maps

Paper: Complete I.3.5.1.1, p. 98. The towers of cosimplicial algebras
and the maps into their limits vary strictly with the input algebra.
The universal algebra totalization turns these maps into a coherent
natural equivalence on all smooth integral algebras.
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


variable (t : Sh)

theorem change_id (X : Nerve) : changeTower t (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun a =>
    PrincipalTower.change_id t n.unop (X.obj a)))

theorem change_comp {X Y Z : Nerve} (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeTower t (f ≫ g) = changeTower t f ≫ changeTower t g :=
  NatTrans.ext (funext fun n => NatTrans.ext (funext fun a =>
    (PrincipalTower.change_comp t (le_refl n.unop) (le_refl n.unop) (f.app a) (g.app a)).symm))

/-- Strictly functorial power towers with their algebra maps. -/
@[expose] def family : Nerve ⥤ ℕᵒᵖ ⥤ Nerve where
  obj X := tower t X
  map f := changeTower t f
  map_id := change_id t
  map_comp := change_comp t

/-- The functor taking the strict limit, already proved to compute the algebra limit. -/
@[expose] def complete : Nerve ⥤ Nerve := family t ⋙ lim

/-- Completion is a strict natural map of cosimplicial algebras. -/
@[expose] def units : 𝟭 (SimplexCategory ⥤ CommAlgCat.{0} Sh) ⟶ complete t where
  app X := unit t X
  naturality X Y f := by
    apply limit.hom_ext
    intro n
    change (f ≫ unit t Y) ≫ limit.π (tower t Y) n =
      (unit t X ≫ limMap (changeTower t f)) ≫ limit.π (tower t Y) n
    erw [Category.assoc, unit_proj, Category.assoc, limMap_π, ← Category.assoc, unit_proj,
      reductions_natural]

local notation "C" => Affine.commonFunctor

/-- An equivalence of coherent algebra diagrams on all smooth rings,
induced by the single natural transformation of completion units. -/
theorem affine_family_equivalence :
    Alike (nerveMap C ≫ (U).functor) (nerveMap (C ⋙ complete hs) ≫ (U).functor) := by
  have := (DSh).property
  refine alike_of_transformation (Functor.whiskerLeft C (units hs)) (U).functor (fun i => ?_)
  refine (Edge.isEquivalence_iff_of_edge_eq (e' := arrow (unit hs ((C).obj i))) ?_).mpr
    (affine_unit_equivalence i)
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor
