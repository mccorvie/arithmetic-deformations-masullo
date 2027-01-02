module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Limit
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Multiplication
import Masullo.PartI.Chapter3.Absolute.Frobenius.AffineCompletion.Terms
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-!
# The intrinsic q-Omega algebra and its map to the limit of powers

Paper: Complete I.3.5.1.1, p. 98. The algebra of the affine Taylor
presentation is complete for h. Its canonical edge to the limit of
the algebra quotients is an equivalence over Ŝ.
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


/-- The complex underlying the coherent algebra, in alternating coordinates. -/
def barIso (X : Nerve) : Q.obj (Masullo.ADII.Hab.PrimePower.CosimplicialCup.A X) ≅ (forgetA).obj (valA X) :=
  let h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((quasiIso_extendMap_iff (normalizeArrow X) upN).mpr (normalizeArrow_quasiIso X))
  @asIso _ _ _ _ _ h ≪≫ ((U).comparison AbsoluteTaylor.normalization).symm.app X

theorem barIso_hom (X : Nerve) :
    (barIso X).hom = (Qℕ).map (normalizeArrow X) ≫
      ((U).comparison AbsoluteTaylor.normalization).inv.app X := (rfl)

theorem barIso_natural {X Y : Nerve} (f : X ⟶ Y) :
    (barIso X).hom ≫ (forgetA).map (res f) = Q.map (Amap f) ≫ (barIso Y).hom := by
  erw [barIso_hom, barIso_hom, Category.assoc]
  have h := ((U).comparison AbsoluteTaylor.normalization).inv.naturality f
  have e := congrArg (Qℕ).map (normalizeArrow_natural f)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)))

theorem edge_of_iso {X Y : Nerve} (f : X ⟶ Y) (hf : IsIso (Q.map (Amap f))) :
    (arrow f).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras RS).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have hm : IsIso ((forgetA).map (res f)) := by
    refine (isIso_comp_left_iff (barIso X).hom _).mp ?_
    rw [barIso_natural]
    exact IsIso.comp_isIso' hf (barIso Y).isIso_hom
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (res f) (algebraToDerived RS)
    hm (algebraToDerived_reflectsIsomorphisms RS)



local notation "C" => Affine.commonFunctor
variable (Y : SmoothZ)

/-- Comparison over the completed base with the prescribed affine model.
It uses the alternating projection followed by the canonical normalization
and the comparison from the completion adjunction. -/
def affineCochainIso : Q.obj (A ((C).obj Y)) ≅ qOmegaSh.obj Y :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (alternatingProjection_quasiIso ((C).obj Y))) ≪≫
  (Qℕ).mapIso (normalizedIso.app ((C).obj Y)) ≪≫ (qOmegaShIsoCochains.app Y).symm

theorem bar_affine :
    (barIso ((C).obj Y)).hom ≫ affineUnderlying.hom.app Y = (affineCochainIso Y).hom := by
  have h : affineUnderlying.hom.app Y =
      ((U).comparison AbsoluteTaylor.normalization).hom.app ((C).obj Y) ≫
        (Qℕ).map (normalizedIso.hom.app ((C).obj Y)) ≫ qOmegaShIsoCochains.inv.app Y :=
    affineUnderlying_hom Y
  erw [h, barIso_hom, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

theorem affineCochainIso_natural {Y Z : SmoothZ} (f : Y ⟶ Z) :
    Q.map (Amap ((C).map f)) ≫ (affineCochainIso Z).hom =
      (affineCochainIso Y).hom ≫ qOmegaSh.map f := by
  erw [← bar_affine, ← bar_affine, ← Category.assoc, ← barIso_natural, Category.assoc]
  exact (congrArg ((barIso ((C).obj Y)).hom ≫ ·) (affineUnderlying.hom.naturality f)).trans
    (Category.assoc _ _ _).symm

theorem common_complete : IsDerivedCompleteAt (Q.obj (A ((C).obj Y))) hs :=
  (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso (affineCochainIso Y) hs).mpr
    (qOmegaSh_complete Y _ (Ideal.mem_span_singleton_self _))

theorem common_h (a : SimplexCategory) : IsSMulRegular (((C).obj Y).obj a) hs :=
  Affine.common_h_regular Y a.len

theorem common_p (p : Nat.Primes) (a : SimplexCategory) :
    IsSMulRegular (((C).obj Y).obj a) (p.val : Sh) :=
  AffineCompletion.common_regular p Y a.len

theorem affine_unit_equivalence : (arrow (unit hs ((C).obj Y))).IsEquivalence :=
  edge_of_iso _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (unit_quasiIso hs ((C).obj Y) (common_h Y) (common_complete Y)))

theorem affine_unit_projection (n : ℕᵒᵖ) :
    res (unit hs ((C).obj Y)) ≫ res (limit.π (tower hs ((C).obj Y)) n) =
      res ((reductions hs ((C).obj Y)).π.app n) := by
  have h := homMk_comp_homMk (((nerve.nonempty_compStruct_iff
    (unit hs ((C).obj Y)) (limit.π (tower hs ((C).obj Y)) n) _).2
      (unit_proj hs ((C).obj Y) n)).some.map (U).functor)
  exact h

end Masullo.Complete.EInfinity.AbsoluteTaylor
