module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Canonical
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Projection

/-!
# Alternating cochains of the coherent Habiro limit

Paper: Complete I.2.1.2.1, pp. 55–56. The limit of a diagram of discrete algebras
is identified with alternating cochains, naturally for every map of diagrams.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.Complete.UncompletedCrystalline
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open Masullo.ADIV.PrimeComparison
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "HH" => CommRingCat.of Habiro
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "U" => universal
local notation "forgetA" => algebraToDerived HH
local notation "valA" X:max => HomotopyCategory.mk (algebraOf U X)
local notation "res" f:max => homMk (algebraMapOf U f)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q)


/-- The projection from alternating cochains to the normalized complex. -/
@[expose] def normalizeArrow (X : Nerve) :
    (affineCochains Habiro).obj X ⟶ (EInfinity.normalization Habiro).obj X :=
  (RelativeTotal.projection Habiro).app ((RelativeAlgebra.modules Habiro).obj X) ≫
    (normalizedCoordinates Habiro).hom.app X

theorem normalizeArrow_quasiIso (X : Nerve) : QuasiIso (normalizeArrow X) := by
  exact quasiIso_comp _ _ (hφ := RelativeTotal.projection_quasiIso
    ((RelativeAlgebra.modules Habiro).obj X)) (hφ' := inferInstanceAs
      (QuasiIso ((normalizedCoordinates Habiro).hom.app X)))

theorem normalizeArrow_natural {X Y : Nerve} (f : X ⟶ Y) :
    (affineCochains Habiro).map f ≫ normalizeArrow Y =
      normalizeArrow X ≫ (EInfinity.normalization Habiro).map f := by
  have h := (RelativeTotal.projection Habiro).naturality ((RelativeAlgebra.modules Habiro).map f)
  have h' := (normalizedCoordinates Habiro).hom.naturality f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

/-- The complex underlying the coherent algebra, in alternating coordinates. -/
def barIso (X : Nerve) : Q.obj (CosimplicialCup.A X) ≅ (forgetA).obj (valA X) :=
  let h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((quasiIso_extendMap_iff (normalizeArrow X) upN).mpr (normalizeArrow_quasiIso X))
  @asIso _ _ _ _ _ h ≪≫ ((U).comparison HabiroFamily.normalization).symm.app X

theorem barIso_hom (X : Nerve) :
    (barIso X).hom = (Qℕ).map (normalizeArrow X) ≫
      ((U).comparison HabiroFamily.normalization).inv.app X := (rfl)

theorem barIso_natural {X Y : Nerve} (f : X ⟶ Y) :
    (barIso X).hom ≫ (forgetA).map (res f) = Q.map (Amap f) ≫ (barIso Y).hom := by
  erw [barIso_hom, barIso_hom, Category.assoc]
  have h := ((U).comparison HabiroFamily.normalization).inv.naturality f
  have e := congrArg (Qℕ).map (normalizeArrow_natural f)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)))

theorem edge_of_iso {X Y : Nerve} (f : X ⟶ Y) (hf : IsIso (Q.map (Amap f))) :
    (algebraMapOf U f).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras HH).property
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have hm : IsIso ((forgetA).map (res f)) := by
    refine (isIso_comp_left_iff (barIso X).hom _).mp ?_
    rw [barIso_natural]
    exact IsIso.comp_isIso' hf (barIso Y).isIso_hom
  exact @isIso_of_reflects_iso _ _ _ _ _ _ (res f) (algebraToDerived HH)
    hm (algebraToDerived_reflectsIsomorphisms HH)

end Masullo.Complete.EInfinity.HabiroFamily
