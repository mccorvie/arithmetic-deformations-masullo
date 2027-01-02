module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_StrictSite
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_RestrictionDetection
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Algebras

/-!
# From completed site cochains to the affine algebra

Paper: Complete I.3.5.1.1, p. 98. Use the strict site comparison and all its scalar-extended quotients.
Both arrows to the common target are equivalences of derived algebras.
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


local notation "H₀" => algebraMap S Habiro h
local notation "HN" => (SimplexCategory ⥤ (CommAlgCat Habiro : Type 1))


open Masullo.ADII.Site.ChartLabels Masullo.Foundations Masullo.ADII.Hab.TaylorNatural
open Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open Masullo.ADII.Hab.PrimePower.SiteProduct
open Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Scholze.RelativeTotal

local notation "X(" R ")" => smoothSpec.obj (op R)
local notation "D(" R ")" => siteNerve X(R)
local notation "B(" R ")" => Hab.common habiroData R
local notation "C" => Affine.commonFunctor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "AA(" R ")" => extendedLimit D(R)
variable (R : SmoothZ)

/-- The projection to the whole affine, before reduction. -/
def strictAffine : D(R) ⟶ B(R) := (strictSite R).choose

theorem strictAffine_marked :
    Q.map (Amap (strictAffine R)) = (siteCochains X(R)).hom ≫ (affineIso R).hom :=
  (strictSite R).choose_spec.2

theorem strictAffine_quasiIso : QuasiIso (Amap (strictAffine R)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (strictSite R).choose_spec.1

theorem habiro_regular (a : SimplexCategory) :
    IsSMulRegular ((B(R)).obj a) H₀ :=
  (algebra_reduction R a).left

/-- The algebra arrow into the same limit that computes qΩ. -/
@[expose] def siteToLimit : AA(R) ⟶ completed hs ((C).obj R) :=
  extendedLimitMap (strictAffine R) ≫ (comparisonLimit R).hom

theorem siteToLimit_equivalence : (arrow (siteToLimit R)).IsEquivalence := by
  apply edge_of_iso
  have hf := extendedLimit_quasiIso (strictAffine R)
    (HabiroFamily.taylorMap_quasiIso (HabiroFamily.siteNerve_regular X(R))
      (habiro_regular R) _ (strictAffine_quasiIso R))
  have e : Q.map (Amap (siteToLimit R)) =
      Q.map (Amap (extendedLimitMap (strictAffine R))) ≫ Q.map (Amap (comparisonLimit R).hom) :=
    (AC ⋙ Q).map_comp _ _
  rw [e]
  exact IsIso.comp_isIso' ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf)
    (inferInstanceAs (IsIso ((AC ⋙ Q).map (comparisonLimit R).hom)))

theorem siteToLimit_unit :
    extendedUnit D(R) ≫ (W).map (siteToLimit R) =
      strictAffine R ≫ taylorAlgebra R ≫ (W).map (unit hs ((C).obj R)) := by
  have e := (W).map_comp (extendedLimitMap (strictAffine R)) (comparisonLimit R).hom
  erw [siteToLimit, e, ← Category.assoc, extendedUnit_natural, Category.assoc,
    comparisonLimit_unit]
  rfl

theorem siteToLimit_projection (n : ℕᵒᵖ) :
    siteToLimit R ≫ limit.π (tower hs ((C).obj R)) n =
      limit.π (extendTower D(R)) n ≫
        (extendTowerMap (strictAffine R)).app n ≫ (comparisonTower R).hom.app n := by
  have e : extendedLimitMap (strictAffine R) ≫ limit.π (extendTower B(R)) n =
      limit.π (extendTower D(R)) n ≫ (extendTowerMap (strictAffine R)).app n :=
    limMap_π (extendTowerMap (strictAffine R)) n
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (extendedLimitMap (strictAffine R) ≫ ·)
    (comparisonLimit_projection R n)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (comparisonTower R).hom.app n) e).trans (Category.assoc _ _ _))

end Masullo.Complete.EInfinity.AbsoluteTaylor
