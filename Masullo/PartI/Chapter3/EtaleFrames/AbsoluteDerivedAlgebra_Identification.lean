module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Family

/-!
# Identifying the actual tower of derived base changes

Paper: Complete I.3.5.1.1, p. 98. The canonical map from Habiro
cohomology to the restricted completed diagram induces an isomorphism
at all the derived quotients. The construction is natural for every
homomorphism of smooth rings.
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


variable (Y : SmoothZ)

/-- The alternating model restricted to the Habiro ring, identified
with Taylor completion by the comparison already defining q-Omega. -/
def restrictedIso : K(Y) ≅ taylorCompletionFunctor.obj ((CH).obj Y) :=
  (R₀).mapDerivedCategoryFactors.symm.app (A ((C).obj Y)) ≪≫
    (Res).mapIso (affineCochainIso Y) ≪≫ qOmegaSh_restrict_iso.app Y

theorem restrictedIso_natural {Y Z : SmoothZ} (f : Y ⟶ Z) :
    Q.map ((RC).map (Amap ((C).map f))) ≫ (restrictedIso Z).hom =
      (restrictedIso Y).hom ≫ taylorCompletionFunctor.map ((CH).map f) := by
  have h := (R₀).mapDerivedCategoryFactors.inv.naturality (Amap ((C).map f))
  have h' := qOmegaSh_restrict_iso.hom.naturality f
  dsimp only [restrictedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc ((Res).map _),
    ← Functor.map_comp, affineCochainIso_natural, Functor.map_comp, Category.assoc, h']
  simp only [Category.assoc]
  rfl

/-- Canonical map into the restricted affine Taylor cochains. -/
def toAbsolute : (CH).obj Y ⟶ K(Y) :=
  taylorCompletionUnit.app ((CH).obj Y) ≫ (restrictedIso Y).inv

theorem toAbsolute_natural {Y Z : SmoothZ} (f : Y ⟶ Z) :
    (CH).map f ≫ toAbsolute Z =
      toAbsolute Y ≫ Q.map ((RC).map (Amap ((C).map f))) := by
  apply (cancel_mono (restrictedIso Z).hom).mp
  rw [toAbsolute, toAbsolute]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, restrictedIso_natural,
    Iso.inv_hom_id_assoc]
  exact taylorCompletionUnit.naturality ((CH).map f)

theorem toAbsolute_tower : IsIso (taylorTower.map (toAbsolute Y)) := by
  have := HabiroFamily.taylorTower_unit ((CH).obj Y)
  erw [toAbsolute, Functor.map_comp]
  infer_instance

/-- The derived quotient diagram of the given Habiro complex is the
underlying tower of the quotient algebras over the completed base. -/
def habiroPowers : taylorTower.obj ((CH).obj Y) ≅ powers ((C).obj Y) :=
  @asIso _ _ _ _ _ (toAbsolute_tower Y) ≪≫ powersIso (common_h Y)

theorem habiroPowers_hom (n : ℕᵒᵖ) :
    (habiroPowers Y).hom.app n =
      (taylorTower.map (toAbsolute Y)).app n ≫ (powersIso (common_h Y)).hom.app n := (rfl)

theorem habiroPowers_natural {Y Z : SmoothZ} (f : Y ⟶ Z) (n : ℕᵒᵖ) :
    (taylorTower.map ((CH).map f)).app n ≫ (habiroPowers Z).hom.app n =
      (habiroPowers Y).hom.app n ≫ Q.map ((RC).map (Amap ((changeTower hs ((C).map f)).app n))) := by
  have h := congrArg taylorTower.map (toAbsolute_natural f)
  rw [Functor.map_comp, Functor.map_comp] at h
  have ht := NatTrans.congr_app h n
  rw [NatTrans.comp_app, NatTrans.comp_app] at ht
  rw [habiroPowers_hom, habiroPowers_hom, ← Category.assoc, ht,
    Category.assoc, powersIso_natural (common_h Y) (common_h Z)]
  exact (Category.assoc _ _ _).symm

/-- In the derived quotient diagram the distinguished maps out of
Habiro cohomology correspond to the actual reductions of cochains.
Both unit identifications use the right derived tensor unitor. -/
theorem habiroPowers_unit (n : ℕᵒᵖ) :
    ((τ).obj ((CH).obj Y)).map ((ι₀).map (PrincipalTensor.quotient (power n.unop))) ≫
      (habiroPowers Y).hom.app n =
      ((τ).map (toAbsolute Y)).app ((ι₀).obj H₀) ≫
        (derivedTensorProductRightUnitorIso K(Y)).hom ≫
          Q.map ((RC).map (Amap ((reductions hs ((C).obj Y)).π.app n))) := by
  have h := ((τ).map (toAbsolute Y)).naturality
    ((ι₀).map (PrincipalTensor.quotient (power n.unop)))
  erw [habiroPowers_hom, ← Category.assoc, h, Category.assoc, powersIso_unit]
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor
