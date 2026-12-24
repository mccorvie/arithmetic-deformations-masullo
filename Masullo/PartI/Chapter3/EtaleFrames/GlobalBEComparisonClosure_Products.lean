module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra

/-! # Singleton and alternating coordinates for the site product

The two Moore inclusions used for the realization agree on cochains.
Transport through the singleton and through the site resolution reduces
the product comparison to the map from cells to alternating cochains.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
section Singleton
open CategoryTheory MonoidalCategory HomologicalComplex Equiv
open Masullo.ADII.Higher BarrattEccles InjectionBar
open scoped Mixed TensorProduct
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle RealizationBE
open scoped Simplicial DoldKan
variable {R : CommRingCat.{0}} (A : ChainAlgebra R)

theorem singletonToRealization_eq :
    singletonToRealization A = RealizationBE.singleton A := by
  let X := replacement A
  have h : (PInftyToNormalizedMooreComplex X).f 0 =
      (Subobject.underlyingIso (𝟙 (X _⦋0⦌))).inv := by
    apply (cancel_mono (Subobject.mk (𝟙 (X _⦋0⦌))).arrow).mp
    rw [Subobject.underlyingIso_arrow]
    change (PInftyToNormalizedMooreComplex X).f 0 ≫ (inclusionOfMooreComplexMap X).f 0 = _
    erw [← comp_f, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    rfl
  ext1 p
  erw [singletonToRealization_f, RealizationBE.singleton, comp_f, includeZero_f, h]
  rfl

local notation "pt" => FintypeCat.of (Fin 1)

theorem singletonToRealization_product (p q : ℤ)
    (x : (A.level pt).homology p) (y : (A.level pt).homology q) :
    homologyMap (singletonToRealization A) (p+q) (External.singletonProduct A p q x y) =
      (realizationBEAlgebra A).product p q
        (homologyMap (singletonToRealization A) p x) (homologyMap (singletonToRealization A) q y) := by
  rw [singletonToRealization_eq]
  exact singleton_product _ _ _ _ _

theorem singletonToRealization_unit :
    homologyMap (singletonToRealization A) 0 (External.singletonUnit A) = (realizationBEAlgebra A).unit := by
  rw [singletonToRealization_eq]
  exact singleton_unit A

theorem singletonToRealization_obstruction (hu : A.unit ≠ 0)
    (B : CosimplicialObject (CommAlgCat.{0} R)) (f : (totalization R).obj B ⟶ A.level pt) :
    ¬ PreservesVertices B (realizationBEAlgebra A) (f ≫ singletonToRealization A) := by
  rw [singletonToRealization_eq]
  exact not_preservesVertices A hu B f

end Singleton

open CategoryTheory HomologicalComplex
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Affine Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.SiteMultiplication
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "H[" p "]" => DerivedCategory.homologyFunctor ModH p
local notation "F[" p "]" => DerivedCategory.homologyFunctorFactors ModH p
local notation "pt" => FintypeCat.of (Fin 1)

section Products
variable (Y : Descent.smoothSchemes.FullSubcategory)
local notation "B" => siteNerve Y

/-- Map a singleton class to the alternating cochains of the site nerve. -/
@[expose] def siteAlternatingClass (p : ℤ) :
    ((siteAlg Y).level pt).homology p ⟶ H[p].obj (Q.obj (A B)) :=
  homologyMap ((RelativeAlgebra.toAlternating Habiro).app B) p ≫ F[p].inv.app _

/-- The corresponding coordinate of an arbitrary realization class on the site. -/
@[expose] def siteRealizedClass (p : ℤ) :
    (siteBEAlgebra Y).X.homology p ⟶ H[p].obj (DerivedCategory.Plus.ι.obj (cohomology Y)) :=
  ((singletonBEGraded (siteAlg Y)).iso p).inv ≫ siteAlternatingClass Y p ≫
    H[p].map (siteCochains Y).hom

theorem siteRealizedClass_singleton (p : ℤ) (x : ((siteAlg Y).level pt).homology p) :
    siteRealizedClass Y p (homologyMap (singletonToRealization (siteAlg Y)) p x) =
      H[p].map (siteCochains Y).hom (siteAlternatingClass Y p x) := by
  rw [singletonToRealization_eq]
  let i := (singletonBEGraded (siteAlg Y)).iso p
  change (i.inv ≫ _ ≫ _) (i.hom x) = _
  erw [← ModuleCat.comp_apply, Iso.hom_inv_id_assoc, ModuleCat.comp_apply]

private theorem siteCup :
    PreservesCup (siteCochains Y).hom (cupD B) (μsite Y) := by
  have h : Respects (siteCochains Y).inv (μsite Y) (ηsite Y) (cupD B) (unitD B) := by
    unfold Respects PreservesCup μsite ηsite SiteMultiplication.product
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, and_self]
  exact (Respects.symm (siteCochains Y).symm h).1

private theorem siteProduct_test (p q : ℤ) (x : ((siteAlg Y).level pt).homology p) (y : ((siteAlg Y).level pt).homology q) :
    let f := singletonToRealization (siteAlg Y)
    siteRealizedClass Y (p+q) ((siteBEAlgebra Y).product p q
        (homologyMap f p x) (homologyMap f q y)) =
      cupH (μsite Y) p q (siteRealizedClass Y p (homologyMap f p x))
        (siteRealizedClass Y q (homologyMap f q y)) ↔
    siteAlternatingClass Y (p+q) (External.singletonProduct (siteAlg Y) p q x y) =
      cupH (cupD B) p q (siteAlternatingClass Y p x) (siteAlternatingClass Y q y) := by
  intro f
  erw [← singletonToRealization_product, siteRealizedClass_singleton, siteRealizedClass_singleton,
    siteRealizedClass_singleton, ← cupH_map (siteCup Y)]
  exact (ConcreteCategory.bijective_of_isIso (H[p+q].map (siteCochains Y).hom)).injective.eq_iff

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Checking the specified site cup on
all realization classes is equivalent to checking the singleton product on
the alternating comparison. This statement tests both directions. -/
theorem siteProduct_iff (p q : ℤ) :
    (∀ (x : (siteBEAlgebra Y).X.homology p) (y : (siteBEAlgebra Y).X.homology q),
      siteRealizedClass Y (p+q) ((siteBEAlgebra Y).product p q x y) =
        cupH (μsite Y) p q (siteRealizedClass Y p x) (siteRealizedClass Y q y)) ↔
    ∀ (x : ((siteAlg Y).level pt).homology p) (y : ((siteAlg Y).level pt).homology q),
      siteAlternatingClass Y (p+q) (External.singletonProduct (siteAlg Y) p q x y) =
        cupH (cupD B) p q (siteAlternatingClass Y p x) (siteAlternatingClass Y q y) := by
  refine ⟨fun h x y => (siteProduct_test Y p q x y).mp (h _ _), ?_⟩
  intro h x y
  have surj (n : ℤ) : Function.Surjective (homologyMap (singletonToRealization (siteAlg Y)) n) := by
    rw [singletonToRealization_eq]
    exact (ConcreteCategory.bijective_of_isIso ((singletonBEGraded (siteAlg Y)).iso n).hom).surjective
  obtain ⟨x, rfl⟩ := surj p x
  obtain ⟨y, rfl⟩ := surj q y
  exact (siteProduct_test Y p q x y).mpr (h x y)

end Products
end Masullo.Complete.EInfinity
