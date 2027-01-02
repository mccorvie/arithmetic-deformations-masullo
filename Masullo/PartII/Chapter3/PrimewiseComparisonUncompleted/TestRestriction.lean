module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TestCategoryBridge

/-!
# Restriction on sections of the prismatic site

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. The map on test strings
computes pullback on the actual flat-site cohomology.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : Normalization G) (p : Nat.Primes) [Fact p.val.Prime]
local notation "P₀" => completedBP p N
local notation "B" => CompletedBase G p
local notation "R(" F ")" => deltaRings P₀ (adamsOver p N F)
local notation "TC" => total B
variable (v : adamsOver p N g ⟶ adamsOver p N f)

/-- Pull back an algebra cochain on the pointed tests by precomposition. -/
@[expose] def restriction : replacement (R(f)) ⟶ replacement (R(g)) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ (onPoints (pointMap v)).op)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem restriction_roos :
    (roosToTotalComplexIso f N p).hom ≫
        (AlgebraicTopology.alternatingCofaceMapComplex _).map
          (Functor.whiskerRight (restriction f g N p v)
            (forget₂ (CommAlgCat.{u + 1} B) (AlgCat.{u + 1} B) ⋙
              forget₂ (AlgCat.{u + 1} B) (ModuleCat.{u + 1} B))) =
      sectionMapC P₀ v ≫ (roosToTotalComplexIso g N p).hom := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem map_square {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {a b c d : C} {i : a ⟶ b} {j : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d}
    (h : i ≫ j = k ≫ l) :
    L.map i ≫ L.map j = L.map k ≫ L.map l := by
  rw [← L.map_comp, h, L.map_comp]

theorem restriction_total :
    (roosToTotalIso f N p).hom ≫ (TC).map (restriction f g N p v) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap (sectionMapC P₀ v)
        ComplexShape.embeddingUpNat) ≫ (roosToTotalIso g N p).hom :=
  map_square (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u+1} B) ⋙ DerivedCategory.Q)
    (restriction_roos f g N p v)

/-- Read the complex on the opposite of the flat site as actual prismatic cohomology. -/
@[expose] def toDelta : (TC).obj (replacement (R(f))) ≅ RGammaDelta P₀ (adamsOver p N f) :=
  (roosToTotalIso f N p).symm ≪≫ roosToDelta P₀ (adamsOver p N f)

/-- The pullback on totalizations is the geometric pullback. -/
theorem restriction_delta :
    (TC).map (restriction f g N p v) ≫ (toDelta g N p).hom =
      (toDelta f N p).hom ≫ deltaPullback P₀ v := by
  apply (cancel_epi (roosToTotalIso f N p).hom).mp
  erw [← Category.assoc, restriction_total, toDelta, toDelta, Iso.trans_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, roosToDelta_natural]
  rfl

end Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback
