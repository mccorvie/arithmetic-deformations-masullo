module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Total

/-!
# From algebra-valued cones to coherent towers of modules

Paper: Complete II.3.8.2.1, p. 208. Compare the small string totalization
with a resolution in the module universe of the site. All comparison
squares are natural for diagram maps before taking individual projections.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open CrystallineTower.Marked CrystallineTower.Coherent
open Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.SmallModel CrystallineCoefficientAlgebras
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] uliftCategory
attribute [local instance] HasDerivedCategory.standard

variable {R I : Type} [CommRing R] [SmallCategory I]
local notation "U" => algebraToDerived (CommRingCat.of R)
local notation "W" => CechCochains.forgetMod R
local notation "F" => largeLimit I R
local notation "rep" => smallReplacement I R

section Resolution

variable {D E : I ⥤ CommAlgCat.{0} R}

/-- Totalize in the small universe, then apply the universe lift and
identify the result with the resolution used by coherent towers. -/
@[expose] def realization (D : I ⥤ CommAlgCat.{0} R) (K : InjectiveResolution (D ⋙ W)) :
    (raise R).obj ((U).obj (.mk (derivedAlgebra (strings D)))) ≅ resolved (F) K :=
  (raise R).mapIso (derivedUnderlying (strings D)) ≪≫ totalSections D K ≪≫ (largeLimitIso K).symm

/-- Restricting the coefficients gives the actual resolved map of sections. -/
theorem realization_map (a : D ⟶ E) (K : InjectiveResolution (D ⋙ W))
    (L : InjectiveResolution (E ⋙ W)) :
    (raise R).map ((U).map (homMk (derivedMap ((rep).map a)))) ≫ (realization E L).hom =
      (realization D K).hom ≫ resolvedMap (F) (Functor.whiskerRight a (W)) K L := by
  let x := extension (Functor.whiskerRight a (W)) K L
  exact (((raise R).map_commSq (CommSq.mk (derivedUnderlying_natural ((rep).map a)))).vert_comp
    ((CommSq.mk (totalSections_natural a x)).vert_comp
      (CommSq.mk (largeLimitIso_natural x)).vert_inv)).w

end Resolution

section Limit

variable {X Y : I ⥤ ModuleCat.{0} R} {T : ℕᵒᵖ ⥤ I ⥤ ModuleCat.{0} R}
  (a : (Functor.const ℕᵒᵖ).obj X ⟶ T) (b : (Functor.const ℕᵒᵖ).obj Y ⟶ T)

/-- Changing the vertex by a map of entire cones agrees with the
derived comparison, even before evaluation at a single precision. -/
theorem limit_change (ha : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (hb : (ShortComplex.mk _ _ (constant_zero b)).ShortExact)
    (g : X ⟶ Y) (h : (Functor.const ℕᵒᵖ).map g ≫ b = a)
    (K : InjectiveResolution X) (L : InjectiveResolution Y) (J : InjectiveResolution T) :
    resolvedMap (F) g K L ≫ (derivedLimitComparison (F) b hb L J).hom =
      (derivedLimitComparison (F) a ha K J).hom := by
  have hid : towerValuePlusMap (F) (𝟙 T) J J = 𝟙 _ := by
    apply Plus.ι.map_injective
    rw [towerValuePlusMap_eq, CategoryTheory.Functor.map_id]
    exact resolvedMap_id _ _
  have w := derivedLimitComparison_natural (F) a b ha hb g (𝟙 T)
    ((Category.comp_id _).trans h.symm) K J L J
  rw [hid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at w
  exact w.symm

end Limit

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
