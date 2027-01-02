module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Realization

/-!
# Finite realizations of a tower of algebras

Paper: Complete II.3.8.2.1, pp. 208–209. Realize a row of algebras in a
coherent tower and identify the restrictions and the limit projections.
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
local notation "A" => underlying ℕᵒᵖ (ModuleCat R : Type 2)

variable {T : ℕᵒᵖ ⥤ I ⥤ ModuleCat.{0} R} (J : InjectiveResolution T)
  {D E : I ⥤ CommAlgCat.{0} R} {i j : ℕᵒᵖ}

/-- Realize the algebra of a row using the given identification of
its modules with the corresponding row of the coherent tower. -/
@[expose] def row (e : (D ⋙ W) ≅ T.obj i) (K : InjectiveResolution (D ⋙ W))
    (H : InjectiveResolution (T.obj i)) :
    (raise R).obj ((U).obj (.mk (derivedAlgebra (strings D)))) ≅
      ((A).obj (coherentSections J)).obj i :=
  realization D K ≪≫ resolvedIso (F) e K H ≪≫ (towerValueLevelIso (F) i J H).symm

/-- A compatible restriction of algebras realizes the transition map. -/
theorem row_transition (t : i ⟶ j) (a : D ⟶ E)
    (e : (D ⋙ W) ≅ T.obj i) (d : (E ⋙ W) ≅ T.obj j)
    (w : Functor.whiskerRight a (W) ≫ d.hom = e.hom ≫ T.map t)
    (K : InjectiveResolution (D ⋙ W)) (H : InjectiveResolution (T.obj i))
    (L : InjectiveResolution (E ⋙ W)) (G : InjectiveResolution (T.obj j)) :
    (raise R).map ((U).map (homMk (derivedMap ((rep).map a)))) ≫ (row J d L G).hom =
      (row J e K H).hom ≫ ((A).obj (coherentSections J)).map t := by
  have hs : resolvedMap (F) (Functor.whiskerRight a (W)) K L ≫ resolvedMap (F) d.hom L G =
      resolvedMap (F) e.hom K H ≫ resolvedMap (F) (T.map t) H G := by
    rw [resolvedMap_comp, resolvedMap_comp, w]
  exact ((CommSq.mk (realization_map a K L)).vert_comp ((CommSq.mk hs).vert_comp
    (CommSq.mk (towerValueLevelIso_transition (F) t J H G)).vert_inv)).w

/-- Projection from the limit realizes the specified coherent cone leg. -/
theorem row_leg (n : ℕ) (a : D ⟶ E) (d : (E ⋙ W) ≅ T.obj (op n))
    (b : (Functor.const ℕᵒᵖ).obj (D ⋙ W) ⟶ T)
    (hb : (ShortComplex.mk _ _ (constant_zero b)).ShortExact)
    (w : Functor.whiskerRight a (W) ≫ d.hom = b.app (op n))
    (K : InjectiveResolution (D ⋙ W))
    (L : InjectiveResolution (E ⋙ W)) (G : InjectiveResolution (T.obj (op n))) :
    (raise R).map ((U).map (homMk (derivedMap ((rep).map a)))) ≫ (row J d L G).hom =
      (realization D K).hom ≫ (derivedLimitComparison (F) b hb K J).hom ≫
        towerLimitLeg (op n) (coherentPlus J) := by
  have hs : resolvedMap (F) (Functor.whiskerRight a (W)) K L ≫ resolvedMap (F) d.hom L G =
      (derivedLimitComparison (F) b hb K J).hom ≫ towerLimitLeg (op n) (coherentPlus J) ≫
        (towerValueLevelIso (F) (op n) J G).hom := by
    exact (resolvedMap_comp _ _ _ _ _ _).trans
      ((congrArg (fun g => resolvedMap (F) g K G) w).trans
        (derivedLimitComparison_level (F) b hb K J n G).symm)
  have h := (Category.assoc (resolvedMap (F) (Functor.whiskerRight a (W)) K L)
    (resolvedMap (F) d.hom L G) (towerValueLevelIso (F) (op n) J G).inv).symm.trans
      ((towerValueLevelIso (F) (op n) J G).comp_inv_eq.mpr
        (hs.trans (Category.assoc _ _ _).symm))
  have he := ((CommSq.mk (realization_map a K L)).vert_comp (CommSq.mk h)).w
  exact he.trans (Category.assoc _ _ _)

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
