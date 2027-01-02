module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsQuasiIso
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechInvariance_Detect

/-!
# Naturality of the comparison from cone points

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison with coherent
strings is natural at the level of complexes, before passage to the derived category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))

open RowLimit

variable {X Y : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (φ : X ⟶ Y)

theorem preserves_above (m : ℤ) (x : (System.ofFunctor X).total m)
    (h : Above X m x) : Above Y m (((System.limMap (System.homOfNatTrans φ)).f m).hom x) := by
  intro d hd k κ j S
  rw [System.limMap_f, System.mapHom_val, h d hd]
  exact map_zero _

theorem cone_natural (C : Cone X) (D : Cone Y) (f : C.pt ⟶ D.pt)
    (e : ∀ j, f ≫ D.π.app j = C.π.app j ≫ φ.app j) :
    f ≫ coneMap Y D = coneMap X C ≫ System.limMap (System.homOfNatTrans φ) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  apply eval_ext Y
  · change Above Y m (((coneMap Y D).f m).hom ((f.f m).hom x))
    rw [coneMap_f, coneLinear_apply]
    exact vertices_above _ _
  · refine preserves_above φ m (((coneMap X C).f m).hom x) ?_
    rw [coneMap_f, coneLinear_apply]
    exact vertices_above _ _
  · intro j
    have w : (f ≫ coneMap Y D) ≫ (System.ofFunctor Y).evalAt j =
        (coneMap X C ≫ System.limMap (System.homOfNatTrans φ)) ≫
          (System.ofFunctor Y).evalAt j := by
      rw [Category.assoc, Category.assoc, System.limMap_evalAt, coneMap_eval,
        ← Category.assoc, coneMap_eval]
      exact e j
    exact ConcreteCategory.congr_hom (congrArg (fun z => z.f m) w) x

end Detection

end Masullo.Complete.EInfinity.Holim
