module

public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalCohomologyFunctor_Limit
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent
public import Masullo.PartI.Chapter2.Crystals.RawChartProjection

import Masullo.PartI.Chapter3.CompletedCrystals.CrystalCohomologyFunctor_Imports

/-!
# Cohomology with completed crystal coefficients

Complete, Proposition I.3.4.3.1, pp. 97–98. Pass to the sheaves on the entire
site before deriving the inverse limit. At the unit the affine quotient
comparison and acyclicity identify this construction with the completed
structure sheaf. The scheme maps at the unit are induced by the joint
site restrictions.

The h-completion in this proposition cannot be omitted, as shown by
`crystalCohomologyUnit_not_raw`.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.CrystallineSite
  CrystallineSite.PairedSite MonoidalCategory
open Masullo.ADII.Site (finiteCartesian)
attribute [local instance] HasDerivedCategory.standard
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "D" => DerivedCategory ModH
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "ι₊" => DerivedCategory.Plus.ι

local notation "Sh(" X ")" => Sheaf (topology X) ModH
local notation "Tw(" X ")" => ℕᵒᵖ ⥤ Sh(X)
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace CrystalTower

section
variable {C : Type*} [Category.{0} C] (F : Cᵒᵖ ⥤ CommAlgCat.{0} Habiro)
local notation "A" => powerRings F
local notation "ModA" => PresheafOfModulesOfCommRing (A)

private def scalars (i : (C × ℕ+)ᵒᵖ) : Habiro →+* (A).obj i :=
  algebraMap Habiro (F.obj (op i.unop.1) ⧸ powerIdeal _ i.unop.2.val)

private theorem scalars_map {i j : (C × ℕ+)ᵒᵖ} (f : i ⟶ j) (r : Habiro) :
    (A).map f (scalars F i r) = scalars F j r :=
  (powerMap (F.map f.unop.1.op)
    (show j.unop.2.val ≤ i.unop.2.val from leOfHom f.unop.2)).commutes r

private def values (M : ModA) : (C × ℕ+)ᵒᵖ ⥤ ModH where
  obj i := (ModuleCat.restrictScalars (scalars F i)).obj (M.obj i)
  map {i j} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (scalars F i)).obj (M.obj i))
    (Y := (ModuleCat.restrictScalars (scalars F j)).obj (M.obj j))
    { toFun := fun x => show M.obj j from M.map f x
      map_add' := fun _ _ => map_add (M.map f).hom _ _
      map_smul' := fun r x => (M.map_smul f (scalars F i r) x).trans
        (congrArg (fun a : (A).obj j => a • (show M.obj j from M.map f x))
          (scalars_map F f r)) }
  map_id i := ModuleCat.hom_ext (LinearMap.ext (M.map_id_apply i))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (M.map_comp_apply f g))

private def valuesMap {M N : ModA} (g : M ⟶ N) : values F M ⟶ values F N where
  app i := (ModuleCat.restrictScalars (scalars F i)).map (g.app i)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext (PresheafOfModules.naturality_apply g f))

end

section

variable (Y : SmSch)
local notation "F" => structureAlgebras Y

private def level (M : SiteBundlesModPowers Y) (s : ℕ+) : Sh(Y) where
  obj := (CategoryTheory.Prod.sectL (CrisQ Y) s).op ⋙ values F M.obj
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp (topology Y) _ (forget₂ ModH AddCommGrpCat.{0})
    exact bundleAtPower_isSheaf Y s M

private def reduce (M : SiteBundlesModPowers Y) {s t : ℕ+} (u : t ⟶ s) :
    level Y M s ⟶ level Y M t where
  hom :=
    { app W := (values F M.obj).map (CategoryTheory.Prod.mkHom (𝟙 W.unop) u).op
      naturality := fun V W g => by
        let D₀ := values F M.obj
        let a := (CategoryTheory.Prod.mkHom g.unop (𝟙 s)).op
        let b := (CategoryTheory.Prod.mkHom (𝟙 W.unop) u).op
        let c := (CategoryTheory.Prod.mkHom (𝟙 V.unop) u).op
        let d := (CategoryTheory.Prod.mkHom g.unop (𝟙 t)).op
        have he : a ≫ b = c ≫ d := Quiver.Hom.unop_inj
          (CategoryTheory.Prod.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
            (Subsingleton.elim _ _))
        exact (D₀.map_comp a b).symm.trans ((congrArg D₀.map he).trans (D₀.map_comp c d)) }

private def power (n : ℕᵒᵖ) : ℕ+ := ⟨n.unop + 1, Nat.succ_pos _⟩

private def exponentMap {n m : ℕᵒᵖ} (u : n ⟶ m) : power m ⟶ power n :=
  homOfLE (Nat.succ_le_succ (leOfHom u.unop))

private def tower (M : SiteBundlesModPowers Y) : Tw(Y) where
  obj n := level Y M (power n)
  map u := reduce Y M (exponentMap u)
  map_id n := Sheaf.hom_ext (NatTrans.ext (funext fun W =>
    (values F M.obj).map_id (op (W.unop, power n))))
  map_comp {n m l} u v := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ?_))
    let a := (CategoryTheory.Prod.mkHom (𝟙 W.unop) (exponentMap u)).op
    let b := (CategoryTheory.Prod.mkHom (𝟙 W.unop) (exponentMap v)).op
    have e : (CategoryTheory.Prod.mkHom (𝟙 W.unop) (exponentMap (u ≫ v))).op = a ≫ b :=
      Quiver.Hom.unop_inj (CategoryTheory.Prod.hom_ext (Category.id_comp _).symm
        (Subsingleton.elim _ _))
    exact (congrArg (values F M.obj).map e).trans ((values F M.obj).map_comp a b)

/-- Paper: Complete §I.3.4.2, p. 92. The compatible sheaves on all étale
objects of the site, with term n at exponent n + 1. -/
def siteTower : SiteBundlesModPowers Y ⥤ Tw(Y) where
  obj M := tower Y M
  map g :=
    { app n := ⟨Functor.whiskerLeft (CategoryTheory.Prod.sectL (CrisQ Y) (power n)).op
        (valuesMap F g.hom)⟩
      naturality := fun _ _ u => Sheaf.hom_ext (NatTrans.ext (funext fun W =>
        (valuesMap F g.hom).naturality (CategoryTheory.Prod.mkHom (𝟙 W.unop) (exponentMap u)).op)) }
  map_id _ := NatTrans.ext (funext fun _ => Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl)))
  map_comp _ _ := NatTrans.ext (funext fun _ => Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl)))

/-- The actual additive presheaf at n is the given bundle at the positive
power n + 1, including its restrictions on the site. -/
theorem siteTower_level (M : SiteBundlesModPowers Y) (n : ℕ) :
    (((siteTower Y).obj M).obj (op n)).obj ⋙ forget₂ ModH AddCommGrpCat.{0} =
      (bundleAtPower Y ⟨n+1, Nat.succ_pos _⟩ M).obj.presheaf := by rfl

end
end CrystalTower

/-- Paper: Complete §I.3.4.2, p. 92. The system of regular modules on all
whole charts, with the ordinary quotient maps as transitions. -/
@[expose] def unitHatCrys (Y : SmSch) : HatCrys Y := 𝟙_ _

namespace CrystalTower
variable (Y : SmSch)

private def unitToSite :
    (wholeQuot Y).inverse.obj (unitHatCrys Y) ≅ 𝟙_ (SiteBundlesModPowers Y) :=
  let e : (wholeQuot Y).functor.obj (𝟙_ (SiteBundlesModPowers Y)) ≅ unitHatCrys Y :=
    (finiteCartesian (modRings (Masullo.ADII.Site.ChartLabels.etaleRings Y))).isoMk
      ((wholeQuot_underlying Y).app (𝟙_ (SiteBundlesModPowers Y)))
  (wholeQuot Y).inverse.mapIso e.symm ≪≫ (wholeQuot Y).unitIso.symm.app _

private def regularIso (W : CrisQ Y) (s : ℕ+) :
    (values (structureAlgebras Y) (𝟙_ (SiteBundlesModPowers Y)).obj).obj (op (W,s)) ≅
      siteUnitSections Y W s.val :=
  let A := (structureAlgebras Y).obj (op W) ⧸ powerIdeal _ s.val
  let M := (ModuleCat.restrictScalars (algebraMap Habiro A)).obj (ModuleCat.of A A)
  let e : M ≅ ModuleCat.of Habiro A :=
    { hom := ModuleCat.ofHom (X := M) (Y := ModuleCat.of Habiro A)
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => (Algebra.smul_def r (show A from x)).symm }
      inv := ModuleCat.ofHom (Y := M) (X := ModuleCat.of Habiro A)
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => Algebra.smul_def r (show A from x) }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  e

private def unitLevelIso (s : ℕ+) :
    level Y (𝟙_ (SiteBundlesModPowers Y)) s ≅ CrystallineSite.quotientSheaf Y s.val :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun W => regularIso Y W.unop s ≪≫ siteUnitLevel Y W.unop s.val)
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (siteUnitLevel_natural Y f.unop s.val) x)))

private def regularTowerIso :
    (siteTower Y).obj (𝟙_ (SiteBundlesModPowers Y)) ≅
      successor ⋙ CrystallineSite.quotientTower Y :=
  NatIso.ofComponents (fun n => unitLevelIso Y (power n))
    (fun u => Sheaf.hom_ext (NatTrans.ext (funext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom
        (siteUnitLevel_transition Y W.unop (Nat.succ_le_succ (leOfHom u.unop))) x))))

end CrystalTower

open CrystalTower

/-- Paper: Complete §I.3.4.2, p. 92. Extend from the whole thickenings to
all affine étale objects and retain all positive powers of h. -/
@[expose] def crystalSheaves (Y : SmSch) : HatCrys Y ⥤ Tw(Y) :=
  (wholeQuot Y).inverse ⋙ siteTower Y

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The tower of the tensor
unit identifies with the positive tail of the cokernel sheaves. -/
def crystalSheavesUnit (Y : SmSch) :
    (crystalSheaves Y).obj (unitHatCrys Y) ≅
      successor ⋙ CrystallineSite.quotientTower Y :=
  (siteTower Y).mapIso (unitToSite Y) ≪≫ regularTowerIso Y

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Derived global sections
on the crystalline site of the derived inverse limit of the compatible
coefficient sheaves, viewed in the derived category of Habiro modules. -/
@[expose] def crystalCohomology (Y : SmSch) : HatCrys Y ⥤ D :=
  crystalSheaves Y ⋙ CrystalTower.derivedLimit Y ⋙
    ChartSite.derivedGlobalSections Habiro (topology Y) ⋙ DerivedCategory.Plus.ι

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. On the unit this computes
the cohomology of the completed structure sheaf. -/
def crystalCohomologyUnit (Y : SmSch) :
    (crystalCohomology Y).obj (unitHatCrys Y) ≅ (ι₊).obj (completedSiteCohomology Y) :=
  (ChartSite.derivedGlobalSections Habiro (topology Y) ⋙ DerivedCategory.Plus.ι).mapIso
    ((CrystalTower.derivedLimit Y).mapIso (crystalSheavesUnit Y) ≪≫ derivedLimitUnit Y)

section UnitPullback

open RawSitePullback Masullo.Complete.Globalisation
variable {X Y : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The unit pullback
uses the two restrictions of the joint completed sheaf. It does not
require descent for general crystals. -/
def crystalUnitPullback (f : X ⟶ Y) :
    (crystalCohomology Y).obj (unitHatCrys Y) ⟶
      (crystalCohomology X).obj (unitHatCrys X) :=
  (crystalCohomologyUnit Y).hom ≫ (ι₊).map (unitSectionsPull f) ≫ (crystalCohomologyUnit X).inv

theorem crystalUnitPullback_natural (f : X ⟶ Y) :
    crystalUnitPullback f ≫ (crystalCohomologyUnit X).hom =
      (crystalCohomologyUnit Y).hom ≫ (ι₊).map (unitSectionsPull f) := by
  rw [crystalUnitPullback, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map from uncompleted cohomology to the cohomology of the unit. -/
def crystalCompletion (Y : SmSch) :
    (ι₊).obj (cohomology Y) ⟶ (crystalCohomology Y).obj (unitHatCrys Y) :=
  (ι₊).map (completionMap Y) ≫ (crystalCohomologyUnit Y).inv

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Naturality with the
actual uncompleted crystalline pullback, via the completion maps. -/
theorem crystalUnitPullback_raw (f : X ⟶ Y) :
    crystalCompletion Y ≫ crystalUnitPullback f =
      (ι₊).map (rawPB f) ≫ crystalCompletion X := by
  rw [crystalCompletion, crystalUnitPullback, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← (ι₊).map_comp, unit_raw, (ι₊).map_comp, Category.assoc, crystalCompletion]

/-- Cohomology of the unit with its contravariant dependence on the scheme. -/
@[expose] def crystalUnitFunctor : SmSchᵒᵖ ⥤ D where
  obj Y := (crystalCohomology Y.unop).obj (unitHatCrys Y.unop)
  map f := crystalUnitPullback f.unop
  map_id Y := by
    rw [crystalUnitPullback, unop_id, unit_id, (ι₊).map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    rw [unop_comp, crystalUnitPullback, unit_comp, (ι₊).map_comp, crystalUnitPullback,
      crystalUnitPullback]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The uncompleted crystalline cohomology functor with its raw maps. -/
@[expose] def rawCohomologyFunctor : SmSchᵒᵖ ⥤ D where
  obj Y := (ι₊).obj (cohomology Y.unop)
  map f := (ι₊).map (rawPB f.unop)
  map_id _ := by rw [unop_id, rawPB_id, (ι₊).map_id]
  map_comp _ _ := by rw [unop_comp, rawPB_comp, (ι₊).map_comp]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Cohomology of the
completed unit is the derived h-completion of raw crystalline cohomology,
naturally for all maps of smooth schemes. -/
def crystalCohomologyUnitIso :
    crystalUnitFunctor ≅ rawCohomologyFunctor ⋙ taylorCompletionFunctor :=
  NatIso.ofComponents (fun Y => crystalCohomologyUnit Y.unop ≪≫
      completedRawIso Y.unop ≪≫ taylorCompletionFunctor.mapIso (rawIso Y.unop).symm)
    (fun f => by
      dsimp only [crystalUnitFunctor, rawCohomologyFunctor, CategoryTheory.Functor.comp_map,
        Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom]
      rw [← Category.assoc, crystalUnitPullback_natural, Category.assoc, ← Category.assoc
        ((ι₊).map (unitSectionsPull _)), unit_raw_square]
      simp only [Category.assoc]
      rw [← taylorCompletionFunctor.map_comp, ← taylorCompletionFunctor.map_comp,
        ← cancel_mono (taylorCompletionFunctor.map (rawIso _).hom)]
      simp only [Category.assoc, ← taylorCompletionFunctor.map_comp, Iso.inv_hom_id,
        Category.comp_id, raw_square, Iso.inv_hom_id_assoc])

theorem crystalCohomologyUnitIso_completion (Y : SmSch) :
    crystalCompletion Y ≫ crystalCohomologyUnitIso.hom.app (op Y) =
      taylorCompletionUnit.app ((ι₊).obj (cohomology Y)) := by
  change ((ι₊).map (completionMap Y) ≫ (crystalCohomologyUnit Y).inv) ≫
    (crystalCohomologyUnit Y).hom ≫ (completedRawIso Y).hom ≫
      taylorCompletionFunctor.map (rawIso Y).inv = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, completedRawIso_unit,
    Category.assoc, ← taylorCompletionUnit.naturality]
  erw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The map in the
comparison is the completion of the map on sections of any two affine
étale models, with the comparison from Theorem I.2.1.2.1. -/
theorem crystalUnitPullback_sections (f : X ⟶ Y) (M : HyperModel ⊥ (chartRule X))
    (N : HyperModel ⊥ (chartRule Y)) :
    crystalUnitPullback f ≫ crystalCohomologyUnitIso.hom.app (op X) ≫
        taylorCompletionFunctor.map (SiteMultiplication.e X M).hom =
      crystalCohomologyUnitIso.hom.app (op Y) ≫
        taylorCompletionFunctor.map (SiteMultiplication.e Y N).hom ≫
          taylorCompletionFunctor.map (rawSectionsPullback f M N) := by
  have hn : crystalUnitPullback f ≫ crystalCohomologyUnitIso.hom.app (op X) =
      crystalCohomologyUnitIso.hom.app (op Y) ≫ taylorCompletionFunctor.map ((ι₊).map (rawPB f)) :=
    crystalCohomologyUnitIso.hom.naturality f.op
  erw [← Category.assoc, hn, Category.assoc, ← taylorCompletionFunctor.map_comp, rawPB_sections f M N,
    taylorCompletionFunctor.map_comp]
  rfl

end UnitPullback

section CoefficientMaps

open TestPull RawSitePullback
variable {X Y : SmSch} (f : X ⟶ Y)

/-- The unit identification in cohomology for a functor equipped with
a unit isomorphism. -/
@[expose] def cohomologyUnitMap (G : HatCrys Y ⥤ HatCrys X)
    (e : G.obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X)) :
    (crystalCohomology X).obj (G.obj (unitHatCrys Y)) ≅
      (crystalCohomology X).obj (unitHatCrys X) := by
  unfold unitHatCrys
  exact (crystalCohomology X).mapIso e

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The unit pullback with
codomain the cohomology of the actual pulled-back crystal. -/
def crystalCohomologyPullbackUnit (hy : DescentAt Y) :
    (crystalCohomology Y).obj (unitHatCrys Y) ⟶
      (crystalCohomology X).obj ((pullHat f hy).obj (unitHatCrys Y)) :=
  crystalUnitPullback f ≫ (cohomologyUnitMap (pullHat f hy) (pullHatUnit f hy)).inv

theorem crystalCohomologyPullbackUnit_map (hy : DescentAt Y) :
    crystalCohomologyPullbackUnit f hy ≫
      (cohomologyUnitMap (pullHat f hy) (pullHatUnit f hy)).hom = crystalUnitPullback f := by
  rw [crystalCohomologyPullbackUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Both the substitution on the joint unit and the completed map on
cohomology use the same restrictions. -/
theorem crystalCohomologyPullbackUnit_joint (hy : DescentAt Y) :
    JointUnitLaw f (pullJointUnit f hy) ∧
    (ι₊).map (targetRestriction f) ≫ (crystalCohomologyUnit Y).inv ≫
        crystalCohomologyPullbackUnit f hy ≫
        (cohomologyUnitMap (pullHat f hy) (pullHatUnit f hy)).hom ≫
          (crystalCohomologyUnit X).hom =
      (ι₊).map (sourceRestriction f) := by
  refine ⟨pullJointUnit_map f hy, ?_⟩
  erw [← Category.assoc (crystalCohomologyPullbackUnit f hy),
    crystalCohomologyPullbackUnit_map, crystalUnitPullback_natural, Iso.inv_hom_id_assoc,
    ← (ι₊).map_comp, unit_joint]
  rfl

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. On the pulled-back
unit one obtains precisely the derived completion of the raw map. -/
theorem crystalCohomologyPullbackUnit_raw (hy : DescentAt Y) :
    crystalCohomologyPullbackUnit f hy ≫
        (cohomologyUnitMap (pullHat f hy) (pullHatUnit f hy)).hom ≫
        crystalCohomologyUnitIso.hom.app (op X) =
      crystalCohomologyUnitIso.hom.app (op Y) ≫ taylorCompletionFunctor.map ((ι₊).map (rawPB f)) := by
  erw [← Category.assoc, crystalCohomologyPullbackUnit_map]
  exact crystalCohomologyUnitIso.hom.naturality f.op

namespace AffinePull

/-- The cohomological pullback of the unit for any affine target. -/
def crystalCohomologyPullbackUnit [IsAffine Y.obj] :
    (crystalCohomology Y).obj (unitHatCrys Y) ⟶
      (crystalCohomology X).obj ((AffinePull.pullHat f).obj (unitHatCrys Y)) :=
  crystalUnitPullback f ≫ (cohomologyUnitMap (AffinePull.pullHat f) (AffinePull.pullHatUnit f)).inv

theorem crystalCohomologyPullbackUnit_raw [IsAffine Y.obj] :
    crystalCohomologyPullbackUnit f ≫
      (cohomologyUnitMap (AffinePull.pullHat f) (AffinePull.pullHatUnit f)).hom ≫
        crystalCohomologyUnitIso.hom.app (op X) =
      crystalCohomologyUnitIso.hom.app (op Y) ≫ taylorCompletionFunctor.map ((ι₊).map (rawPB f)) := by
  erw [crystalCohomologyPullbackUnit, Category.assoc, Iso.inv_hom_id_assoc]
  exact crystalCohomologyUnitIso.hom.naturality f.op

end AffinePull
end CoefficientMaps

section Distinction

open Masullo.Complete.Globalisation CochainComplex.DerivedExtensionScalars

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

-- As in Globalisation.Topologies, compute the scalar on a K-flat representative.
private theorem fibre_scalar_zero {k : Type} [Field k] (ρ : Habiro →+* k) (L : D) (r : Habiro) (hr : ρ r = 0) :
    (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.map (r • 𝟙 L) = 0 := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let T := derivedExtensionScalarsGeneral.{0, 0, 0} ρ
  have := T.comparison_isIso_of_kFlat P hP
  have hscalar : (extensionOfScalarsComplexGeneral.{0, 0, 0} ρ).map (r • 𝟙 P) = 0 := by
    change DerivedCategory.Q.map _ = 0
    rw [← Functor.map_zero DerivedCategory.Q]
    congr 1
    ext n : 1
    simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.zero_f_apply]
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    let M := (ModuleCat.restrictScalars ρ).obj (ModuleCat.of k k)
    let one : M := (1 : k)
    change TensorProduct.tmul Habiro one (r • x) = 0
    have hzero : r • one = 0 := by
      change ρ r * (1 : k) = 0
      rw [hr, zero_mul]
    rw [← TensorProduct.smul_tmul, hzero, TensorProduct.zero_tmul]
  have hq : (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor.map (r • 𝟙 (DerivedCategory.Q.obj P)) = 0 := by
    change T.functor.map (r • 𝟙 (DerivedCategory.Q.obj P)) = 0
    have he := T.comparison.naturality (r • 𝟙 P)
    change T.functor.map (DerivedCategory.Q.map (r • 𝟙 P)) ≫ T.comparison.app P =
      T.comparison.app P ≫ (extensionOfScalarsComplexGeneral.{0, 0, 0} ρ).map (r • 𝟙 P) at he
    rw [Functor.map_smul, DerivedCategory.Q.map_id, hscalar, comp_zero] at he
    exact (cancel_mono (T.comparison.app P)).mp (he.trans zero_comp.symm)
  have he : e.hom ≫ (r • 𝟙 L) = (r • 𝟙 (DerivedCategory.Q.obj P)) ≫ e.hom := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
  apply (cancel_epi (T.functor.map e.hom)).mp
  rw [← T.functor.map_comp, he, T.functor.map_comp, hq, zero_comp, comp_zero]

private theorem invert_scalar (K : D) (hc : IsDerivedCompleteAt K H) :
    IsIso ((1 - H ^ 15) • 𝟙 K) := by
  let r := (1 - H ^ 15) • 𝟙 K
  have he : r = 𝟙 K - (H • 𝟙 K) ≫ (H ^ 14 • 𝟙 K) := by
    rw [show r = (1 - H ^ 15) • 𝟙 K from rfl, Linear.smul_comp, Category.id_comp,
      smul_smul, ← pow_succ', sub_smul, one_smul]
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let := T.commShift_left M
  have := T.exact_left M
  have : (derivedReduction H).Additive := inferInstanceAs (T.tensor.flip.obj M).Additive
  have hred : IsIso ((derivedReduction H).map r) := by
    rw [he, Functor.map_sub, (derivedReduction H).map_id, (derivedReduction H).map_comp,
      derivedReduction_map_scalar,
      zero_comp, sub_zero]
    infer_instance
  have hu := isIso_taylorCompletionUnit_app hc
  have hr := isIso_taylorCompletionFunctor_map hred
  have hi : IsIso (r ≫ taylorCompletionUnit.app K) := by
    erw [taylorCompletionUnit.naturality r]
    infer_instance
  exact IsIso.of_isIso_comp_right r (taylorCompletionUnit.app K)

private theorem completed_fibre_zero {k : Type} [Field k] (ρ : Habiro →+* k)
    (hk : Nat.card k = 16) (ho : orderOf (ρ (algebraMap (Polynomial ℤ) Habiro Polynomial.X)) = 15)
    (Y : SmSch) :
    IsZero ((derivedExtensionScalarsGeneral.{0,0,0} ρ).functor.obj
      ((ι₊).obj (completedSiteCohomology Y))) := by
  have hne : ρ H ≠ 0 := by
    rw [h, map_sub, map_one, map_sub, map_one, sub_ne_zero]
    intro e
    rw [e, orderOf_one] at ho
    contradiction
  have : Finite k := Nat.finite_of_card_ne_zero (hk ▸ (by decide : (16 : ℕ) ≠ 0))
  let := Fintype.ofFinite k
  have hp := FiniteField.pow_card_sub_one_eq_one (ρ H) hne
  rw [← Nat.card_eq_fintype_card, hk] at hp
  have hz : ρ (1 - H ^ 15) = 0 := by rw [map_sub, map_one, map_pow, hp, sub_self]
  let K := (ι₊).obj (completedSiteCohomology Y)
  let E := (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor
  have hi := invert_scalar K (completedSiteCohomology_isCompletion Y).1
  have he := E.map_isIso ((1 - H ^ 15) • 𝟙 K)
  have hzero : E.map ((1 - H ^ 15) • 𝟙 K) = 0 := fibre_scalar_zero ρ K _ hz
  rw [hzero] at he
  exact (IsZero.iff_id_eq_zero _).2
    ((IsIso.hom_inv_id (0 : E.obj K ⟶ E.obj K)).symm.trans zero_comp)

/-- Completion in Proposition I.3.4.3.1 is essential even at the integral point.
At a point of order fifteen the raw fibre is a field in degree zero,
whereas the completed fibre vanishes. -/
theorem completedSite_ne_raw_specZ :
    ¬ Nonempty ((ι₊).obj (completedSiteCohomology specZ) ≅ (ι₊).obj (cohomology specZ)) := by
  rintro ⟨e⟩
  obtain ⟨A, hA, _, ⟨a, _, _⟩, _⟩ := completedSiteCohomology_specZ_joint
  obtain ⟨k, _, ρ, hk, ho⟩ := exists_point_sixteen
  have hn : ¬ IsPrimePow (15 : ℕ) := by
    intro h
    obtain ⟨p, _, hp⟩ := isPrimePow_iff_unique_prime_dvd.mp h
    have h₃ := hp 3 ⟨by norm_num, by decide⟩
    have h₅ := hp 5 ⟨by norm_num, by decide⟩
    omega
  obtain ⟨η, hη⟩ := fibreRule_constant ρ (by rw [ho]; decide) (by rw [ho]; exact hn)
  have := hη A hA
  let E := (derivedExtensionScalarsGeneral.{0, 0, 0} ρ).functor
  have hz := (completed_fibre_zero ρ hk ho specZ).of_iso
    (asIso (η.app A) ≪≫ E.mapIso (e ≪≫ a).symm)
  have hm := ((DerivedCategory.homologyFunctor (ModuleCat.{0} k) 0).map_isZero hz).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} k) 0).app
      (ModuleCat.of k k)).symm
  have hs : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp hm
  exact one_ne_zero (hs.elim 1 0)

end Distinction

/-- Even over Spec ℤ there is no isomorphism to cohomology before completion. -/
theorem crystalCohomologyUnit_not_raw :
    ¬ Nonempty ((crystalCohomology specZ).obj (unitHatCrys specZ) ≅
      (ι₊).obj (cohomology specZ)) := by
  rintro ⟨e⟩
  exact completedSite_ne_raw_specZ ⟨(crystalCohomologyUnit specZ).symm ≪≫ e⟩

end Masullo.Complete.Crystals
