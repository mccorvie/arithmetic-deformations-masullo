module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Geometry

/-! # Taylor completion of the labelled F site and its pullback -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Hab
open Masullo.Complete.CrystallineSite PrimePower
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section SiteCompletion

open Masullo.Complete.CrystallineSite.PairedSite
open Masullo.Complete.CrystallineSite.TaylorGlobal
open Masullo.Complete.CrystallineSite.RawSitePullback

local notation "inc" => DerivedCategory.Plus.ι
local notation "Fsec(" X ")" => Functor.obj (sectionsOfSheaf X) (structureF X)
local notation "Fhat(" X ")" => Functor.obj (sectionsOfSheaf X) (limit (towerF X))

variable (N : NaturalComparison) (M : HabiroModel)

/-- The unit of derived sections induced by the F sheaf map. -/
@[expose] def siteUnitF (X : SmSch) : Fsec(X) ⟶ Fhat(X) :=
  (sectionsOfSheaf X).map (completionSheafMapF X)

/-- The raw comparison read from the common smooth tests, with
the restriction to F coefficients on the source. -/
def rawEtaleF (X : SmSch) : (inc).obj Fsec(X) ⟶ M.sections X :=
  have := RawSiteRestriction.tests_iso X
  let v := RawSiteRestriction.restrictTests X
  (inc).map (inv (v ≫ (siteCohomologyChange X).hom)) ≫ (inc).map v ≫ siteToEtale N M X

theorem rawEtaleF_change (X : SmSch) :
    (inc).map (siteCohomologyChange X).hom ≫ rawEtaleF N M X = siteToEtale N M X := by
  have := RawSiteRestriction.tests_iso X
  apply (cancel_epi ((inc).map (RawSiteRestriction.restrictTests X))).mp
  rw [rawEtaleF, ← Category.assoc, ← (inc).map_comp, ← Category.assoc, ← (inc).map_comp,
    IsIso.hom_inv_id, (inc).map_id, Category.id_comp]

/-- The F unit becomes invertible on Taylor completion. -/
theorem siteUnitF_complete (X : SmSch) :
    IsIso (taylorCompletionFunctor.map ((inc).map (siteUnitF X))) := by
  let L := (inc) ⋙ taylorCompletionFunctor
  have h : L.map (siteCohomologyChange X).hom ≫ L.map (siteUnitF X) =
      L.map (completionMap X) ≫ L.map (completedSiteChange X).hom :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (change_site_unit X)).trans (L.map_comp _ _))
  have : IsIso (L.map (completionMap X)) :=
    isIso_taylorCompletionFunctor_map (completedSiteCohomology_isCompletion X).2
  apply (isIso_comp_left_iff (L.map (siteCohomologyChange X).hom) (L.map (siteUnitF X))).mp
  rw [h]
  infer_instance

/-- Paper: Complete Theorem I.3.2.1.4, pp. 84–85. The comparison
defined by completing the raw F map and inverting the completed F unit. -/
def completedEtaleF (X : SmSch) :
    (inc).obj Fhat(X) ⟶ taylorCompletionFunctor.obj (M.sections X) :=
  have := siteUnitF_complete X
  taylorCompletionUnit.app _ ≫ inv (taylorCompletionFunctor.map ((inc).map (siteUnitF X))) ≫
    taylorCompletionFunctor.map (rawEtaleF N M X)

theorem completedEtaleF_unit (X : SmSch) :
    (inc).map (siteUnitF X) ≫ completedEtaleF N M X =
      rawEtaleF N M X ≫ taylorCompletionUnit.app (M.sections X) := by
  have := siteUnitF_complete X
  let c := (inc).map (siteUnitF X)
  have h : c ≫ taylorCompletionUnit.app _ =
      taylorCompletionUnit.app _ ≫ taylorCompletionFunctor.map c := taylorCompletionUnit.naturality c
  rw [completedEtaleF, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (taylorCompletionUnit.naturality (rawEtaleF N M X)).symm

theorem completedEtaleF_change (X : SmSch) :
    (inc).map (completedSiteChange X).hom ≫ completedEtaleF N M X =
      (PairedSite.completedComparison N M X).hom := by
  apply completedComparison_unique
  erw [← Category.assoc, ← (inc).map_comp, ← change_site_unit, (inc).map_comp, Category.assoc,
    completedEtaleF_unit, ← Category.assoc, rawEtaleF_change]

/-- The global comparison on F uses the postcomposition of the
limit cone of the shared chart resolution. -/
@[expose] def completedOmegaF (X : SmSch) :
    (inc).obj Fhat(X) ⟶ (etaleOmega M X).sections :=
  completedEtaleF N M X ≫ etaleCompletion M X

/-- The completed F comparison agrees with the specified B map. -/
theorem completedOmegaF_change (X : SmSch) :
    (inc).map (completedSiteChange X).hom ≫ completedOmegaF N M X = siteToOmega N M X := by
  exact (Category.assoc _ _ (etaleCompletion M X)).symm.trans
    (congrArg (· ≫ etaleCompletion M X) (completedEtaleF_change N M X))

theorem completedOmegaF_iso (X : SmSch) : IsIso (completedOmegaF N M X) := by
  apply (isIso_comp_left_iff ((inc).map (completedSiteChange X).hom) _).mp
  rw [completedOmegaF_change]
  exact siteToOmega_isIso N M X

section
variable {C : Type*} [Category* C] {X Y X' Y' S T : C}

private theorem via_joint (t : T ≅ Y) (s : T ⟶ X) (p : Y ⟶ X) (h : t.hom ≫ p = s)
    (u : X ≅ X') (v : Y ≅ Y') :
    v.hom ≫ (t ≪≫ v).inv ≫ s ≫ u.hom = p ≫ u.hom := by
  rw [← h, Iso.trans_inv, Category.assoc v.inv, Iso.hom_inv_id_assoc,
    Category.assoc t.hom, Iso.inv_hom_id_assoc]

private theorem via_unit {S' T' : C} (i : S ≅ S') (j : T ⟶ T') (u : X ⟶ X') (v : Y ⟶ Y')
    (s : S ⟶ T) (s' : S' ⟶ T') (t : S ⟶ X) (p : T ⟶ Y)
    (q : X ⟶ Y) (q' : X' ⟶ Y') (t' : S' ⟶ X') (p' : T' ⟶ Y')
    (ht : i.hom ≫ t' = t ≫ u) (hp : j ≫ p' = p ≫ v) (hq : u ≫ q' = q ≫ v)
    (hs : s ≫ j = i.hom ≫ s') (h : t ≫ q = s ≫ p) :
    t' ≫ q' = s' ≫ p' := by
  rw [← cancel_epi i.hom, ← Category.assoc, ht, Category.assoc, hq, ← Category.assoc,
    h, Category.assoc, ← hp, ← Category.assoc, hs, Category.assoc]

private theorem via_square (u : X ≅ X') (v : Y ⟶ Y') (s : S ⟶ T)
    (q : X ⟶ Y) (q' : X' ⟶ Y') (t : X ⟶ S) (t' : X' ⟶ S) (p : Y ⟶ T) (p' : Y' ⟶ T)
    (ht : u.hom ≫ t' = t) (hp : v ≫ p' = p) (hq : u.hom ≫ q' = q ≫ v)
    (h : q ≫ p = t ≫ s) :
    q' ≫ p' = t' ≫ s := by
  rw [← cancel_epi u.hom, ← Category.assoc, hq, Category.assoc, hp, h, ← ht, Category.assoc]

end

variable {X Y : SmSch}

/-- Use the target and source restrictions of the common chart pairs
with F coefficient identifications on each family. -/
def pairPullF (f : X ⟶ Y) : Fhat(Y) ⟶ Fhat(X) :=
  let t := @asIso _ _ _ _ _ (targetRestriction_isIso f)
  (t ≪≫ completedSiteChange Y).inv ≫ sourceRestriction f ≫ (completedSiteChange X).hom

theorem pairPullF_change (f : X ⟶ Y) :
    (completedSiteChange Y).hom ≫ pairPullF f = completedPullback f ≫ (completedSiteChange X).hom := by
  let t := @asIso _ _ _ _ _ (targetRestriction_isIso f)
  exact via_joint t (sourceRestriction f) (completedPullback f) (targetRestriction_completedPullback f)
    (completedSiteChange X) (completedSiteChange Y)

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The two F
pullbacks commute with the F completion unit and both comparisons
with the completed étale model. -/
theorem pairPullF_squares (f : X ⟶ Y) :
    siteUnitF Y ≫ pairPullF f = testPullF f ≫ siteUnitF X ∧
    (inc).map (pairPullF f) ≫ completedEtaleF N M X =
      completedEtaleF N M Y ≫ taylorCompletionFunctor.map (M.pullback f) ∧
    (inc).map (pairPullF f) ≫ completedOmegaF N M X =
      completedOmegaF N M Y ≫ Q.map (omegaPairMap M f) := by
  refine ⟨?_, ?_, ?_⟩
  · exact via_unit (siteCohomologyChange Y) (siteCohomologyChange X).hom
      (completedSiteChange Y).hom (completedSiteChange X).hom (rawPB f) (testPullF f)
      (completionMap Y) (completionMap X) (completedPullback f) (pairPullF f)
      (siteUnitF Y) (siteUnitF X) (change_site_unit Y) (change_site_unit X)
      (pairPullF_change f) (testPullF_change f) (rawPB_completed f)
  · have w := congrArg (inc).map (pairPullF_change f)
    rw [(inc).map_comp, (inc).map_comp] at w
    exact via_square ((inc).mapIso (completedSiteChange Y)) ((inc).map (completedSiteChange X).hom)
      (taylorCompletionFunctor.map (M.pullback f)) ((inc).map (completedPullback f))
      ((inc).map (pairPullF f)) (completedComparison N M Y).hom (completedEtaleF N M Y)
      (completedComparison N M X).hom (completedEtaleF N M X)
      (completedEtaleF_change N M Y) (completedEtaleF_change N M X) w
      (completedPullback_eq_completion N M f)
  · have w := congrArg (inc).map (pairPullF_change f)
    rw [(inc).map_comp, (inc).map_comp] at w
    exact via_square ((inc).mapIso (completedSiteChange Y)) ((inc).map (completedSiteChange X).hom)
      (Q.map (omegaPairMap M f)) ((inc).map (completedPullback f)) ((inc).map (pairPullF f))
      (siteToOmega N M Y) (completedOmegaF N M Y) (siteToOmega N M X) (completedOmegaF N M X)
      (completedOmegaF_change N M Y) (completedOmegaF_change N M X) w
      (omegaPairMap_natural N M f).1

end SiteCompletion
end Masullo.Complete.Globalisation
