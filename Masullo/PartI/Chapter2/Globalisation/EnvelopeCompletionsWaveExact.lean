module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletionsExact
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! # Change of envelope for finite locally free crystals -/

public section
noncomputable section

namespace Masullo.Complete.Globalisation

open AlgebraicGeometry CategoryTheory Opposite
open Masullo.ADII Masullo.ADII.Site Masullo.Foundations.ChartSite Masullo.Foundations.ChartSite.EtaleChart
open Masullo.Complete.CrystallineSite (diagram CrisQ specZ specZ_object)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section ChartDiagrams

variable {A : Type} [CommRing A] {I : Type*} [Category.{0} I]
  (D : I ⥤ CommAlgCat.{0} A)

/-- A finite locally free crystal on the site of étale charts is a module sheaf
whose values on affine étale charts are finite projective and whose scalar-extension
maps along all arrows are isomorphisms. Here we work with affine `W` as allowed in
Complete Definition I.2.1.1.1, pp. 54–55 and §I.2.2.1, p. 56. -/
def finiteLocallyFreeCrystal : ObjectProperty (SheafOfModules.{0} (ringSheaf D)) :=
  fun M => finiteCartesian (sections D) M.val

/-- The crystal condition on the underlying presheaf of modules. -/
theorem finiteLocallyFreeCrystal_def (M : SheafOfModules.{0} (ringSheaf D)) :
    finiteLocallyFreeCrystal D M ↔ finiteCartesian (sections D) M.val := by rfl

/-- The structure sheaf is a rank-one crystal on the étale chart site. -/
theorem structureSheaf_finiteLocallyFreeCrystal :
    finiteLocallyFreeCrystal D (SheafOfModules.unit (ringSheaf D)) :=
  unit_cartesian (sections D)

variable {D} {D' : I ⥤ CommAlgCat.{0} A}

private def sw344_11_ringChange (e : D ≅ D') :
    ringSheaf D ⟶ ((change e).sheafPushforwardContinuous RingCat _ _).obj (ringSheaf D') :=
  ⟨Functor.whiskerRight (changeSections e).hom
    (forget₂ (CommAlgCat A) CommRingCat ⋙ forget₂ CommRingCat RingCat)⟩

private theorem sw344_11_preservesCrystal (e : D ≅ D')
    (M : (finiteLocallyFreeCrystal D').FullSubcategory) :
    finiteLocallyFreeCrystal D ((SheafOfModules.pushforward (sw344_11_ringChange e)).obj M.obj) :=
  ⟨fun _ _ f => M.property.1 ((change e).op.map f), fun Y => M.property.2 ((change e).op.obj Y)⟩

private def sw344_11_crystalChange (e : D ≅ D') :
    (finiteLocallyFreeCrystal D').FullSubcategory ⥤ (finiteLocallyFreeCrystal D).FullSubcategory :=
  (finiteLocallyFreeCrystal D).lift
    ((finiteLocallyFreeCrystal D').ι ⋙ SheafOfModules.pushforward (sw344_11_ringChange e))
    (sw344_11_preservesCrystal e)

private theorem sw344_11_chartSquare {i : I} {R : CommRingCat}
    {f g : Spec R ⟶ chartScheme D i} (h : f = g) :
    Spec.map (𝟙 R) ≫ f = g ≫ chartSchemeMap D (𝟙 i) := by
  rw [Spec.map_id, Category.id_comp, chartSchemeMap_id, Category.comp_id, h]

private def sw344_11_chartRoundTrip (e : D ≅ D') : change e ⋙ change e.symm ≅ 𝟭 _ :=
  NatIso.ofComponents (fun Y => {
    hom := ⟨𝟙 _, 𝟙 _, sw344_11_chartSquare (change_hom_comp e Y).symm⟩
    inv := ⟨𝟙 _, 𝟙 _, sw344_11_chartSquare (change_hom_comp e Y)⟩
    hom_inv_id := Hom.ext (Category.id_comp _) (Category.id_comp _)
    inv_hom_id := Hom.ext (Category.id_comp _) (Category.id_comp _) }) (by
      intro Y Z f
      apply Hom.ext
      · exact (Category.id_comp f.indices).trans (Category.comp_id f.indices).symm
      · exact (Category.id_comp f.pullback).trans (Category.comp_id f.pullback).symm)

private def sw344_11_sheafRoundTrip (e : D ≅ D') :
    SheafOfModules.pushforward.{0} (sw344_11_ringChange e.symm) ⋙
      SheafOfModules.pushforward.{0} (sw344_11_ringChange e) ≅ 𝟭 _ := by
  letI := Functor.isContinuous_comp (change e) (change e.symm) (topology D) (topology D') (topology D)
  refine SheafOfModules.pushforwardComp (sw344_11_ringChange e) (sw344_11_ringChange e.symm) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (sw344_11_chartRoundTrip e).symm ?_ ≪≫
    SheafOfModules.pushforwardId (ringSheaf D)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Y
  rfl

private def sw344_11_crystalRoundTrip (e : D ≅ D') :
    sw344_11_crystalChange e.symm ⋙ sw344_11_crystalChange e ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => (finiteLocallyFreeCrystal D).isoMk ((sw344_11_sheafRoundTrip e).app M.obj))
    (fun f => (finiteLocallyFreeCrystal D).hom_ext ((sw344_11_sheafRoundTrip e).hom.naturality f.hom))

end ChartDiagrams

/-- Restrict a crystal for `F` along the site map induced by multiplication and
use the induced map of structure sheaves for its scalar action. -/
def changeCrystal (X : SmSch) :
    (finiteLocallyFreeCrystal (diagramF X)).FullSubcategory ⥤
      (finiteLocallyFreeCrystal (diagram X)).FullSubcategory :=
  sw344_11_crystalChange (diagramChange X)

/-- On the underlying module sheaves, the comparison is induced by `siteChange`
and the map of structure sheaves `structureChange`. -/
theorem changeCrystal_def (X : SmSch) :
    letI : (siteChange X).IsContinuous (topology (diagram X)) (topology (diagramF X)) :=
      inferInstanceAs ((change (diagramChange X)).IsContinuous _ _)
    changeCrystal X ⋙ (finiteLocallyFreeCrystal (diagram X)).ι =
      (finiteLocallyFreeCrystal (diagramF X)).ι ⋙
        SheafOfModules.pushforward (F := siteChange X)
          ⟨Functor.whiskerRight (structureChange X).hom
            (forget₂ _ CommRingCat ⋙ forget₂ CommRingCat RingCat)⟩ := by rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause c6. The site and structure
sheaf maps induced by multiplication identify the categories of finite locally
free crystals for the tensor-product envelope `B` and the prime-power Adams
envelope `F` on every smooth scheme over `ℤ`. -/
theorem change_finite_locally_free_crystals (X : SmSch) : (changeCrystal X).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (changeCrystal X) (sw344_11_crystalChange (diagramChange X).symm)
    (sw344_11_crystalRoundTrip (diagramChange X).symm).symm
    (sw344_11_crystalRoundTrip (diagramChange X))).isEquivalence_functor

/-- On `Spec(ℤ)`, in every diagonal degree and at every positive precision, the
structure sheaf gives a crystal for `F` whose value on the corresponding `B`
chart under the comparison is nonzero. -/
theorem changeCrystal_specZ_witness (a : SimplexCategory) (r : ℕ+) :
    ∃ (W : CrisQ specZ) (M : (finiteLocallyFreeCrystal (diagramF specZ)).FullSubcategory),
      W.idx.a = a ∧ W.idx.chart.r = r ∧
      M.obj = SheafOfModules.unit (ringSheaf (diagramF specZ)) ∧
      Nontrivial (M.obj.val.obj (op ((siteChange specZ).obj W))) ∧
      Nontrivial (((changeCrystal specZ).obj M).obj.val.obj (op W)) := by
  obtain ⟨W, -, -, ha, hr, hW⟩ := specZ_object a r
  exact ⟨W, ⟨_, structureSheaf_finiteLocallyFreeCrystal (diagramF specZ)⟩, ha, hr, rfl, hW, hW⟩

end Masullo.Complete.Globalisation
