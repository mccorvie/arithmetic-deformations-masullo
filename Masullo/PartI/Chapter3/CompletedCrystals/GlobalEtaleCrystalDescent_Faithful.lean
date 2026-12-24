module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Rows

/-! # Affine étale charts determine morphisms on all tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows

private theorem faithful_of_restrict {C I : Type*} [Category.{0} C] [Category.{0} I]
    (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C) {A : Iᵒᵖ ⥤ CommRingCat.{0}}
    (ha : u.op ⋙ R = A) (h : (TestPull.restrict u R).Faithful) :
    (along R u ha).Faithful := by
  subst A
  exact h

variable {Y : SmSch} {X Z : Cart (rings Y)}

/-- The affine test attached to a label on the small site. -/
@[expose] def chartTest (L : Label (etaleRings Y)) : Test Y :=
  ⟨⟨(etaleRings Y).obj L.chart,L.generators⟩, ((chartScheme Y).obj L.chart).unop.hom⟩

theorem on_chart (l m : X ⟶ Z) (h : (TestPull.restrict (charts Y) (rings Y)).map l = (TestPull.restrict (charts Y) (rings Y)).map m)
    (L : Label (etaleRings Y)) :
    (row (chartTest L)).map l = (row (chartTest L)).map m := by
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ?_)
  let j := op (listIndex L i.unop.unop, i.unop.unop.2.1.unop)
  exact congrArg (fun t => t.hom.app j) h

section
open Classical

/-- A common list containing the images of the generators from two
presentations, with no injectivity requirement. -/
theorem receive (P Q : Presented) (T : Sm) (f : P.ring ⟶ T) (g : Q.ring ⟶ T) :
    ∃ W : generatingSets T.obj, (∀ x ∈ P.list.val, f.hom x ∈ W.val) ∧
      (∀ x ∈ Q.list.val, g.hom x ∈ W.val) := by
  obtain ⟨V⟩ := (generatingSets_filtered T).nonempty
  let w := V.val ∪ (P.list.val.image f.hom ∪ Q.list.val.image g.hom)
  have hw : V.val ⊆ w := Finset.subset_union_left
  refine ⟨⟨w,top_unique (V.property.symm.trans_le (Algebra.adjoin_mono hw))⟩,?_,?_⟩
  · exact fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem f.hom hx))
  · exact fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem g.hom hx))

end

theorem localized {U : Test Y} {r : U.pres.ring.obj} (D : Piece U r) :
    ∃ (V : Test Y) (f : U ⟶ V) (L : Label (etaleRings Y)) (_ : chartTest L ⟶ V),
      letI := f.val.base.hom.hom.toAlgebra
      IsLocalization.Away r V.pres.ring.obj := by
  obtain ⟨G⟩ := (generatingSets_filtered ((etaleRings Y).obj D.index)).nonempty
  let L : Label (etaleRings Y) := ⟨D.index,G⟩
  obtain ⟨W,h,k⟩ := receive U.pres (chartTest L).pres (away U r) (loc U r) D.substitution
  let V : Test Y := ⟨⟨away U r,W⟩, Spec.map (loc U r).hom ≫ U.into⟩
  refine ⟨V, ⟨⟨loc U r,h⟩,rfl⟩,L,⟨⟨D.substitution,k⟩,D.substitution_over⟩,?_⟩
  change @IsLocalization.Away U.pres.ring.obj _ r (Localization.Away r) _
    (algebraMap U.pres.ring.obj (Localization.Away r)).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

theorem on_test (l m : X ⟶ Z) (h : (TestPull.restrict (charts Y) (rings Y)).map l = (TestPull.restrict (charts Y) (rings Y)).map m)
    (U : Test Y) : (row U).map l = (row U).map m := by
  obtain ⟨s,hs,hD⟩ := principalCover U
  refine detect U l m s hs fun r hr => ?_
  obtain ⟨V,f,L,g,hl⟩ := localized (hD r hr).some
  exact ⟨V,f,hl,propagate l m g (on_chart l m h L)⟩

end Rows

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Uniqueness on
all smooth affine tests follows from equality on the small étale site,
even when the target has no global affine chart. -/
theorem onCharts_faithful (Y : SmSch) : (onCharts Y).Faithful := by
  apply Rows.faithful_of_restrict (rings Y) (charts Y) (charts_rings Y)
  constructor
  intro X Z l m h
  refine ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ?_)
  exact congrArg (fun t => t.hom.app (op (op i.unop.unop.2)))
      (Rows.on_test l m h i.unop.unop.1)

end Masullo.Complete.Crystals.EtaleDescent
