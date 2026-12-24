module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Charts
import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Affine_Imports

/-! # All smooth affine tests and the étale basis over an affine scheme -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation "Et" Y:arg => CrystallineSite.PairedSite.Chart Y
local notation "OverY" Y:arg => (CostructuredArrow smoothSpec Y)ᵒᵖ

namespace EtaleDescent

section Family

variable {Y : SmSch} {C : Type} [SmallCategory C] (F : C ⥤ OverY Y)
local notation "R" => F ⋙ overRings Y


/-- All labels and both quotient orders on a family over the base. -/
private def tests : Index (R) × ℕ+ ⥤ (Test Y × Shape)ᵒᵖ :=
  family (X := Y) (R) (fun i => (F.obj i).unop.hom.hom)
    (fun g => congrArg (fun t => t.hom) (CostructuredArrow.w (F.map g).unop))

private theorem tests_rings : (tests F).op ⋙ rings Y = modRings (R) :=
  family_rings (X := Y) (R) (fun i => (F.obj i).unop.hom.hom)
    (fun g => congrArg (fun t => t.hom) (CostructuredArrow.w (F.map g).unop))

private theorem faithful [F.Faithful] : (tests F).Faithful where
  map_injective {i j} f g h := by
    have e := congrArg (fun t => t.unop) h
    have b : (F.map f.1.chart.arrow.base).unop.left =
        (F.map g.1.chart.arrow.base).unop.left :=
      congrArg (fun t => t.1.val.base.op) e
    have c := F.map_injective (Quiver.Hom.unop_inj (CostructuredArrow.hom_ext _ _ b))
    exact CategoryTheory.Prod.hom_ext
      (Index.Hom.ext (Masullo.Complete.Crystals.Chart.Hom.ext
        (Masullo.ADII.Site.ChartLabels.Arrow.ext c)) (congrArg (fun t => t.2.1) e))
      (Subsingleton.elim _ _)

private theorem full [F.Full] : (tests F).Full where
  map_surjective {i j} a := by
    let p := a.unop.1
    let b : F.obj j.1.chart.label.chart ⟶ F.obj i.1.chart.label.chart :=
      (CostructuredArrow.homMk p.val.base.op (ObjectProperty.hom_ext _ p.over)).op
    obtain ⟨c, hc⟩ := F.map_surjective b
    have e : (R).map c = p.val.base :=
      congrArg (overRings Y).map hc
    have l : ∀ x ∈ j.1.chart.label.generators.val,
        ((R).map c).hom x ∈ i.1.chart.label.generators.val := by
      rw [e]
      exact p.val.labels
    refine ⟨(⟨⟨⟨c, l⟩, leOfHom a.unop.2.2.2.unop⟩, a.unop.2.1⟩, a.unop.2.2.1.unop), ?_⟩
    exact Quiver.Hom.unop_inj (CategoryTheory.Prod.hom_ext
      (Test.Hom.ext (Presented.Hom.ext e)) (CategoryTheory.Prod.hom_ext rfl
        (CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))))

open Classical

private def imageList {A B : Sm} (e : A ≅ B) (V : generatingSets A.obj) :
    generatingSets B.obj := by
  let f := e.hom.hom.hom.toIntAlgHom
  have hs : Function.Surjective f := fun y =>
    ⟨e.inv.hom y, ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.inv_hom_id) y⟩
  refine ⟨V.val.image f, ?_⟩
  change Algebra.adjoin ℤ (↑(V.val.image f) : Set B.obj) = ⊤
  rw [Finset.coe_image, Algebra.adjoin_image, show Algebra.adjoin ℤ (V.val : Set A.obj) = ⊤
    from V.property, Algebra.map_top, f.range_eq_top]
  exact hs

private def forgetting (T : Test Y) : OverY Y :=
  op (CostructuredArrow.mk (Y := op T.pres.ring) (ObjectProperty.homMk T.into))

private def rename (T : Test Y) (i : C) (e : forgetting T ≅ F.obj i) :
    T ≅ (⟨⟨(R).obj i, imageList ((overRings Y).mapIso e) T.pres.list⟩, (F.obj i).unop.hom.hom⟩ : Test Y) := by
  let r : T.pres.ring ≅ (R).obj i := (overRings Y).mapIso e
  have f : ∀ x ∈ T.pres.list.val, r.hom.hom x ∈ (imageList r T.pres.list).val :=
    fun _ hx => Finset.mem_image_of_mem r.hom.hom.hom.toIntAlgHom hx
  have g : ∀ y ∈ (imageList r T.pres.list).val, r.inv.hom y ∈ T.pres.list.val := by
    intro y hy
    change y ∈ T.pres.list.val.image r.hom.hom.hom.toIntAlgHom at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have w : r.inv.hom (r.hom.hom x) = x :=
      ConcreteCategory.congr_hom (congrArg (fun h => h.hom) r.hom_inv_id) x
    exact w.symm ▸ hx
  exact {
    hom := ⟨⟨r.hom, f⟩, congrArg (fun t => t.hom) (CostructuredArrow.w e.hom.unop)⟩
    inv := ⟨⟨r.inv, g⟩, congrArg (fun t => t.hom) (CostructuredArrow.w e.inv.unop)⟩
    hom_inv_id := Test.Hom.ext (Presented.Hom.ext r.hom_inv_id)
    inv_hom_id := Test.Hom.ext (Presented.Hom.ext r.inv_hom_id) }

private theorem ess [F.EssSurj] : (tests F).EssSurj where
  mem_essImage x := by
    let T := x.unop.1
    let i := F.objPreimage (forgetting T)
    let e : forgetting T ≅ F.obj i := (F.objObjPreimageIso _).symm
    let V := imageList ((overRings Y).mapIso e) T.pres.list
    exact ⟨(⟨⟨⟨i, V⟩, x.unop.2.2.2.unop⟩, x.unop.2.1⟩, x.unop.2.2.1.unop),
      ⟨(Iso.prod (rename F T i e) (Iso.refl x.unop.2)).op⟩⟩

private theorem tests_equiv [F.IsEquivalence] : (tests F).IsEquivalence :=
  ⟨faithful F, full F, ess F⟩

/-- One row of the test diagram determines the full diagram when its
chart is initial and the unlabelled family represents every test. -/
private theorem row_tests [F.IsEquivalence] (o : Label (R)) (ho : IsInitial o.chart) :
    (TestPull.restrict (atLabel (R) o ⋙ tests F) (rings Y)).IsEquivalence := by
  have := tests_equiv F
  exact (along_then_restrict (rings Y) (tests F) (tests_rings F) (atLabel (R) o)
    (restrictLabel_isEquivalence (R) o ho)).mp (along_equivalence _ _ _)

end Family

section Affine

variable (Y : SmSch)

-- Include an extra copy of the chosen étale chart so no change of
-- representatives enters in comparing the two evaluation functors.
private def represent (i : Et Y) : Option (SmallModel.{0} (OverY Y)) → OverY Y
  | none => (chartsAlong (𝟙 Y)).obj i
  | some t => (equivSmallModel.{0} (OverY Y)).inverse.obj t

private theorem represents (i : Et Y) : (inducedFunctor (represent Y i)).IsEquivalence where
  essSurj := ⟨fun t => ⟨some ((equivSmallModel.{0} (OverY Y)).functor.obj t), ⟨((equivSmallModel.{0} (OverY Y)).unitIso.app t).symm⟩⟩⟩

open Masullo.Foundations.ChartSite

private theorem exists_chart [IsAffine Y.obj] :
    ∃ i : Et Y, IsIso ((chartScheme Y).obj i).unop.hom := by
  let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let U : Y.obj.AffineEtale := Scheme.AffineEtale.mk Y.obj.isoSpec.inv
  let d := (e.unitIso.app (op U)).unop
  refine ⟨e.functor.obj (op U), ?_⟩
  have h := EtaleChart.affineEtale_w d.hom
  have hl : IsIso (Spec.map d.hom.left.unop) := by
    let r : d.hom.left.unop ≫ d.inv.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) d.inv_hom_id
    let s : d.inv.left.unop ≫ d.hom.left.unop = 𝟙 _ :=
      congrArg (fun t => t.left.unop) d.hom_inv_id
    have : IsIso d.hom.left.unop := ⟨d.inv.left.unop, r, s⟩
    infer_instance
  have hu : IsIso U.hom := inferInstanceAs (IsIso Y.obj.isoSpec.inv)
  exact h ▸ (inferInstanceAs (IsIso (Spec.map d.hom.left.unop ≫ U.hom)))


private theorem comp_inv_cancel {A B C : Scheme.{0}} (f : A ⟶ B) (g : C ⟶ B) [IsIso g] :
    (f ≫ inv g) ≫ g = f := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private def terminal (U : Y.obj.AffineEtale) (hU : IsIso U.hom) : IsTerminal U := by
  let f (V : Y.obj.AffineEtale) := V.hom ≫ inv U.hom
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage (f V)).op trivial
      (by change Spec.map (Spec.preimage (f V)) ≫ U.hom = V.hom
          exact (congrArg (· ≫ U.hom) (Spec.map_preimage (f V))).trans (comp_inv_cancel V.hom U.hom))) ?_
  intro V a
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  apply (cancel_mono U.hom).mp
  refine (EtaleChart.affineEtale_w a).trans ?_
  change V.hom = Spec.map (Spec.preimage (f V)) ≫ U.hom
  exact ((congrArg (· ≫ U.hom) (Spec.map_preimage (f V))).trans (comp_inv_cancel V.hom U.hom)).symm

private def pullInitial {I D : Type*} [Category* I] [Category* D]
    (F : I ⥤ D) [F.Full] [F.Faithful] (i : I) (h : IsInitial (F.obj i)) : IsInitial i :=
  IsInitial.ofUniqueHom (fun _ => F.preimage (h.to _))
    (fun _ _ => F.map_injective (h.hom_ext _ _))

private def etaleInitial (i : Et Y) (hi : IsIso ((chartScheme Y).obj i).unop.hom) :
    IsInitial i := by
  have : (chartScheme Y).IsEquivalence :=
    (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).isEquivalence_inverse
  exact pullInitial (chartScheme Y) i (initialOpOfTerminal (terminal Y _ hi))

private def initialOver (o : OverY Y) (ho : IsIso o.unop.hom.hom) :
    IsInitial o := by
  let f (j : OverY Y) := j.unop.hom.hom ≫ inv o.unop.hom.hom
  let g (j : OverY Y) : o ⟶ j :=
    (CostructuredArrow.homMk
      (show j.unop.left ⟶ o.unop.left from (ObjectProperty.homMk (Spec.preimage (f j))).op)
      (ObjectProperty.hom_ext _ (by
        change Spec.map (Spec.preimage (f j)) ≫ o.unop.hom.hom = j.unop.hom.hom
        exact (congrArg (· ≫ o.unop.hom.hom) (Spec.map_preimage (f j))).trans (comp_inv_cancel j.unop.hom.hom o.unop.hom.hom)))).op
  have w {j : OverY Y} (a : o ⟶ j) :
      Spec.map a.unop.left.unop.hom ≫ o.unop.hom.hom = j.unop.hom.hom :=
    congrArg (fun t => t.hom) (CostructuredArrow.w a.unop)
  refine IsInitial.ofUniqueHom g ?_
  intro j a
  apply Quiver.Hom.unop_inj
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  exact (cancel_mono o.unop.hom.hom).mp ((w a).trans (w (g j)).symm)

private def allInitial (i : Et Y) (hi : IsIso ((chartScheme Y).obj i).unop.hom) :
    IsInitial (C := InducedCategory _ (represent Y i)) none := by
  let o := represent Y i none
  have e : IsIso o.unop.hom.hom := by
    change IsIso (((chartScheme Y).obj i).unop.hom ≫ 𝟙 Y.obj)
    exact hi
  let h := initialOver Y o e
  exact IsInitial.ofUniqueHom (fun _ => InducedCategory.homMk (h.to _))
    (fun _ _ => InducedCategory.hom_ext (h.hom_ext _ _))

private theorem atLabel_tests (i : Et Y) (V : generatingSets ((etaleRings Y).obj i).obj) :
    let F := inducedFunctor (represent Y i)
    atLabel (etaleRings Y) ⟨i,V⟩ ⋙ charts Y =
      atLabel (F ⋙ overRings Y) ⟨none,V⟩ ⋙ tests F := by
  intro F
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b g
  apply (conj_eqToHom_iff_heq _ _ rfl rfl).mpr
  apply heq_of_eq
  apply Quiver.Hom.unop_inj
  exact CategoryTheory.Prod.hom_ext (Test.Hom.ext
    (Presented.Hom.ext ((etaleRings Y).map_id i))) rfl

/-- On an affine scheme the diagonal over any list at an identity chart
determines both the étale system and the system on all tests. -/
theorem onCharts_of_iso (i : Et Y) (hi : IsIso ((chartScheme Y).obj i).unop.hom) :
    (onCharts Y).IsEquivalence := by
  obtain ⟨V⟩ := (generatingSets_filtered ((etaleRings Y).obj i)).nonempty
  have h := restrictLabel_isEquivalence (etaleRings Y) ⟨i,V⟩ (etaleInitial Y i hi)
  apply (along_then_restrict (rings Y) (charts Y) (charts_rings Y) _ h).mpr
  rw [atLabel_tests]
  have := represents Y i
  exact row_tests (inducedFunctor (represent Y i)) ⟨none,V⟩ (allInitial Y i hi)

end Affine
end EtaleDescent

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Over an affine
target, restriction from all smooth affine tests to affine étale charts
is an equivalence of categories. There is no étaleness assumption on
the maps of the tests to the target. -/
theorem descentAt_affine (Y : SmSch) [IsAffine Y.obj] : DescentAt Y := by
  obtain ⟨i, hi⟩ := EtaleDescent.exists_chart Y
  exact EtaleDescent.onCharts_of_iso Y i hi

end Masullo.Complete.Crystals
