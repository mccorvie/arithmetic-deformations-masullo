module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Independence

/-! # Full faithfulness of restriction to affine étale charts -/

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
open scoped CategoryTheory.Prod
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

open Masullo.Foundations.ChartSite

/-- A test with étale structure morphism is isomorphic as a labelled
test to the chosen small representative of its affine chart. -/
theorem etale_test (U : Test Y) (hu : Etale U.into) :
    ∃ L : Label (etaleRings Y), Nonempty (U ≅ chartTest L) := by
  classical
  let A := Scheme.AffineEtale.mk U.into
  let E := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let i := E.functor.obj (op A)
  let e := E.unitIso.app (op A)
  let r : U.pres.ring ≅ (etaleRings Y).obj i := (Descent.chartRings Y).mapIso e
  let p := r.hom.hom.hom.toIntAlgHom
  have hs : Function.Surjective p := fun y =>
    ⟨r.inv.hom y, ConcreteCategory.congr_hom (congrArg (fun g => g.hom) r.inv_hom_id) y⟩
  have h : Algebra.adjoin ℤ (↑(U.pres.list.val.image p) : Set ((etaleRings Y).obj i).obj) = ⊤ := by
    rw [Finset.coe_image,Algebra.adjoin_image,U.pres.list.property,Algebra.map_top,p.range_eq_top]
    exact hs
  let L : Label (etaleRings Y) := ⟨i,⟨U.pres.list.val.image p,h⟩⟩
  have f : ∀ x ∈ U.pres.list.val, r.hom.hom x ∈ L.generators.val :=
    fun _ hx => Finset.mem_image_of_mem p hx
  have g : ∀ y ∈ L.generators.val, r.inv.hom y ∈ U.pres.list.val := by
    intro y hy
    change y ∈ U.pres.list.val.image p at hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have w : r.inv.hom (p x) = x :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.hom) r.hom_inv_id) x
    exact w.symm ▸ hx
  refine ⟨L,⟨?_⟩⟩
  exact {
    hom := ⟨⟨r.hom,f⟩,EtaleChart.affineEtale_w e.hom.unop⟩
    inv := ⟨⟨r.inv,g⟩,EtaleChart.affineEtale_w e.inv.unop⟩
    hom_inv_id := Test.Hom.ext (Presented.Hom.ext r.hom_inv_id)
    inv_hom_id := Test.Hom.ext (Presented.Hom.ext r.inv_hom_id) }

private theorem etale_local {R S : CommRingCat.{0}} {T : Scheme.{0}}
    (p : R ⟶ S) (v : Spec R ⟶ T) (r : R) (hv : Etale v)
    (hp : letI := p.hom.toAlgebra; IsLocalization.Away r S) : Etale (Spec.map p ≫ v) := by
  let := p.hom.toAlgebra
  have : IsLocalization.Away r S := hp
  have : IsOpenImmersion (Spec.map p) := IsOpenImmersion.of_isLocalization (S := S) r
  exact Etale.etale_comp _ _

theorem etale_on_open {L : Label (etaleRings Y)}
    {f : chartTest L ⟶ V} {r : (chartTest L).pres.ring.obj} (hf : IsPrincipal r f) :
    Etale V.into := by
  have hv : Etale (chartTest L).into := ((chartScheme Y).obj L.chart).unop.prop
  exact f.over ▸ etale_local f.val.base.hom (chartTest L).into r hv hf

namespace ChartMap
variable (m : ChartMap X Z)

private theorem send_iso {L : Label (etaleRings Y)} (f : chartTest L ⟶ V)
    {K : Label (etaleRings Y)} (e : V ≅ chartTest K) :
    send f (m.app L) = send e.inv (m.app K) := by
  obtain ⟨a,ha⟩ := asTest_full (f ≫ e.hom)
  have h := m.nat a
  rw [ha] at h
  rw [← h,← send_comp,Category.assoc,e.hom_inv_id,Category.comp_id]

theorem original (L : Label (etaleRings Y)) :
    m.localFamily.Represents (chartTest L) (m.app L) := by
  obtain ⟨s,hs,h⟩ := m.covers (chartTest L)
  refine ⟨s,hs,fun r => ?_⟩
  obtain ⟨V,f,_,hf,K,hK,g,rfl⟩ := h r
  obtain ⟨N,⟨e⟩⟩ := etale_test V (etale_on_open hf)
  exact ⟨V,f,hf,K,hK,g,(m.send_iso g e).trans (m.send_iso f e).symm⟩

theorem extend : ∃ l : X ⟶ Z, ∀ L, (row (chartTest L)).map l = m.app L := by
  obtain ⟨l,hl⟩ := m.localFamily.extend
  exact ⟨l,fun L => m.localFamily.unique_rep (hl _) (m.original L)⟩

end ChartMap

private theorem full_of_restrict {C I : Type*} [Category.{0} C] [Category.{0} I]
    (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C) {A : Iᵒᵖ ⥤ CommRingCat.{0}}
    (ha : u.op ⋙ R = A) (h : (TestPull.restrict u R).Full) :
    (along R u ha).Full := by
  subst A
  exact h

end Rows

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Morphisms of
restrictions of two systems to the affine étale charts extend to the
entire test diagram of any smooth target. -/
theorem onCharts_full (Y : SmSch) : (onCharts Y).Full := by
  apply Rows.full_of_restrict (rings Y) (charts Y) (charts_rings Y)
  constructor
  intro X Z m
  obtain ⟨l,hl⟩ := (Rows.readMap m).extend
  exact ⟨l,Rows.readMap_ext m l hl⟩

theorem onCharts_fullyFaithful (Y : SmSch) : Nonempty (onCharts Y).FullyFaithful := by
  have := onCharts_full Y
  have := onCharts_faithful Y
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end Masullo.Complete.Crystals.EtaleDescent
