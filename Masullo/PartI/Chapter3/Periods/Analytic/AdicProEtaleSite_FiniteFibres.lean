module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_FiniteFibres_Imports

/-!
# Finitely many lifts of a compatible pair of adic points

Adapt the local chart argument in AnalyticEtaleSite_Geometry. Restrict
both sources to fixed neighborhoods of the prescribed points, keeping
all lifts, and embed the resulting fibre product in a finite étale chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open AnalyticSite

universe u

variable {X Y Z S : AdicSpace.{u}}

private theorem neighborhood (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    {U : Set X.obj} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ (A : TateChart.{u}) (i : A.space ⟶ X), IsStronglyNoetherian A.R ∧
      IsStablySheafyRing.{u,u} A.R ∧
      IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ U := by
  obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⟨U, ho⟩) hx
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{u,u} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{u} := { R := R, pair := T, sheaf := hT }
  let E : A.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨A, E.hom ≫ X.ofRestrict W, inferInstance, hR, inferInstance, ?_, ?_⟩
  · refine ⟨E.inv.hom.base ⟨x, hxW⟩, ?_⟩
    refine Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
      (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)
  · rintro _ ⟨z, rfl⟩
    simp only [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base, TopCat.coe_comp,
      Function.comp_apply]
    rw [ofRestrict_base_apply]
    exact hWU (E.hom.hom.base z).property

private theorem chart {f : X ⟶ S} (hf : IsEtaleLocalDescription f) (x : X.obj) :
    ∃ (A B : TateChart.{u}) (U : AdicSpace.{u}) (i : A.space ⟶ S) (u : U ⟶ X)
      (j : U ⟶ B.space) (g : B.space ⟶ A.space),
      IsOpenImmersion i.hom ∧ IsOpenImmersion u.hom ∧ IsOpenImmersion j.hom ∧
      FiniteChart g ∧ x ∈ Set.range u.hom.base ∧ u ≫ f = j ≫ g ≫ i := by
  obtain ⟨c⟩ := hf.exists_affinoid_factorization x
  let A : TateChart.{u} := { R := c.data.Target, pair := c.data.targetPair, sheaf := c.data.isSheafyTarget }
  let B : TateChart.{u} := { R := c.data.Source, pair := c.data.sourcePair, sheaf := c.data.isSheafySource }
  refine ⟨A, B, c.U, c.i, c.u, c.j, comapOfPair A.sheaf B.sheaf c.data.pairHom,
    c.isOpenImmersion_i, c.isOpenImmersion_u, c.isOpenImmersion_j, ?_, c.mem, c.fac⟩
  change (ofPairHomEquiv A.sheaf B.sheaf (comapOfPair A.sheaf B.sheaf c.data.pairHom)).IsFiniteEtale
  rw [ofPairHomEquiv_comapOfPair]
  exact c.data.isFiniteEtale

private theorem inside {A B C D : AdicSpace.{u}} {f : B ⟶ A} {g : C ⟶ A}
    {p : D ⟶ B} {q : D ⟶ C} (h : IsPullback p q f g) (i : A ⟶ S) [IsOpenImmersion i.hom]
    (u : X ⟶ B) (v : Y ⟶ C) [IsOpenImmersion u.hom] [IsOpenImmersion v.hom]
    {r : Z ⟶ X} {s : Z ⟶ Y} (hZ : IsPullback r s (u ≫ f ≫ i) (v ≫ g ≫ i)) :
    ∃ b : Z ⟶ D, IsOpenImmersion b.hom ∧ b ≫ p = r ≫ u ∧ b ≫ q = s ≫ v := by
  let a := pullback.snd u p
  let l := pullback.fst u p
  have hu : IsPullback l a u p := .of_hasPullback _ _
  have ht := hu.paste_vert (h.comp_monoTC i)
  have hw := hZ.of_right' ht
  have hb := isOpenImmersion_fst_of_isPullback hw
  refine ⟨ht.lift r (s ≫ v) (by rw [hZ.w, Category.assoc]) ≫ a, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hu.w, ← Category.assoc, ht.lift_fst]
  · rw [Category.assoc, ht.lift_snd]

private theorem refineMap {A : TateChart.{u}} (i : A.space ⟶ S) [IsOpenImmersion i.hom]
    (f : X ⟶ S) (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    (hx : f.hom.base x ∈ Set.range i.hom.base) :
    ∃ (B : TateChart.{u}) (u : B.space ⟶ X) (a : B.space ⟶ A.space),
      IsStronglyNoetherian B.R ∧ IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ u ≫ f = a ≫ i := by
  obtain ⟨B, u, hB, _, hu, hxu, h⟩ := neighborhood hX x
    (i.hom.isOpenEmbedding.isOpen_range.preimage
      (show Continuous f.hom.base from f.hom.base.hom.continuous)) hx
  have h' : Set.range (u ≫ f).hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨b, rfl⟩
    rw [comp_hom_base_apply]
    exact h ⟨b, rfl⟩
  exact ⟨B, u, liftOfIsOpenImmersion i (u ≫ f) h', hB, hu, hxu,
    (liftOfIsOpenImmersion_fac _ _ _).symm⟩

private theorem finiteRestriction {U V : AdicSpace.{u}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback p q f g)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i.hom] [IsOpenImmersion j.hom]
    (x : U.obj) (y : V.obj)
    (hf : ∀ {W : AdicSpace.{u}} {r : W ⟶ U} {s : W ⟶ V},
      IsPullback r s (i ≫ f) (j ≫ g) → (r.hom.base ⁻¹' {x}).Finite) :
    {z : Z.obj | p.hom.base z = i.hom.base x ∧ q.hom.base z = j.hom.base y}.Finite := by
  let a := pullback.fst p i
  let l := pullback.snd p i
  have ht : IsPullback a l p i := .of_hasPullback _ _
  let b := pullback.fst (a ≫ q) j
  let s := pullback.snd (a ≫ q) j
  have hw : IsPullback b s (a ≫ q) j := .of_hasPullback _ _
  apply ((hf (hw.paste_horiz (ht.flip.paste_vert h))).image (b ≫ a).hom.base).subset
  rintro z ⟨hx, hy⟩
  have hz : z ∈ Set.range a.hom.base := by
    rw [show a = pullback.fst p i from rfl, range_pullback_fst_of_isOpenImmersion_right]
    exact ⟨x, hx.symm⟩
  obtain ⟨t, rfl⟩ := hz
  have hm : t ∈ Set.range b.hom.base := by
    rw [show b = pullback.fst (a ≫ q) j from rfl, range_pullback_fst_of_isOpenImmersion_right]
    exact ⟨y, hy.symm⟩
  obtain ⟨w, rfl⟩ := hm
  refine ⟨w, i.hom.isOpenEmbedding.injective ?_, rfl⟩
  change i.hom.base (l.hom.base (b.hom.base w)) = _
  rw [← comp_hom_base_apply, ← ht.w, comp_hom_base_apply, hx]

/-- Finiteness is for the fibre over a pair. A single projection may have infinite fibres. -/
theorem finiteLifts {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback p q f g) (hX : X.IsLocallyNoetherianAnalytic)
    (hg : IsEtaleLocalDescription g) (x : X.obj) (y : Y.obj)
    (hxy : f.hom.base x = g.hom.base y) :
    {z : Z.obj | p.hom.base z = x ∧ q.hom.base z = y}.Finite := by
  obtain ⟨A, C, V, i, v, j, c, hi, hv, hj, hc, ⟨y', rfl⟩, e⟩ := chart hg y
  have hx : f.hom.base x ∈ Set.range i.hom.base := by
    refine ⟨(j ≫ c).hom.base y', ?_⟩
    rw [← comp_hom_base_apply, Category.assoc, ← e, comp_hom_base_apply, hxy]
  obtain ⟨B, u, a, hB, hu, ⟨x', rfl⟩, eu⟩ := refineMap i f hX _ hx
  obtain ⟨D, l, k, hd, hl⟩ := affinoidFiniteEtale_of_chart hc B hB a
  apply finiteRestriction h u v x' y'
  intro W r s hw
  rw [eu, e, ← Category.id_comp a, Category.assoc] at hw
  obtain ⟨t, ht, et, _⟩ := inside hd i (𝟙 B.space) j hw
  rw [Category.comp_id] at et
  rw [← et]
  change (t.hom.base ⁻¹' (l.hom.base ⁻¹' {x'})).Finite
  exact (hl.geom.finite_preimage_singleton x').preimage t.hom.isOpenEmbedding.injective.injOn

end Masullo.Foundations.PrismaticSite.ProEtale
