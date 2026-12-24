module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_GenericFibre
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Base
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Scheme
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Period

/-!
# Formal and algebraic analytification for a proper model

Complete, Theorem I.3.5.3.2, p. 103 and Sch1, Theorem 9.3, p. 75.

For each finite type affine cover of the model the two adic spaces are
constructed by gluing, using respectively the completed model pairs and
the increasing union of coordinate-bounded Tate charts. The valuative
criterion supplies the inverse of the canonical comparison. Naturality
allows the source and target covers to be chosen independently.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} {s : W ⟶ Spec (CommRingCat.of 𝒪[K])}

/-- A map over a scheme morphism agrees with any local representative.
This equality is in the category of pre-adic spaces, including sheaf maps. -/
theorem Atlas.Over.restrict {D : Atlas Y} {E : Atlas Z} {f : Y ⟶ Z}
    {m : D.space ⟶ E.space} (h : D.Over E f m) {i : D.I} {j : E.I}
    {T : PreAdicSpace.{0}} (ht : isAdic T) {a : T ⟶ (D.U i).X} {b : T ⟶ (E.U j).X}
    (e : (D.U i).Along (E.U j) f a b) :
    a ≫ D.incl i ≫ m.hom = b ≫ E.incl j := by
  apply hom_ext_of_forall_exists_isOpenImmersion ht.isSheafy
  intro x
  obtain ⟨k, hk⟩ := E.cover ((a ≫ D.incl i ≫ m.hom).base x)
  obtain ⟨B, u, c, hu, hx, he⟩ := Local.refineAt ht _ (E.incl k) hk
  have h' := h B.space.property (u ≫ a) c (by rw [Category.assoc, he])
  refine ⟨_, u, hu, hx, ?_⟩
  rw [he, ← Category.assoc u b]
  exact E.eq_of_match B.space.property (h'.compare (e.pull B.space.property u))

namespace ModelOpen

variable (U : ModelOpen p)

/-- The coefficient comparison to the formal generic chart. -/
@[expose] def chartIso : (U.P.chart 0).space ≅ (U.domain .formal).space :=
  U.M.boundOneIso (Formal.basis (algebraMap 𝒪[K] U.R U.π))

theorem chart_match :
    ((U.window .formal).patch).Along ((U.window .algebraic).patch) (𝟙 Y)
      U.chartIso.hom.hom (U.P.incl 0).hom := by
  apply Patch.Along.of_eq
  rw [Category.comp_id]
  change sp (U.P.eval 0 (U.chartIso.hom ≫ U.chartIso.inv)) ≫ U.generic =
    sp (U.P.functions (U.P.incl 0)) ≫ U.generic
  rw [U.chartIso.hom_inv_id, Presentation.eval_id, Presentation.functions_chart]

end ModelOpen

namespace ModelCover

variable (D : ModelCover p) [AlgebraicGeometry.IsProper p]

/-- Paper: Theorem I.3.5.3.2, p. 103. The geometric comparison for the proper
model, identifying the formal generic fibre with the analytification of
the algebraic generic fibre as adic spaces. -/
def properFormalAnalytification : D.rigid ≅ D.analytification :=
  D.iso D .formal .algebraic

/-- On each unit ball the comparison is the inverse of the coefficient
identification followed by inclusion into the union of all radii. -/
theorem comparison_chart (i : D.I) :
    (D.U i).chartIso.hom.hom ≫ (D.atlas .formal).incl i ≫
      D.properFormalAnalytification.hom.hom =
    ((D.U i).P.incl 0).hom ≫ (D.atlas .algebraic).incl i :=
  (D.covered D .formal .algebraic _ (Category.id_comp p)).over.restrict
    (i := i) (j := i) ((D.U i).P.chart 0).space.property (D.U i).chart_match

/-- Every analytic point belongs to one of the unit-radius charts. -/
theorem bound_one_cover (x : D.analytification.obj) :
    ∃ i : D.I, x ∈ Set.range (((D.U i).P.incl 0).hom ≫ (D.atlas .algebraic).incl i).base := by
  let e := D.properFormalAnalytification
  obtain ⟨i, y, hy⟩ := (D.atlas .formal).cover (e.inv.hom.base x)
  let u := (D.U i).chartIso
  refine ⟨i, u.inv.hom.base y, ?_⟩
  have hi (A B : AdicSpace.{0}) (t : A ≅ B) (b : B.obj) :
      t.hom.hom.base (t.inv.hom.base b) = b := by
    rw [← comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom, t.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, id_base_apply]
  have he := congrArg (fun g : ((D.U i).P.chart 0).space.obj ⟶ D.analytification.obj =>
    g.base (u.inv.hom.base y)) (D.comparison_chart i).symm
  exact he.trans ((congrArg e.hom.hom.base
    ((congrArg ((D.atlas .formal).incl i).base (hi _ _ u y)).trans hy)).trans (hi _ _ e x))

/-- Naturality for morphisms over the valuation ring, including changes of cover. -/
theorem comparison_natural (E : ModelCover q) [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) :
    D.map E .formal f hf ≫ E.properFormalAnalytification.hom =
      D.properFormalAnalytification.hom ≫ D.map E .algebraic f hf :=
  Atlas.comparison_natural (D.covered D .formal .algebraic _ (Category.id_comp p))
    (D.covered D .algebraic .formal _ (Category.id_comp p))
    (E.covered E .formal .algebraic _ (Category.id_comp q))
    (E.covered E .algebraic .formal _ (Category.id_comp q))
    (D.covered E .formal .formal f hf) (D.covered E .algebraic .algebraic f hf)

local notation "η" => sp (Subring.subtype 𝒪[K])

/-- Base change of a model morphism to the field. -/
def fibreMap (f : Y ⟶ Z) (hf : f ≫ q = p) : pullback p η ⟶ pullback q η :=
  pullback.lift (pullback.fst p η ≫ f) (pullback.snd p η)
    (by rw [Category.assoc, hf, pullback.condition])

theorem fibreMap_fst (f : Y ⟶ Z) (hf : f ≫ q = p) :
    fibreMap f hf ≫ pullback.fst q η = pullback.fst p η ≫ f := pullback.lift_fst _ _ _

theorem fibreMap_snd (f : Y ⟶ Z) (hf : f ≫ q = p) :
    fibreMap f hf ≫ pullback.snd q η = pullback.snd p η := pullback.lift_snd _ _ _

theorem genericIso_natural (E : ModelCover q) [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) :
    D.genericCover.map E.genericCover (fibreMap f hf) (fibreMap_snd f hf) ≫ E.genericIso.hom =
      D.genericIso.hom ≫ D.map E .algebraic f hf := by
  have h := (D.genericCover.map_over E.genericCover (fibreMap f hf)
    (fibreMap_snd f hf)).comp E.genericIso_over
  rw [fibreMap_fst] at h
  exact h.unique (D.genericIso_over.comp (D.covered E .algebraic .algebraic f hf).over)

/-- The comparison with the independent analytification of the pullback to K. -/
def properGenericIso : D.rigid ≅ D.genericCover.space :=
  D.properFormalAnalytification ≪≫ D.genericIso.symm

private theorem compose_naturality {X Y Z X' Y' Z' : AdicSpace.{0}}
    (a : X ≅ Y) (b : Z ≅ Y) (a' : X' ≅ Y') (b' : Z' ≅ Y')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (h : u ≫ a'.hom = a.hom ≫ v) (k : w ≫ b'.hom = b.hom ≫ v) :
    u ≫ (a' ≪≫ b'.symm).hom = (a ≪≫ b.symm).hom ≫ w := by
  rw [← cancel_mono b'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [k, Iso.inv_hom_id_assoc, h]

/-- The comparison carries a map on formal generic fibres to the
analytification of the actual base change of the given model morphism. -/
theorem properGenericIso_natural (E : ModelCover q) [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) :
    D.map E .formal f hf ≫ E.properGenericIso.hom =
      D.properGenericIso.hom ≫
        D.genericCover.map E.genericCover (fibreMap f hf) (fibreMap_snd f hf) :=
  compose_naturality D.properFormalAnalytification D.genericIso E.properFormalAnalytification
    E.genericIso (D.map E .formal f hf) (D.map E .algebraic f hf)
    (D.genericCover.map E.genericCover (fibreMap f hf) (fibreMap_snd f hf))
    (D.comparison_natural E f hf) (D.genericIso_natural E f hf)

end ModelCover

end Masullo.Foundations.PrismaticSite.Analytification
