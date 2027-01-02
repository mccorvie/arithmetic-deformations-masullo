module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Sheafy
import TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
import Mathlib.RingTheory.Ideal.IdempotentFG
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Functions on affinoid charts and shrinking of charts

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3. Let `T` be an affinoid chart.

* `chartEval`: the pullback of the elements of the ring of `T` to functions on a space over `T`.
* `exists_rational`: a point of `T` has arbitrarily small strongly noetherian neighbourhoods whose ring has
  the localization of the ring of `T` at one element as a dense subring.
* `exists_invert`, `exists_integral`: an element which does not vanish at a point is invertible on a
  neighbourhood. An element which vanishes at a point is integral on a neighbourhood.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open CategoryTheory Opposite TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open Masullo.Foundations.PrismaticSite.ProEtale Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.LocalizedTower (chartFunctions_mem)
open AnalyticCoker

section Eval
variable (T : TateChart.{0})

/-- The pullback of the elements of the ring of an affinoid chart to functions on a space over it. -/
@[expose] def chartEval {Y : AdicSpace.{0}} (g : Y ⟶ T.space) : T.R →+* globalFunctions.obj (op Y) :=
  (globalFunctions.map g.op).hom.comp (chartFunctions T).inv.hom

theorem chartEval_comp {Y Z : AdicSpace.{0}} (h : Z ⟶ Y) (g : Y ⟶ T.space) (a : T.R) :
    chartEval T (h ≫ g) a = (globalFunctions.map h.op).hom (chartEval T g a) :=
  ConcreteCategory.congr_hom (globalFunctions.map_comp g.op h.op) ((chartFunctions T).inv.hom a)

variable {T} in
theorem chartEval_chart {T' : TateChart.{0}} {Y : AdicSpace.{0}} (h : Y ⟶ T'.space) (g : T'.space ⟶ T.space)
    (a : T.R) : chartEval T (h ≫ g) a = chartEval T' h (ringMap g a) := by
  rw [chartEval_comp]
  refine congrArg (globalFunctions.map h.op).hom ?_
  have n := chartFunctions_naturality (A := T) (B := T') (ofPairHomEquiv T.sheaf T'.sheaf g)
  have e : comapOfPair T.sheaf T'.sheaf (ofPairHomEquiv T.sheaf T'.sheaf g) = g :=
    comapOfPair_ofPairHomEquiv _ _ _
  rw [e] at n
  have n' := ConcreteCategory.congr_hom n ((chartFunctions T).inv.hom a)
  have e₁ : (chartFunctions T).hom.hom ((chartFunctions T).inv.hom a) = a :=
    ConcreteCategory.congr_hom (chartFunctions T).inv_hom_id a
  have e₂ (z : globalFunctions.obj (op T'.space)) :
      (chartFunctions T').inv.hom ((chartFunctions T').hom.hom z) = z :=
    ConcreteCategory.congr_hom (chartFunctions T').hom_inv_id z
  refine (e₂ _).symm.trans (congrArg (chartFunctions T').inv.hom (n'.trans ?_))
  exact congrArg (ringMap g) e₁

/-- Every function on an affinoid space comes from its ring. -/
theorem exists_chartEval (f : globalFunctions.obj (op T.space)) : ∃ a, chartEval T (𝟙 _) a = f := by
  refine ⟨(chartFunctions T).hom.hom f, ?_⟩
  refine (ConcreteCategory.congr_hom (globalFunctions.map_id _) _).trans ?_
  exact ConcreteCategory.congr_hom (chartFunctions T).hom_inv_id f

variable {T} in
/-- The elements of the plus ring give integral functions. -/
theorem chartEval_mem {Y : AdicSpace.{0}} (g : Y ⟶ T.space) {a : T.R} (ha : a ∈ T.pair.plus) :
    chartEval T g a ∈ Y.obj.plusSubring ⊤ := by
  have h : chartEval T (𝟙 _) a ∈ T.space.obj.plusSubring ⊤ := by
    rw [← chartFunctions_mem]
    have e : chartEval T (𝟙 _) a = (chartFunctions T).inv.hom a :=
      ConcreteCategory.congr_hom (globalFunctions.map_id _) _
    rw [e]
    have e₁ : (chartFunctions T).hom.hom ((chartFunctions T).inv.hom a) = a :=
      ConcreteCategory.congr_hom (chartFunctions T).inv_hom_id a
    exact e₁.symm ▸ ha
  rw [← Category.comp_id g, chartEval_comp]
  exact (mem_plus_iff _).mpr fun y ↦ (leOne_pull g y _).mpr ((mem_plus_iff _).mp h _)

theorem mem_of_chartEval {a : T.R} (h : chartEval T (𝟙 _) a ∈ T.space.obj.plusSubring ⊤) :
    a ∈ T.pair.plus := by
  rw [← chartFunctions_mem] at h
  have e : chartEval T (𝟙 _) a = (chartFunctions T).inv.hom a :=
    ConcreteCategory.congr_hom (globalFunctions.map_id _) _
  rw [e] at h
  have e₁ : (chartFunctions T).hom.hom ((chartFunctions T).inv.hom a) = a :=
    ConcreteCategory.congr_hom (chartFunctions T).inv_hom_id a
  exact e₁ ▸ h

end Eval

section Shrink
variable {B : TateChart.{0}}

/-- The valuation of the ring of a chart at a point of its space. -/
@[expose] def pointAt (B : TateChart.{0}) (x : B.space.obj) : spa B.pair.plus :=
  ofPairHomeomorph B.pair B.sheaf x

theorem pointAt_map {A B : TateChart.{0}} (f : B.space ⟶ A.space) (x : B.space.obj) :
    pointAt A (f.hom.base x) = (ofPairHomEquiv A.sheaf B.sheaf f).spaComap (pointAt B x) := by
  have h := ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf (ofPairHomEquiv A.sheaf B.sheaf f) x
  rw [show comapOfPair A.sheaf B.sheaf (ofPairHomEquiv A.sheaf B.sheaf f) = f from
    comapOfPair_ofPairHomEquiv _ _ _] at h
  exact h

theorem pointAt_supp {A B : TateChart.{0}} (f : B.space ⟶ A.space) (x : B.space.obj) :
    (pointAt B x).val.supp.comap (ringMap f) = (pointAt A (f.hom.base x)).val.supp := by
  rw [pointAt_map, Pair.Hom.spaComap_val, supp_comap]
  rfl

theorem pointAt_vle {A B : TateChart.{0}} (f : B.space ⟶ A.space) (x : B.space.obj) (a : A.R) :
    (pointAt B x).val.toValuativeRel.vle (ringMap f a) 1 ↔
      (pointAt A (f.hom.base x)).val.toValuativeRel.vle a 1 := by
  rw [pointAt_map, Pair.Hom.spaComap_val, comap_vle, map_one]
  rfl

/-- Small strongly noetherian neighbourhoods of a point. The ring of the neighbourhood contains the localization
of the ring of the chart at one element as a dense subring. -/
theorem exists_rational [IsStronglyNoetherian B.R] (x : B.space.obj) {O : Set B.space.obj} (ho : IsOpen O)
    (hx : x ∈ O) :
    ∃ (C : TateChart.{0}) (i : C.space ⟶ B.space), IsStronglyNoetherian C.R ∧ IsOpenImmersion i.hom ∧
      DenseLocalization i ∧ x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ O := by
  let e := ofPairHomeomorph B.pair B.sheaf
  let W : Opens (spa B.pair.plus) := ⟨e.symm ⁻¹' O, ho.preimage e.symm.continuous⟩
  have hx' : e x ∈ W := Set.mem_preimage.mpr (by erw [e.symm_apply_apply]; exact hx)
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_spaRationalOpens B.pair.plus) hx'
  obtain ⟨F, s, hF, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  obtain ⟨P, hP, _⟩ := B.sheaf.exists_compatible_isSheaf
  let L := Localization.Away s
  have hd := P.hasDenominatorPower_of_isOpen_span F s L hF
  let _ := P.locUniformSpace F s L hd
  have _ := P.isUniformAddGroup_locUniformSpace F s L hd
  have _ := P.isTopologicalRing_locUniformSpace F s L hd
  have _ := P.isHuberRing_completion_locTopology F s L hd
  let T := P.rationalLocalizationPair B.pair hP F s L hd
  let φ := P.toCompletionLocHom B.pair hP F s L hd
  have hφ := P.isTopologicallyFiniteType_toCompletionLocHom B.pair hP F s L hd
    (Ideal.isOpen_of_isOpen_subideal (Ideal.span_mono (Set.subset_insert _ _)) hF)
  have : IsTateRing (UniformSpace.Completion L) :=
    IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have hn : IsStronglyNoetherian (UniformSpace.Completion L) :=
    hφ.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  have ht : IsStablySheafyRing.{0,0} (UniformSpace.Completion L) :=
    isStablySheafyRing_of_isStronglyNoetherian
  have hT := ht.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let C : TateChart.{0} := { R := UniformSpace.Completion L, pair := T, sheaf := hT }
  let i := comapOfPair B.sheaf hT φ
  have hi := range_comapOfPair_toCompletionLocHom P B.pair hP F s L hd B.sheaf hT
  refine ⟨C, i, hn, isOpenImmersion_comapOfPair_toCompletionLocHom P B.pair hP F s L hd hF
    B.sheaf hT, ?_, hi.symm ▸ hxU, ?_⟩
  · refine ⟨s, UniformSpace.Completion.coeRingHom, UniformSpace.Completion.denseRange_coe, ?_⟩
    erw [ofPairHomEquiv_comapOfPair B.sheaf hT φ, PairOfDefinition.toRingHom_toCompletionLocHom]
    ext t
    rw [RingHom.comp_apply, PairOfDefinition.toCompletionLoc_apply]
    rfl
  · erw [hi]
    intro y hy
    have hm : e.symm (e y) ∈ O := hUW hy
    erw [e.symm_apply_apply] at hm
    exact hm

/-- An element which does not vanish at any point of the chart is a unit. -/
theorem isUnit_of_forall_supp {t : B.R} (h : ∀ x, t ∉ (pointAt B x).val.supp) : IsUnit t := by
  apply (isUnit_iff_forall_mem_spa_notMem_supp B.pair.plus B.pair.isRingOfIntegralElements _).mpr
  intro v hv
  obtain ⟨y, hy⟩ := (ofPairHomeomorph B.pair B.sheaf).surjective ⟨v, hv⟩
  have := h y
  rwa [show (pointAt B y).val = v from congrArg Subtype.val hy] at this

/-- An element which does not vanish at a point is invertible on a neighbourhood of this point. -/
theorem exists_invert [IsStronglyNoetherian B.R] (x : B.space.obj) {t : B.R} (ht : t ∉ (pointAt B x).val.supp) :
    ∃ (U : TateChart.{0}) (w : U.space ⟶ B.space), IsStronglyNoetherian U.R ∧ IsOpenImmersion w.hom ∧
      x ∈ Set.range w.hom.base ∧ IsUnit (ringMap w t) := by
  have ho := (isOpen_setOf_notMem_supp B.pair.plus t).preimage
    (ofPairHomeomorph B.pair B.sheaf).continuous
  obtain ⟨U, w, hU, hw, _, hx, hr⟩ := exists_rational x ho ht
  refine ⟨U, w, hU, hw, hx, isUnit_of_forall_supp fun y hm ↦ hr ⟨y, rfl⟩ ?_⟩
  have h : t ∈ (pointAt U y).val.supp.comap (ringMap w) := hm
  rwa [pointAt_supp] at h

open scoped Classical in
/-- An element which vanishes at a point is integral on a neighbourhood of this point. -/
theorem exists_integral [IsStronglyNoetherian B.R] (x : B.space.obj) {t : B.R} (ht : t ∈ (pointAt B x).val.supp) :
    ∃ (U : TateChart.{0}) (w : U.space ⟶ B.space), IsStronglyNoetherian U.R ∧ IsOpenImmersion w.hom ∧
      x ∈ Set.range w.hom.base ∧ ringMap w t ∈ U.pair.plus := by
  have hb (y : B.space.obj) : pointAt B y ∈ spaBasicOpen B.pair.plus {1, t} 1 ↔
      (pointAt B y).val.toValuativeRel.vle t 1 := by
    rw [mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨fun hx ↦ hx.2.1 t (by simp), fun hx ↦ ⟨(pointAt B y).property, fun r hr ↦ ?_, ?_⟩⟩
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ((mem_spa_iff _ _).mp (pointAt B y).property).2 1 (one_mem _)
      · exact Finset.mem_singleton.mp hr ▸ hx
    · exact @TauCeti.ValuativeRel.not_vle_zero_of_isUnit _ _ (pointAt B y).val.toValuativeRel _ isUnit_one
  have ho := (spaBasicOpen B.pair.plus {1, t} 1).isOpen.preimage
    (ofPairHomeomorph B.pair B.sheaf).continuous
  have hx : (pointAt B x).val.toValuativeRel.vle t 1 := by
    have h₀ : (pointAt B x).val.toValuativeRel.vle t 0 := (ValuationSpectrum.mem_supp_iff _ _).mp ht
    exact (pointAt B x).val.toValuativeRel.vle_trans h₀
      (((mem_spa_iff _ _).mp (pointAt B x).property).2 0 (zero_mem _))
  obtain ⟨U, w, hU, hw, _, hx, hr⟩ := exists_rational x ho ((hb x).mpr hx)
  refine ⟨U, w, hU, hw, hx, ?_⟩
  refine U.pair.isRingOfIntegralElements.mem_of_forall_vle_one fun v hv ↦ ?_
  obtain ⟨y, hy⟩ := (ofPairHomeomorph U.pair U.sheaf).surjective ⟨v, hv⟩
  have h := (pointAt_vle w y t).mpr ((hb _).mp (hr ⟨y, rfl⟩))
  rwa [show (pointAt U y).val = v from congrArg Subtype.val hy] at h

end Shrink

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
