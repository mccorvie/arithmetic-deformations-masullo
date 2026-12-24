module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Centres
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Models
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Functor.Flat

/-!
# The formal Zariski projection

Paper: Complete Theorem I.3.5.3.1, p. 102, BMS §§8–9. Use all opens of the
closed fibre, lifted a universe for the coefficient categories. Pullback
takes the inverse image under the centre map and then the constant tower.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits TauCeti TopologicalSpace
open Analytification AnalyticSite AnalyticEtale ProEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

section

variable {X : AdicSpace.{0}} {T : Type} [TopologicalSpace T]

/-- The open subspace of the analytic space lying above a base open. -/
@[expose] def openChart (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) (U : Opens T) : AnalyticEtale X :=
  AnalyticEtale.mk (X.ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩)
    (.of_isOpenImmersion _ hX.isAnalytic)

section

/-- An étale map factors through the chosen generic open precisely on its inverse image. -/
theorem intoOpen (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) (V : AnalyticEtale X) (U : Opens T) :
    Nonempty (V ⟶ openChart hX s U) ↔
      ∀ x : ((toAdic X).obj V).obj, s (V.π.hom.base x) ∈ U := by
  let W : Opens X.obj := ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩
  constructor
  · rintro ⟨f⟩ x
    have e := AnalyticEtale.w f
    change (toAdic X).map f ≫ X.ofRestrict W = V.π at e
    have h : Set.range V.π.hom.base ⊆ W :=
      (AdicSpace.exists_comp_ofRestrict_eq_iff W V.π).mp ⟨_, e⟩
    exact h ⟨x, rfl⟩
  · intro h
    obtain ⟨f, hf⟩ := (AdicSpace.exists_comp_ofRestrict_eq_iff W V.π).mpr
      (Set.range_subset_iff.mpr h)
    exact ⟨AnalyticEtale.homMk f hf⟩

/-- Maps into an open over the base are unique. -/
theorem openUnique (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) {V : AnalyticEtale X} {U : Opens T} (f g : V ⟶ openChart hX s U) :
    f = g := by
  have : Mono (openChart hX s U).π :=
    inferInstanceAs (Mono (X.ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩))
  apply (toAdic X).map_injective
  rw [← cancel_mono (openChart hX s U).π, AnalyticEtale.w, AnalyticEtale.w]

end

/-- The inverse-image functor from opens to analytic étale charts. -/
@[expose] def openCharts (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) : Opens T ⥤ AnalyticEtale X where
  obj := openChart hX s
  map {U V} f := ((intoOpen hX s _ V).mpr fun x =>
    f.le ((intoOpen hX s _ U).mp ⟨𝟙 _⟩ x)).some
  map_id _ := openUnique _ _ _ _
  map_comp _ _ := openUnique _ _ _ _

instance openChartsFlat (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) : RepresentablyFlat (openCharts hX s) where
  cofiltered V := by
    let F := openCharts hX s
    have h : Nonempty (V ⟶ F.obj ⊤) := (intoOpen hX s V ⊤).mpr fun _ => trivial
    refine { nonempty := ⟨StructuredArrow.mk h.some⟩
             cone_objs := ?_
             cone_maps := ?_ }
    · intro a b
      have hab : Nonempty (V ⟶ F.obj (a.right ⊓ b.right)) :=
        (intoOpen hX s _ _).mpr fun x => ⟨(intoOpen hX s _ _).mp ⟨a.hom⟩ x,
          (intoOpen hX s _ _).mp ⟨b.hom⟩ x⟩
      exact ⟨StructuredArrow.mk hab.some,
        StructuredArrow.homMk (homOfLE inf_le_left) (openUnique hX s _ _),
        StructuredArrow.homMk (homOfLE inf_le_right) (openUnique hX s _ _), trivial⟩
    · intro a b f g
      exact ⟨a, 𝟙 _, StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

instance openChartsContinuous (hX : X.IsLocallyNoetherianAnalytic)
    (s : C(X.obj, T)) :
    (openCharts hX s).IsContinuous (Opens.grothendieckTopology T) (AnalyticEtale.topology X) := by
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro U S hS
  apply (mem_topology hX).mpr
  intro x
  let F := openCharts hX s
  let π := (F.obj U).π
  have hx := (intoOpen hX s (F.obj U) U).mp ⟨𝟙 _⟩ x
  obtain ⟨W, g, hg, hw⟩ := (Opens.mem_grothendieckTopology T).mp hS _ hx
  refine ⟨F.obj W, F.map g, ⟨W, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, ?_⟩
  let O : Opens X.obj := ⟨s ⁻¹' W, W.isOpen.preimage s.continuous⟩
  have hr : π.hom.base x ∈ Set.range (F.obj W).π.hom.base := by
    change π.hom.base x ∈ Set.range (X.ofRestrict O).hom.base
    rw [AdicSpace.range_ofRestrict]
    exact hw
  obtain ⟨y, hy⟩ := hr
  refine ⟨y, ?_⟩
  have ho : PreAdicSpace.IsOpenImmersion π.hom :=
    inferInstanceAs (PreAdicSpace.IsOpenImmersion
      (X.ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩).hom)
  apply π.hom.isOpenEmbedding.injective
  rw [← PreAdicSpace.comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom]
  exact (congrArg (fun t => t.hom.base y) (AnalyticEtale.w (F.map g))).trans hy

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

/-- The closed fibre as a topological space. The vanishing ideal on the
base consists of its topologically nilpotent elements. -/
@[expose] def formalSpace (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) :=
  {y : Y // ∀ a : 𝒪[K], IsTopologicallyNilpotent (a : K) → a ∈ (p y).asIdeal}

instance formalTopology (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) : TopologicalSpace (formalSpace p) :=
  inferInstanceAs (TopologicalSpace (
    {y : Y // ∀ a : 𝒪[K], IsTopologicallyNilpotent (a : K) → a ∈ (p y).asIdeal}))

/-- Open subsets of the special fibre. The universe lift affects only
objects, so the morphisms are still small inclusions. -/
@[expose] def FormalOpens (T : Type) [TopologicalSpace T] := ULift.{1} (Opens T)

instance formalOpensCategory (T : Type) [TopologicalSpace T] : Category.{0} (FormalOpens T) :=
  uliftCategory (Opens T)

/-- The equivalence removing the object universe lift. -/
@[expose] def formalEquiv (T : Type) [TopologicalSpace T] : Opens T ≌ FormalOpens T :=
  ULift.equivalence

instance formalInverseFlat (T : Type) [TopologicalSpace T] :
    RepresentablyFlat (formalEquiv T).inverse := by
  have : HasLimits (FormalOpens T) := Adjunction.has_limits_of_equivalence (formalEquiv T).inverse
  exact flat_of_preservesFiniteLimits _

instance formalForwardFlat (T : Type) [TopologicalSpace T] :
    RepresentablyFlat (formalEquiv T).functor := flat_of_preservesFiniteLimits _

/-- The transported topology, explicitly given by pointwise covers. -/
@[expose] def liftedTopology (T : Type) [TopologicalSpace T] :
    GrothendieckTopology (FormalOpens T) where
  sieves U := {S | ∀ x ∈ U.down, ∃ (V : FormalOpens T) (g : V ⟶ U), S g ∧ x ∈ V.down}
  top_mem' _ _ hx := ⟨_, 𝟙 _, trivial, hx⟩
  pullback_stable' X Y S f h y hy := by
    obtain ⟨U, g, hg, hu⟩ := h y (leOfHom ((formalEquiv T).inverse.map f) hy)
    refine ⟨⟨U.down ⊓ Y.down⟩, homOfLE inf_le_right, ?_, hu, hy⟩
    exact S.downward_closed hg (homOfLE (show U.down ⊓ Y.down ≤ U.down from inf_le_left))
  transitive' X S hS R hR x hx := by
    obtain ⟨V, g, hg, hv⟩ := hS x hx
    obtain ⟨W, k, hk, hw⟩ := hR hg x hv
    exact ⟨W, k ≫ g, hk, hw⟩

instance formalInverseContinuous (T : Type) [TopologicalSpace T] :
    (formalEquiv T).inverse.IsContinuous (liftedTopology T) (Opens.grothendieckTopology T) := by
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro U S hS x hx
  obtain ⟨V, g, hg, hv⟩ := hS x hx
  exact ⟨_, (formalEquiv T).inverse.map g, ⟨_, _, 𝟙 _, hg, (Category.id_comp _).symm⟩, hv⟩

instance formalForwardContinuous (T : Type) [TopologicalSpace T] :
    (formalEquiv T).functor.IsContinuous (Opens.grothendieckTopology T) (liftedTopology T) := by
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro U S hS x hx
  obtain ⟨V, g, hg, hv⟩ := hS x hx
  exact ⟨_, (formalEquiv T).functor.map g, ⟨_, _, 𝟙 _, hg, (Category.id_comp _).symm⟩, hv⟩

/-- The actual Zariski topology of the formal model. -/
@[expose] def formalZariski (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) :
    GrothendieckTopology (FormalOpens (formalSpace p)) :=
  liftedTopology (formalSpace p)

variable (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsSeparated p]

/-- Specialization by taking the valuation centre on the integral model. -/
@[expose] def specialization : C(D.rigid.obj, formalSpace p) where
  toFun x := ⟨Specialization.point D x, Specialization.point_special D x⟩
  continuous_toFun :=
    ((Specialization.continuous_point D).subtype_mk (Specialization.point_special D))

/-- Inverse image of formal opens in the analytic étale site. -/
@[expose] def sp : FormalOpens (formalSpace p) ⥤ AnalyticEtale D.rigid :=
  (formalEquiv (formalSpace p)).inverse ⋙ openCharts (rigid_analytic D) (specialization D)

instance spContinuous : (sp D).IsContinuous (formalZariski p) (AnalyticEtale.topology D.rigid) :=
  Functor.isContinuous_comp (formalEquiv (formalSpace p)).inverse
    (openCharts (rigid_analytic D) (specialization D)) (liftedTopology (formalSpace p))
    (Opens.grothendieckTopology (formalSpace p)) _

/-- Paper: BMS Definition 9.1. The site functor defining the projection
from the pro-étale generic fibre to the formal Zariski site. -/
@[expose] def ν_formal :
    FormalOpens (formalSpace p) ⥤ AnalyticProEtale D.rigid (rigid_analytic D) :=
  sp D ⋙ ν_X D.rigid (rigid_analytic D)

instance ν_formal_continuous :
    (ν_formal D).IsContinuous (formalZariski p)
      (ProEtale.analyticTopology D.rigid (rigid_analytic D)) :=
  Functor.isContinuous_comp _ _ _ (AnalyticEtale.topology D.rigid) _

instance ν_formal_flat : RepresentablyFlat (ν_formal D) := by
  have := AnalyticEtale.finiteLimits (rigid_analytic D)
  have : RepresentablyFlat (sp D) := by unfold sp; infer_instance
  have := flat_of_preservesFiniteLimits (ν_X D.rigid (rigid_analytic D))
  unfold ν_formal
  infer_instance

/-- The continuous map on special fibres induced by a model morphism. -/
@[expose] def specialMapOf (f : Y ⟶ Z) (hf : f ≫ q = p) :
    C(formalSpace p, formalSpace q) where
  toFun x := ⟨f x.val, by
    change ∀ a : 𝒪[K], IsTopologicallyNilpotent (a : K) →
      a ∈ ((f ≫ q) x.val).asIdeal
    rw [hf]
    exact x.property⟩
  continuous_toFun := by
    exact (f.continuous.comp continuous_subtypeVal).subtype_mk _

theorem specialization_natural [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z) (hf : f ≫ q = p) (x : D.rigid.obj) :
    specialMapOf f hf (specialization D x) =
      specialization E ((D.map E .formal f hf).hom.base x) :=
  Subtype.ext (Specialization.point_natural D E f hf x)

end Masullo.Foundations.PrismaticSite.AOmega
