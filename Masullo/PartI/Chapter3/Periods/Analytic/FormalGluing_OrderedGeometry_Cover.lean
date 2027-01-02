module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains_Cover

/-!
# Ordered intersections as the summands of the Čech nerve

Paper: Complete I.3.5.3.2, p. 103. Each vertex selects its own summand
of the disjoint union. The resulting opens partition the entire level.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits AlgebraicGeometry Opposite ProperPunctured WidePullback
universe u

variable {X : Scheme.{u}} (U : Scheme.OpenCover.{u} X)
local notation "ar(" n ")" => (fun _ : Fin (SimplexCategory.len n + 1) => Sigma.desc U.f)
local notation "L(" n ")" => widePullback X _ ar(n)
local notation "V(" t ")" => intersection U t

section
variable {n : SimplexCategory} (t : Fin (n.len + 1) → U.I₀)

private theorem contained (i : Fin (n.len + 1)) :
    Set.range (V(t)).ι ⊆ Set.range (U.f (t i)) := by
  rw [Scheme.Opens.range_ι]
  exact show V(t) ≤ (U.f (t i)).opensRange from iInf_le _ i

private def component (i : Fin (n.len + 1)) : (V(t)).toScheme ⟶ U.X (t i) :=
  IsOpenImmersion.lift (U.f (t i)) (V(t)).ι (contained U t i)

private theorem component_fac (i : Fin (n.len + 1)) :
    component U t i ≫ U.f (t i) = (V(t)).ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- Scheme map given at each vertex by inclusion in the specified summand. -/
@[expose] def orderedMap : (V(t)).toScheme ⟶ L(n) :=
  let h (i) : Set.range (V(t)).ι ⊆ Set.range (U.f (t i)) := by
    rw [Scheme.Opens.range_ι]
    exact show V(t) ≤ (U.f (t i)).opensRange from iInf_le _ i
  WidePullback.lift (V(t)).ι
    (fun i => IsOpenImmersion.lift (U.f (t i)) (V(t)).ι (h i) ≫ Sigma.ι U.X (t i))
    (fun i => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Sigma.ι_comp_desc U.f (t i))).trans
        (IsOpenImmersion.lift_fac _ _ _)))

private theorem vertex (i : Fin (n.len + 1)) :
    orderedMap U t ≫ π ar(n) i = component U t i ≫ Sigma.ι U.X (t i) :=
  lift_π _ _ _ _ _

private theorem over : orderedMap U t ≫ base ar(n) = (V(t)).ι :=
  lift_base _ _ _ _

private def patch : (L(n)).Opens :=
  ⨅ i, π ar(n) i ⁻¹ᵁ (Sigma.ι U.X (t i)).opensRange

private theorem mem_patch (z : (L(n) : Scheme.{u})) :
    z ∈ (patch U t : Set _) ↔ ∀ i, π ar(n) i z ∈ Set.range (Sigma.ι U.X (t i)) := by
  rw [patch, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

private theorem factors {Y : Scheme.{u}} (f : Y ⟶ L(n))
    (h : Set.range f ⊆ (patch U t : Set _)) :
    ∃ a : Y ⟶ (V(t)).toScheme, a ≫ orderedMap U t = f := by
  have hi (i) : Set.range (f ≫ π ar(n) i) ⊆ Set.range (Sigma.ι U.X (t i)) := by
    rintro _ ⟨z, rfl⟩
    exact (mem_patch U t _).mp (h ⟨z, rfl⟩) i
  let b i := IsOpenImmersion.lift _ _ (hi i)
  have hb (i) : b i ≫ Sigma.ι U.X (t i) = f ≫ π ar(n) i := IsOpenImmersion.lift_fac _ _ _
  have hc (i) : b i ≫ U.f (t i) = f ≫ base ar(n) := by
    rw [← Sigma.ι_comp_desc U.f (t i), ← Category.assoc, hb, Category.assoc]
    exact congrArg (f ≫ ·) (π_arrow ar(n) i)
  have hr : Set.range (f ≫ base ar(n)) ⊆ Set.range (V(t)).ι := by
    rw [Scheme.Opens.range_ι, intersection, TopologicalSpace.Opens.coe_iInf]
    rintro _ ⟨z, rfl⟩
    exact Set.mem_iInter.mpr fun i => ⟨b i z, by rw [← Scheme.Hom.comp_apply, hc]⟩
  let a := IsOpenImmersion.lift _ _ hr
  have ha : a ≫ (V(t)).ι = f ≫ base ar(n) := IsOpenImmersion.lift_fac _ _ _
  refine ⟨a, WidePullback.hom_ext ar(n) _ _ (fun i => ?_) ?_⟩
  · have e : a ≫ component U t i = b i := by
      rw [← cancel_mono (U.f (t i)), Category.assoc, component_fac, ha, hc]
    rw [Category.assoc, vertex, ← Category.assoc, e, hb]
  · rw [Category.assoc, over, ha]

private theorem into_patch : Set.range (orderedMap U t) ⊆ (patch U t : Set _) := by
  rintro _ ⟨z, rfl⟩
  exact (mem_patch U t _).mpr fun i => ⟨component U t i z, by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, vertex]⟩

private theorem ordered_open : IsOpenImmersion (orderedMap U t) := by
  let P := patch U t
  obtain ⟨a, ha⟩ := factors U t P.ι (Scheme.Opens.range_ι P).le
  have h : Set.range (orderedMap U t) ⊆ Set.range P.ι :=
    (into_patch U t).trans (Scheme.Opens.range_ι P).ge
  let b := IsOpenImmersion.lift _ _ h
  have hb : b ≫ P.ι = orderedMap U t := IsOpenImmersion.lift_fac _ _ _
  have : IsIso b := by
    refine ⟨a, ?_, ?_⟩
    · rw [← cancel_mono (V(t)).ι, Category.id_comp, ← over U t, ← Category.assoc,
        Category.assoc b a, ha, hb]
    · rw [← cancel_mono P.ι, Category.id_comp, Category.assoc, hb, ha]
  rw [← hb]
  infer_instance

end

/-- The ordered intersections exhibit the whole level as a coproduct. -/
theorem ordered_coproduct (n : SimplexCategory) :
    Nonempty (IsColimit (Cofan.mk L(n) (orderedMap U (n := n)))) := by
  have := ordered_open U (n := n)
  refine nonempty_isColimit_cofanMk_of _ (top_unique ?_) ?_
  · intro z _
    have h (i) : ∃ j, π ar(n) i z ∈ Set.range (Sigma.ι U.X j) := by
      obtain ⟨⟨j, y⟩, e⟩ := (sigmaMk U.X).surjective (π ar(n) i z)
      exact ⟨j, y, (sigmaMk_mk U.X j y).symm.trans e⟩
    choose t ht using h
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t, ?_⟩
    let P := patch U t
    obtain ⟨a, ha⟩ := factors U t P.ι (Scheme.Opens.range_ι P).le
    have hz : z ∈ Set.range P.ι := (Scheme.Opens.range_ι P).ge ((mem_patch U t z).mpr ht)
    obtain ⟨y, rfl⟩ := hz
    exact ⟨a y, by rw [← Scheme.Hom.comp_apply, ha]⟩
  · intro t s h W ht hs z hz
    have h₁ := (mem_patch U t z).mp (into_patch U t (ht hz))
    have h₂ := (mem_patch U s z).mp (into_patch U s (hs hz))
    apply False.elim ∘ h
    funext i
    obtain ⟨a, ha⟩ := h₁ i
    obtain ⟨b, hb⟩ := h₂ i
    exact congrArg Sigma.fst ((sigmaι_eq_iff U.X _ _ _ _).mp (ha.trans hb.symm))

/-- Global sections take the ordered decomposition to a product. -/
theorem ordered_product (n : SimplexCategory) :
    Nonempty (IsLimit (Fan.mk ((chartRings U).obj n)
      (fun t : Fin (n.len + 1) → U.I₀ => (orderedMap U t).appTop))) :=
  ⟨isLimitFanMkObjOfIsLimit Scheme.Γ _ _ (Cofan.IsColimit.op (ordered_coproduct U n).some)⟩

/-- Identification of the projection in the affine Čech diagram with
the restriction to its specified summand. -/
@[expose] def TupleFormula : Prop :=
  ∀ (n : SimplexCategory) (t : Fin (n.len + 1) → U.I₀),
    tupleRingMap U t = (orderedMap U t).appTop

/-- The product cone with the original ordered projections. -/
theorem tupleRingMap_limit (h : TupleFormula U) (n : SimplexCategory) :
    Nonempty (IsLimit (Fan.mk ((chartRings U).obj n) (tupleRingMap U (n := n)))) := by
  rw [funext (h n)]
  exact ordered_product U n

section
variable {l n : SimplexCategory} (a : l ⟶ n) (t : Fin (n.len + 1) → U.I₀)
local notation "s" => (t ∘ a.toOrderHom)

private theorem ordered_natural (r : (V(t)).toScheme ⟶ (V(s)).toScheme)
    (hr : r ≫ (V(s)).ι = (V(t)).ι) :
    orderedMap U t ≫ ((Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp.map a).unop = r ≫ orderedMap U s := by
  refine WidePullback.hom_ext ar(l) _ _ (fun i => ?_) ?_
  · have e : ((Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp.map a).unop ≫ π ar(l) i = π ar(n) (a.toOrderHom i) := lift_π _ _ _ _ i
    have hc : r ≫ component U s i = component U t (a.toOrderHom i) := by
      apply (cancel_mono (U.f (s i))).mp
      rw [Category.assoc, component_fac, hr]
      exact (component_fac U t _).symm
    rw [Category.assoc, e, vertex, Category.assoc, vertex, ← Category.assoc, hc]
    rfl
  · have e : ((Arrow.mk (Sigma.desc U.f)).cechNerve.rightOp.map a).unop ≫ base ar(l) = base ar(n) := lift_base _ _ _ _
    rw [Category.assoc, e, over, Category.assoc, over, hr]

/-- Selecting vertices of an ordered intersection acts on sections by restriction. -/
theorem tupleRingMap_natural (h : TupleFormula U)
    (r : (V(t)).toScheme ⟶ (V(s)).toScheme) (hr : r ≫ (V(s)).ι = (V(t)).ι) :
    (chartRings U).map a ≫ tupleRingMap U t = tupleRingMap U s ≫ r.appTop := by
  rw [h, h]
  exact (Scheme.Hom.comp_appTop _ _).symm.trans
    ((congrArg Scheme.Hom.appTop (ordered_natural U a t r hr)).trans (Scheme.Hom.comp_appTop _ _))

end
end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
