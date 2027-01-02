module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Chart

/-!
# Integral points of ordinary rational charts

Paper: Complete I.3.5.3.1, pp. 102–103. For the rational case of Sch1,
Lemma 4.5, use the completed localization in the category of Huber pairs.
The target need not be sheafy.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open Filter Topology UniformSpace TauCeti.Localization
open scoped Pointwise

variable {A B : TateChart.{0}} {p : ℕ} {E : Type} [CommRing E]

local notation "O" X:max => adicPlus.obj (op X)
local notation "G" => GenericRing p E
local notation "Q" => GenericRing.pair p E

section

private theorem away (hp : IsPseudoUniformizer (p : A.R)) :
    IsLocalization.Away (p : A.pair.plus) A.R :=
  A.pair.plus.isLocalizationAway_of_isOpen A.pair.isRingOfIntegralElements.isOpen _
    (by rw [SubringClass.coe_natCast]; exact hp.isTopologicallyNilpotent)
    (by rw [SubringClass.coe_natCast]; exact hp.isUnit)

private theorem automatic (hp : IsPseudoUniformizer (p : A.R)) (u : A.R →+* G)
    (h : ∀ x : A.pair.plus, u x ∈ (algebraMap E G).range) : Continuous u := by
  obtain ⟨P, hP, _⟩ := A.sheaf.exists_compatible_isSheaf
  apply continuous_of_continuousAt_zero u
  rw [ContinuousAt, map_zero]
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨n, hn⟩ := (GenericRing.presentation p E).isBounded_ringOfDefinition.exists_pow_mul_subset
    (generic_pseudoUniformizer p E).isTopologicallyNilpotent hU
  rw [GenericRing.presentation_ring] at hn
  refine (hp.hasBasis_nhds_zero P).mem_iff.mpr ⟨n, trivial, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change u ((p : A.R) ^ n * x) ∈ U
  rw [map_mul, map_pow, map_natCast]
  exact hn ⟨_, rfl, _, h ⟨x, hP hx⟩, rfl⟩

end

/-- Extend an arbitrary integral function map by inverting p. -/
def extend (hp : IsPseudoUniformizer (p : A.R)) (f : O A.space →+* E) :
    Pair.Hom A.pair Q := by
  have := away hp
  let v := (algebraMap E G).comp (f.comp (chartPlus A).symm.toRingHom)
  have hv : IsUnit (v (p : A.pair.plus)) := by
    rw [map_natCast]
    exact (generic_pseudoUniformizer p E).isUnit
  let u := IsLocalization.Away.lift (S := A.R) _ hv
  have h (x : A.pair.plus) : u x ∈ (algebraMap E G).range :=
    ⟨_, (IsLocalization.Away.lift_eq (S := A.R) _ hv x).symm⟩
  refine ⟨u, automatic hp u h, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := h ⟨x, hx⟩
  rw [← show algebraMap E G y = u x from hy]
  exact GenericRing.map_mem p E y

theorem extend_apply (hp : IsPseudoUniformizer (p : A.R)) (f : O A.space →+* E)
    (x : O A.space) :
    (extend hp f).toRingHom (chartPlus A x).val = algebraMap E G (f x) := by
  have := away hp
  let v := (algebraMap E G).comp (f.comp (chartPlus A).symm.toRingHom)
  have hv : IsUnit (v (p : A.pair.plus)) := by
    rw [map_natCast]
    exact (generic_pseudoUniformizer p E).isUnit
  exact (IsLocalization.Away.lift_eq (S := A.R) _ hv (chartPlus A x)).trans
    (congrArg ((algebraMap E G).comp f) ((chartPlus A).symm_apply_apply x))

private theorem extPlus (hp : IsPseudoUniformizer (p : A.R)) {u v : A.R →+* G}
    (h : ∀ x : O A.space, u (chartPlus A x).val = v (chartPlus A x).val) : u = v := by
  have := away hp
  refine IsLocalization.ringHom_ext (.powers (p : A.pair.plus)) (RingHom.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := (chartPlus A).surjective y
  exact h x

/-- Integral pullback on the chart is the restriction of the pair morphism. -/
theorem pull_val (i : B.space ⟶ A.space) (x : O A.space) :
    (chartPlus B (adicPlus.map i.op x)).val = ringMap i (chartPlus A x).val := by
  have h := chartPlus_natural (A := A) (B := B) (ofPairHomEquiv A.sheaf B.sheaf i) x
  erw [comapOfPair_ofPairHomEquiv A.sheaf B.sheaf i] at h
  exact h

theorem pseudoMap (hp : IsPseudoUniformizer (p : A.R)) (i : B.space ⟶ A.space) :
    IsPseudoUniformizer (p : B.R) := by
  have h := hp.map (ofPairHomEquiv A.sheaf B.sheaf i).continuous_toRingHom
  rwa [map_natCast] at h

/-- The generic extensions commute with every ordinary restriction. -/
theorem extend_comp (hp : IsPseudoUniformizer (p : A.R)) (i : B.space ⟶ A.space)
    (g : O B.space →+* E) :
    (extend (pseudoMap hp i) g).toRingHom.comp (ringMap i) =
      (extend hp (g.comp (adicPlus.map i.op).hom)).toRingHom := by
  apply extPlus hp
  intro x
  rw [RingHom.comp_apply, ← pull_val, extend_apply, extend_apply]
  rfl

section

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : E)}) E]
  [IsIntegrallyClosedIn E (GenericRing p E)]

/-- Restrict a Huber pair morphism to the actual integral functions. -/
def restrict (hr : (p : E) ∈ E⁰) (u : Pair.Hom A.pair Q) : O A.space →+* E :=
  (closedPlus p hr inferInstance).symm.toRingHom.comp
    ((u.toRingHom.restrict _ _ u.map_mem_plus).comp (chartPlus A).toRingHom)

theorem restrict_apply (hr : (p : E) ∈ E⁰) (u : Pair.Hom A.pair Q) (x : O A.space) :
    algebraMap E G (restrict hr u x) = u.toRingHom (chartPlus A x).val :=
  (closedPlus_val p hr inferInstance (restrict hr u x)).symm.trans <|
  congrArg Subtype.val ((closedPlus p hr inferInstance).apply_symm_apply
    (u.toRingHom.restrict _ _ u.map_mem_plus (chartPlus A x)))

/-- No continuity datum on a map of integral functions is needed. -/
theorem extend_bijective (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰) :
    Function.Bijective (extend (E := E) hp) := by
  constructor
  · intro f g h
    refine RingHom.ext fun x => KummerTorus.away_injective G hr ?_
    rw [← extend_apply hp f, ← extend_apply hp g, h]
  · intro u
    refine ⟨restrict hr u, Pair.Hom.ext (extPlus hp fun x => ?_)⟩
    rw [extend_apply, restrict_apply]

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
