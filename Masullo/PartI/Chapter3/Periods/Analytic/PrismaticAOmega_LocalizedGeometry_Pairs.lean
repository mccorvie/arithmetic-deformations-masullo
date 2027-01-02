module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Geometric
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Pairs_Imports

/-!
# Huber pairs of generic fibres of complete rings

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5 and Proposition 9.14. For a ring `B` the
pair `GenericRing.pair p B` has ring `B[1/p]`, the topology in which the image of `B` is open with its
`p`-adic topology, and as plus ring the integral closure of the image of `B`.

* `genericDesc` and `genericHom` are the maps of Huber pairs given by maps of integral models.
* `genericHom_finiteEtale`: a finite map of integral models which is étale after inverting `p` gives
  a finite étale map of Huber pairs. Both the topology and the plus ring are determined.
* `awayToRationalPair` and `rationalToAwayPair` are inverse isomorphisms of Huber pairs between the
  generic fibre of the completed localization `B[1/s]` and the rational localization at the locus
  `|s| = 1`. In particular the plus rings agree, see `awayToRationalPair_plus`.
* `rational_noetherian`, `away_noetherian`: strong noetherianity passes to these localizations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Huber Filter Topology affineGeneric
open AnalyticSite
open scoped nonZeroDivisors Pointwise

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

section Desc

variable {B E : Type} [CommRing B] [CommRing E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsHuberRing E] (n : ℕ) (Y : Chart E)

private theorem desc_continuous (hn : IsPseudoUniformizer (n : E)) (u : GenericRing n B →+* E)
    (hu : ∀ b, u (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition) :
    Continuous u := by
  apply continuous_of_continuousAt_zero u
  rw [ContinuousAt, map_zero]
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨k, hk⟩ := Y.presentation.isBounded_ringOfDefinition.exists_pow_mul_subset
    hn.isTopologicallyNilpotent hU
  refine (GenericRing.basis n B).mem_iff.mpr ⟨k, trivial, fun z hz => ?_⟩
  obtain ⟨b, rfl⟩ := mem_awayNhd.mp hz
  rw [Set.mem_preimage, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
  exact hk ⟨_, rfl, _, hu b, rfl⟩

private theorem desc_plus (u : GenericRing n B →+* E)
    (hu : ∀ b, u (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition)
    (z : GenericRing n B) (hz : z ∈ (GenericRing.pair n B).plus) : u z ∈ Y.pair.plus := by
  let S := (GenericRing.presentation n B).ringOfDefinition
  have h : ∀ a ∈ S, u a ∈ Y.pair.plus := by
    rw [show S = _ from GenericRing.presentation_ring n B]
    rintro _ ⟨b, rfl⟩
    exact Y.le_plus (hu b)
  have hi : IsIntegral S z := hz
  apply Subring.isIntegrallyClosedIn_iff.mp Y.pair.isRingOfIntegralElements.isIntegrallyClosedIn
  exact hi.map_of_comp_eq (u.restrict S Y.pair.plus h) u (RingHom.ext fun _ => rfl)

/-- A map into a ring of definition extends to a map of Huber pairs from the generic fibre. -/
def genericDesc (hn : IsPseudoUniformizer (n : E)) (u : B →+* E)
    (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) :
    Huber.Pair.Hom (GenericRing.pair n B) Y.pair :=
  let h : IsUnit (u (n : B)) := by rw [map_natCast]; exact hn.isUnit
  let l := IsLocalization.Away.lift (S := GenericRing n B) (n : B) h
  have hl : ∀ b, l (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition :=
    fun b => (IsLocalization.Away.lift_eq (S := GenericRing n B) _ h b).symm ▸ hu b
  ⟨l, desc_continuous n Y hn l hl, desc_plus n Y l hl⟩

theorem genericDesc_apply (hn : IsPseudoUniformizer (n : E)) (u : B →+* E)
    (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) (b : B) :
    (genericDesc n Y hn u hu).toRingHom (algebraMap B (GenericRing n B) b) = u b :=
  IsLocalization.Away.lift_eq (S := GenericRing n B) (n : B) (g := u)
    (by rw [map_natCast]; exact hn.isUnit) b

/-- Maps of Huber pairs out of the generic fibre are determined on the integral model. -/
theorem genericPair_ext {Z : Huber.Pair E} {u v : Huber.Pair.Hom (GenericRing.pair n B) Z}
    (h : ∀ b, u.toRingHom (algebraMap B (GenericRing n B) b) =
      v.toRingHom (algebraMap B (GenericRing n B) b)) : u = v :=
  Huber.Pair.Hom.ext (IsLocalization.ringHom_ext (.powers (n : B)) (RingHom.ext h))

end Desc

section Hom

variable (p : ℕ) {B B' B'' : Type} [CommRing B] [CommRing B'] [CommRing B'']

theorem generic_pseudoUniformizer (B : Type) [CommRing B] :
    IsPseudoUniformizer (p : GenericRing p B) := by
  rw [← map_natCast (algebraMap B (GenericRing p B))]
  exact isPseudoUniformizer_algebraMap_of_hasBasis (GenericRing.basis p B)

theorem generic_mem_definition (b : B) : algebraMap B (GenericRing p B) b ∈
    (genericChart p B).presentation.ringOfDefinition := by
  rw [genericChart, GenericRing.presentation_ring]
  exact ⟨_, rfl⟩

/-- The map of Huber pairs on generic fibres induced by a map of integral models. -/
def genericHom (u : B →+* B') :
    Huber.Pair.Hom (GenericRing.pair p B) (GenericRing.pair p B') :=
  genericDesc p (genericChart p B') (generic_pseudoUniformizer p B')
    ((algebraMap B' (GenericRing p B')).comp u) (fun _ => generic_mem_definition p _)

theorem genericHom_apply (u : B →+* B') (b : B) :
    (genericHom p u).toRingHom (algebraMap B (GenericRing p B) b) =
      algebraMap B' (GenericRing p B') (u b) :=
  genericDesc_apply p (genericChart p B') (generic_pseudoUniformizer p B') _ _ b

/-- The underlying ring map is the map used for the algebras of the Kummer tower. -/
theorem genericHom_ring (u : B →+* B') :
    (genericHom p u).toRingHom = localMap p (GenericRing p B) (GenericRing p B') u :=
  IsLocalization.ringHom_ext (.powers (p : B)) (RingHom.ext fun b =>
    (genericHom_apply p u b).trans (localMap_apply p _ _ u b).symm)

theorem genericHom_id : genericHom p (RingHom.id B) = Huber.Pair.Hom.id _ :=
  genericPair_ext p fun b => (genericHom_apply p (RingHom.id B) b).trans <| by
    rw [Huber.Pair.Hom.toRingHom_id]
    rfl

theorem genericHom_comp (u : B →+* B') (v : B' →+* B'') :
    genericHom p (v.comp u) = (genericHom p v).comp (genericHom p u) :=
  genericPair_ext p fun b => (genericHom_apply p (v.comp u) b).trans <| by
    rw [Huber.Pair.Hom.toRingHom_comp]
    exact ((congrArg (genericHom p v).toRingHom (genericHom_apply p u b)).trans
      (genericHom_apply p v (u b))).symm

theorem genericHom_congr {u v : B →+* B'} (h : u = v) : genericHom p u = genericHom p v := by
  rw [h]

private theorem closure_le_closed {D : Type} [CommRing D] {R S : Subring D}
    [IsIntegrallyClosedIn S D] (h : R ≤ S) : (integralClosure R D).toSubring ≤ S := by
  intro z hz
  have hi : IsIntegral R z := hz
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance
    (hi.map_of_comp_eq (Subring.inclusion h) (RingHom.id D) (RingHom.ext fun _ => rfl))

/-- For a finite map of integral models the plus ring of the target is the integral closure of the
image of the plus ring of the source. -/
theorem genericHom_plus (u : B →+* B') (hu : u.Finite) : (GenericRing.pair p B').plus =
    (integralClosure ((GenericRing.pair p B).plus.map (genericHom p u).toRingHom)
      (GenericRing p B')).toSubring := by
  apply le_antisymm
  · have h : (GenericRing.presentation p B').ringOfDefinition ≤
        (integralClosure ((GenericRing.pair p B).plus.map (genericHom p u).toRingHom)
          (GenericRing p B')).toSubring := by
      rw [GenericRing.presentation_ring]
      let := u.toAlgebra
      have : Module.Finite B B' := hu
      rintro _ ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := B) y).map_of_comp_eq
        (((algebraMap B' (GenericRing p B')).comp u).codRestrict
          ((GenericRing.pair p B).plus.map (genericHom p u).toRingHom)
          fun x => ⟨_, GenericRing.map_mem p B x, genericHom_apply p u x⟩)
        (algebraMap B' (GenericRing p B')) (RingHom.ext fun _ => rfl)
    exact closure_le_closed h
  · have := (GenericRing.pair p B').isRingOfIntegralElements.isIntegrallyClosedIn
    apply closure_le_closed
    rintro _ ⟨x, hx, rfl⟩
    exact (genericHom p u).map_mem_plus x hx

theorem generic_hausdorff [Done(p, B)] (hB : (p : B) ∈ B⁰) : T2Space (GenericRing p B) :=
  t2Space_of_hasBasis (GenericRing.basis p B) hB

theorem generic_complete [Done(p, B)] (hB : (p : B) ∈ B⁰) : CompleteSpace (GenericRing p B) :=
  completeSpace_of_hasBasis (GenericRing.basis p B) hB

/-- Paper: BMS Lemma 5.5. A finite map of `p`-complete integral models which is étale after inverting
`p` gives a finite étale map of Huber pairs. The `p`-adic topology is the natural topology of a finite
module, and the plus ring is the integral closure of the image of the plus ring of the base. -/
theorem genericHom_finiteEtale [Done(p, B)] [Done(p, B')] (hB : (p : B) ∈ B⁰)
    (hB' : (p : B') ∈ B'⁰) (u : B →+* B') (hu : u.Finite)
    (he : (genericHom p u).toRingHom.Finite ∧ (genericHom p u).toRingHom.Etale) :
    (genericHom p u).IsFiniteEtale := by
  refine ⟨he.1, he.2, ?_, genericHom_plus p u hu⟩
  have := generic_hausdorff p hB'
  have := generic_complete p hB'
  have := generic_complete p hB
  let := (genericHom p u).toRingHom.toAlgebra
  have : Module.Finite (GenericRing p B) (GenericRing p B') := he.1
  have : ContinuousSMul (GenericRing p B) (GenericRing p B') :=
    continuousSMul_of_algebraMap _ _ (genericHom p u).continuous_toRingHom
  have : (uniformity (GenericRing p B')).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact IsTateRing.isModuleTopology (A := GenericRing p B) (M := GenericRing p B')

/-- The complete Tate chart of the generic fibre of a `p`-complete ring. -/
@[expose] def integralChart (B : Type) [CommRing B] [Done(p, B)] (hB : (p : B) ∈ B⁰)
    (hN : IsStronglyNoetherian (GenericRing p B)) : TateChart.{0} :=
  letI := generic_hausdorff p hB
  letI := generic_complete p hB
  { R := GenericRing p B
    pair := GenericRing.pair p B
    sheaf := isSheafyForEveryPresentation_of_isStronglyNoetherian
      (GenericRing.pair p B).isRingOfIntegralElements }

end Hom

section Rational

variable (p : ℕ) {B : Type} [CommRing B] (s : B)

local notation "Q" => Chart.localizedPair (genericChart p B) (algebraMap B (GenericRing p B) s)
local notation "W" => AwayRing p s

private theorem rational_uniformizer : IsPseudoUniformizer (p : ratLoc (genericChart p B).presentation
    {1} (algebraMap B (GenericRing p B) s) ((genericChart p B).denominator _)) := by
  have h := (generic_pseudoUniformizer p B).map (rationalMap p s).continuous_toRingHom
  rwa [map_natCast] at h

/-- The map of Huber pairs from the generic fibre of the completed localization `B[1/s]` to the
rational localization at the locus `|s| = 1`. -/
def awayToRationalPair : Huber.Pair.Hom (GenericRing.pair p W) Q :=
  genericDesc p ((genericChart p B).localizedChart (algebraMap B (GenericRing p B) s))
    (rational_uniformizer p s) ((Subring.subtype _).comp (awayToRational p s))
    (fun w => (awayToRational p s w).property)

theorem awayToRationalPair_apply (w : W) :
    (awayToRationalPair p s).toRingHom (algebraMap W (GenericRing p W) w) =
      Subtype.val (awayToRational p s w) :=
  genericDesc_apply p ((genericChart p B).localizedChart (algebraMap B (GenericRing p B) s))
    (rational_uniformizer p s) ((Subring.subtype _).comp (awayToRational p s))
    (fun w => (awayToRational p s w).property) w

/-- The comparison is a map under the generic fibre of `B`. -/
theorem awayToRationalPair_comp :
    (awayToRationalPair p s).comp (genericHom p (toAway p s)) = rationalMap p s := by
  apply genericPair_ext p
  intro b
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, genericHom_apply, awayToRationalPair_apply,
    awayToRational_apply, toRational_val]

variable [Fact p.Prime]

private theorem exists_rationalToAway (hB : (p : B) ∈ B⁰) :
    ∃ g : Huber.Pair.Hom Q (GenericRing.pair p W),
      g.comp (rationalMap p s) = genericHom p (toAway p s) := by
  have hW : (p : W) ∈ W⁰ := away_regular s hB
  have : T2Space (GenericRing p W) := generic_hausdorff p hW
  have : CompleteSpace (GenericRing p W) := generic_complete p hW
  obtain ⟨g, hg, -⟩ := (genericChart p B).exists_localizedLift
    (algebraMap B (GenericRing p B) s) (genericChart p W) (genericHom p (toAway p s))
    (by
      rw [show (genericChart p B).presentation.ringOfDefinition =
        (algebraMap B (GenericRing p B)).range from GenericRing.presentation_ring p B]
      rintro _ ⟨b, rfl⟩
      rw [genericHom_apply]
      exact generic_mem_definition p _)
    (by
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp (toAway_unit p s)
      refine ⟨algebraMap W (GenericRing p W) y, generic_mem_definition p y, ?_⟩
      rw [genericHom_apply, ← map_mul, hy, map_one])
  exact ⟨g, hg⟩

/-- The map of Huber pairs from the rational localization at the locus `|s| = 1` to the generic
fibre of the completed localization `B[1/s]`. -/
def rationalToAwayPair (hB : (p : B) ∈ B⁰) : Huber.Pair.Hom Q (GenericRing.pair p W) :=
  (exists_rationalToAway p s hB).choose

theorem rationalToAwayPair_comp (hB : (p : B) ∈ B⁰) :
    (rationalToAwayPair p s hB).comp (rationalMap p s) = genericHom p (toAway p s) :=
  (exists_rationalToAway p s hB).choose_spec

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The two maps of Huber pairs are
inverse to each other. -/
theorem awayToRationalPair_left (hB : (p : B) ∈ B⁰) :
    (awayToRationalPair p s).comp (rationalToAwayPair p s hB) = Huber.Pair.Hom.id _ := by
  apply (genericChart p B).localized_ext
  refine (Huber.Pair.Hom.comp_assoc _ _ _).trans (Eq.trans ?_ (Huber.Pair.Hom.id_comp _).symm)
  exact (congrArg (awayToRationalPair p s).comp (rationalToAwayPair_comp p s hB)).trans
    (awayToRationalPair_comp p s)

theorem awayToRationalPair_right (hB : (p : B) ∈ B⁰) :
    (rationalToAwayPair p s hB).comp (awayToRationalPair p s) = Huber.Pair.Hom.id _ := by
  have hW : (p : W) ∈ W⁰ := away_regular s hB
  have : T2Space (GenericRing p W) := generic_hausdorff p hW
  apply genericPair_ext p
  intro w
  have hi : Function.Injective (awayToRationalPair p s).toRingHom := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (p : W) z
    have h := congrArg (awayToRationalPair p s).toRingHom ha
    rw [map_mul, hz, zero_mul, awayToRationalPair_apply] at h
    have h0 : a = 0 := (awayToRational_bijective p s hB).1
      (Subtype.ext (h.symm.trans (congrArg Subtype.val (map_zero (awayToRational p s))).symm))
    rw [h0, map_zero] at ha
    exact ((IsLocalization.Away.algebraMap_isUnit (p : W)).pow k).mul_left_eq_zero.mp ha
  apply hi
  have h := congrArg Huber.Pair.Hom.toRingHom (awayToRationalPair_left p s hB)
  rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_id] at h
  rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_id]
  exact DFunLike.congr_fun h _

/-- The comparison of rings after inverting `p`. -/
def awayRationalRingEquiv (hB : (p : B) ∈ B⁰) : GenericRing p W ≃+* ratLoc
    (genericChart p B).presentation {1} (algebraMap B (GenericRing p B) s)
      ((genericChart p B).denominator _) :=
  RingEquiv.ofRingHom (awayToRationalPair p s).toRingHom (rationalToAwayPair p s hB).toRingHom
    (by rw [← Huber.Pair.Hom.toRingHom_comp, awayToRationalPair_left, Huber.Pair.Hom.toRingHom_id])
    (by rw [← Huber.Pair.Hom.toRingHom_comp, awayToRationalPair_right, Huber.Pair.Hom.toRingHom_id])

theorem awayRationalRingEquiv_apply (hB : (p : B) ∈ B⁰) (x : GenericRing p W) :
    awayRationalRingEquiv p s hB x = (awayToRationalPair p s).toRingHom x := by rfl

theorem awayRationalRingEquiv_symm_apply (hB : (p : B) ∈ B⁰) (x) :
    (awayRationalRingEquiv p s hB).symm x = (rationalToAwayPair p s hB).toRingHom x := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison is a homeomorphism for the `p`-adic
topology of `B[1/s]` and the topology of the rational localization. -/
theorem awayRationalRingEquiv_homeomorph (hB : (p : B) ∈ B⁰) :
    IsHomeomorph (awayRationalRingEquiv p s hB) :=
  (Homeomorph.mk (awayRationalRingEquiv p s hB).toEquiv
    (awayToRationalPair p s).continuous_toRingHom
    (rationalToAwayPair p s hB).continuous_toRingHom).isHomeomorph

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The plus ring of the rational localization corresponds
to the integral closure of the completed localization `B[1/s]`. -/
theorem awayToRationalPair_plus (hB : (p : B) ∈ B⁰) (x : GenericRing p W) :
    awayRationalRingEquiv p s hB x ∈ (Q).plus ↔ x ∈ (GenericRing.pair p W).plus := by
  refine ⟨fun h => ?_, (awayToRationalPair p s).map_mem_plus x⟩
  have h' := (rationalToAwayPair p s hB).map_mem_plus _ h
  rw [← awayRationalRingEquiv_symm_apply, RingEquiv.symm_apply_apply] at h'
  exact h'

/-- A rational localization of a strongly noetherian generic fibre is strongly noetherian. -/
theorem rational_noetherian (hN : IsStronglyNoetherian (GenericRing p B)) :
    IsStronglyNoetherian (ratLoc (genericChart p B).presentation {1}
      (algebraMap B (GenericRing p B) s) ((genericChart p B).denominator _)) := by
  let X := genericChart p B
  let t := algebraMap B (GenericRing p B) s
  have ho : IsOpen (Ideal.span (({1} : Finset (GenericRing p B)) : Set (GenericRing p B)) :
      Set (GenericRing p B)) := by
    simp only [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe, isOpen_univ]
  have h := X.presentation.isTopologicallyFiniteType_toCompletionLocHom X.pair X.le_plus {1} t
    (Localization.Away t) (X.denominator t)
    (Ideal.isOpen_of_isOpen_subideal (Ideal.span_mono (Set.subset_insert _ _)) ho)
  exact h.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian

/-- The generic fibre of the completed localization of a strongly noetherian generic fibre is
strongly noetherian. -/
theorem away_noetherian (hB : (p : B) ∈ B⁰) (hN : IsStronglyNoetherian (GenericRing p B)) :
    IsStronglyNoetherian (GenericRing p W) :=
  (isStronglyNoetherian_congr (awayRationalRingEquiv p s hB)
    (awayToRationalPair p s).continuous_toRingHom
    (rationalToAwayPair p s hB).continuous_toRingHom).mpr (rational_noetherian p s hN)

end Rational

end Masullo.Foundations.PrismaticSite.LocalizedTower
