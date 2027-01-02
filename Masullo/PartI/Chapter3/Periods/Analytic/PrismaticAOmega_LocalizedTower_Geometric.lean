module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Frame

/-!
# The localized tower and rational localization on the generic fibre

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. Let `B` be a
`p`-complete ring in which `p` is regular and let `s : B` be arbitrary. The rational localization
of the Tate ring `B[1/p]` at the locus `|s| = 1` has ring of definition the `p`-completion of
`B[1/s]`. This applies to every finite level and to the completed limit of the Kummer tower of a
fixed frame, for an arbitrary `f` in `𝒪_C ⊗ R`. No element is assumed to descend to `R`.

* `rationalEquiv` is the comparison for a general ring `B` and `rationalEquiv_change` its
  functoriality.
* `localStageRational` and `localLimitRational` are the comparisons for the localized tower, with
  their compatibility with transition maps and Kummer actions.
* `frameLevelRational` is the comparison for the finite models of the pro-object of a very small
  frame.
* `modelRational` is the comparison at level zero with the presentation of the period model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Huber Filter Topology affineGeneric
open scoped TensorProduct nonZeroDivisors NormedField Valued Pointwise

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

section Maps

variable {B E : Type} [CommRing B] [CommRing E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsHuberRing E] (n : ℕ) (Y : Chart E)

private theorem lift_continuous (hn : IsPseudoUniformizer (n : E)) (u : GenericRing n B →+* E)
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

private theorem lift_plus (u : GenericRing n B →+* E)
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
private def pairLift (hn : IsPseudoUniformizer (n : E)) (u : B →+* E)
    (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) :
    Huber.Pair.Hom (GenericRing.pair n B) Y.pair :=
  let h : IsUnit (u (n : B)) := by rw [map_natCast]; exact hn.isUnit
  let l := IsLocalization.Away.lift (S := GenericRing n B) (n : B) h
  have hl : ∀ b, l (algebraMap B (GenericRing n B) b) ∈ Y.presentation.ringOfDefinition :=
    fun b => (IsLocalization.Away.lift_eq (S := GenericRing n B) _ h b).symm ▸ hu b
  ⟨l, lift_continuous n Y hn l hl, lift_plus n Y l hl⟩

private theorem pairLift_apply (hn : IsPseudoUniformizer (n : E)) (u : B →+* E)
    (hu : ∀ b, u b ∈ Y.presentation.ringOfDefinition) (b : B) :
    (pairLift n Y hn u hu).toRingHom (algebraMap B (GenericRing n B) b) = u b :=
  IsLocalization.Away.lift_eq (S := GenericRing n B) (n : B) (g := u)
    (by rw [map_natCast]; exact hn.isUnit) b

private theorem pair_ext {Z : Huber.Pair E} {u v : Huber.Pair.Hom (GenericRing.pair n B) Z}
    (h : ∀ b, u.toRingHom (algebraMap B (GenericRing n B) b) =
      v.toRingHom (algebraMap B (GenericRing n B) b)) : u = v :=
  Huber.Pair.Hom.ext (IsLocalization.ringHom_ext (.powers (n : B)) (RingHom.ext h))

end Maps

section General

variable (p : ℕ) (B : Type) [CommRing B]

/-- The generic fibre of the formal scheme of `B`, with the image of `B` as ring of definition. -/
@[expose] def genericChart : Chart (GenericRing p B) where
  pair := GenericRing.pair p B
  presentation := GenericRing.presentation p B
  le_plus := GenericRing.presentation_le p B

private theorem generic_pseudo : IsPseudoUniformizer (p : GenericRing p B) := by
  rw [← map_natCast (algebraMap B (GenericRing p B))]
  exact isPseudoUniformizer_algebraMap_of_hasBasis (GenericRing.basis p B)

private theorem generic_mem (b : B) : algebraMap B (GenericRing p B) b ∈
    (genericChart p B).presentation.ringOfDefinition := by
  rw [genericChart, GenericRing.presentation_ring]
  exact ⟨_, rfl⟩

variable {B} (s : B)

/-- The map of Huber pairs from the generic fibre of `B` to its rational localization at the locus
`|s| = 1`. -/
@[expose] def rationalMap : Huber.Pair.Hom (GenericRing.pair p B)
    ((genericChart p B).localizedPair (algebraMap B (GenericRing p B) s)) :=
  (genericChart p B).restrictMap (algebraMap B (GenericRing p B) s)

/-- On adic spectra the rational localization is the inclusion of the locus `|s| = 1`. -/
theorem rationalMap_range : Topology.IsOpenEmbedding (rationalMap p s).spaComap ∧
    Set.range (rationalMap p s).spaComap =
      {x | x.val.valuation (algebraMap B (GenericRing p B) s) = 1} := by
  refine ⟨(genericChart p B).isOpenEmbedding_restrictMap _, ?_⟩
  refine ((genericChart p B).range_restrictMap _).trans ?_
  exact Set.ext fun x => integral_basic_iff _ (GenericRing.map_mem p B s) x

/-- The ring of definition of the rational localization at the locus `|s| = 1`. It is the closure
of the ring generated by the image of `B` and the inverse of `s`. -/
@[expose] def RationalRing : Type :=
  ((genericChart p B).localizedPresentation (algebraMap B (GenericRing p B) s)).ringOfDefinition

instance rationalRingCommRing : CommRing (RationalRing p s) :=
  inferInstanceAs (CommRing ((genericChart p B).localizedPresentation
    (algebraMap B (GenericRing p B) s)).ringOfDefinition)

private theorem rational_pseudo : IsPseudoUniformizer (p : ratLoc (genericChart p B).presentation
    {1} (algebraMap B (GenericRing p B) s) ((genericChart p B).denominator _)) := by
  have h := (generic_pseudo p B).map (rationalMap p s).continuous_toRingHom
  rwa [map_natCast] at h

instance rationalRingComplete : Done(p, RationalRing p s) := by
  let P := (genericChart p B).localizedPresentation (algebraMap B (GenericRing p B) s)
  have h : IsAdicComplete (span {(p : P.ringOfDefinition)}) P.ringOfDefinition := by
    apply P.isAdicComplete_span_singleton
    rw [Subring.coe_natCast]
    exact rational_pseudo p s
  exact h

/-- The restriction of a function in `B` to the locus `|s| = 1`. -/
def toRational : B →+* RationalRing p s :=
  ((rationalMap p s).toRingHom.comp (algebraMap B (GenericRing p B))).codRestrict
    ((genericChart p B).localizedPresentation (algebraMap B (GenericRing p B) s)).ringOfDefinition
    fun b => (genericChart p B).restrictMap_mem _ (generic_mem p B b)

theorem toRational_val (b : B) : Subtype.val (toRational p s b) =
    (rationalMap p s).toRingHom (algebraMap B (GenericRing p B) b) := by rfl

theorem toRational_unit : IsUnit (toRational p s s) := by
  obtain ⟨y, hy, he⟩ := (genericChart p B).exists_inverse (algebraMap B (GenericRing p B) s)
  exact isUnit_iff_exists_inv'.mpr ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- The comparison from the completed localization to the ring of definition of the rational
localization. -/
def awayToRational : AwayRing p s →+* RationalRing p s :=
  awayDesc (toRational p s) (toRational_unit p s)

theorem awayToRational_apply (b : B) :
    awayToRational p s (toAway p s b) = toRational p s b := awayDesc_apply _ _ b

section Inverse

variable [Fact p.Prime]

local notation "W" => AwayRing p s

private theorem exists_rationalLift (hB : (p : B) ∈ B⁰) :
    ∃ g : Huber.Pair.Hom ((genericChart p B).localizedPair (algebraMap B (GenericRing p B) s))
        (GenericRing.pair p W),
      (∀ b, g.toRingHom ((rationalMap p s).toRingHom (algebraMap B (GenericRing p B) b)) =
        algebraMap W (GenericRing p W) (toAway p s b)) ∧
      ((genericChart p B).localizedPresentation
          (algebraMap B (GenericRing p B) s)).ringOfDefinition ≤
        (algebraMap W (GenericRing p W)).range.comap g.toRingHom := by
  have hW : (p : W) ∈ W⁰ := away_regular s hB
  have : T2Space (GenericRing p W) := t2Space_of_hasBasis (GenericRing.basis p W) hW
  have : CompleteSpace (GenericRing p W) := completeSpace_of_hasBasis (GenericRing.basis p W) hW
  let u : Huber.Pair.Hom (GenericRing.pair p B) (GenericRing.pair p W) :=
    pairLift p (genericChart p W) (generic_pseudo p W)
      ((algebraMap W (GenericRing p W)).comp (toAway p s)) (fun _ => generic_mem p W _)
  have hu (b : B) : u.toRingHom (algebraMap B (GenericRing p B) b) =
      algebraMap W (GenericRing p W) (toAway p s b) :=
    pairLift_apply p (genericChart p W) (generic_pseudo p W)
      ((algebraMap W (GenericRing p W)).comp (toAway p s)) (fun _ => generic_mem p W _) b
  have hr : (genericChart p W).presentation.ringOfDefinition =
      (algebraMap W (GenericRing p W)).range := GenericRing.presentation_ring p W
  obtain ⟨g, hg, hI⟩ := (genericChart p B).exists_localizedLift
    (algebraMap B (GenericRing p B) s) (genericChart p W) u
    (by
      rw [show (genericChart p B).presentation.ringOfDefinition =
        (algebraMap B (GenericRing p B)).range from GenericRing.presentation_ring p B]
      rintro _ ⟨b, rfl⟩
      rw [hu]
      exact generic_mem p W _)
    (by
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp (toAway_unit p s)
      refine ⟨algebraMap W (GenericRing p W) y, generic_mem p W y, ?_⟩
      rw [hu, ← map_mul, hy, map_one])
  refine ⟨g, fun b => ?_, hr ▸ hI⟩
  have h := congrArg Huber.Pair.Hom.toRingHom hg
  rw [Huber.Pair.Hom.toRingHom_comp] at h
  exact (DFunLike.congr_fun h _).trans (hu b)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. For every `s` in a `p`-regular ring `B` the
`p`-completion of `B[1/s]` is the ring of definition of the rational localization of `B[1/p]` at
the locus `|s| = 1`. -/
theorem awayToRational_bijective (hB : (p : B) ∈ B⁰) :
    Function.Bijective (awayToRational p s) := by
  have hW : (p : W) ∈ W⁰ := away_regular s hB
  have hi : Function.Injective (algebraMap W (GenericRing p W)) :=
    IsLocalization.injective (M := Submonoid.powers (p : W)) (GenericRing p W)
      (by rintro _ ⟨n, rfl⟩; exact pow_mem hW n)
  obtain ⟨g, hg, hI⟩ := exists_rationalLift p s hB
  let X := (genericChart p B).localizedChart (algebraMap B (GenericRing p B) s)
  let v : Huber.Pair.Hom (GenericRing.pair p W) X.pair :=
    pairLift p X (rational_pseudo p s) ((Subring.subtype _).comp (awayToRational p s))
      (fun w => (awayToRational p s w).property)
  have hv (w : W) : v.toRingHom (algebraMap W (GenericRing p W) w) =
      Subtype.val (awayToRational p s w) :=
    pairLift_apply p X (rational_pseudo p s) ((Subring.subtype _).comp (awayToRational p s))
      (fun w => (awayToRational p s w).property) w
  have hgv (w : W) : g.toRingHom (Subtype.val (awayToRational p s w)) =
      algebraMap W (GenericRing p W) w := by
    let r : RationalRing p s →+* (algebraMap W (GenericRing p W)).range :=
      (g.toRingHom.comp (Subring.subtype _)).codRestrict _ fun x => hI x.property
    let e : W ≃+* (algebraMap W (GenericRing p W)).range :=
      RingEquiv.ofBijective (algebraMap W (GenericRing p W)).rangeRestrict
        ⟨fun _ _ h => hi (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
    have h : (e.symm.toRingHom.comp r).comp (awayToRational p s) = RingHom.id W := by
      refine away_ext (p := p) fun b => ?_
      change e.symm (r (awayToRational p s (toAway p s b))) = toAway p s b
      rw [awayToRational_apply, RingEquiv.symm_apply_eq]
      exact Subtype.ext ((congrArg g.toRingHom (toRational_val p s b)).trans (hg b))
    have h' := (e.symm_apply_eq).mp (DFunLike.congr_fun h w)
    exact congrArg Subtype.val h'
  constructor
  · intro x y h
    apply hi
    rw [← hgv, ← hgv, h]
  · intro x
    obtain ⟨w, hw⟩ := hI x.property
    refine ⟨w, Subtype.ext ?_⟩
    have hid : v.comp g = Huber.Pair.Hom.id _ := by
      apply (genericChart p B).localized_ext
      refine (Huber.Pair.Hom.comp_assoc _ _ _).trans (Eq.trans ?_ (Huber.Pair.Hom.id_comp _).symm)
      apply pair_ext p
      intro b
      rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_comp]
      exact (congrArg v.toRingHom (hg b)).trans ((hv _).trans
        ((congrArg Subtype.val (awayToRational_apply p s b)).trans (toRational_val p s b)))
    have h := congrArg Huber.Pair.Hom.toRingHom hid
    rw [Huber.Pair.Hom.toRingHom_comp, Huber.Pair.Hom.toRingHom_id] at h
    exact (hv w).symm.trans ((congrArg v.toRingHom hw).trans (DFunLike.congr_fun h x.val))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison isomorphism for the ring of
definition of the rational localization at the locus `|s| = 1`. -/
def rationalEquiv (hB : (p : B) ∈ B⁰) : AwayRing p s ≃+* RationalRing p s :=
  RingEquiv.ofBijective (awayToRational p s) (awayToRational_bijective p s hB)

theorem rationalEquiv_apply (hB : (p : B) ∈ B⁰) (b : B) :
    rationalEquiv p s hB (toAway p s b) = toRational p s b := awayToRational_apply p s b

/-- Maps from the ring of definition to a complete ring are determined on `B`. -/
theorem rational_ext (hB : (p : B) ∈ B⁰) {C : Type} [CommRing C] [Done(p, C)]
    {u v : RationalRing p s →+* C}
    (h : ∀ b, u (toRational p s b) = v (toRational p s b)) : u = v := by
  have e : u.comp (rationalEquiv p s hB).toRingHom = v.comp (rationalEquiv p s hB).toRingHom :=
    away_ext (p := p) fun b => by
      change u (rationalEquiv p s hB (toAway p s b)) = v (rationalEquiv p s hB (toAway p s b))
      rw [rationalEquiv_apply, h]
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (rationalEquiv p s hB).surjective x
  exact DFunLike.congr_fun e y

/-- A map from `B` to a complete ring in which `s` becomes a unit extends to the ring of
definition of the rational localization. -/
def rationalDesc (hB : (p : B) ∈ B⁰) {C : Type} [CommRing C] [Done(p, C)] (u : B →+* C)
    (h : IsUnit (u s)) :
    RationalRing p s →+* C := (awayDesc (p := p) u h).comp (rationalEquiv p s hB).symm.toRingHom

theorem rationalDesc_equiv (hB : (p : B) ∈ B⁰) {C : Type} [CommRing C] [Done(p, C)]
    (u : B →+* C) (h : IsUnit (u s)) (x : AwayRing p s) :
    rationalDesc p s hB u h (rationalEquiv p s hB x) = awayDesc u h x :=
  congrArg (awayDesc u h) ((rationalEquiv p s hB).symm_apply_apply x)

theorem rationalDesc_apply (hB : (p : B) ∈ B⁰) {C : Type} [CommRing C] [Done(p, C)]
    (u : B →+* C) (h : IsUnit (u s)) (b : B) : rationalDesc p s hB u h (toRational p s b) = u b := by
  rw [← rationalEquiv_apply p s hB, rationalDesc_equiv, awayDesc_apply]

variable {B' : Type} [CommRing B'] {s' : B'}

/-- The map on rings of definition induced by a map `u` with `u s = s'`. -/
def rationalChange (hB : (p : B) ∈ B⁰) (u : B →+* B') (h : u s = s') :
    RationalRing p s →+* RationalRing p s' :=
  rationalDesc p s hB ((toRational p s').comp u)
    (by rw [RingHom.comp_apply, h]; exact toRational_unit p s')

theorem rationalChange_apply (hB : (p : B) ∈ B⁰) (u : B →+* B') (h : u s = s') (b : B) :
    rationalChange p s hB u h (toRational p s b) = toRational p s' (u b) :=
  rationalDesc_apply p s hB _ _ b

/-- The comparison isomorphisms are natural for maps of rings. -/
theorem rationalEquiv_change (hB : (p : B) ∈ B⁰) (hB' : (p : B') ∈ B'⁰) (u : B →+* B')
    (h : u s = s') (x : AwayRing p s) :
    rationalChange p s hB u h (rationalEquiv p s hB x) =
      rationalEquiv p s' hB' (awayChange u (toAway_map_unit h) x) := by
  refine DFunLike.congr_fun (away_ext (p := p)
    (u := (rationalChange p s hB u h).comp (rationalEquiv p s hB).toRingHom)
    (v := (rationalEquiv p s' hB').toRingHom.comp (awayChange u (toAway_map_unit h)))
    fun b => ?_) x
  change rationalChange p s hB u h (rationalEquiv p s hB (toAway p s b)) =
    rationalEquiv p s' hB' (awayChange u (toAway_map_unit h) (toAway p s b))
  rw [rationalEquiv_apply, rationalChange_apply, awayChange_apply, rationalEquiv_apply]

/-- The comparison isomorphisms are compatible with restriction to a smaller locus. -/
theorem rationalEquiv_restrict (hB : (p : B) ∈ B⁰) {t : B} (h : IsUnit (toAway p t s)) (x : AwayRing p s) :
    rationalDesc p s hB (toRational p t)
        (by rw [← rationalEquiv_apply p t hB]; exact h.map (rationalEquiv p t hB))
        (rationalEquiv p s hB x) = rationalEquiv p t hB (restrict h x) := by
  rw [rationalDesc_equiv]
  refine DFunLike.congr_fun (away_ext (p := p) (u := awayDesc (toRational p t) _)
    (v := (rationalEquiv p t hB).toRingHom.comp (restrict h)) fun b => ?_) x
  change _ = rationalEquiv p t hB (restrict h (toAway p s b))
  rw [awayDesc_apply, restrict_apply, rationalEquiv_apply]

end Inverse

/-- After inverting `p` the ring of definition gives the whole rational localization. -/
theorem rational_fraction
    (z : ratLoc (genericChart p B).presentation {1} (algebraMap B (GenericRing p B) s)
      ((genericChart p B).denominator _)) :
    ∃ (n : ℕ) (x : RationalRing p s), Subtype.val x = (p : ratLoc (genericChart p B).presentation
      {1} (algebraMap B (GenericRing p B) s) ((genericChart p B).denominator _)) ^ n * z := by
  let P := (genericChart p B).localizedPresentation (algebraMap B (GenericRing p B) s)
  have h := (rational_pseudo p s).isTopologicallyNilpotent.mul_const z
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually
    (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)).exists
  exact ⟨n, ⟨_, hn⟩, rfl⟩

end General

section Transport

variable {p : ℕ} {T T' : Type} [CommRing T] [CommRing T']

/-- Transport of a completed localization along an isomorphism of rings. -/
def awayTransport (e : T ≃+* T') {s : T} {s' : T'} (h : e s = s') : AwayRing p s ≃+* AwayRing p s' :=
  have h' : e.symm.toRingHom s' = s := by rw [← h]; exact e.symm_apply_apply s
  RingEquiv.ofRingHom (awayChange (p := p) e.toRingHom (toAway_map_unit h))
    (awayChange e.symm.toRingHom (toAway_map_unit h'))
    (away_ext fun x => by
      rw [RingHom.comp_apply, awayChange_apply, awayChange_apply]
      exact congrArg (toAway p s') (e.apply_symm_apply x))
    (away_ext fun x => by
      rw [RingHom.comp_apply, awayChange_apply, awayChange_apply]
      exact congrArg (toAway p s) (e.symm_apply_apply x))

theorem awayTransport_apply (e : T ≃+* T') {s : T} {s' : T'} (h : e s = s') (x : T) :
    awayTransport (p := p) e h (toAway p s x) = toAway p s' (e x) :=
  awayChange_apply _ (toAway_map_unit h) x

end Transport

section Tower

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "Γ" => gamma q d O

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized finite level is the ring of definition
of the rational localization of level `n` at the locus `|f| = 1`. -/
def localStageRational (hg : g.Etale) (n : ℕ) :
    LocalStage c d g f n ≃+* RationalRing q (stageMapS c d g n f) :=
  rationalEquiv q _ (stageRegular c d g hg n)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The localized limit is the ring of definition of the
rational localization of the completed limit at the locus `|f| = 1`. -/
def localLimitRational (hg : g.Etale) : LocalLimit c d g f ≃+* RationalRing q (limitMapS c d g f) :=
  rationalEquiv q _ (limitRegular c d g hg)

theorem localStageRational_apply (hg : g.Etale) (n : ℕ) (x : Stage(q, c, d, g, n)) :
    localStageRational c d g f hg n (toLocalStage c d g f n x) =
      toRational q (stageMapS c d g n f) x := rationalEquiv_apply _ _ _ x

theorem localLimitRational_apply (hg : g.Etale) (x : Limit(q, c, d, g)) :
    localLimitRational c d g f hg (toLocalLimit c d g f x) =
      toRational q (limitMapS c d g f) x := rationalEquiv_apply _ _ _ x

/-- The comparison on finite levels is compatible with the transition maps. -/
theorem localStageRational_step (hg : g.Etale) {m n : ℕ} (h : m ≤ n) (x : LocalStage c d g f m) :
    rationalChange q _ (stageRegular c d g hg m) (step c d g h) (step_image c d g f h)
        (localStageRational c d g f hg m x) =
      localStageRational c d g f hg n (localStep c d g f h x) :=
  rationalEquiv_change q _ _ (stageRegular c d g hg n) _ _ x

/-- The comparison is compatible with the maps to the completed limit. -/
theorem localLimitRational_into (hg : g.Etale) (n : ℕ) (x : LocalStage c d g f n) :
    rationalChange q _ (stageRegular c d g hg n) (intoLimit c d g n) (intoLimit_image c d g f n)
        (localStageRational c d g f hg n x) =
      localLimitRational c d g f hg (localInto c d g f n x) :=
  rationalEquiv_change q _ _ (limitRegular c d g hg) _ _ x

/-- The comparison on finite levels is equivariant for the Kummer action. -/
theorem localStageRational_action (hg : g.Etale) (n : ℕ) (t : μ n) (x : LocalStage c d g f n) :
    rationalChange q _ (stageRegular c d g hg n) (atStage c d g n t).toAlgHom.toRingHom
        (atStage_stageMapS c d g n t f) (localStageRational c d g f hg n x) =
      localStageRational c d g f hg n (localStageAction c d g f n t x) :=
  (rationalEquiv_change q _ _ (stageRegular c d g hg n) _ _ x).trans
    (congrArg (localStageRational c d g f hg n)
      (DFunLike.congr_fun (localStageAction_eq c d g f n t) x).symm)

/-- The comparison on the limit is equivariant for the Kummer action. -/
theorem localLimitRational_action (hg : g.Etale) (t : Γ) (x : LocalLimit c d g f) :
    rationalChange q _ (limitRegular c d g hg) (onLimit c d g t).toAlgHom.toRingHom
        (onLimit_limitMapS c d g t f) (localLimitRational c d g f hg x) =
      localLimitRational c d g f hg (localLimitAction c d g f t x) :=
  (rationalEquiv_change q _ _ (limitRegular c d g hg) _ _ x).trans
    (congrArg (localLimitRational c d g f hg)
      (DFunLike.congr_fun (localLimitAction_eq c d g f t) x).symm)

end Tower

section Integral

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R) (z : R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "gz" => RingHom.comp (algebraMap R (Localization.Away z)) g

theorem stageMapS_function (n : ℕ) :
    stageMapS c d g n ((1 : O) ⊗ₜ[ℤ] z) = functions q (stageMap c d n) g z := by
  rw [stageMapS_tmul, map_one, map_one, one_mul]

/-- For a function `z` on the integral chart the localized finite level is the finite level of the
tower of the restricted chart. -/
def localStageIntegral (n : ℕ) :
    LocalStage c d g ((1 : O) ⊗ₜ[ℤ] z) n ≃+* Stage(q, c, d, gz, n) :=
  (RingEquiv.ofBijective (restrict (p := q)
      (h := stageMapS c d g n ((1 : O) ⊗ₜ[ℤ] z)) (f := functions q (stageMap c d n) g z)
      (by rw [stageMapS_function]; exact toAway_unit q _))
    (restrict_bijective _ (by rw [stageMapS_function]; exact toAway_unit q _))).trans
    (restrictionEquiv q (stageMap c d n) g z)

/-- The identification with the tower of the restricted chart extends the functoriality map of the
tower. -/
theorem localStageIntegral_apply (n : ℕ) (x : Stage(q, c, d, g, n)) :
    localStageIntegral c d g z n (toLocalStage c d g ((1 : O) ⊗ₜ[ℤ] z) n x) =
      mapChart q (stageMap c d n) (algebraMap R (Localization.Away z)) (g' := gz) rfl x := by
  refine (congrArg (restrictionEquiv q (stageMap c d n) g z)
    ((restrict_apply _ x).trans (toAway_def q _ x))).trans ?_
  exact restrictionEquiv_apply q (stageMap c d n) g z x

end Integral

section Frame

open EnlargedKummer

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

local notation "q" => (p : ℕ)
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "S" n:max => Aux(q, c, b, U, n)

/-- The function `f` on level `n` of the pro-object of the frame. It is the pullback of `f` along
the projection to the base. -/
@[expose] def frameFunction (n : ℕ) : S n := base c b U n (stageMapS c F.d F.torus 0 f)

theorem frameEquiv_stageMapS (n : ℕ) :
    frameEquiv c F n (stageMapS c F.d F.torus n f) = frameFunction c F f n :=
  (congrArg (frameEquiv c F n) (step_image c F.d F.torus f (Nat.zero_le n)).symm).trans
    (frameEquiv_base c F n _)

theorem frameAux_regular (n : ℕ) : (q : S n) ∈ (S n)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  obtain ⟨y, rfl⟩ := (frameEquiv c F n).surjective x
  rw [← map_natCast (frameEquiv c F n), ← map_mul] at hx
  rw [mem_nonZeroDivisors_iff_right.mp (stageRegular c F.d F.torus F.torus_etale n) y
    ((frameEquiv c F n).injective (hx.trans (map_zero _).symm)), map_zero]

theorem frameFunction_advance {m n : ℕ} (h : m ≤ n) :
    advance c b U h (frameFunction c F f m) = frameFunction c F f n := advance_base c b U h _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. The integral
model of level `n` of the pro-object attached to a very small frame, restricted to the locus
`|f| = 1`, is the localized finite level. -/
def frameLevelRational (n : ℕ) :
    LocalStage c F.d F.torus f n ≃+* RationalRing q (frameFunction c F f n) :=
  (awayTransport (p := q) (frameEquiv c F n) (frameEquiv_stageMapS c F f n)).trans
    (rationalEquiv q _ (frameAux_regular c F n))

theorem frameLevelRational_apply (n : ℕ) (x : Stage(q, c, F.d, F.torus, n)) :
    frameLevelRational c F f n (toLocalStage c F.d F.torus f n x) =
      toRational q (frameFunction c F f n) (frameEquiv c F n x) :=
  (congrArg (rationalEquiv q _ (frameAux_regular c F n))
    (awayTransport_apply (p := q) (frameEquiv c F n) (frameEquiv_stageMapS c F f n) x)).trans
      (rationalEquiv_apply _ _ _ _)

/-- The comparison is compatible with the transition maps of the pro-object. -/
theorem frameLevelRational_step {m n : ℕ} (h : m ≤ n) (x : LocalStage c F.d F.torus f m) :
    rationalChange q _ (frameAux_regular c F m) (advance c b U h)
        (frameFunction_advance c F f h) (frameLevelRational c F f m x) =
      frameLevelRational c F f n (localStep c F.d F.torus f h x) := by
  refine DFunLike.congr_fun (localStage_ext c F.d F.torus f
    (u := (rationalChange q _ (frameAux_regular c F m) (advance c b U h)
      (frameFunction_advance c F f h)).comp
        (frameLevelRational c F f m).toRingHom)
    (v := (frameLevelRational c F f n).toRingHom.comp (localStep c F.d F.torus f h))
    fun y => ?_) x
  change rationalChange q _ (frameAux_regular c F m) (advance c b U h)
    (frameFunction_advance c F f h) (frameLevelRational c F f m (toLocalStage c F.d F.torus f m y)) =
      frameLevelRational c F f n (localStep c F.d F.torus f h (toLocalStage c F.d F.torus f m y))
  rw [frameLevelRational_apply, localStep_apply, frameLevelRational_apply, frameEquiv_step]
  exact rationalChange_apply q _ (frameAux_regular c F m) _ _ _

end Frame

section PeriodModel

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "q" => (p : ℕ)
local notation "Model" X:max => CommAlgCat.carrier (CategoryTheory.Functor.obj (qTarget (QBase.period c)) X)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. For an arbitrary function `s` on the period model,
not only one coming from `E`, the completed formal localization is the ring of definition of the
principal analytic open `|s| = 1`. -/
theorem principalFormalMap_bijective_all (s : Model E) :
    Function.Bijective (principalFormalMap c E s) := by
  have h : principalFormalMap c E s = awayToRational q s := by
    refine away_ext (p := q) (C := RationalRing q s) fun b => Subtype.ext ?_
    refine (congrArg (fun z => Subtype.val (principalFormalMap c E s z))
      (toAway_def q s b)).trans ((principalFormalMap_apply c E s b).trans ?_)
    rw [awayToRational_apply]
    exact (toRational_val q s b).symm
  rw [h]
  exact awayToRational_bijective q s (affineModel_regular c E)

variable (d : ℕ) (w : Laurent(d) →+* E.obj) (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

/-- The identification of level zero of the tower with the period model. -/
@[expose] def zeroModelEquiv : Stage(q, c, d, w, 0) ≃+* Model E := groundEquiv c d w

/-- Level zero of the tower carries the image of `f` to its image in the period model. -/
theorem zeroModelEquiv_stageMapS :
    zeroModelEquiv c E d w (stageMapS c d w 0 f) = modelTensor c E f := by
  rw [stageMapS, step_id, RingHom.id_comp]
  exact groundEquiv_groundMap c d w f

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. Level zero of the localized tower is the ring
of definition of the principal analytic open of the period model given by `f`. The function `f` is
an arbitrary element of `𝒪_C ⊗ E`. -/
def modelRational : LocalStage c d w f 0 ≃+*
    (principalPresentation c E (modelTensor c E f)).ringOfDefinition :=
  (awayTransport (p := q) (zeroModelEquiv c E d w) (zeroModelEquiv_stageMapS c E d w f)).trans
    (rationalEquiv q (modelTensor c E f) (affineModel_regular c E))

theorem modelRational_apply (x : Stage(q, c, d, w, 0)) :
    Subtype.val (modelRational c E d w f (toLocalStage c d w f 0 x)) =
      (principalMap c E (modelTensor c E f)).toRingHom
        (coefficient c E (zeroModelEquiv c E d w x)) := by
  refine Eq.trans (congrArg Subtype.val ?_)
    (toRational_val q (modelTensor c E f) (zeroModelEquiv c E d w x))
  exact (congrArg (rationalEquiv q (modelTensor c E f) (affineModel_regular c E))
    (awayTransport_apply (p := q) (zeroModelEquiv c E d w)
      (zeroModelEquiv_stageMapS c E d w f) x)).trans (rationalEquiv_apply _ _ _ _)

end PeriodModel

end Masullo.Foundations.PrismaticSite.LocalizedTower
