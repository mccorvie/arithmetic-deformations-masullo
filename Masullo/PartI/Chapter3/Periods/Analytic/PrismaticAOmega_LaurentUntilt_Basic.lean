module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SharpResidue_Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalResidue_Sharp
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Pair
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.OfTilt
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Kernel
import TauCeti.RingTheory.Perfectoid.Plus

/-!
# Primitive untilts over a mixed base

Paper: Complete I.3.5.3.1, pp. 102–103.
The same Witt quotient and localization work on the empty chart. We separate
that case when using results which require characteristic exactly p.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue

variable {p : ℕ} [hp : Fact p.Prime]

section Helpers

private def trivialEquiv (R S : Type*) [CommRing R] [CommRing S]
    [Subsingleton R] [Subsingleton S] : R ≃+* S where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _

private theorem trivialUntilt {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [Subsingleton A]
    (P : Pair A) (J : Ideal (WittVector p P.plus)) : Subsingleton (untilt p P J) := by
  let s := untilt.sharp p P J
  exact subsingleton_of_zero_eq_one ((map_zero s).symm.trans
    ((congrArg s (Subsingleton.elim 0 1)).trans (map_one s)))

end Helpers

section Recovery

variable (B : MixedPair p) [IsTateRing (uniformTilt p B.carrier)]

local notation "A" => uniformTilt p B.carrier
local notation "P" => B.pair.tilt (p := p)

/-- A primitive presentation of the original mixed pair. The sharp formula
fixes the identification on every element of the tilt. -/
structure Base where
  ξ : WittVector p (P).plus
  primitive : ξ.IsPrimitive
  equiv : untilt p (P) (Ideal.span {ξ}) ≃+* B.carrier
  continuous : Continuous equiv
  continuousInv : Continuous equiv.symm
  plus : ∀ x, x ∈ untiltPlus p (P) (Ideal.span {ξ}) ↔ equiv x ∈ B.pair.plus
  sharp : ∀ a : A, equiv (untilt.sharp p (P) (Ideal.span {ξ}) a) =
    uniformTilt.coeff p B.carrier 0 a

private theorem recovery [Nontrivial B.carrier] (ξ : WittVector p (P).plus)
    (hξ : ξ.IsPrimitive) (J : Ideal (WittVector p (P).plus))
    (he : J = Ideal.span {ξ}) (e : untilt p (P) J ≃+* B.carrier)
    (hc : IsHomeomorph e) (hm : ∀ x, x ∈ untiltPlus p (P) J ↔ e x ∈ B.pair.plus)
    (hs : ∀ a : A, e (untilt.sharp p (P) J a) = uniformTilt.coeff p B.carrier 0 a) :
    Nonempty (Base B) := by
  subst J
  exact ⟨ξ, hξ, e, hc.continuous, e.toEquiv.continuous_symm_iff.mpr hc.isOpenMap, hm, hs⟩

/-- The Fontaine kernel supplies the primitive presentation. On the zero
base all rings in the comparison vanish. -/
theorem existsBase : Nonempty (Base B) := by
  rcases subsingleton_or_nontrivial B.carrier with h | h
  · let ξ : WittVector p (P).plus := 0
    have hξ : ξ.IsPrimitive := by
      constructor
      · rw [Subsingleton.elim (ξ.coeff 0) 0]
        exact IsTopologicallyNilpotent.zero
      · rw [WittVector.isDistinguished_iff, Subsingleton.elim (ξ.coeff 1) 1]
        exact isUnit_one
    have := trivialUntilt (P) (Ideal.span {ξ})
    refine ⟨ξ, hξ, trivialEquiv _ _, continuous_of_const fun _ _ => Subsingleton.elim _ _,
      continuous_of_const fun _ _ => Subsingleton.elim _ _, fun x => ?_, fun _ =>
        Subsingleton.elim _ _⟩
    exact iff_of_true (Subsingleton.elim x 0 ▸ zero_mem _) (zero_mem _)
  obtain ⟨ξ, hξ, he⟩ := B.pair.exists_isPrimitive_ker_tiltTheta_eq_span (p := p)
  have hF := B.pair.isRingOfIntegralElements.exists_natCast_dvd_sub_pow (p := p)
  exact recovery B ξ hξ _ he (B.pair.untiltTiltEquiv hF)
    (B.pair.isHomeomorph_untiltTiltEquiv hF)
    (fun _ => B.pair.mem_untiltPlus_iff_untiltTiltEquiv_mem hF)
    (B.pair.untiltTiltEquiv_sharp hF)

end Recovery

section Charts

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]

/-- Data on a perfect chart, allowing the prime to vanish in the zero ring. -/
structure Datum (p : ℕ) [Fact p.Prime] (Q : Pair D) where
  ξ : WittVector p Q.plus
  primitive : ξ.IsPrimitive
  zero : (p : D) = 0
  unit : IsUnit (p : untilt p Q (Ideal.span {ξ}))

namespace Datum

variable [PerfectRing D p] {Q : Pair D} (X : Datum p Q)

local notation "J" => Ideal.span (Singleton.singleton X.ξ)
local notation "U" => untilt p Q J

/-- Completeness and separation also hold on an empty chart. -/
theorem completeHausdorff : CompleteSpace U ∧ T2Space U := by
  rcases subsingleton_or_nontrivial D with h | h
  · have := trivialUntilt Q J
    exact ⟨completeSpace_iff_isComplete_univ.mpr Set.finite_univ.isCompact.isComplete,
      ⟨fun x y hne => (hne (Subsingleton.elim x y)).elim⟩⟩
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.zero
  exact ⟨untilt.completeSpace X.primitive, untilt.t2Space X.primitive⟩

/-- Perfectoidness and integral closedness for the primitive chart. -/
theorem facts :
    letI := X.completeHausdorff.1
    letI := X.completeHausdorff.2
    IsPerfectoidTateRing p U ∧ IsRingOfIntegralElements (untiltPlus p Q J) := by
  have := X.completeHausdorff.1
  have := X.completeHausdorff.2
  rcases subsingleton_or_nontrivial D with h | h
  · have := trivialUntilt Q J
    exact ⟨isPerfectoidTateRing_of_subsingleton p _, untilt.isOpen_untiltPlus,
      Subring.isIntegrallyClosedIn_iff.mpr fun x _ => Subsingleton.elim x 0 ▸ zero_mem _,
      untilt.untiltPlus_le_powerBoundedSubring⟩
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.zero
  refine ⟨untilt.isPerfectoidTateRing X.primitive, ?_⟩
  rw [← untilt.pair_plus X.primitive]
  exact (untilt.pair X.primitive).isRingOfIntegralElements

/-- The primitive untilt with the image of the Witt quotient as plus ring. -/
@[expose] def mixed : MixedPair p where
  carrier := U
  complete := X.completeHausdorff.1
  hausdorff := X.completeHausdorff.2
  perfectoid := X.facts.1
  pair := ⟨untiltPlus p Q J, X.facts.2⟩
  unit := X.unit

local notation "T" => uniformTilt.plusSubring p X.mixed.pair.isRingOfIntegralElements

/-- Canonical identification with continuity in both directions. -/
theorem identification :
    ∃ e : T ≃+* Q.plus, Continuous e ∧ Continuous e.symm ∧
      ∀ [CharP D p] [Fact X.ξ.IsPrimitive], e = untilt.tiltPlusEquiv (P := Q) (ξ := X.ξ) := by
  rcases subsingleton_or_nontrivial D with h | h
  · have := trivialUntilt Q J
    have : Subsingleton X.mixed.carrier := this
    exact ⟨trivialEquiv _ _, continuous_of_const fun _ _ => Subsingleton.elim _ _,
      continuous_of_const fun _ _ => Subsingleton.elim _ _,
        RingEquiv.ext fun _ => Subsingleton.elim _ _⟩
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.zero
  have : Fact X.ξ.IsPrimitive := ⟨X.primitive⟩
  let e := untilt.tiltEquiv (P := Q) (ξ := X.ξ)
  have hc := untilt.isHomeomorph_tiltEquiv (P := Q) (ξ := X.ξ)
  refine ⟨untilt.tiltPlusEquiv (P := Q) (ξ := X.ξ), ?_, ?_, rfl⟩
  · apply continuous_induced_rng.mpr
    exact (hc.continuous.comp continuous_subtypeVal).congr fun x =>
      (untilt.coe_tiltPlusEquiv (P := Q) (ξ := X.ξ) x).symm
  · apply continuous_induced_rng.mpr
    exact ((e.toEquiv.continuous_symm_iff.mpr hc.isOpenMap).comp continuous_subtypeVal).congr
      fun x => (untilt.coe_tiltPlusEquiv_symm (P := Q) (ξ := X.ξ) x).symm

/-- The identification with the completed plus ring in characteristic p. -/
@[expose] def identify : T ≃+* Q.plus := X.identification.choose

/-- Form the sharp comparison from just the remaining residue map. -/
@[expose] def comparison {E : Type*} [CommRing E]
    (σ : ModP X.mixed.pair.plus p →+* E) : Comparison p Q.plus E where
  mixed := X.mixed
  tilt := X.identify.symm
  continuous := X.identification.choose_spec.2.1
  continuousInv := X.identification.choose_spec.1
  compare := σ

end Datum

end Charts

section Maps

variable {D F : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
  [CommRing F] [UniformSpace F] [IsUniformAddGroup F] [IsTopologicalRing F]
  [IsTateRing F] [CompleteSpace F] [T2Space F] {Q : Pair D} {R : Pair F}

/-- The comap condition on the two principal ideals follows from equality
on their chosen generators. -/
theorem spanLe (g : Pair.Hom Q R) {ξ : WittVector p Q.plus} {η : WittVector p R.plus}
    (he : WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus) ξ = η) :
    Ideal.span {ξ} ≤ (Ideal.span {η}).comap
      (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus)) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, he]
  exact Ideal.mem_span_singleton_self _

namespace Datum

variable [PerfectRing D p] [PerfectRing F p]
  (X : Datum p Q) (Y : Datum p R) (g : Pair.Hom Q R)

local notation "Compat" => WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus) X.ξ = Y.ξ

/-- Primitive restriction along the specified map of characteristic p pairs. -/
@[expose] def map (he : Compat) : Pair.Hom X.mixed.pair Y.mixed.pair where
  toRingHom := untilt.map g.toRingHom g.map_mem_plus (spanLe g he)
  continuous_toRingHom := untilt.continuous_map _ g.continuous_toRingHom _ (spanLe g he)
  map_mem_plus _ := untilt.map_mem_untiltPlus _ _ (spanLe g he)

/-- Naturality on integral tilts, including the case of a zero target. -/
theorem tiltSquare (he : Compat) (a : Q.plus) :
    (Y.identify (tiltMap (X.map Y g he) (X.identify.symm a)) : F) = g.toRingHom a := by
  rcases subsingleton_or_nontrivial F with h | h
  · exact Subsingleton.elim _ _
  have := g.toRingHom.domain_nontrivial
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr X.zero
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr Y.zero
  have : Fact X.ξ.IsPrimitive := ⟨X.primitive⟩
  have : Fact Y.ξ.IsPrimitive := ⟨Y.primitive⟩
  have hx : X.identify = untilt.tiltPlusEquiv (P := Q) (ξ := X.ξ) :=
    X.identification.choose_spec.2.2
  have hy : Y.identify = untilt.tiltPlusEquiv (P := R) (ξ := Y.ξ) :=
    Y.identification.choose_spec.2.2
  let y := X.identify.symm a
  have hv : untilt.tiltEquiv (P := Q) (ξ := X.ξ) y.val = (a : D) := by
    exact (untilt.coe_tiltPlusEquiv (P := Q) (ξ := X.ξ) y).symm.trans
      (congrArg Subtype.val (hx ▸ X.identify.apply_symm_apply a :
        untilt.tiltPlusEquiv (P := Q) (ξ := X.ξ) y = a))
  rw [hy]
  exact (untilt.coe_tiltPlusEquiv (P := R) (ξ := Y.ξ) _).trans
    ((untilt.tiltEquiv_uniformTilt_map g.toRingHom g.continuous_toRingHom g.map_mem_plus
      (spanLe g he) y.val).trans (congrArg g.toRingHom hv))

/-- Only the residue square is needed to finish a restriction. -/
@[expose] def restriction (he : Compat) {E G : Type*} [CommRing E] [CommRing G]
    (σ : ModP X.mixed.pair.plus p →+* E) (τ : ModP Y.mixed.pair.plus p →+* G)
    (v : E →+* G)
    (hs : ∀ a, τ (ModP.map p ((X.map Y g he).toRingHom.restrict _ _
      (X.map Y g he).map_mem_plus) a) = v (σ a)) :
    (X.comparison σ).Restriction (Y.comparison τ) g.toRingHom v where
  mixedMap := X.map Y g he
  tiltSquare := X.tiltSquare Y g he
  residueSquare := hs

end Datum
end Maps

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
