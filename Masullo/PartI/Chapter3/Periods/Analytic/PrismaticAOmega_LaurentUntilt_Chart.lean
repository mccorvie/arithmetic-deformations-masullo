module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentUntilt_Basic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry_Laurent

/-!
# Chart and refinement maps over the recovered base

Paper: Complete I.3.5.3.1, pp. 102–103.
For a completed rational pair on the tilt the mixed structure map inverts
the sharp denominator and takes the corresponding sharp fractions into plus.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber Perfectoid SharpResidue UniformSpace

variable {p : ℕ} [Fact p.Prime] {B : MixedPair p} [IsTateRing (uniformTilt p B.carrier)]

local notation "A" => uniformTilt p B.carrier

namespace Base

variable (b : Base B) {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
  {Q : Pair D} (f : Pair.Hom (B.pair.tilt (p := p)) Q)

local notation "η" => WittVector.map (f.toRingHom.restrict _ _ f.map_mem_plus) b.ξ
local notation "J" => Ideal.span (Singleton.singleton η)

/-- Push the same primitive generator along the actual integral map. The
mixed unit comes from the base via the induced map on Witt localizations. -/
@[expose] def chart : Datum p Q where
  ξ := η
  primitive := b.primitive.map
    ((f.continuous_toRingHom.comp continuous_subtypeVal).subtype_mk _)
  zero := by
    have hz : (p : A) = 0 := by
      rcases subsingleton_or_nontrivial B.carrier with h | h
      · exact Subsingleton.elim _ _
      exact CharP.cast_eq_zero _ p
    rw [← map_natCast f.toRingHom, hz, map_zero]
  unit := by
    let g := untilt.map f.toRingHom f.map_mem_plus (spanLe f (ξ := b.ξ) rfl)
    rw [← map_natCast g, ← map_natCast b.equiv.symm]
    exact (B.unit.map b.equiv.symm).map g

variable [PerfectRing D p]

/-- Mixed base change to the chart, as a continuous map of pairs. -/
@[expose] def structureMap : Pair.Hom B.pair (b.chart f).mixed.pair where
  toRingHom := (untilt.map f.toRingHom f.map_mem_plus (spanLe f (ξ := b.ξ) rfl)).comp
    b.equiv.symm.toRingHom
  continuous_toRingHom := (untilt.continuous_map _ f.continuous_toRingHom _
    (spanLe f (ξ := b.ξ) rfl)).comp b.continuousInv
  map_mem_plus x hx := untilt.map_mem_untiltPlus _ _ (spanLe f (ξ := b.ξ) rfl)
    ((b.plus (b.equiv.symm x)).mpr (by rwa [RingEquiv.apply_symm_apply]))

/-- Compatibility of the mixed structure map with sharp on the whole tilt. -/
theorem structureMap_sharp (x : A) :
    (b.structureMap f).toRingHom (uniformTilt.coeff p B.carrier 0 x) =
      untilt.sharp p Q J (f.toRingHom x) := by
  rw [← b.sharp]
  change untilt.map f.toRingHom f.map_mem_plus (spanLe f (ξ := b.ξ) rfl)
    (b.equiv.symm (b.equiv _)) = _
  rw [RingEquiv.symm_apply_apply, untilt.map_sharp]

/-- A relation representing a rational fraction gives the same relation
on sharps, with the quotient in the mixed plus ring. -/
theorem fraction (a s : A) (hu : IsUnit (f.toRingHom s)) (z : Q.plus)
    (hz : f.toRingHom a = f.toRingHom s * z) :
    let g : B.carrier →+* untilt p Q J := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    IsUnit (g (sharp s)) ∧ g (sharp a) = g (sharp s) * untilt.sharp p Q J z ∧
      untilt.sharp p Q J z ∈ (b.chart f).mixed.pair.plus := by
  obtain ⟨g, _, _, hs, h⟩ := sharpRestriction f.toRingHom f.continuous_toRingHom
    f.map_mem_plus (spanLe f (ξ := b.ξ) rfl)
  have hr := h a s hu z hz
  rw [hs, hs] at hr
  dsimp only
  erw [b.structureMap_sharp f s, b.structureMap_sharp f a]
  exact hr

variable {F : Type*} [CommRing F] [UniformSpace F] [IsUniformAddGroup F]
  [IsTopologicalRing F] [IsTateRing F] [CompleteSpace F] [T2Space F]
  {R : Pair F} (k : Pair.Hom (B.pair.tilt (p := p)) R) (g : Pair.Hom Q R)

/-- Both paths to the refined chart give the very same Witt vector. -/
theorem image_eq (h : g.toRingHom.comp f.toRingHom = k.toRingHom) :
    WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus) (b.chart f).ξ =
      (b.chart k).ξ := by
  apply WittVector.ext
  intro n
  simp only [chart, WittVector.map_coeff]
  exact Subtype.ext (DFunLike.congr_fun h (b.ξ.coeff n).val)

variable [PerfectRing F p]

/-- The mixed restriction is over the original mixed base. -/
theorem map_commutes (h : g.toRingHom.comp f.toRingHom = k.toRingHom) :
    ((b.chart f).map (b.chart k) g (b.image_eq f k g h)).toRingHom.comp
      (b.structureMap f).toRingHom = (b.structureMap k).toRingHom := by
  rcases k with ⟨k, hk, hm⟩
  change g.toRingHom.comp f.toRingHom = k at h
  subst k
  exact congrArg (fun u => RingHom.comp u b.equiv.symm.toRingHom)
    (untilt.map_comp f.toRingHom f.map_mem_plus (spanLe f (ξ := b.ξ) rfl)
      g.toRingHom g.map_mem_plus (spanLe g (ξ := (b.chart f).ξ)
        (b.image_eq f ⟨_, hk, hm⟩ g rfl)))

end Base

section Localizations

variable {K : Type*} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
  [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K]
  (P : PairOfDefinition K) (Q : Pair K)
  (T : Finset K) (s : K) (S : Type*) [CommRing S] [Algebra K S] [IsLocalization.Away s S]

/-- Completed localization with the closed integral plus ring. -/
@[expose] def localPair
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : K) ∈ Q.plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    Pair (Completion S) :=
  letI := P.locUniformSpace T s S d
  letI := P.isUniformAddGroup_locUniformSpace T s S d
  letI := P.isTopologicalRing_locUniformSpace T s S d
  letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  ⟨P.completedPlusSubring Q.plus T s S d, P.isRingOfIntegralElements_completedPlusSubring
    Q.plus hI Q.isRingOfIntegralElements.isPowerBounded_of_mem T s S d⟩

/-- The completion map on Huber pairs. -/
@[expose] def toLocal
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : K) ∈ Q.plus)
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    Pair.Hom Q (localPair P Q T s S hI d) :=
  letI := P.locUniformSpace T s S d
  letI := P.isUniformAddGroup_locUniformSpace T s S d
  letI := P.isTopologicalRing_locUniformSpace T s S d
  letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  ⟨P.toCompletionLoc T s S d, P.continuous_toCompletionLoc T s S d,
    fun _ ha => P.toCompletionLoc_mem_completedPlusSubring Q.plus T s S d ha⟩

variable (U : Finset K) (u : K) (H : Type*) [CommRing H] [Algebra K H]
  [IsLocalization.Away u H]

/-- Refinement uses the restriction on completions itself. The integral
landing property follows from the plus refinement of the Laurent model. -/
@[expose] def refineMap
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : K) ∈ Q.plus)
    (d : P.HasDenominatorPower T s S)
    (w : P.HasDenominatorPower U u H) (m : K) (hu : u = s * m)
    (ht : ∀ t ∈ T, t * m ∈ U) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.locUniformSpace U u H w
    letI := P.isUniformAddGroup_locUniformSpace U u H w
    letI := P.isTopologicalRing_locUniformSpace U u H w
    letI := P.isTateRing_completion_locTopology_of_isTateRing U u H w
    Pair.Hom (localPair P Q T s S hI d) (localPair P Q U u H hI w) :=
  letI := P.locUniformSpace T s S d
  letI := P.isUniformAddGroup_locUniformSpace T s S d
  letI := P.isTopologicalRing_locUniformSpace T s S d
  letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  letI := P.locUniformSpace U u H w
  letI := P.isUniformAddGroup_locUniformSpace U u H w
  letI := P.isTopologicalRing_locUniformSpace U u H w
  letI := P.isTateRing_completion_locTopology_of_isTateRing U u H w
  ⟨P.restrictionRingHom T s S d U u H w m hu ht,
    P.continuous_restrictionRingHom T s S d U u H w m hu ht, by
      intro x hx
      obtain ⟨l, hl, _⟩ := plusRefinement P Q.plus hI T s S d U u H w m hu ht
      let a : P.completedPlusSubring Q.plus T s S d := ⟨x, hx⟩
      exact (DFunLike.congr_fun hl a) ▸ (l a).property⟩

end Localizations

/-- The prime vanishes on the tilt, including on a trivial base. -/
theorem tiltZero (M : MixedPair p) : (p : uniformTilt p M.carrier) = 0 := by
  rcases subsingleton_or_nontrivial M.carrier with h | h
  · exact Subsingleton.elim _ _
  exact CharP.cast_eq_zero _ p

open TauCeti.Localization

/-- The primitive chart for any rational datum contains the prescribed
sharp fractions. This applies to f/1, 1/f and both overlap generators. -/
theorem sharpFractions (b : Base B) (P : PairOfDefinition (uniformTilt p B.carrier))
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition →
      (j : A) ∈ (B.pair.tilt (p := p)).plus)
    (T : Finset (uniformTilt p B.carrier)) (s : A) (S : Type*) [CommRing S]
    [Algebra (uniformTilt p B.carrier) S] [IsLocalization.Away s S]
    (d : P.HasDenominatorPower T s S) (t : A) (ht : t ∈ T) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S d
    letI := P.perfectRing_completion_locTopology T s S d (tiltZero B)
    let f := toLocal P (B.pair.tilt (p := p)) T s S hI d
    let g := (b.structureMap f).toRingHom
    let sharp := uniformTilt.coeff p B.carrier 0
    IsUnit (g (sharp s)) ∧ ∃ z : (b.chart f).mixed.pair.plus,
      g (sharp t) = g (sharp s) * z := by
  let _ := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := P.perfectRing_completion_locTopology T s S d (tiltZero B)
  let Q := B.pair.tilt (p := p)
  let z : (localPair P Q T s S hI d).plus :=
    ⟨((divBy t s : S) : Completion S), P.divBy_mem_completedPlusSubring Q.plus T s S d ht⟩
  have he : P.toCompletionLoc T s S d t = P.toCompletionLoc T s S d s * z.val := by
    dsimp only [z]
    rw [P.toCompletionLoc_apply, P.toCompletionLoc_apply, ← Completion.coe_mul,
      algebraMap_mul_divBy]
  obtain ⟨hu, hz, hb⟩ := b.fraction (toLocal P Q T s S hI d) t s
    (P.isUnit_toCompletionLoc_of_dvd T s S d dvd_rfl) z he
  exact ⟨hu, ⟨_, hb⟩, hz⟩

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
