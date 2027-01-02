module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentTiltGlue
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentTiltDifference

/-!
# Laurent identities in the ambient completed tilt

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemma 5.6.
Keep the restriction maps on the ambient completions while applying
the integral Laurent identities on their plus subrings.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt

open TauCeti Huber UniformSpace
open scoped Classical

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (Q : Pair A) (h : A)
  (L R H : Type) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away h R]
  [CommRing H] [Algebra A H] [IsLocalization.Away h H]

local notation "Tl" => (Singleton.singleton h : Finset A)
local notation "Tr" => ({1} : Finset A)
local notation "Th" => ({1, h * h} : Finset A)

/-- Gluing and scalar difference with all equations evaluated in the completions. -/
theorem ambientRows (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hp0 : (p : A) = 0)
    (hI : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Q.plus)
    (dl : P.HasDenominatorPower Tl 1 L) (dr : P.HasDenominatorPower Tr h R)
    (dh : P.HasDenominatorPower Th h H) :
    letI := P.locUniformSpace Tl 1 L dl
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L dl
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L dl
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L dl
    letI := P.locUniformSpace Tr h R dr
    letI := P.isUniformAddGroup_locUniformSpace Tr h R dr
    letI := P.isTopologicalRing_locUniformSpace Tr h R dr
    letI := P.isTateRing_completion_locTopology_of_isTateRing Tr h R dr
    letI := P.locUniformSpace Th h H dh
    letI := P.isUniformAddGroup_locUniformSpace Th h H dh
    letI := P.isTopologicalRing_locUniformSpace Th h H dh
    letI := P.isTateRing_completion_locTopology_of_isTateRing Th h H dh
    let V := P.completedPlusSubring Q.plus Tl 1 L dl
    let W := P.completedPlusSubring Q.plus Tr h R dr
    let Z := P.completedPlusSubring Q.plus Th h H dh
    let left := P.restrictionRingHom Tl 1 L dl Th h H dh h (one_mul h).symm (by simp)
    let right := P.restrictionRingHom Tr h R dr Th h H dh 1 (mul_one h).symm (by simp)
    (∀ (a : V) (b : W), left a = right b → ∃ x : Q.plus,
      P.toCompletionLoc Tl 1 L dl x = a ∧ P.toCompletionLoc Tr h R dr x = b) ∧
    (∀ u : Q.plus, IsTopologicallyNilpotent (u : A) → ∀ z : Z,
      ∃ (a : V) (b : W), P.toCompletionLoc Th h H dh u * z = left a - right b) := by
  let _ := P.locUniformSpace Tl 1 L dl
  have := P.isUniformAddGroup_locUniformSpace Tl 1 L dl
  have := P.isTopologicalRing_locUniformSpace Tl 1 L dl
  have := P.isTateRing_completion_locTopology_of_isTateRing Tl 1 L dl
  let _ := P.locUniformSpace Tr h R dr
  have := P.isUniformAddGroup_locUniformSpace Tr h R dr
  have := P.isTopologicalRing_locUniformSpace Tr h R dr
  have := P.isTateRing_completion_locTopology_of_isTateRing Tr h R dr
  let _ := P.locUniformSpace Th h H dh
  have := P.isUniformAddGroup_locUniformSpace Th h H dh
  have := P.isTopologicalRing_locUniformSpace Th h H dh
  have := P.isTateRing_completion_locTopology_of_isTateRing Th h H dh
  intro V W Z left right
  let f := toLocal P Q Tl 1 L hI dl
  let g := toLocal P Q Tr h R hI dr
  let l := refineMap P Q Tl 1 L Th h H hI dl dh h (one_mul h).symm (by simp)
  let r := refineMap P Q Tr h R Th h H hI dr dh 1 (mul_one h).symm (by simp)
  constructor
  · intro a b hab
    obtain ⟨x, hx, hy⟩ := tiltGlue P Q h L R H hI dl dr dh a b (Subtype.ext hab)
    exact ⟨x, congrArg Subtype.val hx, congrArg Subtype.val hy⟩
  intro u hu z
  obtain ⟨a, b, he⟩ := laurentTiltDifference P Q h L R H p hp0 dl dr dh
    (f.toRingHom.restrict _ _ f.map_mem_plus) (g.toRingHom.restrict _ _ g.map_mem_plus)
    (l.toRingHom.restrict _ _ l.map_mem_plus) (r.toRingHom.restrict _ _ r.map_mem_plus)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl u hu z
  refine ⟨a, b, ?_⟩
  have hs := P.restrictionRingHom_comp_toCompletionLoc Tl 1 L dl Th h H dh h
    (one_mul h).symm (by simp)
  rw [← hs]
  exact congrArg Subtype.val he

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.LaurentUntilt
