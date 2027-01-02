module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a homotopy stationary near the branch locus
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace
open scoped unitInterval

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → Y} {D : Set Y}

/-- Lift on the covering locus and leave the remaining points fixed.
On the overlap the two definitions agree by uniqueness of lifting. -/
theorem stationary_lift (hp : IsCoveringMapOn p D) (ho : IsOpen (p ⁻¹' D))
    (U : Set X) (hu : IsOpen U) (hc : ∀ x, p x ∈ D ∨ x ∈ U)
    (F : C(I × X, Y)) (h₀ : ∀ x, F (0, x) = p x)
    (hD : ∀ t x, p x ∈ D → F (t, x) ∈ D) (hU : ∀ t x, x ∈ U → F (t, x) = p x) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ t x, p (H (t, x)) = F (t, x)) ∧
      ∀ t x, x ∈ U → H (t, x) = x := by
  classical
  let A := p ⁻¹' D
  let f : C(I × A, D) := ⟨fun z => ⟨F (z.1, z.2.val), hD _ _ z.2.property⟩,
    (F.continuous.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩
  have h : ∀ x : A, f (0, x) = D.restrictPreimage p ((ContinuousMap.id A) x) :=
    fun x => Subtype.ext (h₀ x.val)
  have cov := hp.isCoveringMap_restrictPreimage
  let K := cov.liftHomotopy f (ContinuousMap.id A) h
  have hk (t : I) (x : A) : D.restrictPreimage p (K (t, x)) = f (t, x) :=
    congrFun (cov.liftHomotopy_lifts _ _ h) (t, x)
  have hz (x : A) : K (0, x) = x := cov.liftHomotopy_zero _ _ h x
  let H (z : I × X) := if hx : z.2 ∈ A then (K (z.1, ⟨z.2, hx⟩)).val else z.2
  have eq (t : I) (x : X) (hx : x ∈ A) : H (t, x) = (K (t, ⟨x, hx⟩)).val := dite_eq_left hx
  have fixed (t : I) (x : X) (hx : x ∈ U) : H (t, x) = x := by
    by_cases ha : x ∈ A
    · let a : A := ⟨x, ha⟩
      have e : K (t, a) = K (0, a) := by
        refine cov.const_of_comp (g := fun s : I => K (s, a))
          (K.continuous.comp (continuous_id.prodMk continuous_const)) ?_ t 0
        intro s u
        exact (hk s a).trans ((Subtype.ext ((hU s x hx).trans (hU u x hx).symm)).trans
          (hk u a).symm)
      exact (eq t x ha).trans (congrArg Subtype.val (e.trans (hz a)))
    · exact dite_eq_right ha
  have cont : Continuous H := by
    let B : Set (I × X) := Prod.snd ⁻¹' A
    have onB : ContinuousOn H B := by
      rw [continuousOn_iff_continuous_domRestrict]
      let m : B → I × A := fun z => (z.val.1, ⟨z.val.2, z.property⟩)
      have em : Set.domRestrict B H = Subtype.val ∘ K ∘ m :=
        funext fun z => eq _ _ z.property
      rw [em]
      exact continuous_subtypeVal.comp (K.continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).prodMk
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)))
    have onU : ContinuousOn H (Prod.snd ⁻¹' U) :=
      continuous_snd.continuousOn.congr fun z hz => fixed z.1 z.2 hz
    rw [continuous_iff_continuousAt]
    intro z
    rcases hc z.2 with ha|ha
    · exact onB.continuousAt ((ho.preimage continuous_snd).mem_nhds ha)
    · exact onU.continuousAt ((hu.preimage continuous_snd).mem_nhds ha)
  refine ⟨⟨H, cont⟩, ?_, ?_, fixed⟩
  · intro x
    rcases hc x with ha|ha
    · exact (eq 0 x ha).trans (congrArg Subtype.val (hz ⟨x, ha⟩))
    · exact fixed 0 x ha
  · intro t x
    rcases hc x with ha|ha
    · exact (congrArg p (eq t x ha)).trans (congrArg Subtype.val (hk t ⟨x, ha⟩))
    · exact (congrArg p (fixed t x ha)).trans (hU t x ha).symm

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
