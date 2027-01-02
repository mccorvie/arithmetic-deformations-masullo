module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofProjection

/-!
# Transferring the numerical bound from closed points
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof

section
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transport fibre counts, unramifiedness and the deficit bound
through a coordinate on the target and an injection into a larger
set of points. Only the exceptional points have to be in the image. -/
theorem projection_of_counts (p : C(X, Y)) (e : Y ≃ₜ ℂ) (l : Y → B) (hl : Function.Injective l)
    (S : Finset B) (hs : ∀ b ∈ S, b ∈ Set.range l)
    (hc : IsClosedMap p) (hp : Function.Surjective p)
    (h : IsLocalHomeomorphOn p {x | l (p x) ∉ S}) (k : B → ℕ)
    (hk : ∀ y : Y, (p ⁻¹' {y}).Finite ∧ Nat.card (p ⁻¹' {y}) = k (l y))
    (d n : ℕ) (hd : ∀ y : Y, l y ∉ S → k (l y) = d)
    (hn : (∑ b ∈ S, ((d : ℤ) - k b)) + 1 ≤ (n : ℤ) + d) : PlaneProjection X n := by
  classical
  let a := l ∘ e.symm
  have hi : Function.Injective a := hl.comp e.symm.injective
  have hf : (a ⁻¹' (S : Set B)).Finite := S.finite_toSet.preimage hi.injOn
  let T := hf.toFinset
  have ht (z : ℂ) : z ∈ T ↔ a z ∈ S := hf.mem_toFinset
  let f := e.toContinuousMap.comp p
  have hv (z : ℂ) : f ⁻¹' {z} = p ⁻¹' {e.symm z} :=
    Set.ext fun _ => e.toEquiv.eq_symm_apply.symm
  have hw (z : ℂ) : Nat.card (f ⁻¹' {z}) = k (a z) := by
    rw [hv]
    exact (hk _).2
  refine ⟨f, T, d, e.isClosedMap.comp hc, e.surjective.comp hp,
    fun z => (hv z).symm ▸ (hk (e.symm z)).1, ?_, ?_, ?_⟩
  · have ha : IsLocalHomeomorphOn e (Set.univ : Set Y) := e.isLocalHomeomorph.isLocalHomeomorphOn
    apply (ha.comp h (Set.mapsTo_univ _ _)).mono
    intro x hx
    change f x ∉ T at hx
    rw [ht] at hx
    exact fun he => hx (by
      change l (e.symm (e (p x))) ∈ S
      rw [e.symm_apply_apply]
      exact he)
  · intro z hz
    exact (hw z).trans (hd _ (fun hm => hz ((ht z).mpr hm)))
  · have eq : deficit f T d = ∑ b ∈ S, ((d : ℤ) - k b) := by
      refine Finset.sum_bij (fun z _ => a z) (fun z hz => (ht z).mp hz)
        (fun _ _ _ _ eq => hi eq) ?_ (fun z _ => by rw [hw])
      intro b hb
      obtain ⟨y, rfl⟩ := hs b hb
      have hy : a (e y) = l y := congrArg l (e.symm_apply_apply y)
      exact ⟨e y, (ht _).mpr (hy.symm ▸ hb), hy⟩
    rwa [eq]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
