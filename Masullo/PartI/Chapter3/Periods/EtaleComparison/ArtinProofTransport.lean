module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Propagation of connectedness along a trivialized family

For a covering of the total space of a fibre bundle, connectedness of
the induced cover of a fibre propagates along paths in a bundle chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace
open scoped unitInterval

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

private theorem propagate (hp : IsCoveringMap p) {A B : Set X}
    (H : C(I × A, X)) (h₀ : ∀ a, H (0, a) = a.val)
    (h₁ : Set.range (fun a => H (1, a)) = B)
    (ha : IsPreconnected (p ⁻¹' A)) : IsPreconnected (p ⁻¹' B) := by
  let D := p ⁻¹' A
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp ha
  let f : C(D, Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  let g : C(D, A) := ⟨fun y => ⟨p y.val, y.property⟩,
    (hp.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let G := H.comp ((ContinuousMap.id I).prodMap g)
  have hz (w : D) : G (0, w) = p (f w) := h₀ (g w)
  let L := hp.liftHomotopy G f hz
  have hL (t : I) (w : D) : p (L (t, w)) = H (t, g w) :=
    congrFun (hp.liftHomotopy_lifts G f hz) (t, w)
  let u : C(D, Y) := ⟨fun w => L (1, w), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  suffices Set.range u = p ⁻¹' B from this ▸ isPreconnected_range u.continuous
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    rw [Set.mem_preimage, ← h₁]
    exact ⟨g w, (hL 1 w).symm⟩
  · intro hy
    rw [Set.mem_preimage, ← h₁] at hy
    obtain ⟨a, ha⟩ := hy
    let γ : Path a.val (p y) := ⟨⟨fun t => H (t, a),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h₀ a, ha⟩
    obtain ⟨v, hv⟩ := (hp.monodromy_bijective (.mk γ)).surjective ⟨y, rfl⟩
    have he : p v.val = a.val := v.property
    let w : D := ⟨v.val, by change p v.val ∈ A; rw [he]; exact a.property⟩
    have hw : g w = a := Subtype.ext he
    let Γ : C(I, Y) := ⟨fun t => L (t, w), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hl : p ∘ Γ = γ := funext fun t => (hL t w).trans (by rw [hw]; rfl)
    have h := hp.monodromy_eq_apply_one (e := v) hl (hp.liftHomotopy_zero G f hz w)
    exact ⟨w, h.symm.trans (congrArg Subtype.val hv)⟩

variable {S F : Type*} [TopologicalSpace S] [TopologicalSpace F] {q : X → S}

/-- Propagate connectedness over a path in the base set by lifting
the paths with fixed fibre coordinate. -/
theorem propagate_in_chart (hp : IsCoveringMap p) (e : Bundle.Trivialization F q)
    {a b : S} (ha : a ∈ e.baseSet) (hb : b ∈ e.baseSet) (γ : Path a b)
    (hγ : ∀ t, γ t ∈ e.baseSet) (h : IsPreconnected (p ⁻¹' (q ⁻¹' {a}))) :
    IsPreconnected (p ⁻¹' (q ⁻¹' {b})) := by
  let u := e.preimageSingletonHomeomorph ha
  let v := e.preimageSingletonHomeomorph hb
  let H : C(I × (q ⁻¹' {a}), X) := ⟨fun z => e.toOpenPartialHomeomorph.symm (γ z.1, u z.2),
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((γ.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd))
      (fun z => e.mem_target.mpr (hγ z.1))⟩
  refine propagate hp H ?_ ?_ h
  · intro z
    change e.toOpenPartialHomeomorph.symm (γ 0, u z) = z.val
    rw [γ.source]
    exact congrArg Subtype.val (u.symm_apply_apply z)
  · have he : (fun z => H (1, z)) = Subtype.val ∘ (u.trans v.symm) := by
      funext z
      change e.toOpenPartialHomeomorph.symm (γ 1, u z) = _
      rw [γ.target]
      rfl
    rw [he, Set.range_comp, (u.trans v.symm).surjective.range_eq,
      Set.image_univ, Subtype.range_val]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
