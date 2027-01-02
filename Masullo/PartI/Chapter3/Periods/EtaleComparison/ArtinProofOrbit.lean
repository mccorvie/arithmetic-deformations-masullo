module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Characters detecting disconnected covers

A group of exponent p acting transitively on the connected components
of a disconnected space admits a nonzero character trivial on a
component stabilizer. This gives an equivariant locally constant label.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof

section
variable {Y D : Type*} [TopologicalSpace Y] [AddCommGroup D] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) D]

/-- A disconnected space with open components and a transitive action
on those components gives a nonconstant equivariant label. -/
theorem component_character (σ : D → Y → Y) (hc : ∀ d, Continuous (σ d))
    (h₀ : ∀ y, σ 0 y = y) (ha : ∀ a b y, σ (a+b) y = σ a (σ b y))
    (ho : ∀ y : Y, IsOpen (connectedComponent y))
    (v : Y) (ht : ∀ y, ∃ a, σ a v ∈ connectedComponent y)
    (hn : ¬ PreconnectedSpace Y) :
    ∃ (χ : D →ₗ[ZMod p] ZMod p) (g : LocallyConstant Y (ZMod p)),
      χ ≠ 0 ∧ ∀ d y, g (σ d y) = χ d + g y := by
  have hinv (a : D) (y : Y) : σ (-a) (σ a y) = y := by rw [← ha, neg_add_cancel, h₀]
  have rot (a : D) {x y : Y} (h : x ∈ connectedComponent y) :
      σ a x ∈ connectedComponent (σ a y) := (hc a).mapsTo_connectedComponent y h
  let H : AddSubgroup D := {
    carrier := {d | σ d v ∈ connectedComponent v}
    zero_mem' := by change σ 0 v ∈ connectedComponent v; rw [h₀]; exact mem_connectedComponent
    add_mem' := by
      intro a b h k
      change σ a v ∈ connectedComponent v at h
      change σ (a+b) v ∈ connectedComponent v
      rw [ha, connectedComponent_eq h]
      exact rot a k
    neg_mem' := by
      intro a h
      change σ a v ∈ connectedComponent v at h
      have k := rot (-a) h
      rw [hinv] at k
      change σ (-a) v ∈ connectedComponent v
      rw [← connectedComponent_eq k]
      exact mem_connectedComponent }
  let K := AddSubgroup.toZModSubmodule p H
  have hK : K < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    apply hn
    apply preconnectedSpace_iff_univ.mpr
    have he : connectedComponent v = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨d, hd⟩ := ht y
      have h : σ d v ∈ connectedComponent v := show d ∈ K from e.symm ▸ Submodule.mem_top
      rw [connectedComponent_eq h, ← connectedComponent_eq hd]
      exact mem_connectedComponent
    rw [← he]
    exact isPreconnected_connectedComponent
  obtain ⟨χ, hχ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hK inferInstance
  have lab (a b : D) (e : σ a v ∈ connectedComponent (σ b v)) : χ a = χ b := by
    have h : a - b ∈ K := by
      change σ (a - b) v ∈ connectedComponent v
      rw [sub_eq_neg_add, ha]
      have r := rot (-b) e
      rw [hinv] at r
      exact r
    have h₁ : χ (a - b) ∈ K.map χ := ⟨_, h, rfl⟩
    rw [hz, Submodule.mem_bot, map_sub, sub_eq_zero] at h₁
    exact h₁
  choose l hl using ht
  have lc : IsLocallyConstant (fun y => χ (l y)) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro y
    refine ⟨connectedComponent y, ho y, mem_connectedComponent, fun z h => lab _ _ ?_⟩
    rw [← connectedComponent_eq (hl y), connectedComponent_eq h]
    exact hl z
  refine ⟨χ, ⟨_, lc⟩, hχ, ?_⟩
  intro d y
  change χ (l (σ d y)) = χ d + χ (l y)
  rw [← map_add]
  apply lab
  have h : σ (d + l y) v ∈ connectedComponent (σ d y) := by rw [ha]; exact rot d (hl y)
  rw [← connectedComponent_eq h]
  exact hl _

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
