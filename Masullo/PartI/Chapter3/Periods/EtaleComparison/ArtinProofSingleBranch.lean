module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCompress
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRadial
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A convex region containing at most one branch value
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace Metric
open scoped unitInterval

section
variable {X : Type} [TopologicalSpace X]

/-- Open contractible neighbourhoods inside arbitrary open sets. -/
@[expose] def DiscBasis (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ContractibleSpace V

private theorem lift_tiles {V : Opens X} {J : Type} (P : J → Opens V) (h : Tiles ⊤ P) :
    ∃ O : J → Opens X, Tiles V O := by
  obtain ⟨he, hc, hd⟩ := h
  let O (j : J) : Opens X := ⟨Subtype.val '' (P j : Set V),
    V.isOpen.isOpenMap_subtypeVal _ (P j).isOpen⟩
  refine ⟨O, ?_, fun j => (IsEmbedding.subtypeVal.homeomorphImage
    (P j : Set V)).symm.contractibleSpace, ?_⟩
  · ext x
    change x ∈ V ↔ x ∈ ⨆ i, O i
    rw [Opens.mem_iSup]
    constructor
    · intro hx
      have hm : (⟨x, hx⟩ : V) ∈ ⨆ j, P j := he ▸ (show (⟨x, hx⟩ : V) ∈ (⊤ : Opens V) from trivial)
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hm
      exact ⟨j, ⟨x, hx⟩, hj, rfl⟩
    · rintro ⟨_, u, _, rfl⟩
      exact u.property
  · intro i j ne
    apply disjoint_iff_inf_le.mpr
    rintro x ⟨⟨u, hu, rfl⟩, v, hv, eq⟩
    have ev : v = u := Subtype.ext eq
    have hm : u ∈ P i ⊓ P j := ⟨hu, ev ▸ hv⟩
    rw [(hd ne).eq_bot] at hm
    exact hm

variable (p : C(X, ℂ)) (B : Opens ℂ)
local notation "V" => Opens.comap p B
local notation "q" => p.comp (ContinuousMap.mk Subtype.val continuous_subtypeVal : C((V), X))

private theorem restrict_cover {b : ℂ} (h : IsCoveringMapOn p ((B : Set ℂ) \ {b})) :
    IsCoveringMapOn (q) ((B : Set ℂ) \ {b}) := by
  let D := (B : Set ℂ) \ {b}
  have ho : IsOpen D := B.isOpen.sdiff isClosed_singleton
  apply IsCoveringMapOn.of_isCoveringMap_restrictPreimage D ho (ho.preimage (q).continuous)
  let e : ((q) ⁻¹' D) ≃ₜ (p ⁻¹' D) := {
    toFun z := ⟨z.val.val, z.property⟩
    invFun z := ⟨⟨z.val, z.property.1⟩, z.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact h.isCoveringMap_restrictPreimage.comp_homeomorph e

private theorem branch_discs [T2Space X] (basis : DiscBasis X)
    (b : ℂ) (hb : b ∈ B) (hf : (p ⁻¹' {b}).Finite) (hp : IsClosedMap p) :
    ∃ (U : (p ⁻¹' {b}) → Opens (V)) (r : ℝ), 0 < r ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (∀ i, ContractibleSpace (U i)) ∧
      (∀ x : V, p x.val ∈ closedBall b r → ∃ i, x ∈ U i) ∧
      ∀ i, ∃ x ∈ U i, p x.val = b := by
  obtain ⟨W, hw, hd⟩ := hf.t2_separation
  let F := p ⁻¹' {b}
  have hi (i : F) : i.val ∈ (V) := show p i.val ∈ B from
    (show p i.val = b from i.property).symm ▸ hb
  let O (i : F) : Opens X := ⟨W i.val, (hw i.val).2⟩ ⊓ (V)
  choose A ha he hc using fun i : F => basis i.val (O i) ⟨(hw _).1, hi i⟩
  have le (i : F) : A i ≤ (V) := (he i).trans inf_le_right
  let U (i : F) : Opens (V) := Opens.comap
    (⟨Subtype.val, continuous_subtypeVal⟩ : C((V), X)) (A i)
  have hull : ∀ᶠ y in 𝓝 b, ∀ x ∈ p ⁻¹' {y}, ∃ i, x ∈ A i := by
    apply hp.eventually_nhds_fiber
    intro x hx
    exact Filter.eventually_of_mem ((A ⟨x, hx⟩).isOpen.mem_nhds (ha ⟨x, hx⟩))
      (fun _ h => ⟨_, h⟩)
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp hull
  refine ⟨U, r, hr, ?_, ?_, fun x hx => h hx x.val rfl,
    fun i => ⟨⟨i.val, hi i⟩, ha i, i.property⟩⟩
  · intro i j ne
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hdis := hd i.property j.property (fun e => ne (Subtype.ext e))
    exact Set.disjoint_left.mp hdis (he i (show x.val ∈ A i from hx.1)).1
      (he j (show x.val ∈ A j from hx.2)).1
  · intro i
    let e : U i ≃ₜ A i := {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, le i z.property⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    exact e.contractibleSpace

/-- The inverse image of a convex region with at most one exceptional
value is partitioned by contractible open sets indexed by that fibre. -/
theorem tiles_single_branch [T2Space X] (basis : DiscBasis X)
    (b : ℂ) (hb : b ∈ B) (hB : Convex ℝ (B : Set ℂ)) (hf : (p ⁻¹' {b}).Finite)
    (hp : IsClosedMap p) (h : IsCoveringMapOn p ((B : Set ℂ) \ {b})) :
    ∃ O : (p ⁻¹' {b}) → Opens X, Tiles (V) O := by
  obtain ⟨U, r, hr, hd, hc, hu, he⟩ := branch_discs p B basis b hb hf hp
  obtain ⟨H, h₀, h₁, hs⟩ := radial_compression (q) hB hb (fun x => x.property)
    (restrict_cover p B h) r hr
  obtain ⟨P, hP⟩ := tiles_of_compression U hd hc H h₀ (fun x => hu _ (h₁ x))
    (fun i => (he i).imp fun x hx => ⟨hx.1, hs x hx.2⟩)
  exact lift_tiles P hP

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
