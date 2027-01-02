module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.FiberBundle.Basic

/-!
# The finite covering defined by changes of local coordinates

We work with relations on the fibres to allow coordinates specified by
equality of germs. The fibre can be in a larger universe than the base.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Topology TopologicalSpace Filter
open scoped Topology

variable {B : Type} [TopologicalSpace B] {ι : Type*} {A : Type*}

section
private theorem of_coordinates {F : Type} [TopologicalSpace F] [DiscreteTopology F]
    [Finite F] [Nonempty F] (e : F ≃ A)
    (Z : FiberBundleCore ι B F) (R : ι → ι → B → A → A → Prop)
    (h : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ a,
      R i j x (e a) (e (Z.coordChange i j x a))) :
    ∃ (Y : TopCat.{0}) (p : Y → B) (b : ι → Y → A), IsCoveringMap p ∧
      Function.Surjective p ∧ (∀ x, Finite (p ⁻¹' {x})) ∧
      (∀ i a, IsOpen {y | p y ∈ Z.baseSet i ∧ b i y = a}) ∧
      ∀ i j y, p y ∈ Z.baseSet i → p y ∈ Z.baseSet j → R i j (p y) (b i y) (b j y) := by
  have hc (x : B) : IsEvenlyCovered Z.proj x F :=
    .of_trivialization (t := Z.localTriv (Z.indexAt x)) (Z.mem_baseSet_at x)
  refine ⟨TopCat.of Z.TotalSpace, Z.proj, fun i y => e ((Z.localTriv i) y).2,
    fun x => (hc x).to_isEvenlyCovered_preimage, fun x => ⟨⟨x, Classical.arbitrary F⟩, rfl⟩,
    fun x => Finite.of_equiv F (hc x).fiberHomeomorph.toEquiv, ?_, ?_⟩
  · intro i a
    let t := Z.localTriv i
    have ho := t.continuousOn_toFun.snd.isOpen_inter_preimage t.open_source
      (isOpen_discrete {e.symm a})
    convert ho using 1
    ext y
    exact and_congr (Z.mem_localTriv_source i y).symm e.eq_symm_apply.symm
  · intro i j y hi hj
    have hr := h i j y.proj hi hj (Z.coordChange (Z.indexAt y.proj) i y.proj y.snd)
    erw [Z.coordChange_comp _ _ _ y.proj ⟨⟨Z.mem_baseSet_at _, hi⟩, hj⟩] at hr
    exact hr
end

/-- A finite discrete system of local coordinates with open agreement
loci determines a finite covering. The covering itself carries coordinates
that agree on every overlap. -/
theorem finite_coordinates [Finite A] [Nonempty A] (O : ι → Opens B)
    (ho : ∀ x, ∃ i, x ∈ O i) (R : ι → ι → B → A → A → Prop)
    (hop : ∀ i j a b, IsOpen {x | R i j x a b})
    (hrefl : ∀ i x, x ∈ O i → ∀ a, R i i x a a)
    (hcomp : ∀ i j k x a b c, R i j x a b → R j k x b c → R i k x a c)
    (hu : ∀ i j x, x ∈ O i → x ∈ O j → ∀ a, ∃! b, R i j x a b) :
    ∃ (Y : TopCat.{0}) (p : Y → B) (b : ι → Y → A), IsCoveringMap p ∧
      Function.Surjective p ∧ (∀ x, Finite (p ⁻¹' {x})) ∧
      (∀ i a, IsOpen {y | p y ∈ O i ∧ b i y = a}) ∧
      ∀ i j y, p y ∈ O i → p y ∈ O j → R i j (p y) (b i y) (b j y) := by
  classical
  choose k hk using ho
  have he (i j : ι) (x : B) (a : A) : ∃ b, x ∈ O i → x ∈ O j → R i j x a b := by
    by_cases H : x ∈ O i ∧ x ∈ O j
    · exact ⟨(hu i j x H.1 H.2 a).choose, fun _ _ => (hu i j x H.1 H.2 a).choose_spec.1⟩
    · exact ⟨a, fun h₁ h₂ => (H ⟨h₁, h₂⟩).elim⟩
  choose c hc using he
  let := Fintype.ofFinite A
  let e := (Fintype.equivFin A).symm
  let Z : FiberBundleCore ι B (Fin (Fintype.card A)) := {
    baseSet := fun i => O i
    isOpen_baseSet := fun i => (O i).isOpen
    indexAt := k
    mem_baseSet_at := hk
    coordChange := fun i j x a => e.symm (c i j x (e a))
    coordChange_self := by
      intro i x hx a
      rw [(hu i i x hx hx _).unique (hc i i x (e a) hx hx) (hrefl i x hx _),
        Equiv.symm_apply_apply]
    continuousOn_coordChange := by
      rintro i j ⟨x, a⟩ ⟨⟨hi, hj⟩, -⟩
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
      have hn := ((hop i j (e a) (c i j x (e a))).prod (isOpen_discrete {a})).mem_nhds
        (x := (x, a)) ⟨hc i j x (e a) hi hj, rfl⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with p hp h
      obtain ⟨y, b⟩ := p
      obtain ⟨hy, rfl : b = a⟩ := hp
      exact congrArg e.symm ((hu i j y h.1.1 h.1.2 _).unique
        (hc i j y _ h.1.1 h.1.2) hy)
    coordChange_comp := by
      rintro i j l x ⟨⟨hi, hj⟩, hl⟩ a
      rw [Equiv.apply_symm_apply]
      exact congrArg e.symm ((hu i l x hi hl _).unique
        (hcomp _ _ _ _ _ _ _ (hc i j x _ hi hj) (hc j l x _ hj hl)) (hc i l x _ hi hl)) }
  refine of_coordinates e Z R ?_
  intro i j x hi hj a
  change R i j x _ (e (e.symm _))
  rw [Equiv.apply_symm_apply]
  exact hc _ _ _ _ hi hj

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
