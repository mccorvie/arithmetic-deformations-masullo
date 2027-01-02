module

public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

/-!
# Moving the exceptional points to the target

Remove the images of the exceptional points. No assumption that all of
them are branch values is needed.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.AmpleDimensionOne

namespace Masullo.BranchCount

/-- The complement of a nonempty open in a curve is a finite set of closed points.
After mapping forward and restricting the target to a chart this remains true. -/
theorem good_chart {k : Type u} [Field k] {X Y V : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsCurve k p] (f : X ⟶ Y) [IsFinite f]
    (a : V ⟶ Y) [IsOpenImmersion a] (B : X.Opens) [Nonempty B] :
    ∃ W : V.Opens, ((W : Set V)ᶜ).Finite ∧
      (∀ y ∉ W, IsClosed ({y} : Set V)) ∧
      ∀ y ∈ W, f ⁻¹' {a y} ⊆ B := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  have hd := IsCurve.topologicalKrullDim_eq_one p
  have hn : (B : Set X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty B›
    exact ⟨x.val, x.property⟩
  have hb := finite_compl_of_ne_bot X hd B
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mpr hn)
  let S := a ⁻¹' (f '' (B : Set X)ᶜ)
  have hc : IsClosed S := (f.isClosedMap _ B.isOpen.isClosed_compl).preimage a.continuous
  refine ⟨⟨Sᶜ, hc.isOpen_compl⟩, ?_, ?_, ?_⟩
  · change ((Sᶜ)ᶜ).Finite
    rw [compl_compl]
    exact (hb.image f).preimage a.isOpenEmbedding.injective.injOn
  · intro y hy
    have hs : y ∈ S := not_not.mp hy
    obtain ⟨x, hx, e⟩ := hs
    have hx' : x ≠ genericPoint X := fun h =>
      hx (h.symm ▸ ((genericPoint_spec X).mem_open_set_iff B.isOpen).mpr (by simpa using hn))
    have hy' := f.isClosedMap _ (isClosed_singleton_of_ne_genericPoint X hd hx')
    rw [Set.image_singleton, e] at hy'
    have he : a ⁻¹' {a y} = {y} := Set.ext fun z => a.isOpenEmbedding.injective.eq_iff
    rw [← he]
    exact hy'.preimage a.continuous
  · intro y hy x hx
    by_contra h
    exact hy ⟨x, h, hx⟩

end Masullo.BranchCount
