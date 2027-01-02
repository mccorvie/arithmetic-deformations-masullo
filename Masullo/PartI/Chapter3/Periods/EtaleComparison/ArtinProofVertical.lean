module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invertibility along a fixed slice

Pairing the original base point with the second coordinate of a
retraction gives a map with block triangular derivative. Its diagonal
blocks are identities because the central slice is fixed pointwise.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open Filter Topology TopologicalSpace

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

/-- The derivative is invertible at a point of a fixed slice. -/
theorem vertical_inverse (a : E) (x : G) (f : E × G → G)
    (h : ContDiffAt ℝ 1 f (a,x)) (he : ∀ᶠ z in 𝓝 x, f (a,z) = z) :
    ∃ e : OpenPartialHomeomorph (E × G) (E × G), (a,x) ∈ e.source ∧
      ∀ z, e z = (z.1, f z) := by
  have hd := h.hasStrictFDerivAt_fderiv one_ne_zero
  let L := fderiv ℝ f (a,x)
  have hv : L.comp (ContinuousLinearMap.inr ℝ E G) = ContinuousLinearMap.id ℝ G := by
    have h₁ := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) a x)
    exact h₁.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  let T := (ContinuousLinearMap.fst ℝ E G).prod L
  have hi : Function.Injective T.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ hzero
    obtain rfl : u = 0 := congrArg Prod.fst hzero
    have hvz : v = 0 := (congrArg (fun A : G →L[ℝ] G => A v) hv).symm.trans
      (congrArg Prod.snd hzero)
    exact Prod.ext rfl hvz
  let i := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt (fun z => (z.1, f z)) (i : E × G →L[ℝ] E × G) (a,x) :=
    hasStrictFDerivAt_fst.prodMk hd
  have : CompleteSpace (E × G) := FiniteDimensional.completeSpace ℝ _
  exact ⟨hf.toOpenPartialHomeomorph _,hf.mem_toOpenPartialHomeomorph_source,fun _ => rfl⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
