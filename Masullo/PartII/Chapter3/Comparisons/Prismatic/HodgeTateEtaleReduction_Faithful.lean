module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Lifting

/-!
# Faithfulness of reduction for formal étale charts

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Maps agreeing on the first fibre agree by uniqueness at each successive level.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry
open TauCeti Masullo.Foundations.PrismaticSite ContinuousForms

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {V W : FormalEt Y}

theorem formal_over (f : V ⟶ W) (n : ℕ) :
    f.left.app n ≫ W.hom.app n = V.hom.app n :=
  congrArg (fun m => PadicFormalTarget.Hom.app m n) f.w

theorem formal_ext {f g : V ⟶ W} (h : f.left.app 0 = g.left.app 0) : f = g := by
  apply FormalEt.Hom.ext
  apply PadicFormalTarget.Hom.ext
  funext n
  change f.left.app n = g.left.app n
  induction n with
  | zero => exact h
  | succ n ih =>
    refine (lift_precision (V := V) (W := W) n _ (formal_over f n)).unique
      ⟨formal_over f _,f.left.naturality n⟩ ⟨formal_over g _,?_⟩
    rw [g.left.naturality n, ih]

theorem lift_reduction_unique (g : V.obj.level 0 ⟶ W.obj.level 0)
    (hg : g ≫ W.hom.app 0 = V.hom.app 0) :
    ∃! k : V ⟶ W, k.left.app 0 = g := by
  obtain ⟨k,hk⟩ := lift_reduction (V := V) (W := W) g hg
  exact ⟨k,hk,fun _ h => formal_ext (h.trans hk.symm)⟩

end Masullo.ADIV.PrimeComparison.HodgeTateChart
