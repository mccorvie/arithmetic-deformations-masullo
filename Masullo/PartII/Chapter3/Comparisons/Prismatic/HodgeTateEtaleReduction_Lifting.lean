module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateEtaleReduction_Steps

/-!
# Maps of formal étale charts from reduction

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The recursive lift preserves the maps to the base and all transition squares.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

universe u

open CategoryTheory Limits AlgebraicGeometry
open TauCeti Masullo.Foundations.PrismaticSite ContinuousForms

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {V W : FormalEt Y}

/-- A map of level-zero schemes over the base lifts to a map of the given formal objects. -/
theorem lift_reduction (g : V.obj.level 0 ⟶ W.obj.level 0)
    (hg : g ≫ W.hom.app 0 = V.hom.app 0) :
    ∃ k : V ⟶ W, k.left.app 0 = g := by
  let T := fun n : ℕ => {f : V.obj.level n ⟶ W.obj.level n // f ≫ W.hom.app n = V.hom.app n}
  let next := fun (n : ℕ) (r : T n) =>
    (lift_precision (V := V) (W := W) n r.val r.property).exists
  let d : ∀ n, T n := Nat.rec (motive := T) ⟨g,hg⟩ (fun n r =>
    ⟨(next n r).choose,(next n r).choose_spec.1⟩)
  let u : V.obj ⟶ W.obj :=
    { app := fun n => (d n).val
      over := fun n => by
        rw [← W.hom.over n, ← Category.assoc, (d n).property, V.hom.over n]
      naturality := fun n => (next n (d n)).choose_spec.2 }
  have hw : u ≫ W.hom = V.hom :=
    PadicFormalTarget.Hom.ext (funext fun n => (d n).property)
  exact ⟨⟨u,hw⟩,rfl⟩

end Masullo.ADIV.PrimeComparison.HodgeTateChart
