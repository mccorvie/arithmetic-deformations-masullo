module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Family

/-!
# Common refinement by all pairwise intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Pointwise multiplication of the two lists of denominators
preserves the unit ideal. The construction retains the two projection
labels even when some localizations are zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

open scoped Pointwise
namespace Cover

theorem span_product {A : Type} [CommRing A] {ι κ : Type} (x : ι → A) (y : κ → A)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤) :
    Ideal.span (Set.range fun k : ι × κ => x k.1 * y k.2) = ⊤ := by
  have e : (Set.range fun k : ι × κ => x k.1 * y k.2) = Set.range x * Set.range y := by
    ext a
    rw [Set.mem_mul]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
  rw [e, ← Ideal.span_mul_span, hx, hy, Ideal.top_mul]

/-- The common refinement of two covers of one affine. -/
@[expose] def pair (P Q : Cover R) : Cover R where
  ι := P.ι × Q.ι
  piece k := (P.piece k.1).meet (Q.piece k.2)
  spans := span_product (fun i => (P.piece i).a) (fun j => (Q.piece j).a) P.spans Q.spans

end Cover

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
