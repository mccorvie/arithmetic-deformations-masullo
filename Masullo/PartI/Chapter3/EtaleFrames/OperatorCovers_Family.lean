module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_BaseChange

/-!
# Finite principal covers by marked charts

Paper: Complete I.3.5.3.1, pp. 102–103. Labels can repeat, and the empty family is permitted exactly
over the zero ring. Every smooth integral affine has such a cover.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

/-- A finite list of framed principal opens covering the base. -/
structure Cover (R : smoothZ.FullSubcategory) where
  ι : Type
  [finite : Finite ι]
  piece : ι → Piece R
  spans : Ideal.span (Set.range fun i => (piece i).a) = ⊤

attribute [instance] Cover.finite

namespace Cover

/-- The finite frame cover, with the given lists of units. -/
@[expose] def ofSmall (P : VerySmallCover R) : Cover R where
  ι := P.opens
  piece i := ⟨i.val, P.frame i⟩
  spans := by
    change Ideal.span (Set.range fun i : P.opens => (i.val : R.obj)) = ⊤
    erw [Subtype.range_val]
    exact P.span

theorem exists_cover (R : smoothZ.FullSubcategory) : Nonempty (Cover R) :=
  (exists_verySmallCover R).map ofSmall

/-- A concrete cover of a smooth ring. -/
@[expose] def initialChoice (R : smoothZ.FullSubcategory) : Cover R :=
  (exists_cover R).some

theorem image_spans (P : Cover R) (f : R ⟶ S) :
    Ideal.span (Set.range fun i => f.hom.hom (P.piece i).a) = ⊤ := by
  rw [show (Set.range fun i => f.hom.hom (P.piece i).a) =
    f.hom.hom '' Set.range (fun i => (P.piece i).a) from Set.range_comp f.hom.hom (fun i => (P.piece i).a)]
  rw [← Ideal.map_span, P.spans, Ideal.map_top]

end Cover

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
