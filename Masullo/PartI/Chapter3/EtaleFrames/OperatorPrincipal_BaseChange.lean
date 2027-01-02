module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Universal
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Pointing

/-!
# Common refinement under arbitrary ring homomorphisms

Paper: Complete I.3.5.3.1, pp. 102–103. The two operations used to lift and compare finite covers are
available at every marked chart. We need no functorial choice of
a lift.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

namespace Piece
variable {X : Piece R} {Y : Piece S} {Z : Piece T} {f : R ⟶ S} {g : S ⟶ T}

theorem meet_change {L : Piece R} {M : Piece S}
    (h : Over f X Y) (k : Over f L M) : Over f (X.meet L) (Y.meet M) :=
  meet_lift (h.after (meet_left Y M)) (k.after (meet_right Y M))

/-- Pull a marked chart to a marked chart lying over another base. -/
@[expose] def change (f : R ⟶ S) (X : Piece R) (Y : Piece S) : Piece S :=
  (refinement f X Y).choose

theorem change_denominator : (change f X Y).a = Y.a * f.hom.hom X.a :=
  (refinement f X Y).choose_spec.1

theorem change_source : Over f X (change f X Y) :=
  (refinement f X Y).choose_spec.2.1

theorem change_target : Over (𝟙 S) Y (change f X Y) :=
  (refinement f X Y).choose_spec.2.2

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
