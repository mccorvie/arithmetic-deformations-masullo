module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Projection

/-!
# Every map of smooth rings lifts from a prescribed cover

Paper: Complete I.3.5.3.1, pp. 102–103. The pullback of the source marking is refined by the finite
cover at the target. This also lifts every string of homomorphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
namespace Atlas
variable {X Y Z : Atlas}

open Masullo.Complete.EInfinity OperatorDescent OperatorDescent.Union

variable (X) {S : smoothZ.FullSubcategory} (f : X.base ⟶ S)

/-- A target cover over S which admits the given base map from X. -/
@[expose] def extend : Atlas :=
  ⟨S, Cover.change f X.cover (Cover.initialChoice S)⟩

/-- The resulting map of marked covers. -/
@[expose] def extendMap : X ⟶ X.extend f :=
  ⟨f, Prod.snd, Cover.change_source f X.cover (Cover.initialChoice S)⟩

theorem reachable : Reach projection where
  start R := ⟨select R.objDown, ⟨𝟙 R⟩⟩
  step A R u := ⟨A.extend (S := R.objDown) u.down, A.extendMap u.down, rfl,
    (Category.comp_id u).symm⟩


end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
