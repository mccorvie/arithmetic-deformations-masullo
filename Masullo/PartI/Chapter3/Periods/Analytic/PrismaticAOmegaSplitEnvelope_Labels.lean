module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Lifts

/-!
# Duplicated and unit labels

Paper: Complete I.3.5.3.1–2, pp. 102–104. The regular presentation may have redundant coordinates. Lift a short tuple by copying slots, or inserting the δ-constant one, without requiring roots or changing the target.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open scoped Classical

open CategoryTheory Opposite TauCeti DeltaRing QCrys
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

local notation "Pts" E:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op E))
variable {E : smoothZ.FullSubcategory} {T U V : ((qPoints b).obj (op E)).Elements}
    {P Q : QPresentation b E} {m : SimplexCategory}

/-- Repeat coordinates, with optional additional slots labelled by one. -/
structure Padding (P Q : QPresentation b E) where
  slot : Fin P.n → Fin Q.n
  fromSlot : Fin Q.n → Option (Fin P.n)
  left : ∀ j, fromSlot (slot j) = some j
  coord : ∀ j, Q.coord b E j = ((fromSlot j).map (P.coord b E)).getD 1

namespace Padding
variable (w : Padding P Q)

theorem coord_slot (j : Fin P.n) : Q.coord b E (w.slot j) = P.coord b E j := by
  rw [w.coord, w.left]; rfl

/-- Keep one designated slot for each label. -/
@[expose] def trim (y : QLifts b E Q m T) : QLifts b E P m T where
  x i j := y.x i (w.slot j)
  delta i j := y.delta i (w.slot j)
  reduce i j := by rw [y.reduce, w.coord_slot]

/-- Fill every extra slot by using the designated label or one. -/
@[expose] def pad (y : QLifts b E P m T) : QLifts b E Q m T where
  x i j := ((w.fromSlot j).map (y.x i)).getD 1
  delta i j := by
    cases w.fromSlot j with
    | none => exact delta_one
    | some k => exact y.delta i k
  reduce i j := by
    rw [w.coord]
    cases w.fromSlot j with
    | none => exact (map_one _).trans (map_one _).symm
    | some k => exact y.reduce i k

theorem pad_slot (y : QLifts b E P m T) (i j) :
    (w.pad y).x i (w.slot j) = y.x i j := by
  change ((w.fromSlot (w.slot j)).map (y.x i)).getD 1 = _
  rw [w.left]; rfl

theorem map_pad (f : T ⟶ U) (y : QLifts b E P m T) (i j) :
    f.hom.map.right.hom.toRingHom ((w.pad y).x i j) =
      (w.pad (liftMap f y)).x i j := by
  change f.hom.map.right.hom.toRingHom (((w.fromSlot j).map (y.x i)).getD 1) =
    ((w.fromSlot j).map ((liftMap f y).x i)).getD 1
  cases w.fromSlot j with
  | none => exact map_one _
  | some k => rfl

theorem map_pad_eq (f : T ⟶ U) (y : QLifts b E P m T) (z : QLifts b E P m U)
    (h : ∀ i j, f.hom.map.right.hom.toRingHom (y.x i j) = z.x i j) (i j) :
    f.hom.map.right.hom.toRingHom ((w.pad y).x i j) = (w.pad z).x i j := by
  rw [map_pad]
  have e : (liftMap f y).x i = z.x i := funext (h i)
  exact congrArg (fun t => ((w.fromSlot j).map t).getD 1) e

end Padding

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
