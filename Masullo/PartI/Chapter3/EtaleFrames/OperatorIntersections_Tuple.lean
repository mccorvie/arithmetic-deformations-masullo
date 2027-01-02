module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Category

/-!
# Framed intersections for a finite principal cover

Paper: Complete I.3.5.3.1, pp. 102–103. Use a tuple of labels in every Čech degree. Repetitions are allowed, and form the degeneracies.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
open scoped Simplicial

namespace Cover

variable {R S : smoothZ.FullSubcategory} (P : Cover R)

/-- Intersection attached to a nonempty ordered list of labels. -/
@[expose] def inter : (n : ℕ) → (Fin (n+1) → P.ι) → Piece R :=
  Nat.rec (motive := fun n => (Fin (n+1) → P.ι) → Piece R)
    (fun i => P.piece (i 0)) (fun _ prev i => (P.piece (i 0)).meet (prev (fun k => i k.succ)))

theorem inter_iff (n : ℕ) (i : Fin (n+1) → P.ι) {f : R ⟶ S} {Y : Piece S} :
    Piece.Over f (P.inter n i) Y ↔ ∀ a, Piece.Over f (P.piece (i a)) Y := by
  induction n with
  | zero =>
    change Piece.Over f (P.piece (i 0)) Y ↔ _
    exact ⟨fun h a => by rwa [Fin.eq_zero a], fun h => h 0⟩
  | succ n ih =>
    change Piece.Over f ((P.piece (i 0)).meet (P.inter n (fun k => i k.succ))) Y ↔ _
    rw [Fin.forall_fin_succ, Piece.meet_iff, ih]

theorem component (n : ℕ) (i : Fin (n+1) → P.ι) (a : Fin (n+1)) :
    Piece.Over (𝟙 R) (P.piece (i a)) (P.inter n i) :=
  (inter_iff P n i).mp (P.inter n i).ident a

end Cover

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
