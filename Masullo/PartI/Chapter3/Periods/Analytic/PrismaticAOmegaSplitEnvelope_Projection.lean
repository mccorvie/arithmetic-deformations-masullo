module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Labels

/-!
# Projection from a padded envelope

Paper: Complete I.3.5.3.1–2, pp. 102–104. The representative of reindexing every block by the redundant labels is idempotent. Its value on the chosen slots is the identity.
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

namespace Padding
variable (w : Padding P Q) (A : SmallEnvelope b E Q m)

/-- The universal arrow copying the designated slots into the extra slots. -/
@[expose] def fold : A.test ⟶ A.test :=
  (A.universal _ (w.pad (w.trim A.lift))).choose

theorem fold_label (i j) :
    (w.fold A).hom.map.right.hom.toRingHom (A.lift.x i j) =
      (w.pad (w.trim A.lift)).x i j :=
  (A.universal _ (w.pad (w.trim A.lift))).choose_spec.1 i j

theorem fold_slot (i j) :
    (w.fold A).hom.map.right.hom.toRingHom ((w.trim A.lift).x i j) =
      (w.trim A.lift).x i j :=
  (w.fold_label A i (w.slot j)).trans (w.pad_slot _ i j)

theorem idempotent : w.fold A ≫ w.fold A = w.fold A := by
  apply (A.universal _ (w.pad (w.trim A.lift))).choose_spec.2
  intro i j
  rw [apply_comp, fold_label]
  exact w.map_pad_eq _ _ _ (w.fold_slot A) i j

theorem universal_split (g : A.test ⟶ T) (s : T ⟶ A.test) (hs : s ≫ g = 𝟙 T)
    (he : g ≫ s = w.fold A) (y : QLifts b E P m U) :
    ∃! f : T ⟶ U, ∀ i j, f.hom.map.right.hom.toRingHom
      ((liftMap g (w.trim A.lift)).x i j) = y.x i j := by
  obtain ⟨u, hu, huni⟩ := A.universal U (w.pad y)
  refine ⟨s ≫ u, fun i j => ?_, fun f hf => ?_⟩
  · rw [apply_comp]
    change u.hom.map.right.hom.toRingHom (s.hom.map.right.hom.toRingHom
      (g.hom.map.right.hom.toRingHom ((w.trim A.lift).x i j))) = _
    rw [← apply_comp g s, he, fold_slot]
    exact (hu i (w.slot j)).trans (w.pad_slot _ i j)
  · have heq : g ≫ f = u := by
      apply huni
      intro i j
      have hw : w.fold A ≫ (g ≫ f) = g ≫ f := by
        rw [← he, Category.assoc, ← Category.assoc s, hs, Category.id_comp]
      rw [← hw, apply_comp, fold_label]
      apply w.map_pad_eq
      intro i j
      rw [apply_comp]
      exact hf i j
    rw [← heq, ← Category.assoc, hs, Category.id_comp]

end Padding

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
