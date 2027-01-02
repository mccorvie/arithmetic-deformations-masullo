module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Completion

/-!
# Transport of covering powers

Paper: Complete I.3.5.3.1, pp. 102–103. Representable flatness preserves all existing finite
powers. This includes the diagonal test for uniqueness of the map to the covered object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C]
variable {B : Type 1} [Category.{0} B] (u : C ⥤ B) [RepresentablyFlat u]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology B} [u.IsContinuous J J']
  {P : SimplicialObject (D ⥤ C)} {T : D ⥤ C}

theorem push_isPower {Y Z : C} {k : ℕ} {p : Fin (k + 1) → (Z ⟶ Y)} (h : IsPower p) :
    IsPower (fun i => u.map (p i)) := by
  have := preservesFiniteLimits_of_flat u
  let l : IsLimit (Fan.mk Z p : Fan (fun _ : Fin (k + 1) => Y)) :=
    Fan.IsLimit.mk _ (fun s => (h s.pt s.proj).choose)
      (fun s => (h s.pt s.proj).choose_spec.1)
      (fun s m hm => (h s.pt s.proj).choose_spec.2 m hm)
  let z := isLimitFanMkObjOfIsLimit u (fun _ : Fin (k + 1) => Y) p l
  intro W v
  let s : Fan (fun _ : Fin (k + 1) => u.obj Y) := Fan.mk W v
  exact ⟨z.lift s, fun i => z.fac s (Discrete.mk i), fun f hf => z.uniq s f fun i => hf i.as⟩

theorem push_unique {Y : C} (h : ∀ Z : C, ∀ a b : Z ⟶ Y, a = b) (W : B)
    (a b : W ⟶ u.obj Y) : a = b := by
  have hp : IsPower (fun _ : Fin (1 + 1) => 𝟙 Y) :=
    fun Z p => ⟨p 0, fun _ => h Z _ _, fun v _ => h Z v _⟩
  obtain ⟨v, hv, _⟩ := push_isPower u hp W (fun i => if i.val = 0 then a else b)
  exact (hv 0).symm.trans (hv 1)

/-- The covering diagram after changing sites, with the specified projections. -/
def push_covering (h : CechCovering J T P) :
    CechCovering J' (T ⋙ u) (pushFamily u P) where
  cover d := u.obj (h.cover d)
  toBase d := u.map (h.toBase d)
  covers d := by
    have e := (CoverPreserving.of_isContinuous u J J').cover_preserve (h.covers d)
    rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton] at e
    exact e
  proj d n i := u.map (h.proj d n i)
  nerve d := {
    power := fun n => push_isPower u ((h.nerve d).power n)
    map := fun σ t => (u.map_comp _ _).symm.trans (congrArg u.map ((h.nerve d).map σ t)) }
  unique d := push_unique u (h.unique d)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
