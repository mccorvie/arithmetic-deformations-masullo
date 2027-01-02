module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBase
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Lifting
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Algebraic
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Smooth
import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Smooth
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Smoothness of the formal tower after arbitrary change of prism
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open TauCeti CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints NearbyCoverage

section Descent

private theorem etale_mono {X Y U V : Scheme.{u}} {f : X ⟶ Y} {i : U ⟶ X}
    {l : U ⟶ V} {j : V ⟶ Y} (h : IsPullback i l f j)
    (he : Etale f) (hj : UniversalHomeomorphism j) [Mono l] : Mono f where
  right_cancellation {Z} s t e := by
    let q := s ≫ f
    let π := pullback.fst q j
    let b := pullback.snd q j
    have hq : IsPullback π b q j := IsPullback.of_hasPullback _ _
    have hs : (π ≫ s) ≫ f = b ≫ j := (assoc _ _ _).trans hq.w
    have ht : (π ≫ t) ≫ f = b ≫ j := by rw [assoc, ← e, ← assoc, hs]
    have k := existsUnique_square_lift hj he h hq (h.lift _ _ hs) (h.lift_snd _ _ hs)
    have w : h.lift _ _ hs = h.lift _ _ ht :=
      (cancel_mono l).mp ((h.lift_snd _ _ hs).trans (h.lift_snd _ _ ht).symm)
    apply k.unique
    · exact ⟨rfl, (h.lift_fst _ _ hs).symm⟩
    · exact ⟨e.symm, by rw [w, h.lift_fst]⟩

private theorem open_all {X Z : PadicFormalTarget P} (i : Z ⟶ X)
    (he : ∀ n, Etale (i.app n)) (h : IsOpenImmersion (i.app 0)) (n : ℕ) :
    IsOpenImmersion (i.app n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have := he (n+1)
    have := etale_mono (cartesian_over i n) this (step_homeomorphism X n)
    exact IsOpenImmersion.of_flat_of_mono _

end Descent

/-- A levelwise smooth formal tower has the prescribed derived complete
flat charts. The smooth algebra lifting the special fibre supplies them. -/
theorem smooth_levels (X : PadicFormalTarget P) (h : ∀ n, Smooth (X.proj n)) :
    SmoothPadic P X := by
  apply OpenDescent.smoothPadic_of_local X h
  intro x
  obtain ⟨T, ht, i, he, hi, hx⟩ := exists_algebraic_chart X h x
  have : Smooth (structureMap P T) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr ht)
  exact ⟨_, i, HodgeTate.ofScheme_smooth P (structureMap P T), open_all i he hi, hx⟩

/-- Smoothness required by the comparison is preserved by any change of prism. -/
theorem smooth_base {X : PadicFormalTarget P} (h : SmoothPadic P X) :
    SmoothPadic Q (bc a X) := by
  apply smooth_levels
  intro n
  have := h.1 n
  exact inferInstanceAs (Smooth (pullback.snd (X.proj n) (baseChangeLevel a n)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
