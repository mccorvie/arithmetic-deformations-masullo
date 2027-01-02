module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Endpoints

/-!
# Interpolating the two lists of lifts

Paper: Complete I.3.5.3.1, p. 102. The interval adds one coordinate of interpolation. At the
left endpoint the chosen vertex and its successor coincide. At the right endpoint the original
list is recovered.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open TauCeti TauCeti.QCrys TauCeti.DeltaRing
variable {R : Type} [CommRing R] (t : R)

open CategoryTheory Opposite
local notation "SmoothZ" => smoothZ.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p} {S : SmoothZ}
local notation "Tests" => Functor.Elements (Functor.obj (qPoints b) (op S))
variable {u : QPresentation b S} {n : ℕ}
local notation "L(" D ")" => QLifts b S u (SimplexCategory.mk (n+1)) D
local notation "τ(" D ")" => param (b := b) (Functor.Elements.obj D)

/-- The congruence on the edge i of an actual lift. -/
@[expose] def adjacent {D : Tests} (l : L(D)) (i : Fin (n+1)) : Prop :=
  ∀ j : Fin u.n, τ(D) ∣ l.x i.succ j - l.x i.castSucc j

/-- Repeat a vertex at one endpoint of the interval. -/
@[expose] def interpolate {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i) : L(pointed D ht) where
  x r j := join τ(D) (l.x (repeatNext i r) j) (l.x r j)
    (join_edge τ(D) i (fun k => l.x k j) (h j) r)
  delta r j := join_delta D.obj ht _ (l.delta _ _) (l.delta _ _)
  reduce r j := by
    refine (join_reduce D.obj ht _).trans ?_
    rw [l.reduce]
    rfl

theorem interpolate_source {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i) (r : Fin (n+2)) (j : Fin u.n) :
    (source D ht).hom.map.right.hom.toRingHom ((interpolate ht l i h).x r j) =
      l.x (repeatNext i r) j := rfl

theorem interpolate_target {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i) (r : Fin (n+2)) (j : Fin u.n) :
    (target D ht).hom.map.right.hom.toRingHom ((interpolate ht l i h).x r j) =
      l.x r j := rfl

theorem interpolate_unchanged {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i) (r : Fin (n+2)) (j : Fin u.n)
    (hr : r ≠ i.castSucc) :
    (interpolate ht l i h).x r j = algebraMap _ (pairs τ(D)) (l.x r j) := by
  apply ext τ(D)
  · exact (interpolate_source ht l i h r j).trans
      (congrArg (fun s => l.x s j) (repeatNext_ne hr))
  · rfl

theorem adjacent_interpolate {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i) {k : Fin (n+1)}
    (hk : i < k) (ha : adjacent l k) : adjacent (interpolate ht l i h) k := by
  intro j
  let f := algebraMap D.obj.U.right.obj.carrier (pairs τ(D))
  have hv := map_dvd f (ha j)
  rw [map_sub] at hv
  change param (test D.obj ht) ∣
    (interpolate ht l i h).x k.succ j - (interpolate ht l i h).x k.castSucc j
  have h₀ : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hk
  have h₁ : i.castSucc < k.succ := lt_trans h₀ Fin.castSucc_lt_succ
  rw [param_test, interpolate_unchanged ht l i h k.succ j h₁.ne',
    interpolate_unchanged ht l i h k.castSucc j h₀.ne']
  exact hv

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
