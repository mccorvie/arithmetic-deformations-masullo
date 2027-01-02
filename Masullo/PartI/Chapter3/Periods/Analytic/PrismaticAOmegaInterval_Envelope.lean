module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Interpolation

/-!
# Maps of envelopes at the two endpoints

Paper: Complete I.3.5.3.1, p. 102. The left evaluation factors through the codegeneracy
duplicating the chosen vertex. Uniqueness of the map from the envelope gives each equality on
its whole ring.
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

variable [s : SmallEnvelopes b S u]
local notation "V" => s.env (SimplexCategory.mk (n+1))

/-- The equations identifying evaluation on a given list of coordinates. -/
@[expose] def represents {D : Tests} (l : L(D)) (f : (V).test ⟶ D) : Prop :=
  ∀ r j, f.hom.map.right.hom.toRingHom ((V).lift.x r j) = l.x r j

theorem eval_comp {B C D : Tests} (f : B ⟶ C) (g : C ⟶ D)
    (x : B.obj.U.right.obj.carrier) :
    (f ≫ g).hom.map.right.hom.toRingHom x =
      g.hom.map.right.hom.toRingHom (f.hom.map.right.hom.toRingHom x) :=
  Prism.Hom.comp_apply _ _ x

theorem at_target {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i)
    (f : (V).test ⟶ D) (hf : represents l f)
    {g : (V).test ⟶ pointed D ht} (hg : represents (interpolate ht l i h) g) :
    g ≫ target D ht = f := by
  refine ((V).universal D l).unique ?_ hf
  intro r j
  rw [eval_comp, hg r j]
  exact interpolate_target ht l i h r j

@[expose] def repeated {D : Tests} (l : L(D)) (i : Fin (n+1)) : L(D) where
  x r j := l.x (repeatNext i r) j
  delta r j := l.delta (repeatNext i r) j
  reduce r j := l.reduce (repeatNext i r) j

theorem at_source {D : Tests} (ht : IsRegular τ(D))
    (l : L(D)) (i : Fin (n+1)) (h : adjacent l i)
    (f : (V).test ⟶ D) (hf : represents l f)
    {g : (V).test ⟶ pointed D ht} (hg : represents (interpolate ht l i h) g) :
    g ≫ source D ht = SmallEnvelopes.operator b S u (SimplexCategory.σ i) ≫
      SmallEnvelopes.operator b S u (SimplexCategory.δ i.castSucc) ≫ f := by
  refine ((V).universal D (repeated l i)).unique ?_ ?_
  · intro r j
    rw [eval_comp, hg r j]
    exact interpolate_source ht l i h r j
  · intro r j
    rw [eval_comp, SmallEnvelopes.operator_apply, eval_comp, SmallEnvelopes.operator_apply]
    exact hf _ _

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
