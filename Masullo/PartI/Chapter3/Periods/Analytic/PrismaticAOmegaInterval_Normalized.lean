module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaInterval_Envelope

/-!
# One factor of q − 1 per codegeneracy

Paper: Complete I.3.5.3.1, p. 102. Evaluate a normalized envelope element on a list of lifts
with consecutive entries equal modulo q − 1. The result is divisible by the full power in the
test ring before any localization.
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

/-- Normalization in positive degree, imposed on the small envelopes themselves. -/
@[expose] def normalized (x : (V).test.obj.U.right.obj.carrier) : Prop :=
  ∀ i : Fin (n+1),
    (SmallEnvelopes.operator b S u (SimplexCategory.σ i)).hom.map.right.hom.toRingHom x = 0

theorem vanishes {x : (V).test.obj.U.right.obj.carrier} (hx : normalized x)
    {D : Tests} (ht : IsRegular τ(D)) (l : L(D)) (i : Fin (n+1)) (h : adjacent l i)
    (f : (V).test ⟶ D) (hf : represents l f)
    {g : (V).test ⟶ pointed D ht} (hg : represents (interpolate ht l i h) g) :
    (source D ht).hom.map.right.hom.toRingHom (g.hom.map.right.hom.toRingHom x) = 0 := by
  rw [← eval_comp, at_source ht l i h f hf hg, eval_comp, hx i, map_zero]

theorem power_tail {x : (V).test.obj.U.right.obj.carrier} (hx : normalized x) (k : ℕ) (hk : k ≤ n+1)
    {D : Tests} (ht : IsRegular τ(D)) (l : L(D))
    (ha : ∀ i : Fin (n+1), n+1 ≤ i.val + k → adjacent l i)
    (f : (V).test ⟶ D) (hf : represents l f) :
    τ(D) ^ k ∣ f.hom.map.right.hom.toRingHom x := by
  induction k generalizing D with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    let i : Fin (n+1) := ⟨n-k, by omega⟩
    have h : adjacent l i := ha i (by dsimp [i]; omega)
    let l' := interpolate ht l i h
    have ha' : ∀ j : Fin (n+1), n+1 ≤ j.val + k → adjacent l' j := by
      intro j hj
      have hij : i < j := by change n-k < j.val; omega
      exact adjacent_interpolate ht l i h hij (ha j (by omega))
    obtain ⟨g,hg,_⟩ := (V).universal _ l'
    have hd := ih (by omega) (D := pointed D ht) (param_regular D.obj ht) l' ha' g hg
    have hz := vanishes hx ht l i h f hf hg
    rw [← at_target ht l i h f hf hg, eval_comp]
    exact finish_next D.obj ht k hd hz

/-- Divisibility in positive degrees. There is no condition that entries be units,
or that the test ring be a domain. -/
theorem power {x : (V).test.obj.U.right.obj.carrier} (hx : normalized x)
    {D : Tests} (ht : IsRegular τ(D)) (l : L(D))
    (ha : ∀ i : Fin (n+1), adjacent l i)
    (f : (V).test ⟶ D) (hf : represents l f) :
    τ(D) ^ (n+1) ∣ f.hom.map.right.hom.toRingHom x :=
  power_tail hx (n+1) le_rfl ht l (fun i _ => ha i) f hf

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
