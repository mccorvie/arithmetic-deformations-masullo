module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Circle
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_NotSplit

/-!
# The characteristic-zero Artin–Schreier untilt

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3; BMS §§5, 9; BS §9. This is the
input that turns an Artin–Schreier class of the tilt into a finite étale cover of the
characteristic-zero ring.

* `artinSchreier_untilt`: for a perfectoid Tate pair `(S, S⁺)` and any `a ∈ S♭` the explicit
  `S`-algebra `T = Untilt P a` is perfectoid and finite étale of rank `p`, its tilt is
  `S♭[X]/(X ^ p - X - a)` over `S♭`, and `X ^ p - X - a` splits in its tilt.
* `artinSchreier_untilt_integral`: for `a ∈ S♭⁺` the root lies in `T♭⁺`, and `T⁺` is finite étale
  over `S⁺` on the powers of its sharp.
* `circle_integralPole`: the case `a = 1 / T♭` on the perfectoid circle.
* `circle_generalPole`: the case `a = 1 / (p♭ T♭)`, which is not power-bounded.
* `complexCircle_poles`: both cases over `ℂ_p`.

For both poles the equation `X ^ p - X = a` has no solution in the tilt of the circle itself, so the
two covers do not split over the base.

Where almost purity would enter. The usual proof that the untilt of `T♭` is finite étale over `S`
quotes almost purity, to bound the denominators of `T♭⁺` over `S♭⁺`. Here the bound is proved in
`exists_coefficients` from the explicit basis and perfectness. For `a ∈ S♭⁺`, in particular for
`1 / T♭`, there are no denominators at all (`coefficients_mem_plus`). The lift to characteristic zero is
`exists_basis_etale`. No descent to a finite level of the tower is used: `T` is constructed directly
over `S`, and no claim about finite levels is made.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite

section General

variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [UniformSpace S]
  [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
  [IsUniform S] [Fact (IsTopologicallyNilpotent (p : S))] [IsTateRing (uniformTilt p S)]
  [Nontrivial S] [IsPerfectoidTateRing p S] (P : Pair S) (a : uniformTilt p S)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The Artin–Schreier untilt.**
Let `(S, S⁺)` be a perfectoid Tate pair and let `a ∈ S♭` be arbitrary; `a` need not be
power-bounded. The `S`-algebra `T = Untilt P a` is perfectoid, étale and free of rank `p`. Its tilt
is `S♭[X]/(X ^ p - X - a)` as a topological `S♭`-algebra. The equation `X ^ p - X = a` has a
solution in the tilt of `T`, and the polynomial splits there. -/
theorem artinSchreier_untilt :
    IsPerfectoidTateRing p (Untilt P a) ∧ Continuous (algebraMap S (Untilt P a)) ∧
    Algebra.Etale S (Untilt P a) ∧ Module.Finite S (Untilt P a) ∧ Module.Free S (Untilt P a) ∧
    Module.finrank S (Untilt P a) = p ∧
    (∃ e : uniformTilt p (Untilt P a) ≃+* Cover p a, IsHomeomorph e ∧
      ∀ x, e (Untilt.tiltMap P a x) = algebraMap _ (Cover p a) x) ∧
    (∃ y : uniformTilt p (Untilt P a), y ^ p - y = Untilt.tiltMap P a a) ∧
    ((poly p a).map (Untilt.tiltMap P a)).Splits :=
  ⟨inferInstance, Untilt.continuous_algebraMap_untilt P a, inferInstance, inferInstance,
    inferInstance, Untilt.finrank_eq P a,
    ⟨Untilt.tiltRingEquiv P a, Untilt.isHomeomorph_tiltRingEquiv P a,
      Untilt.tiltRingEquiv_tiltMap P a⟩,
    ⟨Untilt.root P a, Untilt.root_equation P a⟩, Untilt.splits P a⟩

variable {a}

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The integral case.** If
`a ∈ S♭⁺`, the root of `X ^ p - X = a` lies in the integral tilt `T♭⁺`. The ring of integral elements
`T⁺` is étale over `S⁺`, and the powers of the sharp of the root are a basis of `T⁺` over `S⁺`. This
holds with no almost-zero error. -/
theorem artinSchreier_untilt_integral (ha : a ∈ (P.tilt (p := p)).plus) :
    Untilt.root P a ∈ ((Untilt.pair P a).tilt (p := p)).plus ∧
    letI := (Untilt.plusStructureMap P a).toAlgebra
    (∃ E : Module.Basis (Fin p) P.plus (Untilt.pair P a).plus, ∀ i, (E i : Untilt P a) =
      uniformTilt.coeff p (Untilt P a) 0 (Untilt.root P a) ^ (i : ℕ)) ∧
      Algebra.Etale P.plus (Untilt.pair P a).plus :=
  ⟨Untilt.root_mem_tilt_plus P ha, Untilt.plus_basis_etale P ha⟩

end General

section Circle

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Test 1: `a = 1 / T♭`.** On
the perfectoid circle `S = C⟨T ^ (± 1 / p ^ ∞)⟩` with `S⁺ = S°`, the function `a = 1 / T♭` lies in
`S♭⁺`. Its untilt `T` is perfectoid and finite étale of rank `p` over `S`, its tilt is
`S♭[X]/(X ^ p - X - a)`, the polynomial splits in its tilt, and `T⁺` is étale over `S⁺`. The
equation has no solution in `S♭` itself. -/
theorem circle_integralPole :
    let P := Pair.powerBounded (TorusRing c 1)
    let a := integralPole c 1 0
    a * coordinate c 1 0 = 1 ∧ a ∈ (P.tilt (p := p.val)).plus ∧
    (∀ x : uniformTilt p.val (TorusRing c 1), x ^ p.val - x ≠ a) ∧
    IsPerfectoidTateRing p.val (Untilt P a) ∧ Algebra.Etale (TorusRing c 1) (Untilt P a) ∧
    Module.Finite (TorusRing c 1) (Untilt P a) ∧
    Module.finrank (TorusRing c 1) (Untilt P a) = p.val ∧
    (∃ e : uniformTilt p.val (Untilt P a) ≃+* Cover p.val a, IsHomeomorph e ∧
      ∀ x, e (Untilt.tiltMap P a x) = algebraMap _ (Cover p.val a) x) ∧
    (∃ y ∈ ((Untilt.pair P a).tilt (p := p.val)).plus,
      y ^ p.val - y = Untilt.tiltMap P a a) ∧
    ((poly p.val a).map (Untilt.tiltMap P a)).Splits ∧
    letI := (Untilt.plusStructureMap P a).toAlgebra
    Algebra.Etale P.plus (Untilt.pair P a).plus := by
  intro P a
  have ha : a ∈ (P.tilt (p := p.val)).plus := integralPole_mem c 1 0
  obtain ⟨h1, -, h3, h4, -, h6, h7, -, h9⟩ := artinSchreier_untilt P a
  exact ⟨integralPole_mul c 1 0, ha, integralPole_no_solution c 1 0, h1, h3, h4, h6, h7,
    ⟨Untilt.root P a, Untilt.root_mem_tilt_plus P ha, Untilt.root_equation P a⟩, h9,
    (Untilt.plus_basis_etale P ha).2⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Test 2: `a = 1 / (p♭ T♭)`.**
On the perfectoid circle this function is not power-bounded, and it is not in the integral tilt for
any ring of integral elements. For every Huber pair `(S, S⁺)` on the circle its untilt `T` is
nevertheless perfectoid and finite étale of rank `p` over `S`, its tilt is `S♭[X]/(X ^ p - X - a)`,
and the polynomial splits in its tilt. The equation has no solution in `S♭` itself. -/
theorem circle_generalPole (P : Pair (TorusRing c 1)) :
    let a := generalPole c 1 0
    a * (primeRoot c 1 * coordinate c 1 0) = 1 ∧ ¬ IsPowerBounded a ∧
    a ∉ (P.tilt (p := p.val)).plus ∧
    (∀ x : uniformTilt p.val (TorusRing c 1), x ^ p.val - x ≠ a) ∧
    IsPerfectoidTateRing p.val (Untilt P a) ∧ Algebra.Etale (TorusRing c 1) (Untilt P a) ∧
    Module.Finite (TorusRing c 1) (Untilt P a) ∧
    Module.finrank (TorusRing c 1) (Untilt P a) = p.val ∧
    (∃ e : uniformTilt p.val (Untilt P a) ≃+* Cover p.val a, IsHomeomorph e ∧
      ∀ x, e (Untilt.tiltMap P a x) = algebraMap _ (Cover p.val a) x) ∧
    (∃ y : uniformTilt p.val (Untilt P a), y ^ p.val - y = Untilt.tiltMap P a a) ∧
    ((poly p.val a).map (Untilt.tiltMap P a)).Splits := by
  intro a
  obtain ⟨h1, -, h3, h4, -, h6, h7, h8, h9⟩ := artinSchreier_untilt P a
  exact ⟨generalPole_mul c 1 0, generalPole_not_powerBounded c 1 0, generalPole_not_mem c 1 P 0,
    generalPole_no_solution c 1 0, h1, h3, h4, h6, h7, h8, h9⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Both poles on the perfectoid
circle `ℂ_p⟨T ^ (± 1 / p ^ ∞)⟩`: the first is integral, the second is not power-bounded, and both
untilts are finite étale covers of rank `p` in whose tilts the Artin–Schreier polynomials split,
although neither equation has a solution over the circle. -/
theorem complexCircle_poles (p : Nat.Primes) [Fact p.val.Prime] :
    let P := Pair.powerBounded (TorusRing (complexCyclo p) 1)
    let a₁ := integralPole (complexCyclo p) 1 0
    let a₂ := generalPole (complexCyclo p) 1 0
    a₁ ∈ (P.tilt (p := p.val)).plus ∧ a₂ ∉ (P.tilt (p := p.val)).plus ∧
    ∀ a ∈ ({a₁, a₂} : Set (uniformTilt p.val (TorusRing (complexCyclo p) 1))),
      (∀ x : uniformTilt p.val (TorusRing (complexCyclo p) 1), x ^ p.val - x ≠ a) ∧
      IsPerfectoidTateRing p.val (Untilt P a) ∧
      Algebra.Etale (TorusRing (complexCyclo p) 1) (Untilt P a) ∧
      Module.Finite (TorusRing (complexCyclo p) 1) (Untilt P a) ∧
      Module.finrank (TorusRing (complexCyclo p) 1) (Untilt P a) = p.val ∧
      ((poly p.val a).map (Untilt.tiltMap P a)).Splits := by
  intro P a₁ a₂
  refine ⟨integralPole_mem _ 1 0, generalPole_not_mem _ 1 P 0, fun a ha => ?_⟩
  obtain ⟨h1, -, h3, h4, -, h6, -, -, h9⟩ := artinSchreier_untilt P a
  refine ⟨?_, h1, h3, h4, h6, h9⟩
  rcases ha with rfl | rfl
  · exact integralPole_no_solution _ 1 0
  · exact generalPole_no_solution _ 1 0

end Circle

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
