module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ArtinSchreierUntilt_General
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.RingTheory.Perfectoid.IsAlgClosed
import TauCeti.RingTheory.Perfectoid.Cyclotomic.PowerSeries
import TauCeti.RingTheory.Huber.ValuedField

/-!
# The two poles on the perfectoid circle

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3; BMS §§5, 9. Let `C` be a complete
algebraically closed extension of `ℚ_p`, and let `B∞ = C⟨T ^ (± 1 / p ^ ∞)⟩` be the ring of the
perfectoid torus of dimension `d`. The perfectoid circle is the case `d = 1`. We define `T♭`
(`coordinate`) and `p♭` (`primeRoot`) in the tilt of `B∞`. The two test functions are

* `integralPole = 1 / T♭`, which lies in the integral tilt `B∞♭⁺`;
* `generalPole = 1 / (p♭ T♭)`, which does not lie in the integral tilt for any ring of integral
  elements, and is not power-bounded.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier

open TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

/-- Paper: BMS §9. The ring `C⟨T ^ (± 1 / p ^ ∞)⟩` of the perfectoid torus of dimension `d`.
The perfectoid circle is the case `d = 1`. -/
@[expose] def TorusRing : Type := GenericRing q Torus(q, O, lattice q d)

namespace TorusRing

instance instCommRing : CommRing (TorusRing c d) := inferInstanceAs (CommRing (GenericRing q _))

instance instAlgebra : Algebra Torus(q, O, lattice q d) (TorusRing c d) :=
  inferInstanceAs (Algebra _ (GenericRing q _))

instance instUniformSpace : UniformSpace (TorusRing c d) :=
  inferInstanceAs (UniformSpace (GenericRing q _))

instance instIsUniformAddGroup : IsUniformAddGroup (TorusRing c d) :=
  GenericRing.instUniformAddGroup q _

instance instNonarchimedeanRing : NonarchimedeanRing (TorusRing c d) :=
  GenericRing.instNonarchimedean q _

instance instIsTateRing : IsTateRing (TorusRing c d) := GenericRing.instTateRing q _

instance instCompleteSpace : CompleteSpace (TorusRing c d) := genericComplete c d _

instance instT2Space : T2Space (TorusRing c d) := genericHausdorff c d _

/-- Paper: BMS §9. The ring of the perfectoid torus is perfectoid. -/
instance instIsPerfectoidTateRing : IsPerfectoidTateRing q (TorusRing c d) := cycloTate c d

instance instIsUniform : IsUniform (TorusRing c d) := IsPerfectoidTateRing.isUniform q

instance instFactNilpotent : Fact (IsTopologicallyNilpotent (q : TorusRing c d)) :=
  ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast q⟩

instance instIsTateRingTilt : IsTateRing (uniformTilt q (TorusRing c d)) :=
  (RingHom.id (TorusRing c d)).isTateRing_uniformTilt continuous_id

/-- The power-bounded elements are the integral torus. -/
theorem mem_powerBounded_iff (x : TorusRing c d) : x ∈ powerBoundedSubring (TorusRing c d) ↔
    ∃ y : Torus(q, O, lattice q d), algebraMap _ (TorusRing c d) y = x := by
  have h : powerBoundedSubring (TorusRing c d) =
      (algebraMap Torus(q, O, lattice q d) (TorusRing c d)).range :=
    (cycloGauss c d (lattice q d)).2.1
  rw [h, RingHom.mem_range]

instance instNontrivial : Nontrivial (TorusRing c d) := by
  have h : Function.Injective (algebraMap Torus(q, O, lattice q d) (TorusRing c d)) :=
    IsLocalization.injective (M := Submonoid.powers (q : Torus(q, O, lattice q d)))
      (GenericRing q Torus(q, O, lattice q d))
      (Submonoid.powers_le.mpr (regular _ (prime_norm c).1))
  have hn : ¬ IsUnit (q : Torus(q, O, lattice q d)) :=
    (nonunit (p := q) (R := O) (lattice q d)).out
  have : Nontrivial Torus(q, O, lattice q d) :=
    not_subsingleton_iff_nontrivial.mp fun _ => hn (isUnit_of_subsingleton _)
  exact h.nontrivial

end TorusRing

section Elements

/-- Compatible `p`-power roots of `p` among the integers of `C`. -/
theorem exists_prime_roots : ∃ r : ℕ → O, r 0 = (q : O) ∧ ∀ n, r (n + 1) ^ q = r n := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  choose f hf using fun x : O => IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  exact ⟨fun n => f^[n] (q : O), rfl, fun n =>
    (congrArg (· ^ q) (Function.iterate_succ_apply' f n _)).trans (hf _)⟩

/-- Paper: Sch1 Theorem 9.3. The element `T♭ = (T, T ^ (1 / p), …)` of the tilt. -/
def coordinate (i : Fin d) : uniformTilt q (TorusRing c d) :=
  uniformTilt.mk (fun n => algebraMap _ (TorusRing c d) (u q d O i n)) fun n => by
    rw [← map_pow, u_pow]

/-- Paper: Sch1 Theorem 9.3. The element `p♭ = (p, p ^ (1 / p), …)` of the tilt, for a chosen
system of roots in `C`. -/
def primeRoot : uniformTilt q (TorusRing c d) :=
  uniformTilt.mk (fun n => algebraMap _ (TorusRing c d)
    (algebraMap O Torus(q, O, lattice q d) ((exists_prime_roots c).choose n))) fun n => by
    rw [← map_pow, ← map_pow, (exists_prime_roots c).choose_spec.2]

theorem coeff_coordinate (i : Fin d) (n : ℕ) : uniformTilt.coeff q (TorusRing c d) n
    (coordinate c d i) = algebraMap _ (TorusRing c d) (u q d O i n) :=
  uniformTilt.coeff_mk ..

theorem coeff_primeRoot (n : ℕ) : uniformTilt.coeff q (TorusRing c d) n (primeRoot c d) =
    algebraMap _ (TorusRing c d) (algebraMap O Torus(q, O, lattice q d)
      ((exists_prime_roots c).choose n)) :=
  uniformTilt.coeff_mk ..

theorem coeff_zero_coordinate (i : Fin d) : uniformTilt.coeff q (TorusRing c d) 0
    (coordinate c d i) = algebraMap _ (TorusRing c d) (u q d O i 0) :=
  uniformTilt.coeff_mk ..

/-- The sharp of `p♭` is `p`. -/
theorem coeff_zero_primeRoot : uniformTilt.coeff q (TorusRing c d) 0 (primeRoot c d) =
    (q : TorusRing c d) := by
  rw [primeRoot, uniformTilt.coeff_mk, (exists_prime_roots c).choose_spec.1, map_natCast,
    map_natCast]

/-- The coordinate is invertible on the integral torus. -/
theorem isUnit_u (i : Fin d) : IsUnit (u q d O i 0) := by
  rw [u_eq]
  refine IsUnit.map _ (.of_mul_eq_one
    (AddMonoidAlgebra.single (-(frac q d 0 (Pi.single i 1))) 1) ?_)
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
  rfl

theorem isUnit_coordinate (i : Fin d) : IsUnit (coordinate c d i) := by
  rw [uniformTilt.isUnit_iff_coeff_zero, coeff_zero_coordinate]
  exact (isUnit_u c d i).map _

theorem isUnit_primeRoot : IsUnit (primeRoot c d) := by
  rw [uniformTilt.isUnit_iff_coeff_zero, coeff_zero_primeRoot,
    ← map_natCast (algebraMap Torus(q, O, lattice q d) (TorusRing c d))]
  exact IsLocalization.map_units (M := Submonoid.powers (q : Torus(q, O, lattice q d)))
    (GenericRing q Torus(q, O, lattice q d)) ⟨_, Submonoid.mem_powers _⟩

/-- Paper: Sch1 Theorem 9.3. The first test function `1 / T♭`. -/
def integralPole (i : Fin d) : uniformTilt q (TorusRing c d) :=
  ((isUnit_coordinate c d i).unit⁻¹ : (uniformTilt q (TorusRing c d))ˣ)

/-- Paper: Sch1 Theorem 9.3. The second test function `1 / (p♭ T♭)`. -/
def generalPole (i : Fin d) : uniformTilt q (TorusRing c d) :=
  (((isUnit_primeRoot c d).mul (isUnit_coordinate c d i)).unit⁻¹ :
    (uniformTilt q (TorusRing c d))ˣ)

theorem integralPole_mul (i : Fin d) : integralPole c d i * coordinate c d i = 1 :=
  (isUnit_coordinate c d i).val_inv_mul

theorem generalPole_mul (i : Fin d) :
    generalPole c d i * (primeRoot c d * coordinate c d i) = 1 :=
  ((isUnit_primeRoot c d).mul (isUnit_coordinate c d i)).val_inv_mul

/-- Paper: Sch1 Theorem 9.3. The function `1 / T♭` lies in the integral tilt. -/
theorem integralPole_mem (i : Fin d) : integralPole c d i ∈
    ((Pair.powerBounded (TorusRing c d)).tilt (p := q)).plus := by
  rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, Pair.powerBounded_plus,
    TorusRing.mem_powerBounded_iff]
  obtain ⟨v, hv⟩ := isUnit_u c d i
  refine ⟨((v⁻¹ : (Torus(q, O, lattice q d))ˣ) : Torus(q, O, lattice q d)), ?_⟩
  have h := congrArg (uniformTilt.coeff q (TorusRing c d) 0) (integralPole_mul c d i)
  rw [map_mul, map_one, coeff_zero_coordinate, ← hv] at h
  refine (left_inv_eq_right_inv h ?_).symm
  rw [← map_mul, Units.mul_inv, map_one]

/-- Paper: Sch1 Theorem 9.3. The function `1 / (p♭ T♭)` is not in the integral tilt, for any
ring of integral elements of `B∞`. -/
theorem generalPole_not_mem (P : Pair (TorusRing c d)) (i : Fin d) :
    generalPole c d i ∉ (P.tilt (p := q)).plus := by
  rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero]
  intro hz
  have hz' := P.isRingOfIntegralElements.le_powerBoundedSubring hz
  have hu := (TorusRing.mem_powerBounded_iff c d _).mpr ⟨u q d O i 0, rfl⟩
  have h := congrArg (uniformTilt.coeff q (TorusRing c d) 0) (generalPole_mul c d i)
  rw [map_mul, map_mul, map_one, coeff_zero_coordinate, coeff_zero_primeRoot] at h
  refine (isRingOfIntegralElements_powerBoundedSubring
    (TorusRing c d)).not_isUnit_of_isTopologicallyNilpotent
      (a := (q : powerBoundedSubring (TorusRing c d))) ?_
      (.of_mul_eq_one (⟨_, hu⟩ * ⟨_, hz'⟩) (Subtype.ext ?_))
  · rw [Subring.coe_natCast]
    exact Fact.out
  · rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_natCast, Subring.coe_one]
    exact (by ring : _ = _).trans h

/-- Paper: Sch1 Theorem 9.3. The function `1 / (p♭ T♭)` is not power-bounded in the tilt. -/
theorem generalPole_not_powerBounded (i : Fin d) :
    ¬ IsPowerBounded (generalPole c d i) := fun h =>
  generalPole_not_mem c d (Pair.powerBounded _) i <| by
    rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, Pair.powerBounded_plus]
    exact uniformTilt.mem_plusSubring_iff_coeff_zero.mp
      (uniformTilt.powerBoundedSubring_le_plusSubring (mem_powerBoundedSubring.mpr h))

end Elements

section Complex

variable (p : Nat.Primes) [Fact p.val.Prime] (C : Type) [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]

/-- Paper: BMS §9. A complete algebraically closed extension of `ℚ_p` contains a compatible system
of primitive `p`-power roots of unity. -/
theorem exists_field_roots :
    ∃ (_ : Fact ¬IsUnit (p.val : 𝒪[C]))
      (_ : IsAdicComplete (Ideal.span {(p.val : 𝒪[C])}) 𝒪[C])
      (ε : PreTilt 𝒪[C] p.val), PreTilt.untilt ε = 1 ∧
        PreTilt.untilt ((frobeniusEquiv (PreTilt 𝒪[C] p.val) p.val).symm ε) ≠ 1 := by
  have hn : ‖(p.val : C)‖ = (p.val : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p.val] C), norm_algebraMap', Padic.norm_p]
  have h1 : IsPerfectoidTateRing p.val C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [hn]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.val.Prime).one_lt)
  have h2 : IsIntegralPerfectoid p.val 𝒪[C] :=
    (isRingOfIntegralElements_integer C).isIntegralPerfectoid
  have h3 : IsAdicComplete (Ideal.span {(p.val : 𝒪[C])}) 𝒪[C] :=
    IsIntegralPerfectoid.isAdicComplete_span_natCast
  have h4 : Fact ¬IsUnit (p.val : 𝒪[C]) :=
    ⟨IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)⟩
  have h5 : NeZero (p.val : 𝒪[C]) := ⟨fun h => by
    have he : (p.val : C) = 0 := by
      simpa only [Subring.coe_natCast, Subring.coe_zero] using
        congrArg (fun a : 𝒪[C] => (a : C)) h
    have h0 : 0 < ‖(p.val : C)‖ := by
      rw [hn]
      exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.val.Prime).pos)
    exact (norm_pos_iff.mp h0) he⟩
  have : IsAbsolutelyIntegrallyClosed 𝒪[C] :=
    .of_isIntegrallyClosed_of_isAlgClosed C
  obtain ⟨ε, h⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝒪[C]) (p := p.val)
  exact ⟨h4, h3, ε, h.untilt_eq_one, h.untilt_frobeniusEquiv_symm_ne_one⟩

/-- Paper: BMS §9. The cyclotomic data with a given coefficient field. -/
@[expose] def fieldCyclo : Cyclo p :=
  { C := C
    nonunit := (exists_field_roots p C).choose
    adic := (exists_field_roots p C).choose_spec.choose
    ε := (exists_field_roots p C).choose_spec.choose_spec.choose
    roots := (exists_field_roots p C).choose_spec.choose_spec.choose_spec }

/-- Paper: BMS §9. The cyclotomic data whose coefficient field is `ℂ_p` itself. -/
@[expose] def complexCyclo : Cyclo p := fieldCyclo p ℂ_[p.val]

/-- The field in `complexCyclo` is `ℂ_p`. -/
theorem complexCyclo_field : (complexCyclo p).C = ℂ_[p.val] := rfl

end Complex

end Masullo.Complete.BettiLattices.FormalGluing.ArtinSchreier
