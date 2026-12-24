module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Torsor
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffine
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem

/-!
# The standard Kummer torus over the cyclotomic period base

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, pp. 117–118,
and BMS Theorem 9.4(iii), p. 70.

For a subgroup H of the rational exponent space, `Torus(p, R, H)`
denotes the actual p-adic completion of R[H]. Use `stage p d n` for
a finite level and `lattice p d` for their union. The generic rings
use the localization topology of `GenericRing`.

* `transition`, `toLimit`, `reduction`, `basis`, `cycloFiniteFree`, `completionLevels`
  describe the integral tower.
* `cycloGauss`, `cycloIntegralClosure`, `cycloPerfectoid` and
  `cycloTate` identify the rings of integral and generic functions.
* `cycloTorsor`, `action_toLimit` and `cycloContinuous` give the
  algebraic finite torsors and the continuous inverse-limit action.
* `sigma_coefficients` and `cycloCoordinates` give the Witt equations.

Only the cyclotomic field and root system are needed. The results
therefore apply in particular when the period pair is given.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)

section Field

theorem prime_norm : 0 < ‖(q : c.C)‖ ∧ ‖(q : c.C)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p.val] c.C), norm_algebraMap', Padic.norm_p]
  exact ⟨inv_pos.mpr (by exact_mod_cast hp.out.pos),
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)⟩

theorem prime_ne : (q : O) ≠ 0 := by
  intro e
  exact (norm_pos_iff.mp (prime_norm c).1) (by
    simpa only [Subring.coe_natCast, Subring.coe_zero] using congrArg (fun x : O => (x : c.C)) e)

theorem rootSystem : PreTilt.IsPrimitiveRootSystem c.ε :=
  ⟨c.roots.1, c.roots.2⟩

theorem primitive (n : ℕ) :
    IsPrimitiveRoot (root c.ε c.roots.1 n).val.val (q ^ n) := by
  rw [root_val]
  exact (rootSystem c).isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n

end Field

/-- The level n torus is finite free of rank p^(nd) over level zero. -/
theorem cycloFiniteFree (n : ℕ) :
    letI := baseAlgebra q d n O
    Module.Finite (A 0) (A n) ∧ Module.Free (A 0) (A n) ∧
      Module.finrank (A 0) (A n) = q ^ (n * d) := by
  let := baseAlgebra q d n O
  have h : Fact ¬IsUnit (q : A 0) := nonunit (stage q d 0)
  have : Nontrivial (A 0) := ⟨q, 1, fun e => h.out (e.symm ▸ isUnit_one)⟩
  exact ⟨(finite_free q d n O).1, (finite_free q d n O).2, finrank q d n O⟩

/-- Joint continuity for the product of the inverse-limit root group
and the p-adic limit torus. -/
theorem cycloContinuous :
    letI := (Ideal.span {(q : B)}).adicTopology
    Continuous (fun x : gamma q d O × B => action q x.1 x.2) :=
  continuous_action (d := d) (R := O) q

section Generic

variable (H : AddSubgroup (Fin d → ℚ))
local notation "D" => Torus(q, O, H)
local notation "E" => GenericRing q D

/-- The finite levels and the limit have their completed Gauss absolute
values on the generic fibre. The integral torus is both the unit ball and
the power-bounded subring, and is integrally closed there. The closed
balls of radii ‖p‖^n are the defining neighbourhoods of zero. -/
theorem cycloGauss :
    (∃ w : AbsoluteValue E ℝ, IsNonarchimedean w ∧
      (∀ a : AddMonoidAlgebra O H, w (algebraMap D E (algebraMap _ _ a)) =
        AddMonoidAlgebra.gaussNorm (coeffNorm c.C) a) ∧
      (∀ x, w x ≤ 1 ↔ x ∈ (algebraMap D E).range) ∧
      ∀ n, (awayNhd (q : D) E n : Set E) = {x | w x ≤ ‖(q : c.C)‖ ^ n}) ∧
    powerBoundedSubring E = (algebraMap D E).range ∧ IsIntegrallyClosedIn D E := by
  have : UniqueSums H :=
    UniqueSums.of_injective_addHom H.subtype.toAddHom Subtype.val_injective inferInstance
  exact genericGauss H (prime_norm c).1 (prime_norm c).2 E (GenericRing.basis q D)

theorem genericComplete : CompleteSpace E := by
  have := complete q (AddMonoidAlgebra O H)
  exact completeSpace_of_hasBasis (GenericRing.basis q D) (regular _ (prime_norm c).1)

theorem genericHausdorff : T2Space E := by
  have := complete q (AddMonoidAlgebra O H)
  exact t2Space_of_hasBasis (GenericRing.basis q D) (regular _ (prime_norm c).1)

end Generic

/-- Paper: BS Theorem 17.2, p. 118. Integral perfectoidness for the
standard torus with all p-power roots. -/
theorem cycloPerfectoid : IsIntegralPerfectoid q B := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  exact integralPerfectoid d (prime_ne c)

attribute [local instance] genericComplete genericHausdorff

/-- After inverting p the completed tower is a perfectoid Tate ring. -/
theorem cycloTate : IsPerfectoidTateRing q (GenericRing q B) := by
  have := cycloPerfectoid c d
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a,ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O) hp.out.pos
  apply tate _ (GenericRing.basis q B) (cycloGauss c d (lattice q d)).2.1 (algebraMap O B a)
  rw [← map_pow, ha, map_natCast]

/-- Paper: BS Theorem 17.2, p. 118. The integral closure in the union
of the finite generic extensions has p-adic completion the limit torus. -/
theorem cycloIntegralClosure :
    letI := unionAlgebra q d O
    IsIntegralClosure (levels q d O) (A 0) (Localization.Away (q : levels q d O)) ∧
    Nonempty (PComp(q, levels q d O) ≃+* B) := by
  let := unionAlgebra q d O
  have := (cycloGauss c d (lattice q d)).2.2
  exact ⟨integralClosure q d O (GenericRing q B) (regular _ (prime_norm c).1),
    ⟨completionLevels q d O⟩⟩

/-- Paper: BS Theorem 17.2, p. 118. The finite étale Kummer torsor on
generic rings over the cyclotomic base. -/
theorem cycloTorsor (n : ℕ) :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := awayAlgebra q (GenericRing q (A 0)) (GenericRing q (A n))
      (transition q d O (Nat.zero_le n)).toRingHom
    letI := awayAction q (GenericRing q (A n)) (finiteAction (d := d) (R := O) q n)
    letI := awayComm q (GenericRing q (A 0)) (GenericRing q (A n))
      (transition q d O (Nat.zero_le n)).toRingHom (finiteAction q n) (fixes_base q d n)
    TauCeti.Algebra.IsFiniteEtaleTorsor (Fin d → rootsOfUnity (q ^ n) O)
      (GenericRing q (A 0)) (GenericRing q (A n)) :=
  torsor q d n (primitive c n) (regular _ (prime_norm c).1) (regular _ (prime_norm c).1)
    (GenericRing q (A 0)) (GenericRing q (A n))

attribute [local instance] nonunit

/-- Paper: BMS Theorem 9.4(iii), p. 70. Positive coordinate generators
act through [ε] on their own Witt coordinate and fix the others. -/
theorem cycloCoordinates (i j : Fin d) :
    sigma d (generator d c.ε c.roots.1 j) (WittVector.teichmuller q (flat d q O i)) =
      if i = j then coefficients d (WittVector.teichmuller q c.ε) *
        WittVector.teichmuller q (flat d q O i)
      else WittVector.teichmuller q (flat d q O i) := by
  split
  · subst j
    exact sigma_teichmuller d c.ε c.roots.1 i
  · exact sigma_teichmuller_other d c.ε c.roots.1 ‹i ≠ j›

end Masullo.Foundations.PrismaticSite.KummerTorus
