module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Action
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-!
# Teichmüller coordinates on the Kummer tower

The equations of BMS Theorem 9.4(iii), p. 70, with the positive
root convention of BS Theorem 17.2, p. 118.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Ideal

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]

section

/-- The completion still has nonzero reduction modulo p. -/
theorem nonunit (M : Type) [AddCommGroup M] : Fact ¬IsUnit (p : Torus(p, R, M)) := by
  have : Nontrivial (R ⧸ span {(p : R) ^ 1}) := by
    rw [pow_one]
    exact inferInstanceAs (Nontrivial (ModP R p))
  refine ⟨fun h => (h.map (reduce M p R 1)).ne_zero ?_⟩
  rw [reduce_zero, pow_one]

end

attribute [local instance] nonunit

variable (d : ℕ)

local notation "B" => Torus(p, R, lattice p d)
local notation "W" => WittVector p (PreTilt B p)

/-- The compatible roots of the i-th coordinate, as a single pretilt element. -/
def flat (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)]
    (i : Fin d) : PreTilt Torus(p, R, lattice p d) p :=
  PreTilt.ofRoots (u p d R i) (u_pow p d R i)

theorem coeff_flat (i : Fin d) (n : ℕ) :
    PreTilt.coeff n (flat d p R i) = Ideal.Quotient.mk (span {(p : B)}) (u p d R i n) := by
  rw [flat, PreTilt.coeff_ofRoots]

/-- Pullback on the Witt period ring under the structural map of the torus. -/
def coefficients : WittVector p (PreTilt R p) →+* W :=
  WittVector.map (PreTilt.map p (algebraMap R B))

/-- The induced endomorphism on the Witt period ring. -/
def sigma (g : gamma p d R) : W →+* W :=
  WittVector.map (PreTilt.map p (action p g).toAlgHom.toRingHom)

theorem sigma_one : sigma d (1 : gamma p d R) = RingHom.id W := by
  rw [sigma, map_one]
  change WittVector.map (PreTilt.map p (RingHom.id B)) = _
  rw [PreTilt.map_id, WittVector.map_id]

theorem sigma_mul (g h : gamma p d R) : sigma d (g * h) = (sigma d g).comp (sigma d h) := by
  rw [sigma, sigma, sigma, map_mul, ← WittVector.map_comp, ← PreTilt.map_comp]
  rfl

/-- The entire inverse-limit group fixes the image of the base A_inf. -/
theorem sigma_coefficients (g : gamma p d R) (w : WittVector p (PreTilt R p)) :
    sigma d g (coefficients d w) = coefficients d w := by
  have h : (action p g).toAlgHom.toRingHom.comp (algebraMap R B) = algebraMap R B :=
    RingHom.ext (action p g).commutes
  rw [sigma, coefficients, ← RingHom.comp_apply, ← WittVector.map_comp, ← PreTilt.map_comp, h]

variable [IsAdicComplete (span {(p : R)}) R] (ε : PreTilt R p)

/-- The n-th cyclotomic root represented by ε. -/
def root (h : ε.untilt = 1) (n : ℕ) : rootsOfUnity (p ^ n) R := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact rootsOfUnity.mkOfPowEq _ ((PreTilt.untilt_iterate_frobeniusEquiv_symm_pow ε n).trans h)

theorem root_val (h : ε.untilt = 1) (n : ℕ) :
    (root ε h n).val.val = PreTilt.untilt (((frobeniusEquiv (PreTilt R p) p).symm^[n]) ε) :=
  by rfl

/-- The i-th coordinate element of the cyclotomic root group. -/
def generator (h : ε.untilt = 1) (i : Fin d) : gamma p d R :=
  ⟨fun n j => if j = i then root ε h n else 1, by
    intro n j
    by_cases e : j = i
    · simp only [e, ite_true]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, root_val, root_val]
      exact PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow ε n
    · simp [e]⟩

theorem sigma_flat (h : ε.untilt = 1) (i : Fin d) :
    PreTilt.map p (action p (generator d ε h i)).toAlgHom.toRingHom (flat d p R i) =
      PreTilt.map p (algebraMap R B) ε * flat d p R i := by
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, flat, PreTilt.coeff_ofRoots, ModP.map_mk,
    map_mul, PreTilt.coeff_map, PreTilt.coeff_ofRoots, PreTilt.coeff_eq_mk_untilt_iterate n ε,
    ModP.map_mk]
  change Ideal.Quotient.mk _ (action p (generator d ε h i) (u p d R i n)) = _
  rw [action_u, map_mul, generator]
  simp only [ite_true, root_val]

/-- Paper: BMS Theorem 9.4(iii), p. 70. The i-th generator multiplies
the Teichmüller coordinate by the Teichmüller lift of ε. -/
theorem sigma_teichmuller (h : ε.untilt = 1) (i : Fin d) :
    sigma d (generator d ε h i) (WittVector.teichmuller p (flat d p R i)) =
      coefficients d (WittVector.teichmuller p ε) * WittVector.teichmuller p (flat d p R i) := by
  rw [sigma, coefficients, WittVector.map_teichmuller, sigma_flat, map_mul,
    WittVector.map_teichmuller]

/-- Paper: BMS Theorem 9.4(iii), p. 70. All other generators fix the coordinate. -/
theorem sigma_teichmuller_other (h : ε.untilt = 1) {i j : Fin d} (hij : i ≠ j) :
    sigma d (generator d ε h j) (WittVector.teichmuller p (flat d p R i)) =
      WittVector.teichmuller p (flat d p R i) := by
  rw [sigma, WittVector.map_teichmuller]
  apply congrArg (WittVector.teichmuller p)
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, flat, PreTilt.coeff_ofRoots, ModP.map_mk]
  change Ideal.Quotient.mk _ (action p (generator d ε h j) (u p d R i n)) = _
  rw [action_u, generator]
  simp [hij]

end Masullo.Foundations.PrismaticSite.KummerTorus
