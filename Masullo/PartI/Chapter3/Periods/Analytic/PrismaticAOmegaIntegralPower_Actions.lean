module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Character
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Tower

/-!
# Translations on all Kummer coordinates

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. Every group element acts
trivially on the normalized coordinates modulo μ. This applies to arbitrary finite sets of
units, including redundant ones.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.QInterval

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer TauCeti
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]
local notation "T" => Completed c b U
local notation "G" => gamma q d O
local notation "X" => normalizedTeich c b U
local notation "σ" => AOmega.wittAction c b U
local notation "ι" => towerScalars c b U

theorem translate (g : G) (i : Fin d) :
    σ g (X i) = ι (WittVector.teichmuller q (characterTilt c g i)) * X i := by
  rw [wittAction_period, towerScalars_eq, normalizedTeich, periodMap_teich, periodMap_teich,
    ← map_mul]
  apply congrArg
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_map, PreTilt.coeff_ofRoots, ModP.map_mk]
  change Ideal.Quotient.mk _ (completedAction c b U g (normalizedRoot c b U i n)) = _
  rw [normalizedRoot, completedAction_stage, finiteTwist_root, map_mul,
    ← towerBase_eq c b U n, map_mul, map_mul, PreTilt.coeff_map, characterTilt,
    PreTilt.coeff_ofRoots, PreTilt.coeff_ofRoots, ModP.map_mk]
  rfl

theorem action_divisible (g : G) (i : Fin d) : ι μ ∣ σ g (X i) - X i := by
  have h := map_dvd ι (character_divisible c g i)
  rw [map_sub ι _ (1 : W₀), map_sub ι _ (1 : W₀), map_one] at h
  rw [map_sub, map_one]
  rw [translate]
  have h' := dvd_mul_of_dvd_left h (X i)
  rwa [sub_mul, one_mul] at h'

theorem action_congruent (g h : G) (i : Fin d) :
    ι μ ∣ σ g (X i) - σ h (X i) := by
  simpa only [sub_sub_sub_cancel_right] using
    dvd_sub (action_divisible c b U g i) (action_divisible c b U h i)

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
