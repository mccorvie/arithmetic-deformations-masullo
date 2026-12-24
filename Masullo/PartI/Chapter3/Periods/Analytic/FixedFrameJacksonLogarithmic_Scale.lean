module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart

/-!
# From the divided differential to the ordinary Koszul differential

Paper: BMS §9, proof of Theorem 9.4. In cohomological degree n the
comparison to the undivided complex multiplies by μⁿ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory PeriodChart

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
  {d : ℕ} {D : Fin d → Module.End B M} (a : B)

theorem scaled_commute (hD : ∀ i j, Function.Commute (D i) (D j)) (i j : Fin d) :
    Function.Commute (a • D i : Module.End B M) (a • D j : Module.End B M) := by
  intro x
  simp only [LinearMap.smul_apply, map_smul, hD i j x]

/-- The map to the Koszul complex with operators aDᵢ. -/
def scaleMap (hD : ∀ i j, Function.Commute (D i) (D j)) :
    koszul D hD ⟶ koszul _ (scaled_commute a hD) :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom ((a ^ n) • (LinearMap.id (R := B)))) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext K
      let z : (Fin n ↪o Fin d) → M := x
      simp only [koszul, CochainComplex.of_d]
      change a ^ (n + 1) • differential D n z K =
        differential (fun i => a • D i) n (a ^ n • z) K
      simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Finset.smul_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (a ^ n) ((_ : ℤ) ^ _), smul_smul, pow_succ, smul_comm])

theorem scaleMap_apply (hD : ∀ i j, Function.Commute (D i) (D j)) (n : ℕ)
    (x : (Fin n ↪o Fin d) → M) (K : Fin n ↪o Fin d) :
    (scaleMap a hD).f n x K = a ^ n • x K := by rfl

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
