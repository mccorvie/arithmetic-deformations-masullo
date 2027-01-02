module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralPower_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous
import TauCeti.RingTheory.WittVector.Teichmuller.Basic

/-!
# Continuous division in the weak Witt topology

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, p. 119. A single finite Witt truncation
controls a coordinate of a quotient by μ. This avoids imposing the p-adic topology on the
cochains.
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

open Filter Topology
variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]
local notation "T" => Completed c b U
local notation "G" => gamma q d O
local notation "W" => WittVector q (PreTilt T q)
local notation "ι" => towerScalars c b U
local notation "Cut" i:max => TruncatedWittVector q (i+1) (ModP T q)
local instance discreteResidues : TopologicalSpace (ModP T q) := ⊥
local instance discreteResiduesDiscrete : DiscreteTopology (ModP T q) := ⟨rfl⟩
private local instance discreteValue (i : ℕ) :
    TopologicalSpace (TruncatedWittVector q i (ModP T q)) := ⊥
private local instance discreteValue' (i : ℕ) :
    DiscreteTopology (TruncatedWittVector q i (ModP T q)) := ⟨rfl⟩
local instance weak : TopologicalSpace W := weakTopology c b U

private def cut (i j : ℕ) : W →+* Cut i :=
  (WittVector.truncate (i+1)).comp (WittVector.map (PreTilt.coeff j))

private theorem cut_continuous (i j : ℕ) : Continuous (cut c b U i j) := by
  let a := fun x : W => fun k l => PreTilt.coeff l (x.coeff k)
  have ha : Continuous a := continuous_induced_dom
  have h : Continuous (fun x : W => fun k : Fin (i+1) => a x k j) :=
    continuous_pi fun k => (continuous_apply j).comp ((continuous_apply k.val).comp ha)
  have he : (cut c b U i j : W → _) =
      TruncatedWittVector.mk q ∘ (fun x : W => fun k : Fin (i+1) => a x k j) := by
    funext x
    apply TruncatedWittVector.ext
    intro k
    rw [cut, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff,
      Function.comp_apply, TruncatedWittVector.coeff_mk]
  rw [he]
  exact continuous_of_discreteTopology.comp h

private theorem cut_cancel (i j : ℕ) {z : W} (h : cut c b U i (j+2+i) (ι μ * z) = 0) :
    PreTilt.coeff j (z.coeff i) = 0 := by
  rw [towerScalars_eq, map_sub, map_one, periodMap_teich, sub_mul, one_mul, map_sub,
    sub_eq_zero] at h
  have he := congrArg (fun a : Cut i => a.coeff (Fin.last i)) h
  simp only [cut, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff,
    Fin.val_last, WittVector.teichmuller_mul_coeff] at he
  exact tilt_cancel c (towerBase c b U)
    (isRegular_iff_mem_nonZeroDivisors.mpr (completedRegular c b U)) i j he

theorem tendsto_zero {X : Type*} {L : Filter X} (f : X → W)
    (h : Tendsto (fun x => ι μ * f x) L (𝓝 0)) : Tendsto f L (𝓝 0) := by
  let r := fun x : W => fun i j => PreTilt.coeff j (x.coeff i)
  change Tendsto f L (@nhds W (TopologicalSpace.induced r inferInstance) 0)
  rw [nhds_induced, tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have e := (cut_continuous c b U i (j+2+i)).continuousAt.tendsto.comp h
  have he := e.eventually (show ∀ᶠ y in 𝓝 (cut c b U i (j+2+i) 0),
      y = cut c b U i (j+2+i) 0 from by rw [nhds_discrete]; simp)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with x hx
  rw [Function.comp_apply, map_zero] at hx
  change PreTilt.coeff j ((0 : W).coeff i) = PreTilt.coeff j ((f x).coeff i)
  rw [WittVector.zero_coeff, map_zero]
  exact (cut_cancel c b U i j hx).symm

end Masullo.Foundations.PrismaticSite.AOmega.QInterval
