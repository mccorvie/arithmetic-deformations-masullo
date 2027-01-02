module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Transport

/-!
# Inflation on integral and Witt functions

Paper: Complete I.3.5.3.1, p. 102. Completion and passage to Witt vectors carry the map
on locally constant functions to the usual inflation of continuous cochains.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" r:max => gamma q r O
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b, V, n)
local notation "R" => GenericRing q A

variable (j : Fin d → Fin e) (r : TowerMap c b U V)
local notation "H" k:max => (Fin k → G d)
local notation "H'" k:max => (Fin k → G e)
local notation "P" => plus c b U
local notation "P'" => plus c b V
local notation "L" k:max => LocallyConstant (H k) ↥P
local notation "L'" k:max => LocallyConstant (H' k) ↥P'
local notation "N" k:max => PComp(q, L k)
local notation "N'" k:max => PComp(q, L' k)

theorem project_edges (k : ℕ) :
    Continuous (fun g : H' k => project c j ∘ g) := by
  have hc : Continuous (project c j) := by
    apply continuous_induced_rng.mpr
    refine continuous_pi fun n => continuous_pi fun i => ?_
    simp only [Function.comp_def, project_apply]
    exact (continuous_apply (j i)).comp ((continuous_apply n).comp continuous_subtypeVal)
  exact continuous_pi fun i => hc.comp (continuous_apply i)

/-- Simultaneous change of coefficients and projection of edge coordinates. -/
@[expose] def functions (k : ℕ) : L k →+* L' k where
  toFun f := ⟨fun g => r.onPlus (f (project c j ∘ g)),
    (f.isLocallyConstant.comp_continuous (project_edges c j k)).comp r.onPlus⟩
  map_one' := LocallyConstant.ext fun _ => map_one r.onPlus
  map_mul' f g := LocallyConstant.ext fun y =>
    map_mul r.onPlus (f (project c j ∘ y)) (g (project c j ∘ y))
  map_zero' := LocallyConstant.ext fun _ => map_zero r.onPlus
  map_add' f g := LocallyConstant.ext fun y =>
    map_add r.onPlus (f (project c j ∘ y)) (g (project c j ∘ y))

local notation "u" k:max => CommRingCat.ofHom (functions c b U V j r k)
/-- The induced homomorphism on p-adic completions. -/
@[expose] def completeFunctions (k : ℕ) : N k →+* N' k :=
  (KummerTorus.extend («R» := ℤ) q (functions c b U V j r k).toIntAlgHom).toRingHom

local notation "v" k:max => completeFunctions c b U V j r k

theorem functions_of (k : ℕ) (f : L k) :
    (v k) (algebraMap (L k) (N k) f) =
      algebraMap (L' k) (N' k) (functions c b U V j r k f) :=
  KummerTorus.extend_of («R» := ℤ) q (functions c b U V j r k).toIntAlgHom f

theorem functions_mod (k : ℕ) (x : ModP (N k) q) (g : H' k) :
    completedFunctionsMod q (H' k) ↥P' (ModP.map q (v k) x) g =
      ModP.map q r.completed (completedFunctionsMod q (H k) ↥P x (project c j ∘ g)) := by
  obtain ⟨f,rfl⟩ := completionMod_surj q (L k) x
  erw [ModP.map_mk, functions_of, completedFunctionsMod_of, completedFunctionsMod_of]
  refine Eq.trans ?_ (ModP.map_mk q r.completed
    (algebraMap ↥P PComp(q, ↥P) (f (project c j ∘ g)))).symm
  apply congrArg (Ideal.Quotient.mk _)
  have h := r.completed_finish (f (project c j ∘ g))
  rw [finish_def, finish_def] at h
  exact h.symm

variable [Fact ¬IsUnit (p.val : Completed c b U)] [Fact ¬IsUnit (p.val : Completed c b V)]
attribute [local instance] nerve_nonunit

theorem functions_witt (k : ℕ) (x : WittVector q (PreTilt (N k) q)) (g : H' k) :
    nerveWittEquiv c b V k (@pullWitt q hp (CommRingCat.of (L k)) (CommRingCat.of (L' k))
      (nerve_nonunit c b U k) (nerve_nonunit c b V k) (u k) x) g =
      EtaleKummerTower.periodMap q r.completed
        (nerveWittEquiv c b U k x (project c j ∘ g)) := by
  have h : EtaleKummerTower.periodMap q r.completed = WittVector.map (PreTilt.map q r.completed) := by
    apply WittVector.ringHom_ext_teichmuller
    intro y
    rw [periodMap_teich, WittVector.map_teichmuller]
  rw [h]
  change nerveWittEquiv c b V k (WittVector.map (PreTilt.map q (v k)) x) g =
    WittVector.map (PreTilt.map q r.completed) (nerveWittEquiv c b U k x (project c j ∘ g))
  refine WittVector.ext fun i => PreTilt.ext fun l => ?_
  erw [nerveWittEquiv_coeff c b V k _ g i l, WittVector.map_coeff,
    PreTilt.coeff_map, WittVector.map_coeff, PreTilt.coeff_map,
    nerveWittEquiv_coeff c b U k x _ i l]
  exact functions_mod c b U V j r k _ g

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
