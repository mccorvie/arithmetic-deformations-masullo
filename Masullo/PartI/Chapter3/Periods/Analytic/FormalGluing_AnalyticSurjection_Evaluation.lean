module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Witt

/-!
# The two evaluations of the integral tilt of the perfectoid circle

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(i). There are two maps into the sections of
`𝒪̂^+♭` over `U∞ = circleCover c`: the map `integralEval` from the integral tilt of `B∞`, and the
canonical map `analyticTiltEvaluation` from the tilt of the completed integral functions on `U∞`.

* `integralEval_eq`: for a pro-étale object with `StageMaps`, the first map is the second composed with
  the identification of the completed integral functions with the integral elements.
* `integralEval_bijective`: if the second map is bijective, so is the first.
* `specialMap_unfolded`: the premise on `specialMap` in `PerfectoidCechData.evaluation` holds.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open AnalyticASRoot

section Evaluation
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Y : (objects S).FullSubcategory} {A : Stages Y.obj ℕᵒᵖ}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime]

/-- Evaluation with two descriptions of the same ring modulo `p`. -/
private theorem tiltEvaluation_congr {B B' : Type} [CommRing B] [CommRing B']
    [Fact (¬ IsUnit (p.val : B))] [Fact (¬ IsUnit (p.val : B'))]
    (e : ModP B p.val ≃+* ModP ((integralPresheaf S Γ).obj (op Y)) p.val)
    (e' : ModP B' p.val ≃+* ModP ((integralPresheaf S Γ).obj (op Y)) p.val) (f : B →+* B')
    (hf : ∀ z, e' (ModP.map p.val f z) = e z) (x : PreTilt B p.val) :
    tiltEvaluation (p := p) S Γ (op Y) e' (PreTilt.map p.val f x) =
      tiltEvaluation (p := p) S Γ (op Y) e x := by
  have h := tiltEvaluation_natural (p := p) S Γ (op Y) e (𝟙 (op Y)) e' f (fun z ↦ by
    rw [hf]
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e z)
    rw [← hw, ModP.map_mk]
    exact congrArg (Ideal.Quotient.mk _)
      (ConcreteCategory.congr_hom ((integralPresheaf S Γ).map_id (op Y)) w).symm) x
  exact h.symm.trans (ConcreteCategory.congr_hom ((tiltedSheaf S Γ p.val).obj.map_id (op Y)) _)

variable (S Γ p Y) in
/-- Paper: BMS Lemma 5.5(i). The canonical map from the tilt of the completed integral functions on a
pro-étale object to the sections of `𝒪̂^+♭`. For analytic adic spaces it is `analyticTiltEvaluation`. -/
@[expose] def completedEval [Fact (¬ IsUnit (p.val : (completedColimit S Γ p.val).obj (op Y)))] :
    PreTilt ((completedColimit S Γ p.val).obj (op Y)) p.val →+*
      (tiltedSheaf S Γ p.val).obj.obj (op Y) :=
  tiltEvaluation (p := p) (B := (completedColimit S Γ p.val).obj (op Y)) S Γ (op Y)
    (completionMod p.val ((integralPresheaf S Γ).obj (op Y)))

variable {T : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  {Q : Pair T} (u : StageMaps A Γ p.val Q.plus)
  [IsAdicComplete (Ideal.span {(p.val : Q.plus)}) Q.plus]
  [Fact (¬ IsUnit (p.val : (completedColimit S Γ p.val).obj (op Y)))]

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(i). **The two evaluations agree.** The
map from the integral tilt of `T` to the sections of `𝒪̂^+♭` is the canonical evaluation of the tilt of
the completed integral functions, under the identification `StageMaps.completedSections`. -/
theorem integralEval_eq
    (x : PreTilt ((completedColimit S Γ p.val).obj (op Y)) p.val) :
    integralEval u ((Pair.tiltPlusEquivPreTilt p.val Q).symm
        (PreTilt.map p.val u.completedSections.toRingHom x)) = completedEval S Y Γ p x := by
  rw [integralEval_apply, RingEquiv.apply_symm_apply]
  let e : ModP ((completedColimit S Γ p.val).obj (op Y)) p.val ≃+*
      ModP ((integralPresheaf S Γ).obj (op Y)) p.val :=
    completionMod p.val ((integralPresheaf S Γ).obj (op Y))
  refine tiltEvaluation_congr e u.reductionSections.symm u.completedSections.toRingHom
    (fun z ↦ ?_) x
  obtain ⟨y, rfl⟩ := completionMod_surj p.val ((integralPresheaf S Γ).obj (op Y)) z
  refine Eq.trans ?_ (completionMod_of p.val ((integralPresheaf S Γ).obj (op Y)) y).symm
  rw [RingEquiv.symm_apply_eq, u.reductionSections_mk]
  exact (ModP.map_mk p.val u.completedSections.toRingHom _).trans
    (congrArg (Ideal.Quotient.mk _) (u.completedSections_of y))

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5(i). If the canonical evaluation on
the tilt of the completed integral functions is bijective, the integral tilt of `T` is the ring of
sections of `𝒪̂^+♭` over `Y`. -/
theorem integralEval_bijective (h : Function.Bijective (completedEval S Y Γ p)) :
    Function.Bijective (integralEval u) := by
  let b := PreTilt.map p.val u.completedSections.toRingHom
  let b' := PreTilt.map p.val u.completedSections.symm.toRingHom
  have hb : Function.Bijective b := by
    refine Function.bijective_iff_has_inverse.mpr ⟨b', fun x ↦ ?_, fun x ↦ ?_⟩
    · refine PreTilt.ext fun n ↦ ?_
      rw [PreTilt.coeff_map, PreTilt.coeff_map]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
      rw [← hy, ModP.map_mk, ModP.map_mk]
      exact congrArg (Ideal.Quotient.mk _) (u.completedSections.symm_apply_apply y)
    · refine PreTilt.ext fun n ↦ ?_
      rw [PreTilt.coeff_map, PreTilt.coeff_map]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
      rw [← hy, ModP.map_mk, ModP.map_mk]
      exact congrArg (Ideal.Quotient.mk _) (u.completedSections.apply_symm_apply y)
  let e := (RingEquiv.ofBijective b hb).trans (Pair.tiltPlusEquivPreTilt p.val Q).symm
  have he : ⇑(integralEval u) ∘ ⇑e = completedEval S Y Γ p := funext (integralEval_eq u)
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp (he ▸ h)

end Evaluation

section Special
variable {X : AdicSpace.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime]

/-- Paper: BMS Lemma 5.5(i). The premise on `specialMap` in `PerfectoidCechData.evaluation` holds on
every pro-étale object on which `p` is not a unit in the completed integral functions. -/
theorem specialMap_unfolded (hX : X.IsLocallyNoetherianAnalytic) (Y : AnalyticProEtale X hX)
    (hN : ¬ IsUnit (p.val : analyticPlusRing hX p.val Y)) : SpecialMapUnfolded (p := p) hX Y := by
  let hx : Fact (¬ IsUnit (p.val : analyticPlusRing hX p.val Y)) := ⟨hN⟩
  unfold SpecialMapUnfolded
  let := AnalyticEtale.finiteLimits hX
  intro S x
  exact @specialMap_apply _ _ _ S p _ (analyticPlus X) (op Y) _ _ hx
    (completionMod p.val ((integralPresheaf S (analyticPlus X)).obj (op Y))) x

end Special
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
