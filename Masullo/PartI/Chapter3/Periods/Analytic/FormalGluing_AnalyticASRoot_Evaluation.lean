module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Union
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Basic

/-!
# Evaluation of the tilt of a completed colimit in the tilted sheaf

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5, Definition 5.4(v). Let `Y` be an object of
a pro-étale site which is the limit of a sequence of stages, and let `(T, T⁺)` be a Huber pair such
that the integral functions on the stages exhibit `T⁺` as their completed colimit (`StageMaps`). The
elements of the integral tilt `T♭⁺` are sections over `Y` of the tilted integral sheaf
`𝒪̂^+♭ = tiltedSheaf`.

* `integralEval`: the map `T♭⁺ → 𝒪̂^+♭(Y)`.
* `integralEval_natural`: it is natural for morphisms which are described on the stages.
* `integralEval_base`: on the tilt of the base it is the structure map `tiltBase`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (StageMaps)
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem teichmuller_coeff (p : ℕ) [Fact p.Prime] {R R' R'' : Type*} [CommRing R]
    [CommRing R'] [CommRing R''] (f : R →+* R') (g : R' →+* R'') (z : R) :
    WittVector.coeff (WittVector.map g (WittVector.map f (WittVector.teichmuller p z))) 0 =
      g (f z) := by
  rw [WittVector.map_teichmuller, WittVector.map_teichmuller, WittVector.teichmuller_coeff_zero]

section Evaluation
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Y Z : (objects S).FullSubcategory} {A : Stages Y.obj ℕᵒᵖ} {A' : Stages Z.obj ℕᵒᵖ}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {p : Nat.Primes} [hp : Fact p.val.Prime]

section Object
variable {T : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  {Q : Pair T} (u : StageMaps A Γ p.val Q.plus)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The elements of the integral tilt of
the completed colimit of the integral functions are sections of the tilted integral sheaf. -/
def integralEval : (Q.tilt (p := p.val)).plus →+* (tiltedSheaf S Γ p.val).obj.obj (op Y) :=
  (tiltEvaluation (p := p) S Γ (op Y) u.reductionSections.symm).comp
    (Pair.tiltPlusEquivPreTilt p.val Q).toRingHom

theorem integralEval_apply (x : (Q.tilt (p := p.val)).plus) : integralEval u x =
    tiltEvaluation (p := p) S Γ (op Y) u.reductionSections.symm
      (Pair.tiltPlusEquivPreTilt p.val Q x) := by rfl

/-- The coordinates of the identification of the two integral tilts. -/
theorem coeff_tiltPlusEquiv (x : (Q.tilt (p := p.val)).plus) (n : ℕ)
    (h : uniformTilt.coeff p.val T n x.val ∈ Q.plus) :
    PreTilt.coeff n (Pair.tiltPlusEquivPreTilt p.val Q x) =
      Ideal.Quotient.mk _ (⟨uniformTilt.coeff p.val T n x.val, h⟩ : Q.plus) := by
  rw [Pair.tiltPlusEquivPreTilt_apply, uniformTilt.coeff_plusEquivPreTilt]
  rfl

/-- The coordinates of an element of the integral tilt are integral. -/
theorem coeff_mem_plus (x : (Q.tilt (p := p.val)).plus) (n : ℕ) :
    uniformTilt.coeff p.val T n x.val ∈ Q.plus := by
  have h : x.val ∈ uniformTilt.plusSubring p.val Q.isRingOfIntegralElements :=
    Pair.tilt_plus (p := p.val) Q ▸ x.property
  exact uniformTilt.mem_plusSubring_iff.mp h n

/-- Paper: BMS §5. On the tilt of the base the evaluation is the structure map of the tilted sheaf. -/
theorem integralEval_base (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
    (f : 𝒪[c.C] →+* Q.plus)
    (hf : ∀ x, u.onColimit (((integralBase S Γ c b).app (op Y)).hom x) = f x)
    (z : PreTilt 𝒪[c.C] p.val) (x : (Q.tilt (p := p.val)).plus)
    (hx : Pair.tiltPlusEquivPreTilt p.val Q x = PreTilt.map p.val f z) :
    integralEval u x = ((tiltBase S Γ c b).app (op Y)).hom (ULift.up z) := by
  rw [integralEval_apply, hx]
  have hf' : ∀ x, u.reductionSections.symm (ModP.map p.val f x) =
      ModP.map p.val ((integralBase S Γ c b).app (op Y)).hom x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (congrArg u.reductionSections.symm (ModP.map_mk p.val f x)).trans
      ((u.reductionSections.symm_apply_eq.mpr ?_).trans (ModP.map_mk p.val _ x).symm)
    exact (congrArg (Ideal.Quotient.mk _) (hf x).symm).trans (u.reductionSections_mk _).symm
  have h := congrArg (fun w ↦ WittVector.coeff w 0) (wittEvaluation_base (p := p) S c Γ b (op Y)
    u.reductionSections.symm f hf' (WittVector.teichmuller p.val z))
  have h₁ := teichmuller_coeff p.val (PreTilt.map p.val f)
    (tiltEvaluation (p := p) S Γ (op Y) u.reductionSections.symm) z
  have h₂ := congrArg (fun F ↦ WittVector.coeff (F (WittVector.map (PreTilt.map p.val f)
    (WittVector.teichmuller p.val z))) 0)
      (wittEvaluation_eq (p := p) S Γ (op Y) u.reductionSections.symm)
  refine h₁.symm.trans (h₂.symm.trans (h.trans ?_))
  refine (wittBase_coeff S Γ c b (op Y) _ 0).trans ?_
  exact congrArg (fun y ↦ ((tiltBase S Γ c b).app (op Y)).hom (ULift.up y))
    (WittVector.teichmuller_coeff_zero p.val z)

end Object

section Natural
variable {T U : Type} [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [IsTopologicalRing T]
  [IsTateRing T] [CompleteSpace T] [T2Space T] [IsUniform T]
  [Fact (IsTopologicallyNilpotent (p.val : T))] [IsTateRing (uniformTilt p.val T)] [Nontrivial T]
  [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
  [IsTateRing U] [CompleteSpace U] [T2Space U] [IsUniform U]
  [Fact (IsTopologicallyNilpotent (p.val : U))] [IsTateRing (uniformTilt p.val U)] [Nontrivial U]
  {Q : Pair T} {Q' : Pair U} (u : StageMaps A Γ p.val Q.plus) (u' : StageMaps A' Γ p.val Q'.plus)
  (φ : Pair.Hom Q Q')

/-- A morphism of Huber pairs on integral elements. -/
@[expose] def homPlus : Q.plus →+* Q'.plus := φ.toRingHom.restrict _ _ φ.map_mem_plus

/-- A morphism of Huber pairs on integral tilts. -/
@[expose] def homTiltPlus : (Q.tilt (p := p.val)).plus →+* (Q'.tilt (p := p.val)).plus :=
  (φ.tilt (p := p.val)).toRingHom.restrict _ _ (φ.tilt (p := p.val)).map_mem_plus

theorem tiltPlusEquiv_natural (x : (Q.tilt (p := p.val)).plus) :
    Pair.tiltPlusEquivPreTilt p.val Q' (homTiltPlus φ x) =
      PreTilt.map p.val (homPlus φ) (Pair.tiltPlusEquivPreTilt p.val Q x) := by
  refine PreTilt.ext fun n ↦ ?_
  rw [PreTilt.coeff_map, coeff_tiltPlusEquiv x n (coeff_mem_plus x n),
    coeff_tiltPlusEquiv _ n (coeff_mem_plus _ n), ModP.map_mk]
  refine congrArg _ (Subtype.ext ?_)
  have h := congrArg (uniformTilt.coeff p.val U n)
    (DFunLike.congr_fun (Pair.Hom.toRingHom_tilt (p := p.val) φ) x.val)
  exact h.trans (uniformTilt.coeff_map ..)

/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS §5. The evaluation is natural for
morphisms of pro-étale objects which are described on the stages. -/
theorem integralEval_natural (r : Z ⟶ Y) (t : A'.F ⟶ A.F) (h : A'.Represents A r.hom t)
    (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = homPlus φ (u.map n x))
    (x : (Q.tilt (p := p.val)).plus) :
    ((tiltedSheaf S Γ p.val).obj.map r.op).hom (integralEval u x) =
      integralEval u' (homTiltPlus φ x) := by
  rw [integralEval_apply, integralEval_apply, tiltPlusEquiv_natural]
  exact tiltEvaluation_natural (p := p) S Γ (op Y) _ r.op _ (homPlus φ)
    (StageMaps.reductionSections_symm_natural u u' r t h (homPlus φ) hφ) _

end Natural
end Evaluation

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
