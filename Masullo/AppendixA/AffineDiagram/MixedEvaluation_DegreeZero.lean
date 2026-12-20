module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Forms
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_DegreeZero_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Project the two given evaluations to exterior degree zero. The empty
wedge identifies the outputs with coefficients, with the original denominator bounds.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Pₚ[" p "," n "]" => MvPolynomial (Fin n) (Sp p)

private def singleton {J V : Type} [AddCommGroup V] (i : J) : V →+ (J → V) where
  toFun := single i
  map_zero' := by
    classical
    funext j
    rw [single_apply, ite_self]
    rfl
  map_add' := by
    classical
    intro x y
    funext j
    rw [Pi.add_apply, single_apply, single_apply, single_apply]
    split <;> simp only [add_zero]

section
variable (Y : AffObj) (m : ℕ) (p : Nat.Primes)
local notation "D" => dComplex m Y.ring
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "T" => Rm Y.ring m
local notation "W" => AdicCompletion (Ideal.span {(p.val : T)}) T
local notation "pI" => Ideal.span {(p.val : Sm m)}
local notation "ω" => Ω[T⁄Sm m]

private def projectZero : (D).X 0 →ₗ[Sm m] T :=
  (exteriorPower.zeroEquiv T ω).toLinearMap.restrictScalars (Sm m)

private theorem projectZero_form {d : ℕ} (ε : P[d] →ₐ[S] Y.ring)
    (I : Fin 0 ↪o Fin d) (y : T) :
    projectZero Y m (y • omegaForm m Y ε I) = y := by
  change exteriorPower.zeroEquiv T ω (y • omegaForm m Y ε I) = y
  rw [map_smul,omegaForm,exteriorPower.zeroEquiv_ιMulti,smul_eq_mul,mul_one]

public theorem rm_free : Module.IsTorsionFree ℤ T := by
  have ht : Module.IsTorsionFree ℤ (⋀[T]^0 ω) := forms_torsionFree Y m 0
  let e := (exteriorPower.zeroEquiv T ω).symm
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr (e.injective (smul_right_injective _ ha ?_))
  exact (map_zsmul e _ _).symm.trans ((congrArg e (hx.trans (smul_zero a).symm)).trans (map_zsmul e _ _))

private theorem empty_value {d : ℕ} (ε : P[d] →ₐ[S] Y.ring) (I : Fin 0 ↪o Fin d) (b : P[d]) :
    polyValue m p Y ε I b =
      (ratUnit m).app ((Dp).X 0) ((pUnitC m p D).f 0 (rmMk _ m (ε b) • omegaForm m Y ε I)) := by
  have he := clear_value m p Y ε I b 1 (rmMk _ m (ε b)) (by
    rw [Nat.cast_one,one_mul,taylorSetInv,List.ofFn_zero,List.prod_nil,one_apply_eq_self,
      rmLocMap_of,rmMap_mk])
  rwa [Nat.cast_one,one_smul] at he

private theorem eval_scalar {d : ℕ} (ε : P[d] →ₐ[S] Y.ring) (I : Fin 0 ↪o Fin d)
    (b : P[d]) (x : (Dp).X 0) (n : ℕ)
    (h : (ratUnit m).app ((Dp).X 0) x = (n : ℤ) • polyValue m p Y ε I b) :
    transfer p (R := Sm m) («T» := T) (AdicCompletion.map pI (projectZero Y m) x) =
      n • algebraMap T W (rmMk _ m (ε b)) := by
  have : Module.IsTorsionFree ℤ ((Dp).X 0) := dp_torsionFree m p Y 0
  let w : (D).X 0 := rmMk _ m (ε b) • omegaForm m Y ε I
  have he : x = n • (pUnitC m p D).f 0 w := by
    apply sub_eq_zero.mp
    apply rat_unit_injective m ((Dp).X 0)
    let L := ((ratUnit m).app ((Dp).X 0)).hom
    refine (map_sub L _ _).trans (sub_eq_zero.mpr (h.trans ?_))
    rw [natCast_zsmul, empty_value]
    exact (map_nsmul L _ _).symm
  let G := AdicCompletion.map pI (projectZero Y m)
  have h₁ : G x = n • AdicCompletion.of pI T (rmMk _ m (ε b)) :=
    (congrArg (fun z : (Dp).X 0 ↦ G z) he).trans ((map_nsmul G _ _).trans
      (congrArg (n • ·) (congrArg (AdicCompletion.of pI T) (projectZero_form Y m ε I (rmMk _ m (ε b))))))
  rw [show AdicCompletion.map pI (projectZero Y m) x = _ from h₁, map_nsmul, transfer_of]
  rfl
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str)
local notation "Y" => last.obj σ
local notation "T" => Rm (AffObj.ring Y) m
local notation "W" => AdicCompletion (Ideal.span {(p.val : T)}) T

public theorem graph_zero (hσ : SpecialNonempty (last.obj σ)) :
    ∃ (k : ℕ) (L : envelopeHPrec p (idealAt Ch p σ hσ) m →+ W), (m < p.val → k = 0) ∧
      ∀ b : P[vars Ch σ hσ], L ((rectSystem p (envelopeAlg p (idealAt Ch p σ hσ)) m).of
        (algebraMap Pₚ[p,vars Ch σ hσ] (envelopeAlg p (idealAt Ch p σ hσ)) (toSp p _ b))) =
        p.val ^ k • algebraMap T W (rmMk _ m (aug Ch σ hσ b)) := by
  obtain ⟨k,hk,F,hF,_⟩ := (evalP_spec Ch p m σ hσ).2
  let I : Fin 0 ↪o Fin (vars Ch σ hσ) := OrderEmbedding.ofIsEmpty
  let f : envelopeHPrec p (idealAt Ch p σ hσ) m →+ AdicCompletion (Ideal.span {(p.val : Sm m)}) ((dComplex m (Y).ring).X 0) :=
    (F.f 0).hom.toAddMonoidHom.comp (singleton I)
  let g := AdicCompletion.map (Ideal.span {(p.val : Sm m)}) (projectZero Y m)
  refine ⟨k, (transfer p).comp (g.toAddMonoidHom.comp f), hk, fun b ↦ ?_⟩
  refine eval_scalar Y m p (aug Ch σ hσ) I b (F.f 0 (polyForm Ch p m σ hσ b I)) _ ?_
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hF 0))
    (polyForm Ch p m σ hσ b I)).symm.trans
      (congrArg (((p.val^k : ℕ) : ℤ) • ·) (evalP_poly Ch p m σ hσ 0 I b))
end

section
variable (Ch : Choices) (Y : AffObj) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "A" => P[U.vars]
local notation "ε" => U.data.ε

public theorem chosen_zero (k : ℕ) (eM : M ⟶ D)
    (he : ∀ (I : Fin 0 ↪o Fin U.vars) (b : A),
      eM.f 0 ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X 0)) =
        (m.factorial^k) • ((rmMk _ m (ε b) • omegaForm m Y ε I) : (D).X 0)) :
    ∃ L : U.data.completedModule →ₛₗ[algebraMap S (Sm m)] Rm Y.ring m, ∀ b,
      L (U.coeff b) = m.factorial^k • rmMk _ m (ε b) := by
  let I : Fin 0 ↪o Fin U.vars := OrderEmbedding.ofIsEmpty
  let f := ((toSmUnitC m U.complex ≫ (resC m).map eM).f 0).hom
  let L : U.data.completedModule →ₛₗ[algebraMap S (Sm m)] (D).X 0 :=
    { toFun := fun x ↦ f (singleton I x)
      map_add' := fun x y ↦ (congrArg f (map_add (singleton I) x y)).trans (map_add f _ _)
      map_smul' := fun c x ↦ (congrArg f (single_smul I c x)).trans (map_smul f _ _) }
  refine ⟨(projectZero Y m).comp L, fun b ↦ ?_⟩
  exact (congrArg (projectZero Y m) (he I b)).trans ((map_nsmul (projectZero Y m) _ _).trans
    (congrArg (m.factorial^k • ·) (projectZero_form Y m ε I _)))
end
end Masullo.ADI.AffineDiagram.MixedProof
