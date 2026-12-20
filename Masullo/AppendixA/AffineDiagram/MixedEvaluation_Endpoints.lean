module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Forms

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Identify the values of the marked and graph evaluations on single
polynomial forms, including the empty wedge.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (Ch : Choices) (Y : AffObj) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "A" => P[U.vars]
local notation "g" => Graph.identityChart U.vars
local notation "ε" => U.data.ε

private theorem loc_injective {T : Type} [CommRing T] (s : Sm m →+* T)
    (hl : letI := s.toAlgebra; IsLocalization.Away (m.factorial : Sm m) T) (B : ModuleCat.{0} (Sm m)) [Module.IsTorsionFree ℤ B] :
    Function.Injective (fun x : B ↦ ((1 : T) ⊗ₜ[Sm m, s] x)) := by
  let := s.toAlgebra
  have : IsLocalization.Away (m.factorial : Sm m) T := hl
  let L := Submonoid.powers (m.factorial : Sm m)
  let f := TensorProduct.mk (Sm m) T B 1
  have : IsLocalizedModule L f := IsLocalization.tensorProduct_isLocalizedModule («M» := ↥B) L T
  intro x y h
  have hf : f (x-y) = 0 := (map_sub f _ _).trans (sub_eq_zero.mpr h)
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff L f).mp hf
  have he : (m.factorial : Sm m) ^ k • (x-y) = 0 := hk
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← natCast_zsmul] at he
  exact sub_eq_zero.mp (smul_right_injective B
    (Int.natCast_ne_zero.mpr (pow_ne_zero k (Nat.factorial_ne_zero m))) (he.trans (smul_zero _).symm))

private theorem eval_clear
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : A) (z : Rm A m)
    (hz : rmLocOf A m z = (taylorDenom m : RmLoc A m) *
      taylorSetInv g m I (rmLocOf _ m (rmMk _ m b))) :
    rmLocOf _ m ((m.factorial ^ BoundedComparison.a C) • rmMap ε m z) =
      (taylorDenom m : RmLoc Y.ring m) * coeffEval (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U I
        (BoundedComparison.f C (Submodule.Quotient.mk (U.coeff b))) := by
  have hh : BoundedComparison.f C (Submodule.Quotient.mk (U.coeff b)) =
      (m.factorial ^ BoundedComparison.a C) • ordEnvModOf U.data m b := by
    rw [PolynomialPresentation.coeff, map_smul, Submodule.Quotient.mk_smul, LinearMap.map_smulₛₗ,
      smul_eq_mul, nsmul_eq_mul, mul_comm]
    exact congrArg (· * ordEnvModOf U.data m b) (BoundedComparison.f_one C)
  rw [hh, map_nsmul, map_nsmul, (coeffEval_spec (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U I).1, ← rmLocMap_of, hz,
    map_mul, map_natCast, mul_smul_comm]

private theorem cancel_factor {B : Type} [AddCommGroup B] [Module.IsTorsionFree ℤ B]
    (a d k : ℕ) (ha : 0 < a) (x y : B)
    (H : (d*a) • x = k • (a • y)) : d • x = k • y := by
  apply smul_right_injective B (Int.natCast_ne_zero.mpr ha.ne')
  simp only [natCast_zsmul, ← mul_smul] at *
  rw [mul_comm a d, mul_comm a k, H]
/-- Integral polynomial formula for any representative of the prescribed marked evaluation. -/
private theorem marked_polynomial
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj M ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : M ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e)
    (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : A) (z : Rm A m)
    (hz : rmLocOf A m z = (taylorDenom m : RmLoc A m) *
      taylorSetInv g m I (rmLocOf _ m (rmMk _ m b))) :
    (taylorDenom m) • eM.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I (U.coeff b) : U.complex.X r)) =
      (m.factorial ^ k) • ((rmMap ε m z • omegaForm m Y ε I) : (D).X r) := by
  have : Module.IsTorsionFree ℤ ((D).X r) := forms_torsionFree Y m r
  let x : (M).X r := (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r)
  let y := (1 : SmLoc m) ⊗ₜ[Sm m, algebraMap (Sm m) (SmLoc m)] x
  let L := ((ModuleCat.extendRestrictScalarsAdj (algebraMap (Sm m) (SmLoc m))).unit.app
    ((D).X r)).hom
  have hh : L (eM.f r x) = ((m.factorial^k : ℕ) : ℤ) • e.f r y :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hk r)) y
  let a := m.factorial ^ BoundedComparison.a C
  let w : (D).X r := rmMap ε m z • omegaForm m Y ε I
  have hval : (taylorDenom m * a) • e.f r y = L (a • w) := by
    have ht := he.1 r I (U.coeff b) (m-1) _ (eval_clear Ch Y m U C r I b z hz)
    dsimp only at ht
    rw [pow_add, Nat.cast_smul_eq_nsmul] at ht
    refine ht.trans (congrArg L ?_)
    exact smul_assoc a (rmMap ε m z) (omegaForm m Y ε I)
  rw [natCast_zsmul] at hh
  apply cancel_factor a _ _ (pow_pos (Nat.factorial_pos m) _)
  have ncomm (t l : ℕ) (v : ((locCC m).obj D).X r) : t • l • v = l • t • v := by
    rw [← mul_smul, mul_comm, mul_smul]
  apply loc_injective m (algebraMap (Sm m) (SmLoc m)) (by
    rw [toAlgebra_algebraMap]
    exact inferInstanceAs (IsLocalization.Away _ (Localization.Away (m.factorial : Sm m)))) ((D).X r)
  exact (map_nsmul L _ _).trans ((congrArg ((taylorDenom m*a) • ·) hh).trans
    ((ncomm _ _ _).trans ((congrArg ((m.factorial^k) • ·) hval).trans
      (map_nsmul L _ _).symm)))
end
section
variable (Ch : Choices) (Y : AffObj) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "A" => P[U.vars]
local notation "g" => Graph.identityChart U.vars
local notation "ε" => U.data.ε

local notation "Dp" p => Functor.obj (dpFunctor m p) Y

/-- Polynomial forms in the completion of the chosen presentation. -/
public theorem marked_rat
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj M ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : M ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e)
    (p : Nat.Primes) (r : ℕ) (I : Fin r ↪o Fin U.vars) (b : A) :
    (ratUnit m).app ((Dp p).X r) ((pUnitC m p D).f r (eM.f r
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r)))) =
      (m.factorial ^ k) • polyValue m p Y ε I b := by
  obtain ⟨z,hz⟩ := (taylorDenom_clears g m I (rmMk A m b)).2
  have hx := marked_polynomial Ch Y m U C e he k eM hk r I b z hz.symm
  have hv := clear_value m p Y ε I b (taylorDenom m) (rmMap ε m z) (by
    rw [← rmLocMap_of, ← hz, map_mul, map_natCast])
  rw [natCast_zsmul] at hv
  let L := ((ratUnit m).app ((Dp p).X r)).hom.comp ((pUnitC m p D).f r).hom
  apply tensor_zsmul_injective ((Dp p).X r) ((taylorDenom_witness.2 m))
  let y := polyValue m p Y ε I b
  have hh : (taylorDenom m) • (m.factorial ^ k) • y = (m.factorial ^ k) • (taylorDenom m) • y := by
    rw [← mul_smul, mul_comm, mul_smul]
  exact (natCast_zsmul _ _).trans ((map_nsmul L _ _).symm.trans ((congrArg L hx).trans
    ((map_nsmul L _ _).trans ((congrArg ((m.factorial^k) • ·) hv.symm).trans
      (hh.symm.trans (natCast_zsmul _ _).symm)))))

/-- Empty-wedge specialization, before completion. -/
public theorem marked_empty
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj M ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : M ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e)
    (I : Fin 0 ↪o Fin U.vars) (b : A) :
    eM.f 0 ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X 0)) =
      (m.factorial^k) • ((rmMk _ m (ε b) • omegaForm m Y ε I) : (D).X 0) := by
  have : Module.IsTorsionFree ℤ ((D).X 0) := forms_torsionFree Y m 0
  have hv := marked_polynomial Ch Y m U C e he k eM hk 0 I b
    ((taylorDenom m) • rmMk _ m b) (by
      rw [map_nsmul, nsmul_eq_mul, taylorSetInv, List.ofFn_zero, List.prod_nil, one_apply_eq_self])
  rw [map_nsmul, rmMap_mk] at hv
  apply smul_right_injective ((D).X 0)
    (Int.natCast_ne_zero.mpr (taylorDenom_witness.2 m).ne')
  have hh (v : (D).X 0) : (taylorDenom m) • (m.factorial^k) • v =
      (m.factorial^k) • (taylorDenom m) • v := by
    rw [← mul_smul, mul_comm, mul_smul]
  exact (natCast_zsmul _ _).trans (hv.trans
    ((congrArg ((m.factorial^k) • ·) (map_nsmul (LinearMap.toSpanSingleton (Rm Y.ring m) _ (omegaForm m Y ε I)) (taylorDenom m) (rmMk _ m (ε b)))).trans
      ((hh _).symm.trans (natCast_zsmul _ _).symm)))
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ)
    (σ : Str)
local notation "Y" => last.obj σ

private theorem evalForm_eq (hσ : SpecialNonempty (last.obj σ)) {r : ℕ} (I : Fin r ↪o Fin (vars Ch σ hσ)) (z : Rm P[vars Ch σ hσ] m) :
    evalForm Ch m σ hσ I z = (rmMap (aug Ch σ hσ) m z •
      omegaForm m Y (aug Ch σ hσ) I : ((dFunctor m).obj Y).X r) := by
  let A := Rm (Y).ring m
  let a := fun j ↦ rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (I j)))
  have he : a = fun j ↦ rmMk _ m (aug Ch σ hσ (MvPolynomial.X (I j))) := by
    funext j
    exact rmMap_mk _ _ _
  change rmMap (aug Ch σ hσ) m z •
    exteriorPower.ιMulti A r (fun j ↦ KaehlerDifferential.D (Sm m) A (a j)) = _
  rw [he]
  rfl

public theorem evalP_poly (hσ : SpecialNonempty (last.obj σ)) (r : ℕ) (I : Fin r ↪o Fin (vars Ch σ hσ)) (b : P[vars Ch σ hσ]) :
    (evalP Ch p m σ hσ).f r (polyForm Ch p m σ hσ b I) =
      polyValue m p Y (aug Ch σ hσ) I b := by
  obtain ⟨z,hz⟩ := (taylorDenom_clears (Graph.identityChart (vars Ch σ hσ)) m I (rmMk _ m b)).2
  rw [(evalP_spec Ch p m σ hσ).1 r b I z hz.symm, evalForm_eq, polyValue_spec _ _ _ _ _ _ z hz.symm]
  rfl
end
end Masullo.ADI.AffineDiagram.MixedProof
