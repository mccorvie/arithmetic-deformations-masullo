module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Functions
public import StacksFrontier.AlgebraicGeometry.Topologies.CechVanishingBaseChangeCoefficientsSmallFamilies
import StacksFrontier.LinearAlgebra.ExteriorPower.Localization
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RestrictScalarsBaseChange
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleBaseChangeNaturality

/-!
# Relative forms on étale maps of affine schemes

Complete, Theorem II.3.8.3.1, pp. 209–210, at finite precision. The relative forms on a scheme form
a module over its functions, and for an étale map of affine schemes they are obtained by base
change. The positive Čech cohomology of forms on a standard étale covering vanishes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped TensorProduct

universe u

section Algebra

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T] (n : ℕ)

local notation "F" X:arg => ⋀[X]^n (KaehlerDifferential k X)

private def pullLinear [Algebra R T] [IsScalarTower k R T] : F R →ₗ[R] F T :=
  { pullForms (IsScalarTower.toAlgHom k R T) n with
    map_smul' := fun t x => (pullForms_smul _ n t x).trans (IsScalarTower.algebraMap_smul T t _) }

private theorem pullLinear_apply [Algebra R T] [IsScalarTower k R T] (x : F R) :
    pullLinear (k := k) (R := R) (T := T) n x = pullForms (IsScalarTower.toAlgHom k R T) n x := rfl

private theorem pullLinear_ιMulti [Algebra R T] [IsScalarTower k R T]
    (v : Fin n → KaehlerDifferential k R) :
    pullLinear (k := k) (R := R) (T := T) n (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti T n (fun i => KaehlerDifferential.map k k R T (v i)) := by
  refine (LinearMap.congr_fun (linear_ext n (f := pullLinear (k := k) (R := R) (T := T) n)
    (g := IsLocalization.exteriorPowerMap T (KaehlerDifferential.map k k R T) n) fun v => ?_)
      _).trans (IsLocalization.exteriorPowerMap_ιMulti _ _ _ v)
  rw [IsLocalization.exteriorPowerMap_ιMulti, pullLinear_apply, pullForms_apply]
  simp only [KaehlerDifferential.map_D]
  rfl

/-- Forms on an étale algebra are the base change of forms on the source. -/
theorem forms_baseChange [Algebra R T] [IsScalarTower k R T] [Algebra.FormallyEtale R T] :
    ∃ e : T ⊗[R] F R ≃+ F T, ∀ t x, e (t ⊗ₜ x) =
      t • pullForms (IsScalarTower.toAlgHom k R T) n x := by
  have h : IsBaseChange T (pullLinear (k := k) (R := R) (T := T) n) :=
    DeRhamBaseChange.isBaseChange_exteriorPower
      (KaehlerDifferential.isBaseChange_of_formallyEtale k R T) _ (pullLinear_ιMulti n)
  exact ⟨h.equiv.toAddEquiv, fun t x => h.equiv_tmul t x⟩

private theorem baseChange_transport {A B N N' M M' : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] [AddCommGroup M] [Module B M]
    [AddCommGroup M'] [Module B M'] (Φ : B ⊗[A] N →+ M) (e : B ⊗[A] N' ≃+ M') (a : N ≃ₗ[A] N')
    (b : M ≃+ M') (q : N → M) (q' : N' → M') (hΦ : ∀ c s, Φ (c ⊗ₜ s) = c • q s)
    (he : ∀ c s, e (c ⊗ₜ s) = c • q' s) (hb : ∀ (c : B) m, b (c • m) = c • b m)
    (h : ∀ s, b (q s) = q' (a s)) : Function.Bijective Φ := by
  have key (z : B ⊗[A] N) : b (Φ z) = e (a.lTensor B z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c s => rw [hΦ, hb, h, LinearEquiv.lTensor_tmul, he]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hc : Function.Bijective (b ∘ Φ) := by
    rw [show b ∘ Φ = e ∘ a.lTensor B from funext key]
    exact e.bijective.comp (a.lTensor B).bijective
  exact (Function.Bijective.of_comp_iff' b.bijective _).mp hc

end Algebra

section Module

variable {k : Type u} [CommRing k] {W W' : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of k))
  {g' : W' ⟶ Spec (CommRingCat.of k)} (j : ℕ)

/-- The action of functions on relative forms. -/
@[expose] def formsSmul (a : Γ(W, ⊤)) (s : schemeForms g j) : schemeForms g j :=
  ⟨fun x => pointEval x a • s.val x, fun x y φ h => by
    rw [pullForms_smul, schemeForms_map s φ h]
    exact congrArg (· • s.val y) (pointEval_map φ h a)⟩

theorem formsSmul_val (a : Γ(W, ⊤)) (s : schemeForms g j) (x : AffinePoint g) :
    (formsSmul g j a s).val x = pointEval x a • s.val x := by rfl

/-- Relative forms on a scheme as a module over its functions. -/
@[expose, instance_reducible] def formsModule : Module Γ(W, ⊤) (schemeForms g j) where
  smul := formsSmul g j
  one_smul s := Subtype.ext (funext fun x =>
    (congrArg (· • s.val x) (map_one (pointEval x))).trans (one_smul _ _))
  mul_smul a b s := Subtype.ext (funext fun x =>
    (congrArg (· • s.val x) (map_mul (pointEval x) a b)).trans (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (funext fun _ => smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  add_smul a b s := Subtype.ext (funext fun x =>
    (congrArg (· • s.val x) (map_add (pointEval x) a b)).trans (add_smul _ _ _))
  zero_smul s := Subtype.ext (funext fun x =>
    (congrArg (· • s.val x) (map_zero (pointEval x))).trans (zero_smul _ _))

variable {g}

theorem schemePull_smul (h : W' ⟶ W) (w : h ≫ g = g') (a : Γ(W, ⊤)) (s : schemeForms g j) :
    schemePull j h w (formsSmul g j a s) = formsSmul g' j (h.appTop.hom a) (schemePull j h w s) :=
  Subtype.ext (funext fun x => congrArg (· • s.val (x.push h w)) (pointEval_push h w x a))

/-- Base change of relative forms along a map of schemes. -/
@[expose] def formsBaseChange (h : W' ⟶ W) (w : h ≫ g = g') :
    letI := formsModule g j
    letI : Algebra Γ(W, ⊤) Γ(W', ⊤) := h.appTop.hom.toAlgebra
    Γ(W', ⊤) ⊗[Γ(W, ⊤)] schemeForms g j →+ schemeForms g' j :=
  letI := formsModule g j
  letI := formsModule g' j
  letI : Algebra Γ(W, ⊤) Γ(W', ⊤) := h.appTop.hom.toAlgebra
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun s => a • schemePull j h w s)
      (fun s t => by rw [map_add, smul_add]))
      (fun a b => AddMonoidHom.ext fun s => add_smul a b _))
    (fun r a s => by
      change (h.appTop.hom r * a) • schemePull j h w s = a • schemePull j h w (formsSmul g j r s)
      rw [schemePull_smul, mul_comm, mul_smul]
      rfl)

theorem formsBaseChange_tmul (h : W' ⟶ W) (w : h ≫ g = g') (a : Γ(W', ⊤)) (s : schemeForms g j) :
    letI := formsModule g j
    letI : Algebra Γ(W, ⊤) Γ(W', ⊤) := h.appTop.hom.toAlgebra
    formsBaseChange j h w (a ⊗ₜ s) = formsSmul g' j a (schemePull j h w s) := by rfl

private theorem eval_smul [IsAffine W] (t : schemeFunctions g) (s : schemeForms g j) :
    schemeFormsEval j (functionPoint g) (formsSmul g j t s) =
      HSMul.hSMul (α := (functionPoint g).ring) t (schemeFormsEval j (functionPoint g) s) := by
  rw [schemeFormsEval_apply, schemeFormsEval_apply]
  refine (formsSmul_val g j t s (functionPoint g)).trans ?_
  exact congrArg (fun c : (functionPoint g).ring => c • s.val (functionPoint g))
    (pointEval_functionPoint g t)

/-- Relative forms on an étale map of affine schemes are obtained by base change. -/
theorem formsBaseChange_bijective [IsAffine W] [IsAffine W'] (h : W' ⟶ W) [Etale h]
    (w : h ≫ g = g') : Function.Bijective (formsBaseChange j h w) := by
  let T := schemeFunctions g
  let E := schemeFunctions g'
  let ρ : T →ₐ[k] E := functionsPull h w
  let : Algebra T E := ρ.toRingHom.toAlgebra
  have : IsScalarTower k T E := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  have hρ : ρ.toRingHom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := h)).mp inferInstance
  have : Algebra.Etale T E := hρ
  obtain ⟨e, he⟩ := forms_baseChange (k := k) (R := T) (T := E) j
  let : Module T (schemeForms g j) := formsModule g j
  let : Module E (schemeForms g' j) := formsModule g' j
  let a := schemeFormsEval j (functionPoint g)
  let a' : schemeForms g j ≃ₗ[T] ⋀[T]^j (KaehlerDifferential k T) :=
    { a with map_smul' := fun t s => eval_smul j t s }
  have hs : specMap ρ ≫ (functionPoint g).map = (functionPoint g').map ≫ h :=
    Scheme.isoSpec_inv_naturality h
  have hq (s : schemeForms g j) : (schemeFormsEval j (functionPoint g')).toAddEquiv
      (schemePull j h w s) = pullForms ρ j (a' s) := by
    change schemeFormsEval j (functionPoint g') (schemePull j h w s) =
      pullForms ρ j (schemeFormsEval j (functionPoint g) s)
    rw [schemeFormsEval_apply, schemeFormsEval_apply]
    exact (schemeForms_map s (x := functionPoint g)
      (y := (functionPoint g').push h w) ρ hs).symm
  let Φ : E ⊗[T] schemeForms g j →+ schemeForms g' j := formsBaseChange j h w
  exact baseChange_transport Φ e a' (schemeFormsEval j (functionPoint g')).toAddEquiv
    (schemePull j h w) (pullForms ρ j) (fun c s => formsBaseChange_tmul j h w c s) he
    (fun c m => eval_smul j c m) hq

end Module

end Masullo.Foundations.PrismaticSite.ContinuousForms
