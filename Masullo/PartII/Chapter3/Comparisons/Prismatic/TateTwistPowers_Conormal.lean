module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_BaseChange

/-!
# Reduction of the powers of a dual line

Complete, Proposition II.3.8.3.2, p. 210, second assertion (algebra). Let `M` be a line over `R`, let
`Λ` be a line over an `R`-algebra `S`, and let `σ : S ⊗ M ≅ Λ⁻¹` be an isomorphism. We extend `σ` to
isomorphisms `S ⊗ (M^∨)ⁿ ≅ Λⁿ` for all integers `n`. They are the map of scalars for `n = 0`, respect
products, and give back `σ` for `n = -1`. In the application `M` is `A{-1}`, `Λ` is the conormal module
`J/J²`, and `(M^∨)ⁿ` is `A{n}`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

section Evaluation

variable (L : ModuleCat.{u} R) [Module.Invertible R L]

/-- The evaluation of the power `-1` of a line on the line. -/
def negOneEval : linePower L (-1) ⊗[R] L ≃ₗ[R] R := (lineStep L (-1)).trans (linePowerZero L)

theorem negOneEval_apply (x : linePower L (-1)) (l : L) :
    negOneEval L (x ⊗ₜ l) = linePowerZero L (lineStep L (-1) (x ⊗ₜ l)) := by rfl

/-- A line is the dual of its power `-1`. -/
private def toDualNegOne : L ≃ₗ[R] Module.Dual R (linePower L (-1)) :=
  Module.Invertible.linearEquivDual ((TensorProduct.comm R L _).trans (negOneEval L))

private theorem toDualNegOne_apply (l : L) (x : linePower L (-1)) :
    toDualNegOne L l x = negOneEval L (x ⊗ₜ l) := by rfl

/-- An element of the power `-1` is determined by its values on the line. -/
theorem negOne_ext {x y : linePower L (-1)}
    (h : ∀ l, negOneEval L (x ⊗ₜ l) = negOneEval L (y ⊗ₜ l)) : x = y := by
  have := linePower_invertible L (-1)
  let e : linePower L (-1) ≃ₗ[R] Module.Dual R L := Module.Invertible.linearEquivDual (negOneEval L)
  exact e.injective (LinearMap.ext h)

/-- The linear map `x ↦ ⟨x, f⟩` on the power `-1`. -/
private def evalAt (l : L) : linePower L (-1) →ₗ[R] R :=
  (negOneEval L).toLinearMap ∘ₗ (TensorProduct.mk R _ L).flip l

/-- The evaluation of the power `-1` of the dual line on a linear form. -/
theorem dualPowerNegOne_eval (x : linePower (dualLine L) (-1)) (f : dualLine L) :
    negOneEval (dualLine L) (x ⊗ₜ f) = (show Module.Dual R L from f) (dualPowerNegOne L x) := by
  let E : linePower L (-(-1 + 1)) ⊗[R] L ≃ₗ[R] linePower (dualLine L) (-1) :=
    ((lineStep L (-(-1 + 1))).trans
      (linePowerCast L (by ring : -(-1 + 1) + 1 = -(-1 : ℤ)))).trans (dualPower L (-1)).symm
  have hE (z) : dualPower L (-1) (E z) = linePowerCast L (by ring : -(-1 + 1) + 1 = -(-1 : ℤ))
      (lineStep L (-(-1 + 1)) z) := (dualPower L (-1)).apply_symm_apply _
  suffices h : evalAt (dualLine L) f ∘ₗ E.toLinearMap =
      (show Module.Dual R L from f) ∘ₗ (dualPowerNegOne L).toLinearMap ∘ₗ E.toLinearMap by
    obtain ⟨z, rfl⟩ := E.surjective x
    exact LinearMap.congr_fun h z
  refine TensorProduct.ext' fun y l => ?_
  obtain ⟨r, rfl⟩ := ((linePowerZero L).symm.trans (linePowerCast L neg_zero.symm)).surjective y
  set y := ((linePowerZero L).symm.trans (linePowerCast L neg_zero.symm)) r with hy
  have h := dualPower_step L (-1) (E (y ⊗ₜ l)) f y l (hE _)
  have h₀ : lineStep (dualLine L) (-1) (E (y ⊗ₜ l) ⊗ₜ f) =
      (linePowerZero (dualLine L)).symm ((show Module.Dual R L from f) l * r) := by
    apply (dualPower L (-1 + 1)).injective
    refine h.trans (Eq.trans ?_ (dualPower_zero L _).symm)
    rw [← smul_eq_mul, map_smul, map_smul]
    rfl
  have h₃ : dualPower L (-1) (E (y ⊗ₜ l)) = linePowerCast L (by norm_num : (0 : ℤ) + 1 = -(-1))
      (lineStep L 0 ((linePowerZero L).symm r ⊗ₜ l)) :=
    (hE _).trans ((congrArg (linePowerCast L _) (lineStep_cast neg_zero.symm _ l)).trans
      (linePowerCast_trans _ _ _))
  have h₁ : dualPowerNegOne L (E (y ⊗ₜ l)) = r • l := by
    rw [dualPowerNegOne_apply, h₃, linePowerCast_trans]
    exact (congrArg (linePowerOne L) (linePowerCast_self _ _)).trans (lineStep_zero L r l)
  change linePowerZero (dualLine L) (lineStep (dualLine L) (-1) (E (y ⊗ₜ l) ⊗ₜ f)) =
    (show Module.Dual R L from f) (dualPowerNegOne L (E (y ⊗ₜ l)))
  rw [h₀, h₁, map_smul, smul_eq_mul, mul_comm]
  exact (linePowerZero (dualLine L)).apply_symm_apply _

end Evaluation

section Reduce

variable (S : Type u) [CommRing S] [Algebra R S] (M : ModuleCat.{u} R) [Module.Invertible R M]

/-- The pairing of the extensions of scalars of a line and of its dual. -/
def extendPairing : extendLine S (dualLine M) ⊗[S] extendLine S M ≃ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M).symm.trans
    (((Module.Invertible.linearEquiv R M).baseChange R S _ _).trans
      (TensorProduct.AlgebraTensorModule.rid R S S))

theorem extendPairing_tmul (s s' : S) (f : Module.Dual R M) (m : M) :
    extendPairing S M ((s ⊗ₜ[R] f) ⊗ₜ[S] (s' ⊗ₜ[R] m)) = f m • (s * s') := by
  change TensorProduct.AlgebraTensorModule.rid R S S
    ((Module.Invertible.linearEquiv R M).baseChange R S _ _
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M).symm
        ((s ⊗ₜ[R] f) ⊗ₜ[S] (s' ⊗ₜ[R] m)))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  rfl

variable {S M} {Λ : ModuleCat.{u} S} [Module.Invertible S Λ]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The isomorphism `S ⊗ M^∨ ≅ Λ` dual to an
isomorphism `σ : S ⊗ M ≅ Λ⁻¹`. -/
def reduceOne (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) : extendLine S (dualLine M) ≃ₗ[S] Λ :=
  (Module.Invertible.linearEquivDual (extendPairing S M)).trans
    (σ.symm.dualMap.trans (toDualNegOne Λ).symm)

/-- The isomorphism `reduceOne σ` is dual to `σ`. -/
theorem reduceOne_eval (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (g : extendLine S (dualLine M))
    (y : extendLine S M) :
    negOneEval Λ (σ y ⊗ₜ reduceOne σ g) = extendPairing S M (g ⊗ₜ y) := by
  rw [← toDualNegOne_apply]
  refine (LinearMap.congr_fun ((toDualNegOne Λ).apply_symm_apply _) _).trans ?_
  exact congrArg (fun z => extendPairing S M (g ⊗ₜ z)) (σ.symm_apply_apply y)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The isomorphisms `S ⊗ (M^∨)ⁿ ≅ Λⁿ` given by
`σ : S ⊗ M ≅ Λ⁻¹`. -/
def reducePower (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (n : ℤ) :
    S ⊗[R] linePower (dualLine M) n ≃ₗ[S] linePower Λ n :=
  (lineExtend S (dualLine M) n).trans (lineMap (reduceOne σ) n)

/-- In weight zero the reduction is the map of scalars. -/
theorem reducePower_zero (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (s : S) (r : R) :
    reducePower σ 0 (s ⊗ₜ (linePowerZero (dualLine M)).symm r) = (linePowerZero Λ).symm (r • s) :=
  (congrArg (lineMap (reduceOne σ) 0) (lineExtend_zero S (dualLine M) s r)).trans
    (lineMap_zero _ _)

theorem reducePower_cast (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) {m n : ℤ} (h : m = n) (s : S)
    (x : linePower (dualLine M) m) : reducePower σ n (s ⊗ₜ linePowerCast (dualLine M) h x) =
      linePowerCast Λ h (reducePower σ m (s ⊗ₜ x)) :=
  (congrArg (lineMap (reduceOne σ) n) (lineExtend_cast S h s x)).trans (lineMap_cast _ h _)

/-- The reduction respects the steps. -/
theorem reducePower_step (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (n : ℤ) (s s' : S)
    (x : linePower (dualLine M) n) (f : dualLine M) :
    reducePower σ (n + 1) ((s * s') ⊗ₜ lineStep (dualLine M) n (x ⊗ₜ f)) =
      lineStep Λ n (reducePower σ n (s ⊗ₜ x) ⊗ₜ reduceOne σ (s' ⊗ₜ[R] f)) :=
  (congrArg (lineMap (reduceOne σ) (n + 1)) (lineExtend_step S (dualLine M) n s s' x f)).trans
    (lineMap_step _ n _ _)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduction respects products. -/
theorem reducePower_mul (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) {m : ℤ} (n : ℤ) (s : S)
    (x : linePower (dualLine M) m) (y : linePower (dualLine M) n) :
    reducePower σ (m + n) (s ⊗ₜ lineMul (dualLine M) m n (x ⊗ₜ y)) =
      lineMul Λ m n (reducePower σ m (s ⊗ₜ x) ⊗ₜ reducePower σ n (1 ⊗ₜ y)) :=
  (congrArg (lineMap (reduceOne σ) (m + n)) (lineExtend_mul S (dualLine M) n s x y)).trans
    (lineMap_mul _ n _ _)

/-- In weight one the reduction is the dual of `σ`. -/
theorem reducePower_one (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (s : S)
    (x : linePower (dualLine M) 1) : linePowerOne Λ (reducePower σ 1 (s ⊗ₜ x)) =
      reduceOne σ (s ⊗ₜ[R] linePowerOne (dualLine M) x) :=
  (lineMap_one _ _).trans (congrArg (reduceOne σ) (lineExtend_one S (dualLine M) s x))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. In weight `-1` the reduction is `σ`. -/
theorem reducePower_negOne (σ : extendLine S M ≃ₗ[S] linePower Λ (-1)) (s : S)
    (x : linePower (dualLine M) (-1)) :
    reducePower σ (-1) (s ⊗ₜ x) = σ (s ⊗ₜ[R] dualPowerNegOne M x) := by
  refine negOne_ext Λ fun l => ?_
  obtain ⟨g, rfl⟩ := (reduceOne σ).surjective l
  refine Eq.trans ?_ (reduceOne_eval σ g (s ⊗ₜ[R] dualPowerNegOne M x : S ⊗[R] M)).symm
  induction g using TensorProduct.inductionOn with
  | add a b ha hb =>
    have h₁ := (congrArg (negOneEval Λ) (TensorProduct.tmul_add (R := S)
      (reducePower σ (-1) (s ⊗ₜ x)) (reduceOne σ a) (reduceOne σ b))).trans (map_add _ _ _)
    have h₂ := (congrArg (extendPairing S M) (TensorProduct.add_tmul (R := S) a b
      (s ⊗ₜ[R] dualPowerNegOne M x : S ⊗[R] M))).trans (map_add _ _ _)
    refine Eq.trans ?_ (h₁.trans ((congrArg₂ (· + ·) ha hb).trans h₂.symm))
    exact congrArg (fun z => negOneEval Λ (reducePower σ (-1) (s ⊗ₜ x) ⊗ₜ z)) (map_add _ a b)
  | tmul s' f =>
    have h := reducePower_step σ (-1) s s' x f
    have h' : lineStep (dualLine M) (-1) (x ⊗ₜ f) = (linePowerZero (dualLine M)).symm
        ((show Module.Dual R M from f) (dualPowerNegOne M x)) := by
      rw [LinearEquiv.eq_symm_apply, ← dualPowerNegOne_eval, negOneEval_apply]
    refine (congrArg (linePowerZero Λ) h.symm).trans ?_
    refine (congrArg (fun z => linePowerZero Λ (reducePower σ 0 ((s * s') ⊗ₜ z))) h').trans ?_
    refine (congrArg (linePowerZero Λ) (reducePower_zero σ _ _)).trans ?_
    refine ((linePowerZero Λ).apply_symm_apply _).trans ?_
    exact (congrArg _ (mul_comm s s')).trans (extendPairing_tmul S M s' s f _).symm

end Reduce

end Masullo.ADIV.TateTwist
