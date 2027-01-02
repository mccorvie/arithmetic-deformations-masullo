module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Lines

/-!
# Scalar extension and the powers of the dual line

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, p. 207. The signed powers of a line commute
with extension of scalars, compatibly with products. The `n`-th power of the dual of `L` is the
power `-n` of `L`, so that `A{-1}` is recovered from its dual `A{1}`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S] (L : ModuleCat.{u} R) [Module.Invertible R L]

/-- The extension of scalars of a line. -/
@[expose] def extendLine (L : ModuleCat.{u} R) : ModuleCat.{u} S := ModuleCat.of S (S ⊗[R] L)

instance extendLine_invertible : Module.Invertible S (extendLine S L) :=
  inferInstanceAs (Module.Invertible S (S ⊗[R] L))

private def extendStep (n : ℤ) :
    (S ⊗[R] linePower L n) ⊗[S] extendLine S L ≃ₗ[S] S ⊗[R] linePower L (n + 1) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S (linePower L n) L).symm.trans
    ((lineStep L n).baseChange R S _ _)

private theorem extendStep_tmul (n : ℤ) (s s' : S) (x : linePower L n) (l : L) :
    extendStep S L n ((s ⊗ₜ x) ⊗ₜ (s' ⊗ₜ l)) = (s * s') ⊗ₜ lineStep L n (x ⊗ₜ l) := by
  change (lineStep L n).baseChange R S _ _ ((TensorProduct.AlgebraTensorModule.distribBaseChange
    R S (linePower L n) L).symm ((s ⊗ₜ x) ⊗ₜ (s' ⊗ₜ l))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The signed powers of a line commute with extension
of scalars. -/
def lineExtend (n : ℤ) : S ⊗[R] linePower L n ≃ₗ[S] linePower (extendLine S L) n :=
  transport (extendLine S L) (T := fun n => S ⊗[R] linePower L n)
    (T' := fun n => linePower (extendLine S L) n) (extendStep S L) (lineStep (extendLine S L))
    (((linePowerZero L).baseChange R S _ _).trans
      ((TensorProduct.AlgebraTensorModule.rid R S S).trans (linePowerZero (extendLine S L)).symm)) n

/-- In weight zero the comparison is the map of scalars. -/
theorem lineExtend_zero (s : S) (r : R) : lineExtend S L 0 (s ⊗ₜ (linePowerZero L).symm r) =
    (linePowerZero (extendLine S L)).symm (r • s) := by
  rw [lineExtend, transport_zero]
  rfl

theorem lineExtend_step (n : ℤ) (s s' : S) (x : linePower L n) (l : L) :
    lineExtend S L (n + 1) ((s * s') ⊗ₜ lineStep L n (x ⊗ₜ l)) =
      lineStep (extendLine S L) n (lineExtend S L n (s ⊗ₜ x) ⊗ₜ (s' ⊗ₜ[R] l)) := by
  rw [← extendStep_tmul]
  exact transport_step (extendLine S L) (T := fun n => S ⊗[R] linePower L n)
    (T' := fun n => linePower (extendLine S L) n) (extendStep S L) (lineStep (extendLine S L)) _ n
    (s ⊗ₜ x) (s' ⊗ₜ l)

/-- In weight one the comparison is the identity of `S ⊗ L`. -/
theorem lineExtend_one (s : S) (x : linePower L 1) :
    linePowerOne (extendLine S L) (lineExtend S L 1 (s ⊗ₜ x)) = s ⊗ₜ[R] linePowerOne L x := by
  obtain ⟨l, rfl⟩ := (linePowerOne L).symm.surjective x
  have h' : (linePowerOne L).symm l = lineStep L 0 ((linePowerZero L).symm 1 ⊗ₜ l) := by
    rw [LinearEquiv.symm_apply_eq, lineStep_zero, one_smul]
  have h := lineExtend_step S L 0 1 s ((linePowerZero L).symm 1) l
  rw [one_mul, lineExtend_zero, one_smul] at h
  rw [LinearEquiv.apply_symm_apply, h']
  exact (congrArg (linePowerOne (extendLine S L)) h).trans
    ((lineStep_zero (extendLine S L) 1 _).trans (one_smul S _))

variable {L} in
theorem lineExtend_cast {m n : ℤ} (h : m = n) (s : S) (x : linePower L m) :
    lineExtend S L n (s ⊗ₜ linePowerCast L h x) =
      linePowerCast (extendLine S L) h (lineExtend S L m (s ⊗ₜ x)) := by
  subst h
  rw [linePowerCast_self, linePowerCast_self]

omit [Module.Invertible R L] in
/-- Linear maps out of an extension of scalars agree if they agree on the original module. -/
private theorem ext_base {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {f f' : S ⊗[R] M →ₗ[S] N} (h : ∀ y, f (1 ⊗ₜ y) = f' (1 ⊗ₜ y)) : f = f' :=
  LinearMap.ext fun z => by
    induction z with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a y =>
      have e : a ⊗ₜ[R] y = a • ((1 : S) ⊗ₜ[R] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, h]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The comparison with the extension of scalars
respects products. -/
theorem lineExtend_mul {m : ℤ} (n : ℤ) (s : S) (x : linePower L m) (y : linePower L n) :
    lineExtend S L (m + n) (s ⊗ₜ lineMul L m n (x ⊗ₜ y)) =
      lineMul (extendLine S L) m n (lineExtend S L m (s ⊗ₜ x) ⊗ₜ lineExtend S L n (1 ⊗ₜ y)) := by
  let w := lineExtend S L m (s ⊗ₜ x)
  let T' : ℤ → ModuleCat.{u} S := fun n => linePower (extendLine S L) (m + n)
  let t' : ∀ n, T' n ⊗[S] extendLine S L ≃ₗ[S] T' (n + 1) := fun n =>
    (lineStep (extendLine S L) (m + n)).trans (linePowerCast _ (add_assoc m n 1))
  let g : ∀ n, S ⊗[R] linePower L n →ₗ[S] T' n := fun n => s • (lineExtend S L (m + n)).toLinearMap.comp
    (((lineMul L m n).toLinearMap.comp (TensorProduct.mk R _ _ x)).baseChange S)
  let g' : ∀ n, S ⊗[R] linePower L n →ₗ[S] T' n := fun n =>
    (lineMul (extendLine S L) m n).toLinearMap.comp
      ((TensorProduct.mk S _ _ w).comp (lineExtend S L n).toLinearMap)
  have hg (n : ℤ) (y : linePower L n) :
      g n (1 ⊗ₜ y) = lineExtend S L (m + n) (s ⊗ₜ lineMul L m n (x ⊗ₜ y)) := by
    change s • lineExtend S L (m + n) (1 ⊗ₜ lineMul L m n (x ⊗ₜ y)) = _
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hc : Commutes (extendLine S L) (extendStep S L) t' g := fun n z v => by
    have e : (g (n + 1)).comp (extendStep S L n).toLinearMap =
        (t' n).toLinearMap.comp ((g n).rTensor (S ⊗[R] L)) := by
      apply TensorProduct.ext
      refine ext_base S fun y => ext_base S fun l => ?_
      change g (n + 1) (extendStep S L n ((1 ⊗ₜ y) ⊗ₜ (1 ⊗ₜ l))) =
        t' n (g n (1 ⊗ₜ y) ⊗ₜ (1 ⊗ₜ l))
      have h := lineExtend_step S L (m + n) s 1 (lineMul L m n (x ⊗ₜ y)) l
      rw [mul_one] at h
      rw [extendStep_tmul, mul_one, hg, hg, lineMul_step, lineExtend_cast, h]
      rfl
    exact LinearMap.congr_fun e (z ⊗ₜ v)
  have hc' : Commutes (extendLine S L) (extendStep S L) t' g' := fun n z v => by
    change lineMul (extendLine S L) m (n + 1) (w ⊗ₜ lineExtend S L (n + 1) (extendStep S L n _)) = _
    have h : lineExtend S L (n + 1) (extendStep S L n (z ⊗ₜ v)) =
        lineStep (extendLine S L) n (lineExtend S L n z ⊗ₜ v) :=
      transport_step (extendLine S L) (T := fun n => S ⊗[R] linePower L n)
        (T' := fun n => linePower (extendLine S L) n) (extendStep S L) (lineStep (extendLine S L))
        _ n z v
    rw [h, lineMul_step]
    rfl
  have h := hc.ext hc' (ext_base S fun y => by
    obtain ⟨r, rfl⟩ := (linePowerZero L).symm.surjective y
    refine (hg 0 _).trans ?_
    change _ = lineMul (extendLine S L) m 0 (w ⊗ₜ lineExtend S L 0 (1 ⊗ₜ _))
    rw [lineMul_zero, lineExtend_zero, lineMul_zero, lineExtend_cast]
    congr 1
    have e : s ⊗ₜ[R] (r • x) = (r • (1 : S)) • (s ⊗ₜ[R] x) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_assoc,
        one_smul]
    rw [e, map_smul]) n
  exact (hg n y).symm.trans (LinearMap.congr_fun h (1 ⊗ₜ y))

end BaseChange

section DualPower

variable (L : ModuleCat.{u} R) [Module.Invertible R L]

/-- The dual line, as a module. -/
@[expose] def dualLine (L : ModuleCat.{u} R) : ModuleCat.{u} R := ModuleCat.of R (Module.Dual R L)

instance dualLine_invertible : Module.Invertible R (dualLine L) :=
  inferInstanceAs (Module.Invertible R (Module.Dual R L))

/-- The step `L⁻ⁿ ⊗ L^∨ ≅ L⁻ⁿ⁻¹`, which cancels one factor. -/
private def dualStep (n : ℤ) :
    linePower L (-n) ⊗[R] dualLine L ≃ₗ[R] linePower L (-(n + 1)) :=
  (TensorProduct.congr ((lineStep L (-(n + 1))).trans
    (linePowerCast L (by ring : -(n + 1) + 1 = -n))).symm (.refl R (Module.Dual R L))).trans
      (Module.Invertible.rightCancelEquiv (linePower L (-(n + 1))) (pairing R L))

private theorem dualStep_tmul (n : ℤ) (x : linePower L (-(n + 1))) (l : L) (f : Module.Dual R L) :
    dualStep L n (linePowerCast L (by ring : -(n + 1) + 1 = -n)
      (lineStep L (-(n + 1)) (x ⊗ₜ l)) ⊗ₜ f) = f l • x := by
  refine (congrArg (fun z => Module.Invertible.rightCancelEquiv (linePower L (-(n + 1)))
    (pairing R L) (z ⊗ₜ f)) (LinearEquiv.symm_apply_apply ((lineStep L (-(n + 1))).trans
      (linePowerCast L (by ring : -(n + 1) + 1 = -n))) (x ⊗ₜ l))).trans ?_
  change TensorProduct.rid R _ ((pairing R L).lTensor _ (x ⊗ₜ (l ⊗ₜ f))) = _
  rw [LinearEquiv.lTensor_tmul, pairing_tmul, TensorProduct.rid_tmul]

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The signed powers of the dual of a line are the
opposite signed powers of the line. -/
def dualPower (n : ℤ) : linePower (dualLine L) n ≃ₗ[R] linePower L (-n) :=
  transport (dualLine L) (T := fun n => linePower (dualLine L) n) (T' := fun n => linePower L (-n))
    (lineStep (dualLine L)) (dualStep L)
    ((linePowerZero (dualLine L)).trans ((linePowerZero L).symm.trans (linePowerCast L neg_zero.symm)))
    n

theorem dualPower_zero (r : R) : dualPower L 0 ((linePowerZero (dualLine L)).symm r) =
    linePowerCast L neg_zero.symm ((linePowerZero L).symm r) := by
  rw [dualPower, transport_zero]
  rfl

/-- The comparison evaluates the last dual factor: if `x ∈ (L^∨)ⁿ` corresponds to `y ⊗ l`, then
`x ⊗ f` corresponds to `f(l) y`. -/
theorem dualPower_step (n : ℤ) (x : linePower (dualLine L) n) (f : Module.Dual R L)
    (y : linePower L (-(n + 1))) (l : L) (h : dualPower L n x =
      linePowerCast L (by ring : -(n + 1) + 1 = -n) (lineStep L (-(n + 1)) (y ⊗ₜ l))) :
    dualPower L (n + 1) (lineStep (dualLine L) n (x ⊗ₜ f)) = f l • y := by
  refine (transport_step (dualLine L) (T := fun n => linePower (dualLine L) n)
    (T' := fun n => linePower L (-n)) (lineStep (dualLine L)) (dualStep L) _ n x f).trans ?_
  exact (congrArg (fun z => dualStep L n (z ⊗ₜ f)) h).trans (dualStep_tmul L n y l f)

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The power `-1` of the dual line is the line. -/
def dualPowerNegOne : linePower (dualLine L) (-1) ≃ₗ[R] L :=
  (dualPower L (-1)).trans ((linePowerCast L (neg_neg 1)).trans (linePowerOne L))

theorem dualPowerNegOne_apply (x : linePower (dualLine L) (-1)) : dualPowerNegOne L x =
    linePowerOne L (linePowerCast L (neg_neg 1) (dualPower L (-1) x)) := by rfl

end DualPower

end Masullo.ADIV.TateTwist
