module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Transport

/-!
# Products and duals of the signed powers of a line

Complete, Definition II.3.8.1.1, pp. 206–207. For an invertible module `L` the signed powers
`linePower L n` are tensor powers of `L` for `n ≥ 0` and of the dual of `L` for `n < 0`. We construct

* the steps `Lⁿ ⊗ L ≅ Lⁿ⁺¹`, by concatenation of factors or by evaluation;
* the products `Lᵐ ⊗ Lⁿ ≅ Lᵐ⁺ⁿ`, which are unital, associative and commutative;
* the duality `L⁻ⁿ ≅ Hom(Lⁿ, R)` given by the product;
* the functoriality in isomorphisms of `L`.

Each of these families is the unique one compatible with the steps and with its value in weight zero.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

section Step

variable (L : ModuleCat.{u} R)

/-- A line is its own first tensor power. -/
private def single (M : Type*) [AddCommGroup M] [Module R M] : TensorPower R 1 M ≃ₗ[R] M :=
  PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => M) (0 : Fin 1)

/-- Adding a factor on the right of a tensor power. -/
private def addFactor (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    TensorPower R n M ⊗[R] M ≃ₗ[R] TensorPower R (n + 1) M :=
  (TensorProduct.congr (.refl R _) (single M).symm).trans TensorPower.mulEquiv

variable [Module.Invertible R L]

/-- The evaluation of the dual of a line on the line. -/
private def evaluate : Module.Dual R L ⊗[R] L ≃ₗ[R] R := Module.Invertible.linearEquiv R L

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The step `Lⁿ ⊗ L ≅ Lⁿ⁺¹` between the signed
powers of a line. In nonnegative weights it adds a factor. In negative weights it evaluates the last
dual factor. -/
def lineStep : ∀ n : ℤ, linePower L n ⊗[R] L ≃ₗ[R] linePower L (n + 1)
  | .ofNat 0 => (TensorProduct.lid R L).trans (single L).symm
  | .ofNat (n + 1) => addFactor L (n + 1)
  | .negSucc 0 => (TensorProduct.congr (single (Module.Dual R L)) (.refl R L)).trans (evaluate L)
  | .negSucc (n + 1) =>
      (TensorProduct.congr (addFactor (Module.Dual R L) (n + 1)).symm (.refl R L)).trans
        ((TensorProduct.assoc R _ _ _).trans
          ((TensorProduct.congr (.refl R _) (evaluate L)).trans (TensorProduct.rid R _)))

/-- The first power of a line is the line. -/
def linePowerOne : linePower L 1 ≃ₗ[R] L :=
  ((TensorProduct.lid R L).symm.trans (lineStep L 0)).symm

theorem lineStep_zero (r : R) (l : L) :
    linePowerOne L (lineStep L 0 ((linePowerZero L).symm r ⊗ₜ l)) = r • l :=
  congrArg (TensorProduct.lid R L)
    ((lineStep L 0).symm_apply_apply ((linePowerZero L).symm r ⊗ₜ l))

/-- In weight `-1` the step is the evaluation of linear forms. -/
theorem lineStep_negOne (v : Fin 1 → Module.Dual R L) (l : L) :
    linePowerZero L (lineStep L (-1) (PiTensorProduct.tprod R v ⊗ₜ l)) = v 0 l := by
  change evaluate L (single (Module.Dual R L) (PiTensorProduct.tprod R v) ⊗ₜ l) = _
  rw [single, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- In positive weights the step is the concatenation of factors. -/
theorem lineStep_positive (n : ℕ) (v : Fin (n + 1) → L) (l : L) :
    lineStep L ((n + 1 : ℕ) : ℤ) ((PiTensorProduct.tprod R v : TensorPower R (n + 1) L) ⊗ₜ l) =
      (PiTensorProduct.tprod R (Fin.append v fun _ : Fin 1 => l) : TensorPower R (n + 1 + 1) L) := by
  change TensorPower.mulEquiv ((PiTensorProduct.tprod R v) ⊗ₜ (single L).symm l) = _
  have h : (single L).symm l = PiTensorProduct.tprod R fun _ : Fin 1 => l :=
    (LinearEquiv.symm_apply_eq _).mpr
      (PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) fun _ => l).symm
  rw [h]
  exact TensorPower.tprod_mul_tprod R v fun _ => l

omit [Module.Invertible R L] in
variable {L} in
theorem linePowerCast_self {n : ℤ} (h : n = n) (x : linePower L n) : linePowerCast L h x = x :=
  LinearEquiv.congr_fun (linePowerCast_refl L n) x

variable {L} in
theorem lineStep_cast {m n : ℤ} (h : m = n) (x : linePower L m) (l : L) :
    lineStep L n (linePowerCast L h x ⊗ₜ l) =
      linePowerCast L (congrArg (· + 1) h) (lineStep L m (x ⊗ₜ l)) := by
  subst h
  rw [linePowerCast_self, linePowerCast_self]

omit [Module.Invertible R L] in
variable {L} in
theorem linePowerCast_trans {k m n : ℤ} (h : k = m) (h' : m = n) (x : linePower L k) :
    linePowerCast L h' (linePowerCast L h x) = linePowerCast L (h.trans h') x := by
  subst h h'
  rw [linePowerCast_self, linePowerCast_self]

variable {L} in
/-- The steps do not depend on the order of two factors, since the exchange of the factors of
`L ⊗ L` is the identity for a line. -/
theorem lineStep_comm (n : ℤ) (x : linePower L n) (l l' : L) :
    lineStep L (n + 1) (lineStep L n (x ⊗ₜ l) ⊗ₜ l') =
      lineStep L (n + 1) (lineStep L n (x ⊗ₜ l') ⊗ₜ l) := by
  have h : l ⊗ₜ[R] l' = l' ⊗ₜ[R] l :=
    LinearEquiv.congr_fun (Module.Invertible.tensorProductComm_eq_refl (R := R) (M := L)).symm
      (l ⊗ₜ l')
  let f : L ⊗[R] L →ₗ[R] linePower L (n + 1 + 1) :=
    (lineStep L (n + 1)).toLinearMap.comp
      (((lineStep L n).toLinearMap.comp (TensorProduct.mk R _ _ x)).rTensor L)
  exact congrArg f h

end Step

section Product

variable (L : ModuleCat.{u} R) [Module.Invertible R L] (m : ℤ)

/-- The steps of `n ↦ M ⊗ Lⁿ`. -/
private def stepRight (M : Type u) [AddCommGroup M] [Module R M] (n : ℤ) :
    (M ⊗[R] linePower L n) ⊗[R] L ≃ₗ[R] M ⊗[R] linePower L (n + 1) :=
  (TensorProduct.assoc R _ _ _).trans (TensorProduct.congr (.refl R M) (lineStep L n))

/-- The steps of `n ↦ Lᵐ⁺ⁿ`. -/
private def stepShift (n : ℤ) : linePower L (m + n) ⊗[R] L ≃ₗ[R] linePower L (m + (n + 1)) :=
  (lineStep L (m + n)).trans (linePowerCast L (add_assoc m n 1))

private def startProduct : linePower L m ⊗[R] linePower L 0 ≃ₗ[R] linePower L (m + 0) :=
  (TensorProduct.congr (.refl R _) (linePowerZero L)).trans
    ((TensorProduct.rid R _).trans (linePowerCast L (add_zero m).symm))

/-- Paper: Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, p. 207. The canonical product
`Lᵐ ⊗ Lⁿ ≅ Lᵐ⁺ⁿ` of signed powers of a line. -/
def lineMul (n : ℤ) : linePower L m ⊗[R] linePower L n ≃ₗ[R] linePower L (m + n) :=
  transport L (T := fun n => linePower L m ⊗[R] linePower L n) (T' := fun n => linePower L (m + n))
    (stepRight L (linePower L m)) (stepShift L m) (startProduct L m) n

variable {L m}

/-- The product with a scalar in weight zero. -/
theorem lineMul_zero (x : linePower L m) (r : R) :
    lineMul L m 0 (x ⊗ₜ (linePowerZero L).symm r) = linePowerCast L (add_zero m).symm (r • x) := by
  rw [lineMul, transport_zero]
  rfl

/-- The product respects the steps in the second factor. -/
theorem lineMul_step (n : ℤ) (x : linePower L m) (y : linePower L n) (l : L) :
    lineMul L m (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l)) =
      linePowerCast L (add_assoc m n 1) (lineStep L (m + n) (lineMul L m n (x ⊗ₜ y) ⊗ₜ l)) :=
  transport_step L (T := fun n => linePower L m ⊗[R] linePower L n)
    (T' := fun n => linePower L (m + n)) (stepRight L (linePower L m)) (stepShift L m)
    (startProduct L m) n (x ⊗ₜ y) l

theorem lineMul_cast {m m' n n' : ℤ} (h : m = m') (h' : n = n') (x : linePower L m)
    (y : linePower L n) : lineMul L m' n' (linePowerCast L h x ⊗ₜ linePowerCast L h' y) =
      linePowerCast L (congrArg₂ (· + ·) h h') (lineMul L m n (x ⊗ₜ y)) := by
  subst h h'
  rw [linePowerCast_self, linePowerCast_self, linePowerCast_self]

/-- Two families of maps out of `M ⊗ Lⁿ` with the same steps agree if they agree for `n = 0`. -/
private theorem ext_right {M : Type u} [AddCommGroup M] [Module R M] {T' : ℤ → Type*}
    [∀ n, AddCommGroup (T' n)] [∀ n, Module R (T' n)] (t' : ∀ n, T' n ⊗[R] L ≃ₗ[R] T' (n + 1))
    (g g' : ∀ n, M ⊗[R] linePower L n →ₗ[R] T' n)
    (h : ∀ n x y l, g (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l)) = t' n (g n (x ⊗ₜ y) ⊗ₜ l))
    (h' : ∀ n x y l, g' (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l)) = t' n (g' n (x ⊗ₜ y) ⊗ₜ l))
    (h₀ : ∀ x, g 0 (x ⊗ₜ (linePowerZero L).symm 1) = g' 0 (x ⊗ₜ (linePowerZero L).symm 1))
    (n : ℤ) : g n = g' n := by
  have hc (f : ∀ n, M ⊗[R] linePower L n →ₗ[R] T' n)
      (hf : ∀ n x y l, f (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l)) = t' n (f n (x ⊗ₜ y) ⊗ₜ l)) :
      Commutes L (stepRight L M) t' f := fun n z l => by
    have e : ((f (n + 1)).comp (stepRight L M n).toLinearMap) =
        (t' n).toLinearMap.comp ((f n).rTensor L) :=
      TensorProduct.ext_threefold fun x y l => hf n x y l
    exact LinearMap.congr_fun e (z ⊗ₜ l)
  refine (hc g h).ext (hc g' h') (TensorProduct.ext' fun x y => ?_) n
  have hy : y = (linePowerZero L y) • (linePowerZero L).symm (1 : R) := by
    apply (linePowerZero L).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hy, TensorProduct.tmul_smul, map_smul, map_smul, h₀]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The products of signed powers of a line are
associative. -/
theorem lineMul_assoc {a b : ℤ} (c : ℤ) (x : linePower L a) (y : linePower L b)
    (z : linePower L c) :
    linePowerCast L (add_assoc a b c) (lineMul L (a + b) c (lineMul L a b (x ⊗ₜ y) ⊗ₜ z)) =
      lineMul L a (b + c) (x ⊗ₜ lineMul L b c (y ⊗ₜ z)) := by
  let g : ∀ c, (linePower L a ⊗[R] linePower L b) ⊗[R] linePower L c →ₗ[R]
      linePower L (a + (b + c)) := fun c =>
    (linePowerCast L (add_assoc a b c)).toLinearMap.comp ((lineMul L (a + b) c).toLinearMap.comp
      ((lineMul L a b).toLinearMap.rTensor _))
  let g' : ∀ c, (linePower L a ⊗[R] linePower L b) ⊗[R] linePower L c →ₗ[R]
      linePower L (a + (b + c)) := fun c =>
    (lineMul L a (b + c)).toLinearMap.comp (((lineMul L b c).toLinearMap.lTensor _).comp
      (TensorProduct.assoc R _ _ _).toLinearMap)
  let t' : ∀ c, linePower L (a + (b + c)) ⊗[R] L ≃ₗ[R] linePower L (a + (b + (c + 1))) := fun c =>
    (lineStep L (a + (b + c))).trans (linePowerCast L (by ring))
  have hg : ∀ c w y l, g (c + 1) (w ⊗ₜ lineStep L c (y ⊗ₜ l)) = t' c (g c (w ⊗ₜ y) ⊗ₜ l) := by
    intro c w y l
    change linePowerCast L _ (lineMul L (a + b) (c + 1) (lineMul L a b w ⊗ₜ lineStep L c (y ⊗ₜ l))) =
      linePowerCast L _ (lineStep L _ (linePowerCast L _
        (lineMul L (a + b) c (lineMul L a b w ⊗ₜ y)) ⊗ₜ l))
    rw [lineMul_step, lineStep_cast, linePowerCast_trans, linePowerCast_trans]
  have hg' : ∀ c w y l, g' (c + 1) (w ⊗ₜ lineStep L c (y ⊗ₜ l)) = t' c (g' c (w ⊗ₜ y) ⊗ₜ l) := by
    intro c w y l
    have e : (g' (c + 1)).comp ((TensorProduct.mk R _ _).flip (lineStep L c (y ⊗ₜ l))) =
        (t' c).toLinearMap.comp (((TensorProduct.mk R _ _).flip l).comp ((g' c).comp
          ((TensorProduct.mk R _ _).flip y))) := TensorProduct.ext' fun x₁ x₂ => by
      change lineMul L a (b + (c + 1)) (x₁ ⊗ₜ lineMul L b (c + 1) (x₂ ⊗ₜ lineStep L c (y ⊗ₜ l))) =
        linePowerCast L _ (lineStep L _ (lineMul L a (b + c) (x₁ ⊗ₜ lineMul L b c (x₂ ⊗ₜ y)) ⊗ₜ l))
      rw [lineMul_step]
      have h := lineMul_cast (rfl : a = a) (add_assoc b c 1) x₁
        (lineStep L (b + c) (lineMul L b c (x₂ ⊗ₜ y) ⊗ₜ l))
      rw [linePowerCast_self] at h
      rw [h, lineMul_step, linePowerCast_trans]
    exact LinearMap.congr_fun e w
  have h := ext_right (L := L) t' g g' hg hg' (fun w => by
    have e : (g 0).comp ((TensorProduct.mk R _ _).flip ((linePowerZero L).symm 1)) =
        (g' 0).comp ((TensorProduct.mk R _ _).flip ((linePowerZero L).symm 1)) :=
      TensorProduct.ext' fun x₁ x₂ => by
        change linePowerCast L _ (lineMul L (a + b) 0 (lineMul L a b (x₁ ⊗ₜ x₂) ⊗ₜ
          (linePowerZero L).symm 1)) =
            lineMul L a (b + 0) (x₁ ⊗ₜ lineMul L b 0 (x₂ ⊗ₜ (linePowerZero L).symm 1))
        rw [lineMul_zero, lineMul_zero, one_smul, one_smul, linePowerCast_trans]
        have h := lineMul_cast (rfl : a = a) (add_zero b).symm x₁ x₂
        rw [linePowerCast_self] at h
        exact h.symm
    exact LinearMap.congr_fun e w) c
  exact LinearMap.congr_fun h ((x ⊗ₜ y) ⊗ₜ z)

/-- The product with a scalar in weight zero on the left. -/
theorem lineMul_zero_left (n : ℤ) (r : R) (y : linePower L n) :
    lineMul L 0 n ((linePowerZero L).symm r ⊗ₜ y) = linePowerCast L (zero_add n).symm (r • y) := by
  let g : ∀ n, linePower L 0 ⊗[R] linePower L n →ₗ[R] linePower L (0 + n) :=
    fun n => (lineMul L 0 n).toLinearMap
  let g' : ∀ n, linePower L 0 ⊗[R] linePower L n →ₗ[R] linePower L (0 + n) := fun n =>
    ((linePowerCast L (zero_add n).symm).toLinearMap.comp (TensorProduct.lid R _).toLinearMap).comp
      ((linePowerZero L).toLinearMap.rTensor _)
  have h := ext_right (L := L) (stepShift L 0) g g' (fun n x y l => lineMul_step n x y l)
    (fun n x y l => by
      change linePowerCast L _ (linePowerZero L x • lineStep L n (y ⊗ₜ l)) =
        linePowerCast L _ (lineStep L (0 + n) (linePowerCast L _ (linePowerZero L x • y) ⊗ₜ l))
      rw [lineStep_cast, linePowerCast_trans, ← TensorProduct.smul_tmul']
      exact congrArg _ (map_smul (lineStep L n) _ _).symm)
    (fun x => by
      refine (lineMul_zero x 1).trans ?_
      change _ = linePowerCast L _ (linePowerZero L x • (linePowerZero L).symm (1 : R))
      rw [one_smul]
      congr 1
      apply (linePowerZero L).injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]) n
  exact LinearMap.congr_fun h ((linePowerZero L).symm r ⊗ₜ y)

/-- The product respects the steps in the first factor. -/
theorem lineMul_step_left (n : ℤ) (x : linePower L m) (l : L) (y : linePower L n) :
    lineMul L (m + 1) n (lineStep L m (x ⊗ₜ l) ⊗ₜ y) =
      linePowerCast L (add_right_comm m n 1) (lineStep L (m + n) (lineMul L m n (x ⊗ₜ y) ⊗ₜ l)) := by
  let g : ∀ n, (linePower L m ⊗[R] L) ⊗[R] linePower L n →ₗ[R] linePower L (m + 1 + n) :=
    fun n => (lineMul L (m + 1) n).toLinearMap.comp ((lineStep L m).toLinearMap.rTensor _)
  let g' : ∀ n, (linePower L m ⊗[R] L) ⊗[R] linePower L n →ₗ[R] linePower L (m + 1 + n) := fun n =>
    ((linePowerCast L (add_right_comm m n 1)).toLinearMap.comp ((lineStep L (m + n)).toLinearMap.comp
      ((lineMul L m n).toLinearMap.rTensor L))).comp (TensorProduct.rightComm R _ _ _).toLinearMap
  have h := ext_right (L := L) (stepShift L (m + 1)) g g' (fun n x y l => lineMul_step n _ y l)
    (fun n w y l => by
      have e : (g' (n + 1)).comp ((TensorProduct.mk R _ _).flip (lineStep L n (y ⊗ₜ l))) =
          (stepShift L (m + 1) n).toLinearMap.comp (((TensorProduct.mk R _ _).flip l).comp
            ((g' n).comp ((TensorProduct.mk R _ _).flip y))) := TensorProduct.ext' fun x l' => by
        change linePowerCast L _ (lineStep L _ (lineMul L m (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l)) ⊗ₜ
          l')) = linePowerCast L _ (lineStep L _ (linePowerCast L _
            (lineStep L _ (lineMul L m n (x ⊗ₜ y) ⊗ₜ l')) ⊗ₜ l))
        rw [lineMul_step, lineStep_cast, lineStep_cast, linePowerCast_trans, linePowerCast_trans,
          lineStep_comm]
      exact LinearMap.congr_fun e w)
    (fun w => by
      have e : (g 0).comp ((TensorProduct.mk R _ _).flip ((linePowerZero L).symm 1)) =
          (g' 0).comp ((TensorProduct.mk R _ _).flip ((linePowerZero L).symm 1)) :=
        TensorProduct.ext' fun x l => by
          change lineMul L (m + 1) 0 (lineStep L m (x ⊗ₜ l) ⊗ₜ (linePowerZero L).symm 1) =
            linePowerCast L _ (lineStep L _ (lineMul L m 0 (x ⊗ₜ (linePowerZero L).symm 1) ⊗ₜ l))
          rw [lineMul_zero, lineMul_zero, one_smul, one_smul, lineStep_cast, linePowerCast_trans]
      exact LinearMap.congr_fun e w) n
  exact LinearMap.congr_fun h ((x ⊗ₜ l) ⊗ₜ y)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The products of signed powers of a line are
commutative, without signs. -/
theorem lineMul_comm (n : ℤ) (x : linePower L m) (y : linePower L n) :
    lineMul L m n (x ⊗ₜ y) = linePowerCast L (add_comm n m) (lineMul L n m (y ⊗ₜ x)) := by
  let g : ∀ n, linePower L m ⊗[R] linePower L n →ₗ[R] linePower L (m + n) :=
    fun n => (lineMul L m n).toLinearMap
  let g' : ∀ n, linePower L m ⊗[R] linePower L n →ₗ[R] linePower L (m + n) := fun n =>
    ((linePowerCast L (add_comm n m)).toLinearMap.comp (lineMul L n m).toLinearMap).comp
      (TensorProduct.comm R _ _).toLinearMap
  have h := ext_right (L := L) (stepShift L m) g g' (fun n x y l => lineMul_step n x y l)
    (fun n x y l => by
      change linePowerCast L _ (lineMul L (n + 1) m (lineStep L n (y ⊗ₜ l) ⊗ₜ x)) =
        linePowerCast L _ (lineStep L _ (linePowerCast L _ (lineMul L n m (y ⊗ₜ x)) ⊗ₜ l))
      rw [lineMul_step_left, lineStep_cast, linePowerCast_trans, linePowerCast_trans])
    (fun x => by
      change lineMul L m 0 (x ⊗ₜ (linePowerZero L).symm 1) =
        linePowerCast L _ (lineMul L 0 m ((linePowerZero L).symm 1 ⊗ₜ x))
      rw [lineMul_zero, lineMul_zero_left, linePowerCast_trans]) n
  exact LinearMap.congr_fun h (x ⊗ₜ y)

end Product

section Dual

variable (L : ModuleCat.{u} R) [Module.Invertible R L] (n : ℤ)

/-- The product of opposite powers of a line, with values in the ring. -/
def linePairing : linePower L (-n) ⊗[R] linePower L n ≃ₗ[R] R :=
  (lineMul L (-n) n).trans ((linePowerCast L (neg_add_cancel n)).trans (linePowerZero L))

/-- Paper: Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, p. 207. The duality
`L⁻ⁿ ≅ Hom(Lⁿ, R)`. -/
def lineDual : linePower L (-n) ≃ₗ[R] Module.Dual R (linePower L n) :=
  Module.Invertible.linearEquivDual (linePairing L n)

theorem lineDual_apply (x : linePower L (-n)) (y : linePower L n) :
    lineDual L n x y = linePairing L n (x ⊗ₜ y) := by rfl

theorem linePairing_apply (x : linePower L (-n)) (y : linePower L n) : linePairing L n (x ⊗ₜ y) =
    linePowerZero L (linePowerCast L (neg_add_cancel n) (lineMul L (-n) n (x ⊗ₜ y))) := by rfl

end Dual

section Map

variable {L L' L'' : ModuleCat.{u} R} [Module.Invertible R L] [Module.Invertible R L']
  [Module.Invertible R L'']

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The signed powers of an isomorphism of lines. -/
def lineMap (e : L ≃ₗ[R] L') (n : ℤ) : linePower L n ≃ₗ[R] linePower L' n :=
  transport L (T := fun n => linePower L n) (T' := fun n => linePower L' n) (lineStep L)
    (fun n => (TensorProduct.congr (.refl R _) e).trans (lineStep L' n))
    ((linePowerZero L).trans (linePowerZero L').symm) n

theorem lineMap_start (e : L ≃ₗ[R] L') :
    lineMap e 0 = (linePowerZero L).trans (linePowerZero L').symm := by
  rw [lineMap, transport_zero]

theorem lineMap_zero (e : L ≃ₗ[R] L') (r : R) :
    lineMap e 0 ((linePowerZero L).symm r) = (linePowerZero L').symm r := by
  rw [lineMap_start]
  rfl

theorem lineMap_step (e : L ≃ₗ[R] L') (n : ℤ) (x : linePower L n) (l : L) :
    lineMap e (n + 1) (lineStep L n (x ⊗ₜ l)) = lineStep L' n (lineMap e n x ⊗ₜ e l) :=
  transport_step L (T := fun n => linePower L n) (T' := fun n => linePower L' n) (lineStep L)
    (fun n => (TensorProduct.congr (.refl R _) e).trans (lineStep L' n))
    ((linePowerZero L).trans (linePowerZero L').symm) n x l

/-- In weight one the power of an isomorphism is the isomorphism. -/
theorem lineMap_one (e : L ≃ₗ[R] L') (x : linePower L 1) :
    linePowerOne L' (lineMap e 1 x) = e (linePowerOne L x) := by
  obtain ⟨l, rfl⟩ := (linePowerOne L).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  have h := lineMap_step e 0 ((linePowerZero L).symm 1) l
  have h' : (linePowerOne L).symm l = lineStep L 0 ((linePowerZero L).symm 1 ⊗ₜ l) := by
    rw [LinearEquiv.symm_apply_eq, lineStep_zero, one_smul]
  rw [h']
  refine (congrArg (linePowerOne L') h).trans ?_
  rw [lineMap_zero, lineStep_zero, one_smul]

theorem lineMap_cast (e : L ≃ₗ[R] L') {m n : ℤ} (h : m = n) (x : linePower L m) :
    lineMap e n (linePowerCast L h x) = linePowerCast L' h (lineMap e m x) := by
  subst h
  rw [linePowerCast_self, linePowerCast_self]

/-- The powers of an isomorphism respect products. -/
theorem lineMap_mul (e : L ≃ₗ[R] L') {m : ℤ} (n : ℤ) (x : linePower L m) (y : linePower L n) :
    lineMap e (m + n) (lineMul L m n (x ⊗ₜ y)) =
      lineMul L' m n (lineMap e m x ⊗ₜ lineMap e n y) := by
  let g : ∀ n, linePower L m ⊗[R] linePower L n →ₗ[R] linePower L' (m + n) := fun n =>
    (lineMap e (m + n)).toLinearMap.comp (lineMul L m n).toLinearMap
  let g' : ∀ n, linePower L m ⊗[R] linePower L n →ₗ[R] linePower L' (m + n) := fun n =>
    (lineMul L' m n).toLinearMap.comp
      (TensorProduct.map (lineMap e m).toLinearMap (lineMap e n).toLinearMap)
  have h := ext_right (L := L) (fun n => (TensorProduct.congr (.refl R _) e).trans (stepShift L' m n))
    g g'
    (fun n x y l => by
      change lineMap e _ (lineMul L m (n + 1) (x ⊗ₜ lineStep L n (y ⊗ₜ l))) =
        linePowerCast L' _ (lineStep L' _ (lineMap e _ (lineMul L m n (x ⊗ₜ y)) ⊗ₜ e l))
      rw [lineMul_step, lineMap_cast, lineMap_step])
    (fun n x y l => by
      change lineMul L' m (n + 1) (lineMap e m x ⊗ₜ lineMap e _ (lineStep L n (y ⊗ₜ l))) =
        linePowerCast L' _ (lineStep L' _ (lineMul L' m n (lineMap e m x ⊗ₜ lineMap e n y) ⊗ₜ e l))
      rw [lineMap_step, lineMul_step])
    (fun x => by
      change lineMap e _ (lineMul L m 0 (x ⊗ₜ (linePowerZero L).symm 1)) =
        lineMul L' m 0 (lineMap e m x ⊗ₜ lineMap e 0 ((linePowerZero L).symm 1))
      rw [lineMul_zero, lineMap_zero, lineMul_zero, one_smul, one_smul, lineMap_cast]) n
  exact LinearMap.congr_fun h (x ⊗ₜ y)

/-- The powers of an isomorphism respect the duality pairing. -/
theorem lineMap_pairing (e : L ≃ₗ[R] L') (n : ℤ) (x : linePower L (-n)) (y : linePower L n) :
    linePairing L' n (lineMap e (-n) x ⊗ₜ lineMap e n y) = linePairing L n (x ⊗ₜ y) := by
  rw [linePairing_apply, linePairing_apply, ← lineMap_mul, ← lineMap_cast,
    lineMap_start]
  rfl

private theorem ext_self {T' : ℤ → Type*} [∀ n, AddCommGroup (T' n)] [∀ n, Module R (T' n)]
    (t' : ∀ n, T' n ⊗[R] L ≃ₗ[R] T' (n + 1)) (g g' : ∀ n, linePower L n →ₗ[R] T' n)
    (h : Commutes L (lineStep L) t' g) (h' : Commutes L (lineStep L) t' g')
    (h₀ : g 0 = g' 0) (n : ℤ) (x : linePower L n) : g n x = g' n x :=
  LinearMap.congr_fun (h.ext h' h₀ n) x

theorem lineMap_refl (n : ℤ) (x : linePower L n) : lineMap (.refl R L) n x = x :=
  ext_self (L := L) (lineStep L) (fun n => (lineMap (.refl R L) n).toLinearMap)
    (fun _ => LinearMap.id) (fun n x l => lineMap_step _ n x l) (fun _ _ _ => rfl)
    (by rw [lineMap_start]; rfl) n x

theorem lineMap_trans (e : L ≃ₗ[R] L') (e' : L' ≃ₗ[R] L'') (n : ℤ) (x : linePower L n) :
    lineMap (e.trans e') n x = lineMap e' n (lineMap e n x) :=
  ext_self (L := L) (fun n => (TensorProduct.congr (.refl R _) (e.trans e')).trans (lineStep L'' n))
    (fun n => (lineMap (e.trans e') n).toLinearMap)
    (fun n => (lineMap e' n).toLinearMap.comp (lineMap e n).toLinearMap)
    (fun n x l => lineMap_step _ n x l)
    (fun n x l => (congrArg (lineMap e' (n + 1)) (lineMap_step e n x l)).trans
      (lineMap_step e' n (lineMap e n x) (e l)))
    (by rw [lineMap_start, lineMap_start, lineMap_start]; rfl) n x

end Map

end Masullo.ADIV.TateTwist
