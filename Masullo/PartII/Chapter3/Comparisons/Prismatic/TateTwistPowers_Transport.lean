module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Twist

/-!
# Families of modules indexed by the integers with a line as step

Complete, Definition II.3.8.1.1, pp. 206–207. The signed powers of a line `M` come with
isomorphisms `Mⁿ ⊗ M ≅ Mⁿ⁺¹`. Two families with such steps which agree in weight zero agree in all
weights, by exactly one family of isomorphisms compatible with the steps. In positive weights we
use the steps directly. In negative weights we cancel the factor `M`, which is possible since `M` is
invertible. No basis of `M` enters.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open scoped TensorProduct

section Cancel

variable {R : Type*} [CommRing R] {M P Q : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [Module.Invertible R M]

/-- The pairing of a line with its dual, with the line on the left. -/
def pairing (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    M ⊗[R] Module.Dual R M ≃ₗ[R] R :=
  (TensorProduct.comm R M (Module.Dual R M)).trans (Module.Invertible.linearEquiv R M)

theorem pairing_tmul (x : M) (f : Module.Dual R M) : pairing R M (x ⊗ₜ f) = f x := by rfl

/-- Two linear maps which agree after tensoring with a line agree. -/
theorem cancel_injective {f g : P →ₗ[R] Q} (h : f.rTensor M = g.rTensor M) : f = g :=
  (Module.Invertible.rTensorEquiv P Q (pairing R M)).injective h

/-- An isomorphism between the tensor products with a line comes from a unique isomorphism. -/
def cancelLine (e : P ⊗[R] M ≃ₗ[R] Q ⊗[R] M) : P ≃ₗ[R] Q :=
  let t := Module.Invertible.rTensorEquiv P Q (pairing R M)
  let t' := Module.Invertible.rTensorEquiv Q P (pairing R M)
  have h : (t.symm e.toLinearMap).rTensor M = e.toLinearMap := t.apply_symm_apply _
  have h' : (t'.symm e.symm.toLinearMap).rTensor M = e.symm.toLinearMap := t'.apply_symm_apply _
  .ofLinearMap (t.symm e.toLinearMap) (t'.symm e.symm.toLinearMap)
    (cancel_injective (M := M) (by
      rw [LinearMap.rTensor_comp, h, h', LinearMap.rTensor_id]
      exact e.comp_symm))
    (cancel_injective (M := M) (by
      rw [LinearMap.rTensor_comp, h, h', LinearMap.rTensor_id]
      exact e.symm_comp))

theorem cancelLine_rTensor (e : P ⊗[R] M ≃ₗ[R] Q ⊗[R] M) :
    (cancelLine e).toLinearMap.rTensor M = e.toLinearMap :=
  (Module.Invertible.rTensorEquiv P Q (pairing R M)).apply_symm_apply _

theorem cancelLine_tmul (e : P ⊗[R] M ≃ₗ[R] Q ⊗[R] M) (x : P) (m : M) :
    cancelLine e x ⊗ₜ[R] m = e (x ⊗ₜ m) :=
  LinearMap.congr_fun (cancelLine_rTensor e) (x ⊗ₜ m)

end Cancel

section Family

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
variable {T T' : ℤ → Type*} [∀ n, AddCommGroup (T n)] [∀ n, Module R (T n)]
  [∀ n, AddCommGroup (T' n)] [∀ n, Module R (T' n)]
variable (t : (n : ℤ) → T n ⊗[R] M ≃ₗ[R] T (n + 1)) (t' : (n : ℤ) → T' n ⊗[R] M ≃ₗ[R] T' (n + 1))

/-- A family of maps commutes with the steps. -/
@[expose] def Commutes (g : ∀ n, T n →ₗ[R] T' n) : Prop :=
  ∀ n (x : T n) (m : M), g (n + 1) (t n (x ⊗ₜ m)) = t' n (g n x ⊗ₜ m)

variable {M t t'} in
/-- Paper: Complete, Definition II.3.8.1.1, p. 207. A family of maps which commutes with the steps
is determined by its value in weight zero. -/
theorem Commutes.ext [Module.Invertible R M] {g g' : ∀ n, T n →ₗ[R] T' n}
    (h : Commutes M t t' g) (h' : Commutes M t t' g') (h₀ : g 0 = g' 0) (n : ℤ) : g n = g' n := by
  induction n using Int.induction_on with
  | zero => exact h₀
  | succ n ih =>
    have hc : (g (n + 1)).comp (t n).toLinearMap = (g' (n + 1)).comp (t n).toLinearMap :=
      TensorProduct.ext' fun x m => (h n x m).trans
        ((congrArg (fun f => t' n (f x ⊗ₜ m)) ih).trans (h' n x m).symm)
    exact LinearMap.ext fun y => by
      obtain ⟨z, rfl⟩ := (t n).surjective y
      exact LinearMap.congr_fun hc z
  | pred n ih =>
    have key : ∀ k : ℤ, g (k + 1) = g' (k + 1) → g k = g' k := fun k hk => by
      refine cancel_injective (M := M) (TensorProduct.ext' fun x m => (t' k).injective ?_)
      exact (h k x m).symm.trans ((LinearMap.congr_fun hk _).trans (h' k x m))
    have ih' : g (-(n : ℤ) - 1 + 1) = g' (-(n : ℤ) - 1 + 1) := by
      rw [Int.sub_add_cancel]
      exact ih
    exact key _ ih'

variable [Module.Invertible R M] (z : T 0 ≃ₗ[R] T' 0)

private def above : ∀ n : ℕ, T (Int.ofNat n) ≃ₗ[R] T' (Int.ofNat n)
  | 0 => z
  | n + 1 => (t (Int.ofNat n)).symm.trans
      ((TensorProduct.congr (above n) (.refl R M)).trans (t' (Int.ofNat n)))

private def below : ∀ n : ℕ, T (Int.negSucc n) ≃ₗ[R] T' (Int.negSucc n)
  | 0 => cancelLine ((t (Int.negSucc 0)).trans (.trans z (t' (Int.negSucc 0)).symm))
  | n + 1 => cancelLine ((t (Int.negSucc (n + 1))).trans
      (.trans (below n) (t' (Int.negSucc (n + 1))).symm))

/-- Paper: Complete, Definition II.3.8.1.1, p. 207. The isomorphisms of two families with the same
line as step which extend a given isomorphism in weight zero. -/
def transport : ∀ n : ℤ, T n ≃ₗ[R] T' n
  | .ofNat n => above M t t' z n
  | .negSucc n => below M t t' z n

theorem transport_zero : transport M t t' z 0 = z := by rfl

theorem transport_commutes : Commutes M t t' fun n => (transport M t t' z n).toLinearMap := by
  intro n x m
  match n with
  | .ofNat n =>
    change t' (Int.ofNat n) (TensorProduct.congr (above M t t' z n) (.refl R M)
      ((t (Int.ofNat n)).symm (t (Int.ofNat n) (x ⊗ₜ m)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  | .negSucc 0 =>
    have h := cancelLine_tmul ((t (Int.negSucc 0)).trans (.trans z (t' (Int.negSucc 0)).symm)) x m
    exact ((congrArg (t' (Int.negSucc 0)) h).trans ((t' (Int.negSucc 0)).apply_symm_apply _)).symm
  | .negSucc (n + 1) =>
    have h := cancelLine_tmul ((t (Int.negSucc (n + 1))).trans
      (.trans (below M t t' z n) (t' (Int.negSucc (n + 1))).symm)) x m
    exact ((congrArg (t' (Int.negSucc (n + 1))) h).trans
      ((t' (Int.negSucc (n + 1))).apply_symm_apply _)).symm

/-- The step of the isomorphisms, on pure tensors. -/
theorem transport_step (n : ℤ) (x : T n) (m : M) :
    transport M t t' z (n + 1) (t n (x ⊗ₜ m)) = t' n (transport M t t' z n x ⊗ₜ m) :=
  transport_commutes M t t' z n x m

end Family

end Masullo.ADIV.TateTwist
