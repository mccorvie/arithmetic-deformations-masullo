module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Localizing finite multilinear operations

Clear a denominator in each slot independently. Injectivity on the original
modules makes the evaluation formula independent of the chosen representatives.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open LocalizedModule Function

variable {R : Type} [CommRing R] (S : Submonoid R) {r : ℕ}
  {M : Fin r → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  {N : Type} [AddCommGroup N] [Module R N]

section
variable (f : (Π i, M i) →ₘₗ[R] N)

private theorem clear (x : ∀ i, LocalizedModule S (M i)) :
    ∃ (s : Fin r → S) (u : ∀ i, M i), ∀ i, (s i : R) • x i = mkLinearMap S (M i) (u i) := by
  choose a ha using fun i ↦ IsLocalizedModule.surj S (mkLinearMap S (M i)) (x i)
  exact ⟨fun i ↦ (a i).2, fun i ↦ (a i).1, ha⟩

private theorem clear_two (x y : LocalizedModule S N) :
    ∃ (s : S) (u v : N), (s : R) • x = mkLinearMap S N u ∧ (s : R) • y = mkLinearMap S N v := by
  obtain ⟨⟨u,s⟩,hs⟩ := IsLocalizedModule.surj S (mkLinearMap S N) x
  obtain ⟨⟨v,t⟩,ht⟩ := IsLocalizedModule.surj S (mkLinearMap S N) y
  refine ⟨s*t, (t : R) • u, (s : R) • v, ?_, ?_⟩
  · rw [mul_comm, Submonoid.coe_mul, mul_smul, map_smul]
    exact congrArg ((t : R) • ·) hs
  · rw [Submonoid.coe_mul, mul_smul, map_smul]
    exact congrArg ((s : R) • ·) ht

private theorem update_at {x : ∀ i, LocalizedModule S (M i)} {s : Fin r → S} {u : ∀ i, M i}
    (hx : ∀ i, (s i : R) • x i = mkLinearMap S (M i) (u i)) (i : Fin r)
    {t : S} {y : LocalizedModule S (M i)} {v : M i} (hy : (t : R) • y = mkLinearMap S (M i) v) :
    ∀ j, (update s i t j : R) • update x i y j = mkLinearMap S (M j) (update u i v j) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [update_self] using hy
  · simpa only [update_of_ne h] using hx j

private theorem smul_all (s : Fin r → S) (u : ∀ i, M i) :
    f (fun i ↦ (s i : R) • u i) = ((∏ i, s i : S) : R) • f u := by
  rw [f.map_smul_univ (fun i ↦ (s i : R))]
  exact congrArg (· • f u) (map_prod S.subtype s Finset.univ).symm

private theorem value_exists (h : ∀ i, Injective (mkLinearMap S (M i)))
    (x : ∀ i, LocalizedModule S (M i)) :
    ∃ y : LocalizedModule S N, ∀ (s : Fin r → S) (u : ∀ i, M i),
      (∀ i, (s i : R) • x i = mkLinearMap S (M i) (u i)) → ((∏ i, s i : S) : R) • y = mkLinearMap S N (f u) := by
  obtain ⟨t,v,ht⟩ := clear S x
  let y := IsLocalizedModule.mk' (mkLinearMap S N) (f v) (∏ i, t i)
  have hy : ((∏ i, t i : S) : R) • y = mkLinearMap S N (f v) :=
    IsLocalizedModule.mk'_cancel' (mkLinearMap S N) (f v) (∏ i, t i)
  refine ⟨y, fun s u hs ↦ ?_⟩
  have e : (fun i ↦ (s i : R) • v i) = fun i ↦ (t i : R) • u i := by
    funext i
    apply h i
    rw [map_smul, map_smul, ← hs, ← ht, smul_comm]
  apply IsLocalizedModule.smul_injective (mkLinearMap S N) (∏ i, t i)
  dsimp only [Submonoid.smul_def]
  rw [smul_comm, hy, ← map_smul (mkLinearMap S N), ← map_smul (mkLinearMap S N),
    ← smul_all S f, ← smul_all S f, e]

private def value (h : ∀ i, Injective (mkLinearMap S (M i))) (x : ∀ i, LocalizedModule S (M i)) :=
  (value_exists S f h x).choose

private theorem value_spec (h : ∀ i, Injective (mkLinearMap S (M i))) {x : ∀ i, LocalizedModule S (M i)}
    {s : Fin r → S} {u : ∀ i, M i} (hx : ∀ i, (s i : R) • x i = mkLinearMap S (M i) (u i)) :
    ((∏ i, s i : S) : R) • value S f h x = mkLinearMap S N (f u) :=
  (value_exists S f h x).choose_spec s u hx

private def extend (h : ∀ i, Injective (mkLinearMap S (M i))) :
    (Π i, LocalizedModule S (M i)) →ₘₗ[R] LocalizedModule S N :=
  MultilinearMap.mk' (value S f h) (by
    intro x i y z
    obtain ⟨s,u,hs⟩ := clear S x
    obtain ⟨t,v,w,hv,hw⟩ := clear_two S y z
    have hvw : (t : R) • (y+z) = mkLinearMap S (M i) (v+w) := by rw [smul_add, hv, hw, map_add]
    apply IsLocalizedModule.smul_injective (mkLinearMap S N) (∏ j, update s i t j)
    dsimp only [Submonoid.smul_def]
    rw [smul_add, value_spec S f h (update_at S hs i hvw),
      value_spec S f h (update_at S hs i hv), value_spec S f h (update_at S hs i hw),
      f.map_update_add, map_add]) (by
    intro x i c y
    obtain ⟨s,u,hs⟩ := clear S x
    obtain ⟨t,v,_,hv,_⟩ := clear_two S y y
    have hc : (t : R) • (c • y) = mkLinearMap S (M i) (c • v) := by rw [smul_comm, hv, map_smul]
    apply IsLocalizedModule.smul_injective (mkLinearMap S N) (∏ j, update s i t j)
    dsimp only [Submonoid.smul_def, RingHom.id_apply]
    rw [smul_comm _ c, value_spec S f h (update_at S hs i hc),
      value_spec S f h (update_at S hs i hv), f.map_update_smul, map_smul]
    rfl)

/-- Extension to localized inputs, linear also in the operation. -/
def localizeMultilinear (h : ∀ i, Injective (mkLinearMap S (M i))) :
    ((Π i, M i) →ₘₗ[R] N) →ₗ[R] ((Π i, LocalizedModule S (M i)) →ₘₗ[R] LocalizedModule S N) where
  toFun g := extend S g h
  map_add' g k := by
    apply MultilinearMap.ext
    intro x
    obtain ⟨s,u,hs⟩ := clear S x
    change value S (g+k) h x = value S g h x + value S k h x
    apply IsLocalizedModule.smul_injective (mkLinearMap S N) (∏ i, s i)
    dsimp only [Submonoid.smul_def]
    rw [smul_add, value_spec S _ h hs, value_spec S _ h hs, value_spec S _ h hs, add_apply, map_add]
  map_smul' c g := by
    apply MultilinearMap.ext
    intro x
    obtain ⟨s,u,hs⟩ := clear S x
    change value S (c • g) h x = c • value S g h x
    apply IsLocalizedModule.smul_injective (mkLinearMap S N) (∏ i, s i)
    dsimp only [Submonoid.smul_def]
    rw [smul_comm _ c, value_spec S _ h hs, value_spec S _ h hs, smul_apply, map_smul]

theorem localizeMultilinear_apply (h : ∀ i, Injective (mkLinearMap S (M i))) (u : ∀ i, M i) :
    localizeMultilinear S h f (fun i ↦ mkLinearMap S (M i) (u i)) = mkLinearMap S N (f u) := by
  have e := value_spec S f h (x := fun i ↦ mkLinearMap S (M i) (u i)) (s := fun _ ↦ 1) (u := u)
    (fun i ↦ one_smul R _)
  rw [Finset.prod_const_one, Submonoid.coe_one, one_smul] at e
  exact e

end
end Masullo.Complete.EInfinity.BEDecalage
