module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Reduction

/-!
# RespectsProducts families of isomorphisms between powers of lines

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, pp. 206–207 (algebra). Let `M` be a line over `R`,
let `S` be an `R`-algebra and let `Λ` be a line over `S`. A family of isomorphisms `S ⊗ Mⁿ ≅ Λⁿ` for all
integers `n` is multiplicative if it respects the products `Mᵐ ⊗ Mⁿ ≅ Mᵐ⁺ⁿ` and `Λᵐ ⊗ Λⁿ ≅ Λᵐ⁺ⁿ`.

* Two multiplicative families differ by the powers `vⁿ` of exactly one unit `v` of `S`
  (`RespectsProducts.exists_unit`).
* A multiplicative family is determined by its member in weight `-1` (`RespectsProducts.ext_negOne`).
* It is the map of scalars in weight zero (`RespectsProducts.zero`).
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.ADIV.PrimeComparison Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u

section Scalar

variable {S : Type*} [CommRing S] {T L : Type*} [AddCommGroup T] [Module S T] [AddCommGroup L]
  [Module S L] [Module.Invertible S L]

/-- Two isomorphisms to a line differ by exactly one unit. -/
theorem existsUnique_unit (e e' : T ≃ₗ[S] L) : ∃! v : Sˣ, ∀ z, e' z = (v : S) • e z := by
  have hb := Module.Invertible.toModuleEnd_bijective S L
  let f : Module.End S L := (e.symm.trans e').toLinearMap
  let g : Module.End S L := (e'.symm.trans e).toLinearMap
  obtain ⟨a, ha⟩ := hb.surjective f
  obtain ⟨b, hb'⟩ := hb.surjective g
  have ha' (l : L) : a • l = e' (e.symm l) := LinearMap.congr_fun ha l
  have hb' (l : L) : b • l = e (e'.symm l) := LinearMap.congr_fun hb' l
  have hab : a * b = 1 := hb.injective (LinearMap.ext fun l => by
    change (a * b) • l = (1 : S) • l
    rw [mul_smul, hb', ha', LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, one_smul])
  refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, fun z => ?_, fun v hv => Units.ext ?_⟩
  · exact ((ha' (e z)).trans (congrArg e' (e.symm_apply_apply z))).symm
  · refine hb.injective (LinearMap.ext fun l => ?_)
    change (v : S) • l = a • l
    rw [ha', hv, LinearEquiv.apply_symm_apply]

end Scalar

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {M : ModuleCat.{u} R} [Module.Invertible R M] {Λ : ModuleCat.{u} S} [Module.Invertible S Λ]

variable (S M Λ) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (algebra). A family of isomorphisms `S ⊗ Mⁿ ≅ Λⁿ`, one
for every integer `n`. -/
@[expose] def PowerFamily : Type u := ∀ n : ℤ, S ⊗[R] linePower M n ≃ₗ[S] linePower Λ n

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (algebra). The family respects the products
`Mᵐ ⊗ Mⁿ ≅ Mᵐ⁺ⁿ` and `Λᵐ ⊗ Λⁿ ≅ Λᵐ⁺ⁿ`. -/
@[expose] def RespectsProducts (Φ : PowerFamily S M Λ) : Prop :=
  ∀ (m n : ℤ) (x : linePower M m) (y : linePower M n),
    Φ (m + n) (1 ⊗ₜ lineMul M m n (x ⊗ₜ y)) = lineMul Λ m n (Φ m (1 ⊗ₜ x) ⊗ₜ Φ n (1 ⊗ₜ y))

/-- Linear maps out of an extension of scalars agree if they agree on the original module. -/
theorem extension_ext {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    {f f' : S ⊗[R] V →ₗ[S] W} (h : ∀ y, f (1 ⊗ₜ y) = f' (1 ⊗ₜ y)) : f = f' :=
  LinearMap.ext fun z => by
    induction z with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a y =>
      have e : a ⊗ₜ[R] y = a • ((1 : S) ⊗ₜ[R] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, h]

/-- A family respects equalities of weights. -/
theorem PowerFamily.cast (Φ : PowerFamily S M Λ) {m n : ℤ} (h : m = n) (c : S) (x : linePower M m) :
    Φ n (c ⊗ₜ linePowerCast M h x) = linePowerCast Λ h (Φ m (c ⊗ₜ x)) := by
  subst h
  rw [linePowerCast_self, linePowerCast_self]

/-- A multiplicative family respects products with coefficients. -/
theorem RespectsProducts.mul {Φ : PowerFamily S M Λ} (h : RespectsProducts Φ) (m n : ℤ) (c d : S)
    (x : linePower M m) (y : linePower M n) :
    Φ (m + n) ((c * d) ⊗ₜ lineMul M m n (x ⊗ₜ y)) = lineMul Λ m n (Φ m (c ⊗ₜ x) ⊗ₜ Φ n (d ⊗ₜ y)) := by
  have e {V : Type u} [AddCommGroup V] [Module R V] (a : S) (v : V) :
      a ⊗ₜ[R] v = a • ((1 : S) ⊗ₜ[R] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e (c * d), e c, e d, map_smul, map_smul, map_smul, h, TensorProduct.smul_tmul_smul, map_smul]

/-- The unit by which two families differ in one weight is multiplicative in the weight. -/
private theorem unit_mul {Φ Ψ : PowerFamily S M Λ} (hΦ : RespectsProducts Φ) (hΨ : RespectsProducts Ψ)
    {v : ℤ → Sˣ} (hv : ∀ n z, Ψ n z = (v n : S) • Φ n z) (m n : ℤ) : v (m + n) = v m * v n := by
  have hi := linePower_invertible Λ (m + n)
  refine Units.ext ((Module.Invertible.toModuleEnd_bijective S (linePower Λ (m + n))).injective ?_)
  let μ := lineMul Λ m n
  let B (a : S) : (S ⊗[R] linePower M m) →ₗ[S] (S ⊗[R] linePower M n) →ₗ[S] linePower Λ (m + n) :=
    a • ((TensorProduct.mk S _ _).compr₂ μ.toLinearMap).compl₁₂ (Φ m).toLinearMap (Φ n).toLinearMap
  have hB : B (v (m + n)) = B (v m * v n) := by
    refine extension_ext fun x => extension_ext fun y => ?_
    change (v (m + n) : S) • μ (Φ m (1 ⊗ₜ x) ⊗ₜ Φ n (1 ⊗ₜ y)) =
      ((v m : S) * v n) • μ (Φ m (1 ⊗ₜ x) ⊗ₜ Φ n (1 ⊗ₜ y))
    rw [← hΦ m n x y, ← hv, hΨ m n x y, hv, hv, TensorProduct.smul_tmul_smul, map_smul, hΦ m n x y]
  refine LinearMap.ext fun l => ?_
  obtain ⟨t, rfl⟩ := μ.surjective l
  change (v (m + n) : S) • μ t = ((v m : S) * v n) • μ t
  induction t with
  | add a b ha hb => rw [map_add, smul_add, smul_add, ha, hb]
  | tmul a b =>
    obtain ⟨a, rfl⟩ := (Φ m).surjective a
    obtain ⟨b, rfl⟩ := (Φ n).surjective b
    exact LinearMap.congr_fun (LinearMap.congr_fun hB a) b

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (algebra). Two multiplicative families differ by the powers
of exactly one unit. -/
theorem RespectsProducts.exists_unit {Φ Ψ : PowerFamily S M Λ} (hΦ : RespectsProducts Φ)
    (hΨ : RespectsProducts Ψ) : ∃! v : Sˣ, ∀ n z, Ψ n z = ((v ^ n : Sˣ) : S) • Φ n z := by
  have hi (n : ℤ) := linePower_invertible Λ n
  choose v hv hu using fun n => existsUnique_unit (Φ n) (Ψ n)
  let w : Multiplicative ℤ →* Sˣ := MonoidHom.mk' (fun n => v n.toAdd) fun m n =>
    unit_mul hΦ hΨ hv m.toAdd n.toAdd
  have hw (n : ℤ) : v n = v 1 ^ n := by
    have := map_zpow w (Multiplicative.ofAdd 1) n
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at this
    exact this
  refine ⟨v 1, fun n z => hw n ▸ hv n z, fun v' h => hu 1 v' fun z => ?_⟩
  exact (h 1 z).trans (congrArg (fun a : Sˣ => (a : S) • Φ 1 z) (zpow_one v'))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (algebra). A multiplicative family is determined by its
member in weight `-1`. -/
theorem RespectsProducts.ext_negOne {Φ Ψ : PowerFamily S M Λ} (hΦ : RespectsProducts Φ)
    (hΨ : RespectsProducts Ψ) (h : ∀ x, Ψ (-1) (1 ⊗ₜ x) = Φ (-1) (1 ⊗ₜ x)) : Ψ = Φ := by
  have := linePower_invertible Λ (-1)
  obtain ⟨v, hv, -⟩ := hΦ.exists_unit hΨ
  have h' : (Ψ (-1)).toLinearMap = (Φ (-1)).toLinearMap := extension_ext h
  have h₁ : v ^ (-1 : ℤ) = 1 := (existsUnique_unit (Φ (-1)) (Ψ (-1))).unique (hv (-1)) fun z =>
    (LinearMap.congr_fun h' z).trans (one_smul S _).symm
  have h₂ : v = 1 := by rwa [zpow_neg_one, inv_eq_one] at h₁
  refine funext fun n => LinearEquiv.ext fun z => (hv n z).trans ?_
  rw [h₂, one_zpow, Units.val_one, one_smul]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (algebra). In weight zero every multiplicative family is
the map of scalars. -/
theorem RespectsProducts.zero {Φ : PowerFamily S M Λ} (h : RespectsProducts Φ) (c : S) (r : R) :
    Φ 0 (c ⊗ₜ (linePowerZero M).symm r) = (linePowerZero Λ).symm (r • c) := by
  let e : S ⊗[R] linePower M 0 ≃ₗ[S] linePower Λ 0 := ((linePowerZero M).baseChange R S _ _).trans
    ((TensorProduct.AlgebraTensorModule.rid R S S).trans (linePowerZero Λ).symm)
  have := linePower_invertible Λ 0
  obtain ⟨v, hv, -⟩ := existsUnique_unit e (Φ 0)
  have he (c : S) (r : R) : e (c ⊗ₜ (linePowerZero M).symm r) = (linePowerZero Λ).symm (r • c) := by
    rfl
  let s : linePower Λ 0 := (linePowerZero Λ).symm 1
  have h₁ : Φ 0 (1 ⊗ₜ (linePowerZero M).symm 1) = (linePowerZero Λ).symm (v : S) := by
    rw [hv, he, one_smul, ← map_smul, smul_eq_mul, mul_one]
  have h₂ := h 0 0 ((linePowerZero M).symm 1) ((linePowerZero M).symm 1)
  have h₃ : (v : S) = v * v := by
    rw [lineMul_zero, h₁, lineMul_zero, one_smul, Φ.cast, h₁, ← map_smul, smul_eq_mul] at h₂
    exact (linePowerZero Λ).symm.injective ((linePowerCast Λ _).injective h₂)
  have h₄ : (v : S) = 1 := (v.isUnit.mul_left_cancel ((mul_one (v : S)).trans h₃)).symm
  rw [hv, he, h₄, one_smul]

end Masullo.ADIV.TateTwist
