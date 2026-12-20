module

public import Masullo.PartIV.Chapter2.StrataGrassmannian
public import Masullo.PartIV.Chapter2.FamilyCoefficients
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartIV.Chapter2.BoundedFormalStack_Imports

/-! Complete IV.2.4.4. A quotient presentation is specified on the free charts
before stackification. The map on objects is onto and induces bijections on arrows
over every nilpotent test. Descent allows projectives without a chosen basis. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII CategoryTheory AlgebraicGeometry
open scoped Matrix TensorProduct

universe u

open scoped Polynomial
local notation "Mat" R:max r:max => Matrix (Fin r) (Fin r) R
local notation "GLr" R:max r:max => GL (Fin r) R

section Contraction
variable {D U : Type u} [CommRing D] [CommRing U] [Algebra D U] {r : ℕ}

/-- Paper: Complete (IV.2.4.4.1), p. 420. Both integral maps after clearing
poles. The two inclusions are equivalent to integrality of t^N C and t^N C⁻¹. -/
@[expose] def adicBound (t : D) (N : ℕ) (C : GLr U r) : Prop :=
  ∃ A B : Mat D r, A.map (algebraMap D U) = (algebraMap D U t)^N • C.val ∧
    B.map (algebraMap D U) = (algebraMap D U t)^N • (C⁻¹).val

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Kernel K_n. -/
@[expose] def inJetKernel (h : D) (n : ℕ) (g : GLr D r) : Prop :=
  ∀ i j, h^n ∣ (g.val - 1) i j

private theorem adic_conjugation_integral (h t : D) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (A B M : Mat D r)
    (hA : A.map (algebraMap D U) = (algebraMap D U t)^N • C.val)
    (hB : B.map (algebraMap D U) = (algebraMap D U t)^N • (C⁻¹).val) :
    let f := algebraMap D U
    f (h^n * t^(n-2*N)) • (A * M * B).map f =
      C.val * (f ((h*t)^n) • M.map f) * (C⁻¹).val := by
  intro f
  rw [Matrix.map_mul, Matrix.map_mul, hA, hB, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  congr 1
  dsimp only [f]
  rw [map_mul, map_pow, map_pow, mul_assoc _ (_ ^ N) _, ← pow_add, ← two_mul,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le, mul_pow, map_mul, map_pow, map_pow]

/-- Paper: Complete (IV.2.4.4.2), p. 421. Frobenius followed by conjugation. -/
@[expose] def conjugateFrob (φ : D →+* D) (C : GLr U r) (g : GLr D r) : GLr U r :=
  C * Matrix.GeneralLinearGroup.map ((algebraMap D U).comp φ) g * C⁻¹

/-- Paper: Complete (IV.2.4.4.2), p. 421. The two matrix inclusions. The smaller
ideal is retained so that the loss of exactly two pole bounds is visible. -/
theorem adic_contraction (φ : D →+* D) (h t : D) (I : Ideal D)
    (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I) (N n a : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (g : GLr D r)
    (hg : ∀ i j, (g.val - 1) i j ∈ Ideal.span {h^n} * I^a) :
    let J := Ideal.span {h^n * t^(n-2*N)} * I^a
    (∀ i j, ((conjugateFrob φ C g).val - 1) i j ∈ (algebraMap D U) '' (J : Set D)) ∧
      J ≤ Ideal.span {h^n} * I^(a+1) := by
  constructor
  · obtain ⟨A, B, hA, hB⟩ := hc
    let f := algebraMap D U
    have he : ∀ i j, ∃ z ∈ I^a, (h*t)^n * z = φ ((g.val - 1) i j) := by
      intro i j
      obtain ⟨z, hz, hz'⟩ := Ideal.mem_span_singleton_mul.mp (hg i j)
      refine ⟨φ z, ?_, ?_⟩
      · have hm := Ideal.mem_map_of_mem φ hz
        rw [Ideal.map_pow] at hm
        exact (Ideal.pow_right_mono hi a) hm
      · rw [← hz', map_mul, map_pow, hf]
    choose z hz hz' using he
    let M : Mat D r := Matrix.of z
    have hM : f ((h*t)^n) • M.map f = (Matrix.GeneralLinearGroup.map (f.comp φ) g).val - 1 := by
      have hmap : f ((h*t)^n) • M.map f = (g.val - 1).map (f.comp φ) := by
        ext i j
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply,
          ← map_mul, RingHom.comp_apply]
        exact congrArg f (hz' i j)
      rw [hmap, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    have hm := adic_conjugation_integral h t N n hn C A B M hA hB
    dsimp only at hm
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv] at hm
    intro i j
    refine ⟨h^n * t^(n-2*N) * (A*M*B) i j, Ideal.mem_span_singleton_mul.mpr
      ⟨(A*M*B) i j, ?_, rfl⟩, ?_⟩
    · rw [Matrix.mul_apply]
      apply Ideal.sum_mem
      intro k _
      apply Ideal.mul_mem_right
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (hz l k))
    · rw [map_mul]
      exact congrArg (fun X : Mat U r => X i j) hm
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    rw [mul_assoc, pow_succ']
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_, Ideal.mul_mem_mul (I.pow_mem_of_mem ht _ (Nat.sub_pos_of_lt hn)) hz, rfl⟩

section AdicMatrixLifts
private theorem adic_eq_of_mem_powers (I : Ideal D) [IsAdicComplete I D] {x y : D}
    (hxy : ∀ m, x - y ∈ I ^ m) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact hxy m

private theorem adic_matrix_limit (I : Ideal D) [IsAdicComplete I D] (p : ℕ → Mat D r)
    (hp : ∀ m i j, (p (m+1) - p m) i j ∈ I ^ m) :
    ∃ L : Mat D r, ∀ m i j, (L - p m) i j ∈ I ^ m := by
  have hc (i j) : ∀ {m n}, m ≤ n → p m i j ≡ p n i j
      [SMOD I ^ m • (⊤ : Submodule D D)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel (p m i j) (p n i j) (p (n+1) i j)]
      exact Ideal.add_mem _ ih ((Ideal.pow_le_pow_right hmn)
        (by rw [← neg_sub]; exact (I^n).neg_mem (hp n i j)))
  choose L hL using fun i j => IsPrecomplete.prec
    (inferInstance : IsPrecomplete I D) (hc i j)
  refine ⟨Matrix.of L, fun m i j => ?_⟩
  have h := hL i j m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rw [Matrix.sub_apply, Matrix.of_apply, ← neg_sub]
  exact (I^m).neg_mem h

private theorem adic_matrix_map_powers (I : Ideal D) (φ : D →+* D) (hi : I.map φ ≤ I)
    {a : ℕ} {x : D} (hx : x ∈ I ^ a) : φ x ∈ I ^ a := by
  have h := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hi a h

private theorem adic_matrix_mul_mem (J : Ideal D) {A : Mat D r}
    (hA : ∀ i j, A i j ∈ J) (B : Mat D r) :
    (∀ i j, (A * B) i j ∈ J) ∧ ∀ i j, (B * A) i j ∈ J := by
  constructor <;> intro i j <;> rw [Matrix.mul_apply] <;> apply Ideal.sum_mem <;> intro k _
  · exact Ideal.mul_mem_right _ _ (hA i k)
  · exact Ideal.mul_mem_left _ _ (hA k j)

private theorem adic_matrix_unit (I : Ideal D) [IsAdicComplete I D] (h : D) (hh : h ∈ I)
    (n : ℕ) (hn : 0 < n) (Z : Mat D r) : IsUnit (1 + h^n • Z) := by
  let q := Ideal.Quotient.mk I
  let M : Mat D r := 1 + h^n • Z
  have hq : q (h^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (I.pow_mem_of_mem hh _ hn)
  have hM : M.map q = 1 := by
    dsimp only [M]
    rw [Matrix.map_add _ (map_add q), Matrix.map_one _ (map_zero q) (map_one q),
      Matrix.map_smulₛₗ q q _ (fun _ => map_mul q _ _), hq, zero_smul, add_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (M.det - 1) = 0
  rw [map_sub, map_one, RingHom.map_det]
  change (M.map q).det - 1 = 0
  rw [hM, Matrix.det_one, sub_self]

private theorem adic_smul_difference {J : Ideal D} {X Y : Mat D r} (s : D)
    (hXY : ∀ i j, (X-Y) i j ∈ J) :
    ∀ i j, ((1 + s • X) - (1 + s • Y)) i j ∈ Ideal.span {s} * J := by
  rw [add_sub_add_left_eq_sub, ← smul_sub]
  intro i j
  exact Ideal.mem_span_singleton_mul.mpr ⟨_, hXY i j, rfl⟩

private theorem adic_affine_contraction (φ : D →+* D) (t : D) (I : Ideal D)
    (ht : t ∈ I) (hi : I.map φ ≤ I) (N n : ℕ) (hn : 2*N < n)
    (u A B V : Mat D r) :
    let F := fun Z : Mat D r => V + t^(n-2*N) • (u * (A * Z.map φ * B))
    ∀ a X Y, (∀ i j, (X-Y) i j ∈ I^a) → ∀ i j, (F X - F Y) i j ∈ I^(a+1) := by
  intro F a X Y hXY
  dsimp only [F]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mul_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub, ← Matrix.map_sub _ (map_sub φ)]
  have hm : ∀ i j, ((X-Y).map φ) i j ∈ I^a :=
    fun i j => adic_matrix_map_powers I φ hi (hXY i j)
  have hA := (adic_matrix_mul_mem _ hm A).2
  have hB := (adic_matrix_mul_mem _ hA B).1
  have hu := (adic_matrix_mul_mem _ hB u).2
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, pow_succ']
  exact Ideal.mul_mem_mul (I.pow_mem_of_mem ht _ (Nat.sub_pos_of_lt hn)) (hu i j)

private theorem adic_affine_iterate (I : Ideal D) [IsAdicComplete I D] (F : Mat D r → Mat D r)
    (hF : ∀ a X Y, (∀ i j, (X-Y) i j ∈ I^a) → ∀ i j, (F X - F Y) i j ∈ I^(a+1)) :
    ∃ (p : ℕ → Mat D r) (L : Mat D r), p 0 = 0 ∧ (∀ m, p (m+1) = F (p m)) ∧
      F L = L ∧ ∀ m i j, (L - p m) i j ∈ I^m := by
  let p : ℕ → Mat D r := fun m => F^[m] 0
  have hstep (m : ℕ) : p (m+1) = F (p m) := Function.iterate_succ_apply' F m 0
  have hp (m : ℕ) : ∀ i j, (p (m+1) - p m) i j ∈ I^m := by
    induction m with
    | zero => intro i j; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m hm =>
      rw [hstep (m+1)]
      simpa only [← hstep] using hF m _ _ hm
  obtain ⟨L, hL⟩ := adic_matrix_limit I p hp
  refine ⟨p, L, rfl, hstep, ?_, hL⟩
  ext i j
  apply adic_eq_of_mem_powers I
  intro m
  have h := hF m L (p m) (hL m) i j
  rw [← hstep] at h
  exact Ideal.pow_le_pow_right (Nat.le_succ m)
    (by rw [← Matrix.sub_apply, ← sub_sub_sub_cancel_right (F L) L (p (m+1)),
      Matrix.sub_apply]; exact Ideal.sub_mem _ h (hL (m+1) i j))

private theorem adic_integral_iteration (φ : D →+* D) (h t : D) (I : Ideal D)
    [IsAdicComplete I D] (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    (N n : ℕ) (hn : 2*N < n) (C : GLr U r) (hc : adicBound t N C)
    (u : GLr D r) (hu : inJetKernel h n u) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    ∃ (p : ℕ → GLr D r) (g : GLr D r), p 0 = 1 ∧ inJetKernel h n g ∧
      i g = i u * conjugateFrob φ C g ∧
      (∀ m, inJetKernel h n (p m) ∧ i (p (m+1)) = i u * conjugateFrob φ C (p m)) ∧
      ∀ m a b, (g.val - (p m).val) a b ∈ Ideal.span {h^n} * I^m := by
  classical
  intro i
  obtain ⟨A, B, hA, hB⟩ := hc
  choose v hv using hu
  let V : Mat D r := Matrix.of v
  have huv : u.val = 1 + h^n • V := by
    ext a b
    have e := hv a b
    rw [Matrix.sub_apply, sub_eq_iff_eq_add, add_comm] at e
    exact e
  let F := fun Z : Mat D r => V + t^(n-2*N) • (u.val * (A * Z.map φ * B))
  obtain ⟨p, L, hp0, hp, hL, hlim⟩ :=
    adic_affine_iterate I F (adic_affine_contraction φ t I ht hi N n hn u.val A B V)
  let G (Z : Mat D r) : GLr D r := (adic_matrix_unit I h hh n (Nat.zero_lt_of_lt hn) Z).unit
  have hG (Z : Mat D r) : (G Z).val = 1 + h^n • Z := IsUnit.unit_spec _
  have hker (Z : Mat D r) : inJetKernel h n (G Z) := by
    intro a b
    rw [hG, add_sub_cancel_left]
    exact ⟨Z a b, rfl⟩
  have heq (Z : Mat D r) : i (G (F Z)) = i u * conjugateFrob φ C (G Z) := by
    apply Units.ext
    let f := algebraMap D U
    change (G (F Z)).val.map f = u.val.map f *
      (C.val * (G Z).val.map (f.comp φ) * (C⁻¹).val)
    have hφ : (G Z).val.map (f.comp φ) = 1 + f ((h*t)^n) • (Z.map φ).map f := by
      rw [hG, Matrix.map_add _ (map_add (f.comp φ)),
        Matrix.map_one _ (map_zero (f.comp φ)) (map_one (f.comp φ)),
        Matrix.map_smulₛₗ (f.comp φ) (f.comp φ) _ (fun _ => map_mul _ _ _),
        RingHom.comp_apply, map_pow φ, hf, Matrix.map_map]
      rfl
    rw [hG, hφ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv,
      Matrix.mul_add, Matrix.mul_one,
      ← adic_conjugation_integral h t N n hn C A B (Z.map φ) hA hB]
    dsimp only [F]
    rw [smul_add, ← add_assoc, ← huv, smul_smul, ← Matrix.mul_smul,
      ← Matrix.map_smulₛₗ f f _ (fun _ => map_mul f _ _), ← Matrix.map_mul,
      Matrix.map_add _ (map_add f)]
  refine ⟨G ∘ p, G L, ?_, hker L, by simpa only [hL] using heq L, ?_, ?_⟩
  · apply Units.ext
    rw [Function.comp_apply, hp0, hG, smul_zero, add_zero]
    rfl
  · intro m
    exact ⟨hker _, by rw [Function.comp_apply, Function.comp_apply, hp]; exact heq _⟩
  · intro m
    simp only [Function.comp_apply, hG]
    exact adic_smul_difference _ (hlim m)
end AdicMatrixLifts

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The successive partial
products, recursively u times the conjugate Frobenius of the previous product,
converge I-adically to the solution. -/
theorem adic_infinite_product (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (u : GLr D r) (hu : inJetKernel h n u) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    ∃ (p : ℕ → GLr D r) (g : GLr D r), p 0 = 1 ∧ inJetKernel h n g ∧
      i g = i u * conjugateFrob φ C g ∧
      (∀ m, inJetKernel h n (p m) ∧ i (p (m+1)) = i u * conjugateFrob φ C (p m)) ∧
      ∀ m a b, (g.val - (p m).val) a b ∈ Ideal.span {h^n} * I^m := by
  exact adic_integral_iteration φ h t I hh ht hf hi N n hn C hc u hu

section AdicKernel
private theorem adic_kernel_iff (h : D) (n : ℕ) (g : GLr D r) :
    inJetKernel h n g ↔
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {h^n})) g = 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {h^n})
  change (∀ i j, h^n ∣ (g.val - 1) i j) ↔ Matrix.GeneralLinearGroup.map q g = 1
  rw [Matrix.GeneralLinearGroup.ext_iff]
  have he : (g.val - 1).map q = g.val.map q - 1 := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_one _ (map_zero q) (map_one q)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change ((g.val - 1).map q) i j = 0 ↔ (g.val.map q) i j = (1 : Mat (D ⧸ Ideal.span {h^n}) r) i j
  rw [he, Matrix.sub_apply, sub_eq_zero]

private theorem adic_conjugate_lift (φ : D →+* D) (h t : D) (I : Ideal D)
    [IsAdicComplete I D] (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    (N n : ℕ) (hn : 2*N < n) (C : GLr U r) (hc : adicBound t N C)
    (g : GLr D r) (hg : inJetKernel h n g) :
    ∃ v : GLr D r, inJetKernel h n v ∧
      Matrix.GeneralLinearGroup.map (algebraMap D U) v = conjugateFrob φ C g := by
  have hm (i j) : (g.val - 1) i j ∈ Ideal.span {h^n} * I^0 := by
    rw [pow_zero, mul_one, Ideal.mem_span_singleton]
    exact hg i j
  obtain ⟨ha, hb⟩ := adic_contraction φ h t I ht hf hi N n 0 hn C hc g hm
  have hl (i j) : ∃ z, algebraMap D U (h^n * z) = ((conjugateFrob φ C g).val - 1) i j := by
    obtain ⟨x, hx, he⟩ := ha i j
    have hx' : x ∈ Ideal.span {h^n} := Ideal.mul_le_left (hb hx)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    exact ⟨z, he⟩
  choose z hz using hl
  let Z : Mat D r := Matrix.of z
  let hu := adic_matrix_unit I h hh n (Nat.zero_lt_of_lt hn) Z
  refine ⟨hu.unit, ?_, ?_⟩
  · intro i j
    rw [hu.unit_spec, add_sub_cancel_left]
    exact ⟨z i j, rfl⟩
  · apply Units.ext
    change (↑hu.unit : Mat D r).map (algebraMap D U) = (conjugateFrob φ C g).val
    rw [hu.unit_spec, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    ext i j
    rw [Matrix.add_apply, Matrix.map_apply]
    rw [add_comm]
    exact eq_sub_iff_add_eq.mp (hz i j)

private theorem adic_kernel_rigid (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (g : GLr D r) (hg : inJetKernel h n g)
    (he : Matrix.GeneralLinearGroup.map (algebraMap D U) g = conjugateFrob φ C g) : g = 1 := by
  let f := algebraMap D U
  have hinj : Function.Injective f := IsLocalization.injectiveₛ (M := Submonoid.powers t) U
    (fun s hs => by obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs; exact reg.pow k)
  have hpow (m : ℕ) : ∀ i j, (g.val - 1) i j ∈ Ideal.span {h^n} * I^m := by
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, mul_one, Ideal.mem_span_singleton]
      exact hg i j
    | succ m hm =>
      obtain ⟨ha, hb⟩ := adic_contraction φ h t I ht hf hi N n m hn C hc g hm
      intro i j
      obtain ⟨z, hz, hze⟩ := ha i j
      have hentry : f ((g.val - 1) i j) = ((conjugateFrob φ C g).val - 1) i j := by
        change ((g.val - 1).map f) i j = ((conjugateFrob φ C g).val - 1) i j
        rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
        change ((Matrix.GeneralLinearGroup.map f g).val - 1) i j = _
        rw [he]
      exact hinj (hze.trans hentry.symm) ▸ hb hz
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply adic_eq_of_mem_powers I
  intro m
  exact Ideal.mul_le_right (hpow m i j)
end AdicKernel

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The fixed point equation on
the kernel has exactly one solution by I-adic contraction. -/
theorem adic_fixed_point (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C : GLr U r) (hc : adicBound t N C) (u : GLr D r) (hu : inJetKernel h n u) :
    ∃! g : GLr D r, inJetKernel h n g ∧ Matrix.GeneralLinearGroup.map (algebraMap D U) g =
      Matrix.GeneralLinearGroup.map (algebraMap D U) u * conjugateFrob φ C g := by
  obtain ⟨_, g, _, hg, he, _, _⟩ :=
    adic_infinite_product φ h t I hh ht hf hi reg N n hn C hc u hu
  refine ⟨g, ⟨hg, he⟩, ?_⟩
  rintro g' ⟨hg', he'⟩
  have hk : inJetKernel h n (g⁻¹ * g') := by
    rw [adic_kernel_iff] at hg hg' ⊢
    simp only [map_mul, map_inv, hg, hg', inv_one, mul_one]
  apply Eq.symm
  apply inv_mul_eq_one.mp
  apply adic_kernel_rigid φ h t I ht hf hi reg N n hn C hc _ hk
  rw [map_mul, map_inv, he, he']
  simp only [conjugateFrob, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc,
    inv_mul_cancel_left]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Twisted K_n acts freely with
the ordinary left orbits. The identity target gives freeness. -/
theorem adic_kernel_orbits (φ : D →+* D) (h t : D) (I : Ideal D) [IsAdicComplete I D]
    (hh : h ∈ I) (ht : t ∈ I) (hf : φ h = h*t) (hi : I.map φ ≤ I)
    [IsLocalization.Away t U] (reg : IsRegular t) (N n : ℕ) (hn : 2*N < n)
    (C C' : GLr U r) (hc : adicBound t N C) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap D U) (n := Fin r)
    let act := fun g : GLr D r => i g * C * (i (Matrix.GeneralLinearGroup.map φ g))⁻¹
    (∀ g g', inJetKernel h n g → inJetKernel h n g' → act g = act g' → g = g') ∧
    ((∃ g, inJetKernel h n g ∧ act g = C') ↔ ∃ u, inJetKernel h n u ∧ i u * C = C') := by
  intro i act
  let F := conjugateFrob φ C
  have hact (g : GLr D r) : act g = i g * (F g)⁻¹ * C := by
    change i g * C * (i (Matrix.GeneralLinearGroup.map φ g))⁻¹ =
      i g * (C * i (Matrix.GeneralLinearGroup.map φ g) * C⁻¹)⁻¹ * C
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hfixed (g u : GLr D r) : act g = i u * C ↔ i g = i u * F g := by
    rw [hact, mul_left_inj, ← mul_inv_eq_iff_eq_mul]
  have horbit (g : GLr D r) (hg : inJetKernel h n g) :
      ∃ u, inJetKernel h n u ∧ act g = i u * C := by
    obtain ⟨v, hv, he⟩ := adic_conjugate_lift φ h t I hh ht hf hi N n hn C hc g hg
    refine ⟨g * v⁻¹, ?_, ?_⟩
    · rw [adic_kernel_iff] at hg hv ⊢
      simp only [map_mul, map_inv, hg, hv, inv_one, mul_one]
    · rw [hact, map_mul, map_inv, he]
  constructor
  · intro g g' hg hg' he
    let j := i.comp (Matrix.GeneralLinearGroup.map φ)
    have hcancel (x : GLr D r) : i x = act x * j x * C⁻¹ := by
      change i x = i x * C * (j x)⁻¹ * j x * C⁻¹
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    have hratio : i (g'⁻¹ * g) = F (g'⁻¹ * g) := by
      rw [map_mul, map_inv, hcancel g, he]
      change (i g')⁻¹ * (i g' * C * (j g')⁻¹ * j g * C⁻¹) =
        C * j (g'⁻¹ * g) * C⁻¹
      simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    have hk : inJetKernel h n (g'⁻¹ * g) := by
      rw [adic_kernel_iff] at hg hg' ⊢
      simp only [map_mul, map_inv, hg, hg', inv_one, mul_one]
    exact (inv_mul_eq_one.mp (adic_kernel_rigid φ h t I ht hf hi reg N n hn C hc _ hk hratio)).symm
  · constructor
    · rintro ⟨g, hg, he⟩
      obtain ⟨u, hu, heq⟩ := horbit g hg
      exact ⟨u, hu, heq.symm.trans he⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨_, g, _, hg, hfix, _, _⟩ := adic_infinite_product φ h t I hh ht hf hi reg N n hn C hc u hu
      exact ⟨g, hg, ((hfixed g u).mpr hfix).trans he⟩

section AdicMatrixFactorization
private theorem adic_periodic_one_side (T : D) (hT : IsRegular T) (A B : Mat D r)
    (hAB : A * B = T • (1 : Mat D r)) (hBA : B * A = T • (1 : Mat D r)) :
    let q := Ideal.Quotient.mk (Ideal.span {T})
    LinearMap.ker (A.map q).mulVecLin = LinearMap.range (B.map q).mulVecLin := by
  intro q
  have hq : q T = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  have hmap (M : Mat D r) (x : Fin r → D) :
      q ∘ M.mulVec x = (M.map q).mulVec (q ∘ x) :=
    funext (RingHom.map_mulVec q M x)
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    choose w hw using fun i : Fin r => Ideal.Quotient.mk_surjective (I := Ideal.span {T}) (x i)
    have hqx : q ∘ w = x := funext hw
    have hy (i : Fin r) : T ∣ A.mulVec w i := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      exact congrFun ((hmap A w).trans (hqx ▸ hx)) i
    choose y hy' using hy
    have hAy : A.mulVec w = T • y := funext hy'
    have hcancel : T • w = T • B.mulVec y := by
      rw [← Matrix.one_mulVec w, ← Matrix.smul_mulVec, ← hBA,
        ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_smul]
    have hwB : w = B.mulVec y := funext fun i => hT.1 (congrFun hcancel i)
    exact ⟨q ∘ y, by rw [Matrix.mulVecLin_apply, ← hmap, ← hwB, hqx]⟩
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB,
      Matrix.map_smulₛₗ q q _ (fun _ => map_mul q _ _), hq, zero_smul, Matrix.zero_mulVec]
end AdicMatrixFactorization

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Integral products and exact
alternating resolution modulo T, valid after any base change preserving regularity. -/
theorem adic_periodic_exact (T : D) (hT : IsRegular T) (A B : Mat D r)
    (hAB : A * B = T • (1 : Mat D r)) (hBA : B * A = T • (1 : Mat D r)) :
    let q := Ideal.Quotient.mk (Ideal.span {T})
    LinearMap.ker (A.map q).mulVecLin = LinearMap.range (B.map q).mulVecLin ∧
    LinearMap.ker (B.map q).mulVecLin = LinearMap.range (A.map q).mulVecLin := by
  exact ⟨adic_periodic_one_side T hT A B hAB hBA, adic_periodic_one_side T hT B A hBA hAB⟩
end Contraction

section Jets
variable {B : Type u} [CommRing B] {r : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Polynomial model for a frame
modulo h^n on the preimage U. The set consists of all polynomial lifts. -/
@[expose] def frameModulo (n : ℕ) (U : Submodule B[X] (Fin r → B[X]))
    (β : Set (Mat B[X] r)) : Prop :=
  ∃ M : Mat B[X] r,
    (∀ x, M.mulVec x ∈ U) ∧
    (∀ y ∈ U, ∃ x, ∃ z ∈ U, y = M.mulVec x + (Polynomial.X : B[X])^n • z) ∧
    (∀ x, (∃ z ∈ U, M.mulVec x = (Polynomial.X : B[X])^n • z) →
      ∀ i, Polynomial.X^n ∣ x i) ∧
    β = {M' | ∀ x, ∃ z ∈ U, (M' - M).mulVec x = (Polynomial.X : B[X])^n • z}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Y_{N,n} in one factor.
Polynomial submodules encode h-stability and the quotient being projective
encodes the summand condition in the finite free module modulo T = P^(2N). -/
structure BoundedFrame (P : B[X]) (N n r : ℕ) where
  U : Submodule B[X] (Fin r → B[X])
  lower (x : Fin r → B[X]) : P^(2*N) • x ∈ U
  finite : Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B)
  flat : Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B)
  β : Set (Mat B[X] r)
  basis : frameModulo n U β

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Jet matrices in the unique
polynomial representatives of degree less than n. -/
structure BasisJet (B : Type u) [CommRing B] (n r : ℕ) where
  M : Mat B[X] r
  trunc (i j : Fin r) (k : ℕ) (hk : n ≤ k) : (M i j).coeff k = 0
  unit : IsUnit (M.map Polynomial.constantCoeff)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Action graph on polynomial
models. The frame equation is written β' g = φ(g) β modulo h^n U'. -/
@[expose] def jetActionGraph {P : B[X]} {N n : ℕ} (σ : B →+* B) (Ψ : B[X])
    (g : BasisJet B n r) (x y : BoundedFrame P N n r) : Prop :=
  let Φ := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
  let A := g.M.map Φ
  (∀ v, v ∈ y.U ↔ ∃ u ∈ x.U, ∃ z, v = A.mulVec u + P^(2*N) • z) ∧
  ∀ M ∈ x.β, ∀ M' ∈ y.β, ∀ u,
    ∃ z ∈ y.U, (M' * g.M - A * M).mulVec u = (Polynomial.X : B[X])^n • z

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Recover the polynomial pair
from the integral matrix A = P^N C⁻¹ on a nilpotent test ring. -/
@[expose] def presentsFrame {P : B[X]} {N n : ℕ} (A : Mat (PowerSeries B) r)
    (x : BoundedFrame P N n r) : Prop :=
  let i := Polynomial.coeToPowerSeries.ringHom (R := B)
  (∀ u, u ∈ x.U ↔ ∃ v, i ∘ u = A.mulVec v) ∧
  ∀ M, M ∈ x.β ↔ ∃ Z : Mat (PowerSeries B) r,
    M.map i = A * (1 + (PowerSeries.X : PowerSeries B)^n • Z)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The object map in the
quotient presentation, specifying the lattice and frame simultaneously. -/
@[expose] def presentsComparison {P : B[X]} {N n : ℕ} {t : PowerSeries B}
    (C : GLr (Localization.Away t) r) (x : BoundedFrame P N n r) : Prop :=
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  ∃ A : Mat (PowerSeries B) r, A.map i = i (P : PowerSeries B)^N • (C⁻¹).val ∧
    presentsFrame A x

section NilpotentEvaluation
private theorem adic_evaluation_shift (Q : Type u) [AddCommGroup Q] [Module B Q]
    (H : Module.End B Q) (m : ℕ) (hm : H^m = 0) (a : ℕ → Q) (j : ℕ) :
    (∑ i ∈ Finset.range m, (H^i) (a (j+i))) =
      a j + H (∑ i ∈ Finset.range m, (H^i) (a (j+1+i))) := by
  calc
    _ = ∑ i ∈ Finset.range (m+1), (H^i) (a (j+i)) := by
      rw [Finset.sum_range_succ, hm, LinearMap.zero_apply, add_zero]
    _ = _ := by
      rw [Finset.sum_range_succ', map_sum, add_comm (a j)]
      simp only [pow_zero, one_apply_eq_self, Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', mul_apply_eq_comp, Nat.add_assoc, Nat.add_comm i 1]
end NilpotentEvaluation

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Exact sequence for a nilpotent
operator on a finite projective module, using coefficient sequences for Q⟦h⟧. -/
theorem adic_evaluation_exact (Q : Type u) [AddCommGroup Q] [Module B Q]
    (H : Module.End B Q) (m : ℕ) (hm : H^m = 0) :
    let d := fun a : ℕ → Q => fun i : ℕ => (if i = 0 then 0 else a (i-1)) - H (a i)
    let ev := fun a : ℕ → Q => ∑ i ∈ Finset.range m, (H^i) (a i)
    Function.Injective d ∧ Function.Surjective ev ∧
      ∀ a, ev a = 0 ↔ a ∈ Set.range d := by
  intro d ev
  let E (a : ℕ → Q) (j : ℕ) := ∑ i ∈ Finset.range m, (H^i) (a (j+i))
  have hshift (a : ℕ → Q) (j : ℕ) : E a j = a j + H (E a (j+1)) :=
    adic_evaluation_shift Q H m hm a j
  have heval (a : ℕ → Q) : ev a = E a 0 := by
    simp only [ev, E, Nat.zero_add]
  have htail (a : ℕ → Q) (j : ℕ) : E (d a) (j+1) = a j := by
    dsimp only [E, d]
    simp only [Nat.add_right_comm j 1, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, map_sub, Finset.sum_sub_distrib]
    have hcomm : (∑ i ∈ Finset.range m, (H^i) (H (a (j+i+1)))) =
        H (E a (j+1)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_apply_eq_comp, ((Commute.refl H).pow_left i).eq,
        mul_apply_eq_comp, Nat.add_right_comm j i]
    rw [hcomm]
    exact sub_eq_of_eq_add (hshift a j)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    funext j
    rw [← htail a j, ← htail b j, hab]
  · intro x
    let a : ℕ → Q := fun i => if i = 0 then x else 0
    refine ⟨a, ?_⟩
    have hzero : E a 1 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [a, Nat.one_add, Nat.add_one_ne_zero, ite_false, map_zero]
    rw [heval, hshift, hzero, map_zero, add_zero]
    exact ite_eq_left rfl
  · intro a
    constructor
    · intro ha
      refine ⟨fun j => E a (j+1), ?_⟩
      funext j
      cases j with
      | zero =>
        rw [heval, hshift] at ha
        simpa only [d, ite_true, zero_sub, Nat.zero_add] using (eq_neg_of_add_eq_zero_left ha).symm
      | succ j =>
        simp only [d, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
        exact sub_eq_of_eq_add (hshift a (j+1))
    · rintro ⟨b, rfl⟩
      rw [heval, hshift, htail]
      simp only [d, ite_true, zero_sub, neg_add_cancel]
end Jets

section Quotient
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
variable {B : Type u} [CommRing B]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Substitution of the
Frobenius remainder factors through jets. This is the divisibility
h^n t^n ∈ (h^n T) used to define the action. -/
theorem bounded_jet_substitution (P Ψ : B[X]) (v : B[X])
    (hΨ : Ψ = Polynomial.X * P * v) (N n : ℕ) (hn : 2*N < n) :
    Polynomial.X^n * P^(2*N) ∣ Ψ^n := by
  rw [hΨ, mul_pow, mul_pow]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (pow_dvd_pow _ hn.le)) _

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Equivalence on the free charts
before descent. Lattice and frame determine the object modulo K_n. Every arrow
in the finite quotient lifts uniquely to a twisted change of basis between the
chosen matrices. This is the presentation criterion on nilpotent tests. -/
@[expose] def boundedChart (P Ψ : B[X]) (t : PowerSeries B) (σ : B →+* B)
    (N n r : ℕ) : Prop :=
  let φ := fun a : PowerSeries B => PowerSeries.subst (PowerSeries.X*t) (PowerSeries.map σ a)
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  (∀ C : GLr (Localization.Away t) r, adicBound t N C →
    ∃! x : BoundedFrame P N n r, presentsComparison C x) ∧
  (∀ x : BoundedFrame P N n r, ∃ C : GLr (Localization.Away t) r,
    adicBound t N C ∧ presentsComparison C x) ∧
  ∀ (C D : GLr (Localization.Away t) r) (x y : BoundedFrame P N n r),
    adicBound t N C → adicBound t N D → presentsComparison C x → presentsComparison D y →
    ∀ g : BasisJet B n r,
      let lifts := fun u : GLr (PowerSeries B) r => u.val.map (PowerSeries.trunc n) = g.M ∧
        u.val.map i * C.val = D.val * (u.val.map φ).map i
      (jetActionGraph σ Ψ g x y ↔ ∃ u, lifts u) ∧ ∀ u v, lifts u → lifts v → u = v

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. A smooth finite type jet
group and separated finite type atlas over O by restriction of scalars.
Naturality and the action are specified even away from the closed fibre. -/
structure JetPresentation (π : O) (P Ψ : V[X]) (t : PowerSeries V)
    (σ : V ≃ₐ[O] V) (N n r : ℕ) where
  Y : FiniteModel O (fun R _ _ =>
    BoundedFrame (P.map (algebraMap V (V ⊗[O] R))) N n r)
  J : FiniteModel O (fun R _ _ => BasisJet (V ⊗[O] R) n r)
  smooth : Smooth J.π
  separated : IsSeparated Y.π
  affine : IsAffineHom J.π
  jets {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) g h :
    (J.pt S h).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (J.pt R g).val ↔
      h.M = g.M.map (Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom)
  pairs {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) x y :
    let p := Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom
    (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
      y.U = Submodule.span _ ((fun z => p ∘ z) '' (x.U : Set (Fin r → (V ⊗[O] R)[X]))) ∧
      ∀ M ∈ x.β, M.map p ∈ y.β
  action (R : Type u) [CommRing R] [Algebra O R]
      (g : BasisJet (V ⊗[O] R) n r) (x : BoundedFrame (P.map (algebraMap V (V ⊗[O] R))) N n r) :
    ∃! y, jetActionGraph (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom
      (Ψ.map (algebraMap V (V ⊗[O] R))) g x y
  action_laws (R : Type u) [CommRing R] [Algebra O R] :
    let act := jetActionGraph (N := N) (n := n) (r := r)
      (P := P.map (algebraMap V (V ⊗[O] R)))
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom
      (Ψ.map (algebraMap V (V ⊗[O] R)))
    (∀ (g : BasisJet (V ⊗[O] R) n r) x, g.M = 1 → act g x x) ∧
    ∀ g h (k : BasisJet (V ⊗[O] R) n r) x y z, act g x y → act h y z →
      (∀ i j, Polynomial.X^n ∣ (k.M - h.M * g.M) i j) → act k x z
  completion (R : Type u) [CommRing R] [Algebra O R] (nil : IsNilpotent (algebraMap O R π)) :
    let i := algebraMap V (V ⊗[O] R)
    boundedChart (P.map i) (Ψ.map i) (PowerSeries.map i t)
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom N n r

end Quotient

section Window

variable {B : Type*} [CommRing B]

private theorem window_cokernel_projective (a : B) (ha : IsNilpotent a) {T : B[X]}
    (hT : T.IsDistinguishedAt (Ideal.span {a})) {r : ℕ}
    (A E : Matrix (Fin r) (Fin r) (PowerSeries B))
    (hAE : A * E = (T : PowerSeries B) • 1)
    (hEA : E * A = (T : PowerSeries B) • 1) :
    let q := Ideal.Quotient.mk (Ideal.span {(T : PowerSeries B)})
    Module.Projective B ((Fin r → PowerSeries B ⧸ Ideal.span {(T : PowerSeries B)}) ⧸
      (LinearMap.range (A.map q).mulVecLin).restrictScalars B) := by
  intro q
  let S := PowerSeries B ⧸ Ideal.span {(T : PowerSeries B)}
  have := nilpotent_ideal_adic_complete a ha
  let W : AdjoinRoot T ≃ₐ[B] S := hT.algEquivQuotient
  let b := (AdjoinRoot.powerBasisAux' hT.monic).map W.toLinearEquiv
  have : Module.Free B S := Module.Free.of_basis b
  have : Module.Finite B S := Module.Finite.of_basis b
  let d := ((A.map q).mulVecLin).restrictScalars B
  let e := ((E.map q).mulVecLin).restrictScalars B
  have hker : LinearMap.ker (A.map q).mulVecLin = LinearMap.range (E.map q).mulVecLin :=
    (adic_periodic_exact _ (distinguished_series_regular hT) A E hAE hEA).1
  apply finite_free_cokernel_projective_of_reductions d e
  · intro x
    have hh : e x ∈ LinearMap.ker (A.map q).mulVecLin :=
      hker.symm ▸ LinearMap.mem_range_self (E.map q).mulVecLin x
    exact LinearMap.mem_ker.mp hh
  · intro I x hx
    let f := Ideal.Quotient.mk I
    let T' := T.map f
    have hc : IsAdicComplete ((Ideal.span {a}).map f) (B ⧸ I) := by
      rw [Ideal.map_span, Set.image_singleton]
      exact nilpotent_ideal_adic_complete (f a) (ha.map f)
    obtain ⟨j, hjs, hj, hjq⟩ := distinguished_window_reduction hT I
    let q' := Ideal.Quotient.mk (Ideal.span {(T' : PowerSeries (B ⧸ I))})
    let A' := A.map (PowerSeries.map f)
    let E' := E.map (PowerSeries.map f)
    have hm (M : Matrix (Fin r) (Fin r) (PowerSeries B)) :
        (M.map q).map j = (M.map (PowerSeries.map f)).map q' := by
      ext i k
      exact hjq (M i k)
    have hprod (M L : Matrix (Fin r) (Fin r) (PowerSeries B))
        (hML : M * L = (T : PowerSeries B) • 1) :
        M.map (PowerSeries.map f) * L.map (PowerSeries.map f) = (T' : PowerSeries (B ⧸ I)) • 1 := by
      let g := PowerSeries.map f
      rw [← Matrix.map_mul, hML, Matrix.map_smulₛₗ g g _ (fun _ => map_mul g _ _),
        Matrix.map_one _ (map_zero g) (map_one g)]
      exact congrArg (fun z : PowerSeries (B ⧸ I) => z • (1 : Matrix (Fin r) (Fin r) _))
        Polynomial.polynomial_map_coe.symm
    have hker' : LinearMap.ker (A'.map q').mulVecLin = LinearMap.range (E'.map q').mulVecLin :=
      (adic_periodic_exact _ (distinguished_series_regular (distinguished_polynomial_map f hT)) A' E'
        (hprod A E hAE) (hprod E A hEA)).1
    have hzero : (A'.map q').mulVec (j ∘ x) = 0 := by
      ext k
      rw [← hm A, ← RingHom.map_mulVec]
      exact (hj _).2 ((Ideal.mem_smul_top_pi_iff I).mp hx k)
    have hopen : j ∘ x ∈ LinearMap.range (E'.map q').mulVecLin := by
      rw [← hker', LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hzero
    obtain ⟨z, hz⟩ := hopen
    choose y hy using fun k => hjs (z k)
    have hyz : j ∘ y = z := funext hy
    refine ⟨y, (Ideal.mem_smul_top_pi_iff I).mpr (fun k => (hj _).mp ?_)⟩
    rw [Pi.sub_apply, map_sub, sub_eq_zero]
    change j (x k) = j ((E.map q).mulVec y k)
    rw [RingHom.map_mulVec, hm E, hyz]
    exact (congrFun hz k).symm

private theorem polynomial_lattice_quotient (a : B) (ha : IsNilpotent a) {T : B[X]}
    (hT : T.IsDistinguishedAt (Ideal.span {a})) {r : ℕ}
    (A E : Matrix (Fin r) (Fin r) (PowerSeries B))
    (hAE : A * E = (T : PowerSeries B) • 1)
    (hEA : E * A = (T : PowerSeries B) • 1) :
    let i := Polynomial.coeToPowerSeries.ringHom (R := B)
    let j : (Fin r → B[X]) →ₛₗ[i] (Fin r → PowerSeries B) :=
      { toFun := fun v => i ∘ v
        map_add' := fun v w => funext fun k => map_add i (v k) (w k)
        map_smul' := fun c v => funext fun k => map_mul i c (v k) }
    let U := (LinearMap.range A.mulVecLin).comap j
    (∀ v, v ∈ U ↔ ∃ w, i ∘ v = A.mulVec w) ∧
    (∀ x : Fin r → B[X], T • x ∈ U) ∧
    Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B) ∧
    Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B) := by
  intro i j U
  let S := PowerSeries B ⧸ Ideal.span {(T : PowerSeries B)}
  let q : PowerSeries B →+* S := Ideal.Quotient.mk _
  let F := Fin r → B[X]
  let G := Fin r → S
  let W := (LinearMap.range (A.map q).mulVecLin).restrictScalars B
  let b := (Ideal.Quotient.mkₐ B (Ideal.span {(T : PowerSeries B)})).comp
    (Polynomial.coeToPowerSeries.algHom B)
  let l : F →ₗ[B] G := LinearMap.pi fun k => b.toLinearMap ∘ₗ LinearMap.proj k
  let p := W.mkQ ∘ₗ l
  have := nilpotent_ideal_adic_complete a ha
  have hb : Function.Surjective b := hT.algEquivQuotient.surjective.comp
    (Ideal.Quotient.mk_surjective (I := Ideal.span {T}))
  have hp : Function.Surjective p := (Submodule.mkQ_surjective W).comp fun x => by
    choose y hy using fun k => hb (x k)
    exact ⟨y, funext hy⟩
  have hU (v : F) : v ∈ U ↔ ∃ w, i ∘ v = A.mulVec w := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
  have heq : LinearMap.ker p = U.restrictScalars B := by
    apply Submodule.ext
    intro v
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (p := W) (l v) = 0) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change l v ∈ (A.map q).mulVecLin.range ↔ v ∈ U
    rw [hU]
    change (∃ w, (A.map q).mulVec w = l v) ↔ _
    constructor
    · rintro ⟨w, hw⟩
      choose y hy using fun k => Ideal.Quotient.mk_surjective (I := Ideal.span {(T : PowerSeries B)}) (w k)
      have hz (k : Fin r) : (T : PowerSeries B) ∣ i (v k) - A.mulVec y k := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        change q (i (v k) - A.mulVec y k) = 0
        rw [map_sub, sub_eq_zero, RingHom.map_mulVec q]
        have hyw : (q : PowerSeries B → S) ∘ y = w := funext hy
        rw [hyw]
        exact (congrFun hw k).symm
      choose z hz' using hz
      refine ⟨y + E.mulVec z, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAE, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext k
      change i (v k) = A.mulVec y k + (T : PowerSeries B) * z k
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp (hz' k))
    · rintro ⟨y, hy⟩
      refine ⟨q ∘ y, ?_⟩
      ext k
      rw [← RingHom.map_mulVec q]
      exact congrArg q (congrFun hy.symm k)
  let e : (F ⧸ U.restrictScalars B) ≃ₗ[B] (G ⧸ W) :=
    (Submodule.quotEquivOfEq _ _ heq.symm).trans (LinearMap.quotKerEquivOfSurjective p hp)
  have : Module.Finite B S := Module.Finite.of_basis
    ((AdjoinRoot.powerBasisAux' hT.monic).map hT.algEquivQuotient.toLinearEquiv)
  have : Module.Projective B (G ⧸ W) := window_cokernel_projective a ha hT A E hAE hEA
  refine ⟨hU, ?_, Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Projective.of_equiv' e.symm⟩
  intro x
  refine (hU _).2 ⟨E.mulVec (i ∘ x), ?_⟩
  rw [Matrix.mulVec_mulVec, hAE, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact funext (fun k => map_mul i T (x k))

open scoped Matrix in
private theorem bound_integral_factorization {t : PowerSeries B} {P : B[X]}
    (ht : Associated t (P : PowerSeries B)) (hreg : IsRegular t) (N r : ℕ)
    (C : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C) :
    let i := algebraMap (PowerSeries B) (Localization.Away t)
    ∃ A E : Matrix (Fin r) (Fin r) (PowerSeries B),
      A.map i = i (P : PowerSeries B)^N • C⁻¹.val ∧
      E.map i = i (P : PowerSeries B)^N • C.val ∧
      A * E = (P : PowerSeries B)^(2*N) • 1 ∧
      E * A = (P : PowerSeries B)^(2*N) • 1 := by
  intro i
  obtain ⟨u, hu⟩ := ht
  obtain ⟨E₀, A₀, he, ha⟩ := hC
  let s := (u : PowerSeries B)^N
  let A := s • A₀
  let E := s • E₀
  have hs : i s * i t ^ N = i (P : PowerSeries B)^N := by
    dsimp only [s]
    rw [map_pow, ← mul_pow, ← map_mul, mul_comm (u : PowerSeries B) t, hu]
  have hA : A.map i = i (P : PowerSeries B)^N • (C⁻¹).val := by
    dsimp only [A]
    rw [Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), ha, smul_smul, hs]
  have hE : E.map i = i (P : PowerSeries B)^N • C.val := by
    dsimp only [E]
    rw [Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), he, smul_smul, hs]
  have hi : Function.Injective i := IsLocalization.injectiveₛ (M := Submonoid.powers t)
    (Localization.Away t) (fun z hz => by
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff z t).mp hz
      exact hreg.pow k)
  refine ⟨A, E, hA, hE, ?_, ?_⟩
  · have hmap : (A*E).map i = ((P : PowerSeries B)^(2*N) • (1 : Matrix (Fin r) (Fin r) _)).map i := by
      rw [Matrix.map_mul, hA, hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Units.inv_mul, ← pow_add, ← two_mul,
        Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), Matrix.map_one _ (map_zero i) (map_one i), map_pow]
    exact Matrix.ext fun j k => hi (congrArg (fun M : Matrix (Fin r) (Fin r) _ => M j k) hmap)
  · have hmap : (E*A).map i = ((P : PowerSeries B)^(2*N) • (1 : Matrix (Fin r) (Fin r) _)).map i := by
      rw [Matrix.map_mul, hE, hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Units.mul_inv, ← pow_add, ← two_mul,
        Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), Matrix.map_one _ (map_zero i) (map_one i), map_pow]
    exact Matrix.ext fun j k => hi (congrArg (fun M : Matrix (Fin r) (Fin r) _ => M j k) hmap)

end Window

section Frame
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MatP" => Matrix (Fin r) (Fin r) B[X]
local notation "MatS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "pX" => (Polynomial.X : B[X])

private theorem polynomial_frame_from_factorization {T : B[X]} (a : B) (ha : IsNilpotent a)
    (hT : T.IsDistinguishedAt (Ideal.span {a})) (A E : MatS)
    (hAE : A * E = (T : PowerSeries B) • 1)
    (hEA : E * A = (T : PowerSeries B) • 1)
    (U : Submodule B[X] (Fin r → B[X]))
    (hU : ∀ v, v ∈ U ↔ ∃ w, i₀ ∘ v = A.mulVec w) (n : ℕ) :
    ∃ β : Set MatP, frameModulo n U β ∧
      ∀ M, M ∈ β ↔ ∃ Z : MatS, M.map i₀ = A * (1 + sX^n • Z) := by
  have := nilpotent_ideal_adic_complete a ha
  have hreg := distinguished_series_regular hT
  have hX : (Polynomial.X : B[X]).IsDistinguishedAt (Ideal.span {a}) := by
    refine ⟨⟨?_⟩, Polynomial.monic_X⟩
    intro j hj
    have hj0 : j = 0 := by have := hj.trans_le Polynomial.natDegree_X_le; omega
    rw [hj0, Polynomial.coeff_X_zero]
    exact Ideal.zero_mem _
  have hpow (k : ℕ) : (pX^k).IsDistinguishedAt (Ideal.span {a}) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨⟨fun {_} hi => by rw [Polynomial.natDegree_one] at hi; omega⟩, Polynomial.monic_one⟩
    | succ k ih => rw [pow_succ]; exact ih.mul hX
  let H := ((hpow n).mul hT).isWeierstrassDivisorAt'
  let M : MatP := Matrix.of fun j k => H.mod (A j k)
  let R : MatS := Matrix.of fun j k => H.div (A j k)
  have hm : A = sX^n • ((T : PowerSeries B) • R) + M.map i₀ := by
    apply Matrix.ext
    intro j k
    have hd := (H.isWeierstrassDivisionAt_div_mod (A j k)).eq_mul_add
    change A j k = sX^n * ((T : PowerSeries B) * H.div (A j k)) +
      (H.mod (A j k) : PowerSeries B)
    simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply, mul_assoc, M, R] using hd
  let Z₀ := -(E * R)
  have hM : M.map i₀ = A + sX^n • (A * Z₀) := by
    dsimp only [Z₀]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hAE, Matrix.smul_mul, Matrix.one_mul,
      smul_neg, hm]
    abel
  have hinj : Function.Injective A.mulVec := by
    intro v w hvw
    have he := congrArg E.mulVec hvw
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEA, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    exact funext fun k => hreg.1 (congrFun he k)
  have hMx (x : Fin r → B[X]) :
      i₀ ∘ M.mulVec x = A.mulVec (i₀ ∘ x + sX^n • Z₀.mulVec (i₀ ∘ x)) := by
    rw [polynomial_map_mulVec, hM, Matrix.add_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  let β : Set MatP := {M' | ∀ x, ∃ z ∈ U, (M' - M).mulVec x = pX^n • z}
  refine ⟨β, ⟨M, fun x => (hU _).mpr ⟨_, hMx x⟩, ?_, ?_, rfl⟩, ?_⟩
  · intro y hy
    obtain ⟨w, hw⟩ := (hU y).mp hy
    let x : Fin r → B[X] := fun j => PowerSeries.trunc n (w j)
    have hd (j : Fin r) : sX^n ∣ w j - i₀ (x j) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      change PowerSeries.coeff k (w j - (x j : PowerSeries B)) = 0
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hk, sub_self]
    choose v hv using hd
    have hv' : w - i₀ ∘ x = sX^n • v := funext hv
    have he : i₀ ∘ (y - M.mulVec x) = sX^n • A.mulVec (v - Z₀.mulVec (i₀ ∘ x)) := by
      have hsub : i₀ ∘ (y - M.mulVec x) = (i₀ ∘ y) - i₀ ∘ M.mulVec x :=
        funext fun j => map_sub i₀ _ _
      rw [hsub, hw, hMx, ← Matrix.mulVec_sub, ← sub_sub, hv', ← smul_sub, Matrix.mulVec_smul]
    obtain ⟨z, hz, hz'⟩ := (polynomial_frame_divisibility hU n _).mpr ⟨_, he⟩
    exact ⟨x, z, hz, sub_eq_iff_eq_add'.mp hz'⟩
  · rintro x ⟨z, hz, h⟩ j
    obtain ⟨w, hw⟩ := (hU z).mp hz
    have h' := congrArg (fun v => i₀ ∘ v) h
    rw [hMx, polynomial_coe_smul, hw] at h'
    have h'' := hinj (h'.trans (Matrix.mulVec_smul A (sX^n) w).symm)
    have hs : sX^n ∣ (x j : PowerSeries B) := ⟨w j - Z₀.mulVec (i₀ ∘ x) j, by
      have he := congrFun h'' j
      change i₀ (x j) + sX^n * Z₀.mulVec (i₀ ∘ x) j = sX^n * w j at he
      rw [mul_sub, ← he, add_sub_cancel_right]
      rfl⟩
    rw [Polynomial.X_pow_dvd_iff]
    exact fun k hk => (Polynomial.coeff_coe _ _).symm.trans (PowerSeries.X_pow_dvd_iff.mp hs k hk)
  · intro M'
    change (∀ x, ∃ z ∈ U, (M' - M).mulVec x = pX^n • z) ↔ _
    rw [polynomial_frame_matrix_error hU n, Matrix.map_sub _ (map_sub i₀), hM]
    constructor
    · rintro ⟨Z, hZ⟩
      refine ⟨Z + Z₀, ?_⟩
      rw [sub_eq_iff_eq_add] at hZ
      rw [hZ, mul_add, mul_one, Matrix.mul_smul, Matrix.mul_add, smul_add]
      abel
    · rintro ⟨Z, hZ⟩
      refine ⟨Z - Z₀, ?_⟩
      rw [hZ, mul_add, mul_one, Matrix.mul_smul, Matrix.mul_sub, smul_sub, add_sub_add_left_eq_sub]

end Frame

section ObjectExistence
open scoped Matrix
variable {B : Type*} [CommRing B]

private theorem comparison_frame_unique {P : B[X]} {N n r : ℕ} {t : PowerSeries B}
    (ht : IsRegular t)
    (C : GL (Fin r) (Localization.Away t)) (x y : BoundedFrame P N n r)
    (hx : presentsComparison C x) (hy : presentsComparison C y) : x = y := by
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  have hi : Function.Injective i := IsLocalization.injectiveₛ (M := Submonoid.powers t)
    (Localization.Away t) (fun s hs => by
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs
      exact ht.pow k)
  obtain ⟨A, hA, hx⟩ := hx
  obtain ⟨D, hD, hy⟩ := hy
  have hAD : A = D := by
    apply Matrix.ext
    intro a b
    exact hi (congrArg (fun M : Matrix (Fin r) (Fin r) (Localization.Away t) => M a b)
      (hA.trans hD.symm))
  subst D
  have hU : x.U = y.U := Submodule.ext fun u => (hx.1 u).trans (hy.1 u).symm
  have hβ : x.β = y.β := Set.ext fun M => (hx.2 M).trans (hy.2 M).symm
  cases x
  cases y
  cases hU
  cases hβ
  rfl

private theorem comparison_frame_existsUnique (a : B) (ha : IsNilpotent a) {P : B[X]}
    (hP : P.IsDistinguishedAt (Ideal.span {a})) {t : PowerSeries B}
    (ht : Associated t (P : PowerSeries B)) (N n r : ℕ)
    (C : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C) :
    ∃! x : BoundedFrame P N n r, presentsComparison C x := by
  have := nilpotent_ideal_adic_complete a ha
  have hreg := distinguished_series_regular hP
  have htreg : IsRegular t := by
    obtain ⟨u, hu⟩ := ht.symm
    rw [← hu]
    exact hreg.mul u.isRegular
  obtain ⟨A, E, hA, _, hAE, hEA⟩ := bound_integral_factorization ht htreg N r C hC
  have hpows (m : ℕ) : (P^m).IsDistinguishedAt (Ideal.span {a}) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact ⟨⟨fun {_} hi => by rw [Polynomial.natDegree_one] at hi; omega⟩, Polynomial.monic_one⟩
    | succ m ih =>
      rw [pow_succ]
      exact ih.mul hP
  rw [← Polynomial.coe_pow] at hAE hEA
  obtain ⟨hm, hl, hf, hp⟩ := polynomial_lattice_quotient a ha (hpows (2*N)) A E hAE hEA
  obtain ⟨β, hb, hβ⟩ := polynomial_frame_from_factorization a ha (hpows (2*N)) A E hAE hEA _ hm n
  let x : BoundedFrame P N n r := ⟨_, hl, hf, hp, β, hb⟩
  have hx : presentsComparison C x := ⟨A, hA, hm, hβ⟩
  exact ⟨x, hx, fun y hy => comparison_frame_unique htreg C y x hy hx⟩

end ObjectExistence

section ReverseFrame
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MatP" => Matrix (Fin r) (Fin r) B[X]
local notation "MatS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "pX" => (Polynomial.X : B[X])

private theorem frame_integral_factorization {P : B[X]} {N n : ℕ} (hn : 0 < n)
    (hpow : ∃ k : ℕ, P^(2*N) ∣ pX^k) (x : BoundedFrame P N n r) :
    ∃ A E : MatS, A * E = (P : PowerSeries B)^(2*N) • 1 ∧ presentsFrame A x := by
  obtain ⟨k, q, hq⟩ := hpow
  obtain ⟨M, hM, hspan, _, hβ⟩ := x.basis
  let T := P^(2*N)
  let A := M.map i₀
  have hkn : n+k ≤ n*(k+1) := by
    have h := Nat.mul_le_mul_right k hn
    rw [Nat.one_mul] at h
    rw [Nat.mul_succ]
    omega
  obtain ⟨p, hp⟩ : pX^n * T ∣ pX^(n*(k+1)) := by
    apply dvd_trans _ (pow_dvd_pow _ hkn)
    rw [pow_add]
    exact mul_dvd_mul_left _ ⟨q, hq⟩
  have hcols (j : Fin r) :
      ∃ v z : Fin r → B[X], M.mulVec v = T • (Pi.single j 1 - pX^n • z) := by
    obtain ⟨v, z, _, hz⟩ := iterate_frame_spanning x.U M n hspan (k+1)
      (T • Pi.single j 1) (x.lower _)
    refine ⟨v, p • z, ?_⟩
    have he : pX^(n*(k+1)) • z = T • (pX^n • (p • z)) := by
      rw [hp, ← mul_smul, ← mul_smul]
      congr 1
      ring
    rw [he] at hz
    rw [smul_sub, hz, add_sub_cancel_right]
  choose v z hz using hcols
  let F : MatP := Matrix.of fun i j => v j i
  let Z : MatP := Matrix.of fun i j => z j i
  have hF : M * F = T • (1 - pX^n • Z) := by
    apply Matrix.ext
    intro i j
    have he := congrFun (hz j) i
    change (M * F) i j = _
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
    simpa only [Matrix.mulVec, dotProduct, F, Z, Matrix.of_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Pi.single_apply, Matrix.one_apply, eq_comm] using he
  have hF' : A * F.map i₀ = (T : PowerSeries B) • (1 - sX^n • Z.map i₀) := by
    rw [← Matrix.map_mul, hF, Matrix.map_smulₛₗ i₀ i₀ _ (fun _ => map_mul _ _ _),
      Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smulₛₗ i₀ i₀ _ (fun _ => map_mul _ _ _)]
    rw [show i₀ (pX^n) = sX^n by rw [map_pow, show i₀ pX = sX from Polynomial.coe_X]]
    rfl
  let W := (one_sub_X_pow_matrix_unit n hn (Z.map i₀)).unit
  have hW : W.val = 1 - sX^n • Z.map i₀ := IsUnit.unit_spec _
  let E := F.map i₀ * W⁻¹.val
  have hAE : A * E = (T : PowerSeries B) • 1 := by
    dsimp only [E]
    rw [← Matrix.mul_assoc, hF', ← hW, Matrix.smul_mul, Units.mul_inv]
  have hU (y : Fin r → B[X]) : y ∈ x.U ↔ ∃ w, i₀ ∘ y = A.mulVec w := by
    constructor
    · intro hy
      obtain ⟨v, z, _, hz⟩ := iterate_frame_spanning x.U M n hspan (k+1) y hy
      rw [hp] at hz
      have hy' : y = M.mulVec v + T • ((pX^n * p) • z) := by
        rw [hz, ← mul_smul]
        congr 2
        ring
      refine ⟨i₀ ∘ v + E.mulVec (i₀ ∘ ((pX^n * p) • z)), ?_⟩
      rw [hy', Matrix.mulVec_add, Matrix.mulVec_mulVec, hAE, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← polynomial_map_mulVec]
      funext j
      exact (map_add i₀ _ _).trans (congrArg (i₀ (M.mulVec v j) + ·) (map_mul i₀ _ _))
    · rintro ⟨w, hw⟩
      let v : Fin r → B[X] := fun j => PowerSeries.trunc k (w j)
      have hd (j : Fin r) : sX^k ∣ w j - i₀ (v j) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        change PowerSeries.coeff m (w j - (v j : PowerSeries B)) = 0
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]
      choose z hz using hd
      have hzz : w - i₀ ∘ v = sX^k • z := funext hz
      have he : i₀ ∘ (y - M.mulVec v) = sX^k • A.mulVec z := by
        have hsub : i₀ ∘ (y - M.mulVec v) = (i₀ ∘ y) - i₀ ∘ M.mulVec v :=
          funext fun j => map_sub i₀ _ _
        rw [hsub, hw, polynomial_map_mulVec, ← Matrix.mulVec_sub, hzz, Matrix.mulVec_smul]
      have hdiv (j : Fin r) : pX^k ∣ (y - M.mulVec v) j := by
        have hd' : sX^k ∣ ((y - M.mulVec v) j : PowerSeries B) :=
          ⟨A.mulVec z j, congrFun he j⟩
        rw [Polynomial.X_pow_dvd_iff]
        exact fun m hm => (Polynomial.coeff_coe _ _).symm.trans (PowerSeries.X_pow_dvd_iff.mp hd' m hm)
      choose u hu using hdiv
      have hu' : y - M.mulVec v = pX^k • u := funext hu
      have hmem : y - M.mulVec v ∈ x.U := by
        rw [hu', hq, mul_smul]
        exact x.lower _
      have hadd := x.U.add_mem hmem (hM v)
      rwa [sub_add_cancel] at hadd
  refine ⟨A, E, ?_, hU, ?_⟩
  · rw [← Polynomial.coe_pow]
    exact hAE
  · intro M'
    rw [hβ]
    change (∀ v, ∃ z ∈ x.U, (M' - M).mulVec v = pX^n • z) ↔ _
    rw [polynomial_frame_matrix_error hU n, Matrix.map_sub _ (map_sub _)]
    constructor
    · rintro ⟨Z', hZ'⟩
      refine ⟨Z', ?_⟩
      rw [mul_add, mul_one, Matrix.mul_smul]
      exact sub_eq_iff_eq_add'.mp hZ'
    · rintro ⟨Z', hZ'⟩
      exact ⟨Z', by rw [hZ', mul_add, mul_one, Matrix.mul_smul, add_sub_cancel_left]⟩

private theorem comparison_from_factorization {P : B[X]} {N n : ℕ} {t : PowerSeries B}
    (ht : Associated t (P : PowerSeries B)) (x : BoundedFrame P N n r)
    (A E : MatS) (hAE : A * E = (P : PowerSeries B)^(2*N) • 1)
    (hx : presentsFrame A x) :
    ∃ C : GL (Fin r) (Localization.Away t), adicBound t N C ∧ presentsComparison C x := by
  let L := Localization.Away t
  let i := algebraMap (PowerSeries B) L
  obtain ⟨v, hv⟩ := ht
  have hP : IsUnit (i (P : PowerSeries B)) := by
    rw [← hv, map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit t).mul (v.isUnit.map i)
  let s := (hP.pow N).unit
  have hs : s.val = i (P : PowerSeries B)^N := IsUnit.unit_spec _
  have hprod : A.map i * E.map i = (s.val*s.val) • 1 := by
    rw [← Matrix.map_mul, hAE, Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _),
      Matrix.map_one _ (map_zero i) (map_one i), map_pow, two_mul, pow_add, hs]
  have hK : (s⁻¹.val • A.map i) * (s⁻¹.val • E.map i) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod, smul_smul, smul_smul,
      mul_mul_mul_comm, Units.inv_mul, one_mul, one_smul]
  let K : GL (Fin r) L := Units.mkOfMulEqOne _ _ hK
  let C := K⁻¹
  have hA : A.map i = s.val • C⁻¹.val := by
    change A.map i = s.val • (s⁻¹.val • A.map i)
    rw [smul_smul, Units.mul_inv, one_smul]
  have hE : E.map i = s.val • C.val := by
    change E.map i = s.val • (s⁻¹.val • E.map i)
    rw [smul_smul, Units.mul_inv, one_smul]
  have hv' : i (v⁻¹.val)^N * s.val = i t ^ N := by
    rw [hs, ← mul_pow, ← map_mul, ← hv, mul_left_comm, Units.inv_mul, mul_one]
  refine ⟨C, ⟨v⁻¹.val^N • E, v⁻¹.val^N • A, ?_, ?_⟩, ⟨A, ?_, hx⟩⟩
  · rw [Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), map_pow, hE, smul_smul, hv']
  · rw [Matrix.map_smulₛₗ i i _ (fun _ => map_mul i _ _), map_pow, hA, smul_smul, hv']
  · rw [← hs]
    exact hA

private theorem comparison_frame_surjective (a : B) (ha : IsNilpotent a)
    {P : B[X]} (hP : P.IsDistinguishedAt (Ideal.span {a})) {t : PowerSeries B}
    (ht : Associated t (P : PowerSeries B)) {N n : ℕ} (hn : 0 < n)
    (x : BoundedFrame P N n r) :
    ∃ C : GL (Fin r) (Localization.Away t), adicBound t N C ∧ presentsComparison C x := by
  have hpows (m : ℕ) : (P^m).IsDistinguishedAt (Ideal.span {a}) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact ⟨⟨fun {_} hi => by rw [Polynomial.natDegree_one] at hi; omega⟩, Polynomial.monic_one⟩
    | succ m ih => rw [pow_succ]; exact ih.mul hP
  obtain ⟨A, E, hAE, hx⟩ := frame_integral_factorization hn
    (distinguished_dvd_X_pow a ha (hpows (2*N))) x
  exact comparison_from_factorization ht x A E hAE hx

end ReverseFrame

section OrdinaryOrbit
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MatS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)

private theorem jet_kernel_quotient (n : ℕ) (g : GL (Fin r) (PowerSeries B)) :
    inJetKernel sX n g ↔
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {sX^n})) g = 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {sX^n})
  change (∀ i j, sX^n ∣ (g.val - 1) i j) ↔ Matrix.GeneralLinearGroup.map q g = 1
  rw [Matrix.GeneralLinearGroup.ext_iff]
  have he : (g.val - 1).map q = g.val.map q - 1 := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_one _ (map_zero q) (map_one q)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change ((g.val - 1).map q) i j = 0 ↔ (g.val.map q) i j = (1 : Matrix (Fin r) (Fin r) (PowerSeries B ⧸ Ideal.span {sX^n})) i j
  rw [he, Matrix.sub_apply, sub_eq_zero]

private theorem jet_kernel_unit (n : ℕ) (hn : 0 < n) (Z : MatS) :
    ∃ g : GL (Fin r) (PowerSeries B), g.val = 1 + sX^n • Z ∧ inJetKernel sX n g := by
  have h : IsUnit (1 + sX^n • Z) := by
    simpa only [smul_neg, sub_neg_eq_add] using one_sub_X_pow_matrix_unit n hn (-Z)
  refine ⟨h.unit, h.unit_spec, ?_⟩
  intro i j
  rw [h.unit_spec, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

end OrdinaryOrbit

section NilpotentChart

open scoped Matrix

private theorem twisted_jet_lift_unique {B : Type*} [CommRing B] {r N n : ℕ}
    (φ : PowerSeries B →+* PowerSeries B) (t : PowerSeries B) (I : Ideal (PowerSeries B))
    [IsAdicComplete I (PowerSeries B)] (hX : PowerSeries.X ∈ I) (htI : t ∈ I)
    (hφ : φ PowerSeries.X = PowerSeries.X*t) (hI : I.map φ ≤ I) (hreg : IsRegular t)
    (hn : 2*N < n) (C D : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C)
    (u v : GL (Fin r) (PowerSeries B)) :
    let i := Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries B) (Localization.Away t))
    let j := i.comp (Matrix.GeneralLinearGroup.map φ)
    u.val.map (PowerSeries.trunc n) = v.val.map (PowerSeries.trunc n) →
      i u * C = D * j u → i v * C = D * j v → u = v := by
  intro i j htr hu hv
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B)^n})
  let red := Matrix.GeneralLinearGroup.map (n := Fin r) q
  have hred : red u = red v := by
    rw [Matrix.GeneralLinearGroup.ext_iff]
    intro a b
    change q (u.val a b) = q (v.val a b)
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro k hk
    have he := congrArg (fun M : Matrix (Fin r) (Fin r) B[X] => (M a b).coeff k) htr
    simp only [Matrix.map_apply, PowerSeries.coeff_trunc, ite_eq_left hk] at he
    rw [map_sub, he, sub_self]
  let w := v⁻¹ * u
  have hw : inJetKernel PowerSeries.X n w := by
    have hrw : red w = 1 := by
      dsimp only [w]
      rw [map_mul, map_inv, hred, inv_mul_cancel]
    intro a b
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub]
    apply sub_eq_zero.mpr
    have he := congrArg (fun g : GL (Fin r) (PowerSeries B ⧸ Ideal.span {PowerSeries.X^n}) =>
      g.val a b) hrw
    have hq1 : (1 : Matrix (Fin r) (Fin r) (PowerSeries B)).map q = 1 :=
      Matrix.map_one _ (map_zero q) (map_one q)
    exact he.trans (congrArg
      (fun M : Matrix (Fin r) (Fin r) (PowerSeries B ⧸ Ideal.span {PowerSeries.X^n}) => M a b)
      hq1).symm
  have hv' : (i v)⁻¹ * D = C * (j v)⁻¹ := by
    calc
      _ = (i v)⁻¹ * (D * j v) * (j v)⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      _ = _ := by rw [← hv, inv_mul_cancel_left]
  have hw' : i w * C * (j w)⁻¹ = C := by
    have he : i w * C = C * j w := by
      dsimp only [w]
      rw [map_mul, map_inv, map_mul, map_inv, mul_assoc, hu, ← mul_assoc, hv', mul_assoc]
    rw [he, mul_inv_cancel_right]
  have K := (adic_kernel_orbits φ PowerSeries.X t I hX htI hφ hI hreg N n hn C C hC).1
  have h1 : inJetKernel (PowerSeries.X : PowerSeries B) n (1 : GL (Fin r) (PowerSeries B)) := by
    intro a b
    change PowerSeries.X^n ∣ ((1 : Matrix (Fin r) (Fin r) (PowerSeries B)) - 1) a b
    rw [sub_self, Matrix.zero_apply]
    exact dvd_zero _
  have hw1 : w = 1 := K w 1 hw h1 (by
    simpa only [i, j, MonoidHom.comp_apply, map_one, inv_one, mul_one, one_mul] using hw')
  exact (inv_mul_eq_one.mp (show v⁻¹ * u = 1 from hw1)).symm

end NilpotentChart

section PolynomialAction
variable {B : Type u} [CommRing B] {P Ψ : B[X]} {N n r : ℕ}

private theorem jet_frame_rep (x : BoundedFrame P N n r) :
    ∃ M ∈ x.β, (∀ v, M.mulVec v ∈ x.U) ∧
      ∀ L ∈ x.β, ∀ v, ∃ z ∈ x.U, (L - M).mulVec v = (Polynomial.X : B[X])^n • z := by
  obtain ⟨M, hm, _, _, hβ⟩ := x.basis
  rw [hβ]
  refine ⟨M, ?_, hm, fun L hL => hL⟩
  intro v
  exact ⟨0, x.U.zero_mem, by rw [sub_self, Matrix.zero_mulVec, smul_zero]⟩

private theorem jet_frame_mem (x : BoundedFrame P N n r) {M : Mat B[X] r} (hM : M ∈ x.β)
    (v : Fin r → B[X]) : M.mulVec v ∈ x.U := by
  obtain ⟨L, _, hL, h⟩ := jet_frame_rep x
  obtain ⟨z, hz, he⟩ := h M hM v
  rw [Matrix.sub_mulVec] at he
  rw [sub_eq_iff_eq_add.mp he]
  exact x.U.add_mem (x.U.smul_mem _ hz) (hL v)

private theorem jet_action_id (σ : B →+* B) (Ψ : B[X])
    (g : BasisJet B n r) (x : BoundedFrame P N n r) (hg : g.M = 1) :
    jetActionGraph σ Ψ g x x := by
  dsimp only [jetActionGraph]
  rw [hg, Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · intro v
    simp only [Matrix.one_mulVec]
    constructor
    · exact fun hv => ⟨v, hv, 0, by rw [smul_zero, add_zero]⟩
    · rintro ⟨u, hu, z, rfl⟩
      exact x.U.add_mem hu (x.lower z)
  · intro M hM L hL v
    obtain ⟨K, _, _, h⟩ := jet_frame_rep x
    obtain ⟨a, ha, ea⟩ := h M hM v
    obtain ⟨b, hb, eb⟩ := h L hL v
    refine ⟨b - a, x.U.sub_mem hb ha, ?_⟩
    rw [mul_one, one_mul, smul_sub, ← eb, ← ea, ← Matrix.sub_mulVec, sub_sub_sub_cancel_right]

private theorem jet_map_error (σ : B →+* B)
    (hd : (Polynomial.X : B[X])^n * P^(2*N) ∣ Ψ^n) {K H : Mat B[X] r}
    (hk : ∀ i j, (Polynomial.X : B[X])^n ∣ (K - H) i j) :
    let Φ := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
    ∃ Z W : Mat B[X] r, K = H + (Polynomial.X : B[X])^n • Z ∧
      K.map Φ = H.map Φ + (Polynomial.X : B[X])^n • (P^(2*N) • W) := by
  intro Φ
  choose Z hZ using hk
  have he : K = H + (Polynomial.X : B[X])^n • (Matrix.of Z) := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact Matrix.ext hZ
  obtain ⟨w, hw⟩ := hd
  have hX : Φ Polynomial.X = Ψ := Polynomial.eval₂_X _ _
  refine ⟨Matrix.of Z, w • (Matrix.of Z).map Φ, he, ?_⟩
  rw [he, Matrix.map_add _ (map_add _), Matrix.map_smulₛₗ Φ Φ _ (fun _ => map_mul Φ _ _),
    map_pow, hX, hw, mul_smul, mul_smul]

private theorem jet_composite_lattice {x y z : BoundedFrame P N n r} {A D : Mat B[X] r}
    (hx : ∀ v, v ∈ y.U ↔ ∃ u ∈ x.U, ∃ w, v = A.mulVec u + P^(2*N) • w)
    (hy : ∀ v, v ∈ z.U ↔ ∃ u ∈ y.U, ∃ w, v = D.mulVec u + P^(2*N) • w)
    (W : Mat B[X] r) (v : Fin r → B[X]) :
    v ∈ z.U ↔ ∃ u ∈ x.U, ∃ w, v = (D*A + (Polynomial.X : B[X])^n • (P^(2*N) • W)).mulVec u +
      P^(2*N) • w := by
  have he (u) : (D*A + (Polynomial.X : B[X])^n • (P^(2*N) • W)).mulVec u =
      D.mulVec (A.mulVec u) + P^(2*N) • ((Polynomial.X : B[X])^n • W.mulVec u) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_comm, Matrix.mulVec_mulVec]
  constructor
  · intro hv
    obtain ⟨a, ha, w, rfl⟩ := (hy v).mp hv
    obtain ⟨u, hu, b, rfl⟩ := (hx a).mp ha
    refine ⟨u, hu, D.mulVec b + w - (Polynomial.X : B[X])^n • W.mulVec u, ?_⟩
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc, add_assoc, ← smul_add _ ((Polynomial.X : B[X])^n • W.mulVec u),
      add_sub_cancel, smul_add]
  · rintro ⟨u, hu, w, rfl⟩
    refine (hy _).mpr ⟨A.mulVec u, (hx _).mpr ⟨u, hu, 0, by rw [smul_zero, add_zero]⟩,
      (Polynomial.X : B[X])^n • W.mulVec u + w, ?_⟩
    rw [he, add_assoc, smul_add]

private theorem jet_action_mul (σ : B →+* B) (hd : (Polynomial.X : B[X])^n * P^(2*N) ∣ Ψ^n)
    (g h k : BasisJet B n r) (x y z : BoundedFrame P N n r)
    (hg : jetActionGraph σ Ψ g x y) (hh : jetActionGraph σ Ψ h y z)
    (hk : ∀ i j, (Polynomial.X : B[X])^n ∣ (k.M - h.M*g.M) i j) :
    jetActionGraph σ Ψ k x z := by
  let Φ := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
  let D := h.M.map Φ
  obtain ⟨Z, W, he, hf⟩ := jet_map_error σ hd hk
  rw [Matrix.map_mul] at hf
  dsimp only [jetActionGraph]
  rw [hf]
  refine ⟨jet_composite_lattice hg.1 hh.1 W, ?_⟩
  intro M hM L hL u
  obtain ⟨K, hK, _⟩ := jet_frame_rep y
  obtain ⟨a, ha, ea⟩ := hg.2 M hM K hK u
  obtain ⟨b, hb, eb⟩ := hh.2 K hK L hL (g.M.mulVec u)
  have ha' : D.mulVec a ∈ z.U :=
    (hh.1 _).mpr ⟨a, ha, 0, by rw [smul_zero, add_zero]⟩
  refine ⟨b + D.mulVec a + L.mulVec (Z.mulVec u) - P^(2*N) • W.mulVec (M.mulVec u),
    z.U.sub_mem (z.U.add_mem (z.U.add_mem hb ha') (jet_frame_mem z hL _)) (z.lower _), ?_⟩
  rw [he, smul_sub, smul_add, smul_add, ← eb, ← Matrix.mulVec_smul, ← ea]
  simp only [D, Φ, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

private theorem jet_inverse (g : BasisJet B n r) :
    ∃ (G : Mat B[X] r) (s : B[X]), G * g.M = (1 + Polynomial.X^n * s) • 1 ∧
      g.M * G = (1 + Polynomial.X^n * s) • 1 := by
  let I : Ideal B[X] := Ideal.span {Polynomial.X^n}
  let q := Ideal.Quotient.mk I
  have hu : IsUnit (Polynomial.constantCoeff g.M.det) := by
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.unit
  have hq : IsUnit (q g.M.det) := by
    rw [Polynomial.constantCoeff_apply] at hu
    have hx : IsNilpotent (q Polynomial.X) := by
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
    obtain ⟨b, hb⟩ := Polynomial.X_dvd_sub_C (p := g.M.det)
    rw [sub_eq_iff_eq_add.mp hb, map_add, map_mul]
    exact ((Commute.all _ _).isNilpotent_mul_right hx).isUnit_add_right_of_commute
      ((hu.map Polynomial.C).map q) (.all _ _)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (↑hq.unit⁻¹)
  have hd : Polynomial.X^n ∣ a * g.M.det - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, map_mul, map_one, ha]
    exact sub_eq_zero.mpr hq.val_inv_mul
  obtain ⟨s, hs⟩ := hd
  have he := (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  refine ⟨a • g.M.adjugate, s, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, he]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, he]

private theorem jet_inverse_eval (σ : B →+* B) (hd : (Polynomial.X : B[X])^n * P^(2*N) ∣ Ψ^n)
    (g : BasisJet B n r) :
    let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ)
    ∃ (D : Mat B[X] r) (d : B[X]), D * A = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1 ∧
      A * D = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1 := by
  let Φ := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
  obtain ⟨G, s, hG, hg⟩ := jet_inverse g
  obtain ⟨w, hw⟩ := hd
  have hX : Φ Polynomial.X = Ψ := Polynomial.eval₂_X _ _
  refine ⟨G.map Φ, w * Φ s, ?_, ?_⟩
  all_goals
    rw [← Matrix.map_mul]
    first | rw [hG] | rw [hg]
    rw [Matrix.map_smulₛₗ Φ Φ _ (fun _ => map_mul Φ _ _), Matrix.map_one _ (map_zero Φ) (map_one Φ),
      map_add, map_one, map_mul, map_pow, hX, hw, mul_assoc, mul_assoc]

private theorem jet_mul_inverse {A D : Mat B[X] r} {a b : B[X]}
    (h : D * A = (1 + a * b) • 1) (v : Fin r → B[X]) :
    D.mulVec (A.mulVec v) = v + a • (b • v) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
    one_smul, mul_smul]

private theorem jet_quotient (x : BoundedFrame P N n r) {A D : Mat B[X] r} {d : B[X]}
    (hd : D * A = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1) :
    let U := x.U.comap D.mulVecLin
    Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B) ∧
      Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B) := by
  intro U
  let q := (x.U.restrictScalars B).mkQ
  let f := q.comp (D.mulVecLin.restrictScalars B)
  have hk : U.restrictScalars B = LinearMap.ker f := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (x.U.restrictScalars B) y
    refine ⟨A.mulVec v, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      jet_mul_inverse hd, map_add, add_eq_left, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mul_smul]
    exact x.U.smul_mem _ (x.lower _)
  let e := (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)
  have := x.finite
  have := x.flat
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

private theorem jet_image_lattice (x : BoundedFrame P N n r)
    {A D : Mat B[X] r} {d : B[X]}
    (hd : D * A = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1)
    (ha : A * D = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1) :
    let U := x.U.comap D.mulVecLin
    (∀ v, P^(2*N) • v ∈ U) ∧ (∀ v ∈ x.U, A.mulVec v ∈ U) ∧
    ∀ v, v ∈ U ↔ ∃ u ∈ x.U, ∃ w, v = A.mulVec u + P^(2*N) • w := by
  intro U
  have hlow (v) : P^(2*N) • v ∈ U := by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    exact x.lower _
  have hmap (v) (hv : v ∈ x.U) : A.mulVec v ∈ U := by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, jet_mul_inverse hd]
    exact x.U.add_mem hv (x.U.smul_mem _ (x.U.smul_mem _ hv))
  refine ⟨hlow, hmap, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · refine ⟨D.mulVec v, hv, -((Polynomial.X : B[X])^n • (d • v)), ?_⟩
    rw [jet_mul_inverse ha, mul_smul, smul_neg, smul_comm, add_neg_cancel_right]
  · rintro ⟨u, hu, w, rfl⟩
    exact U.add_mem (hmap u hu) (hlow w)

private theorem jet_frame_surject (x : BoundedFrame P N n r)
    {A D G H M : Mat B[X] r} {d s : B[X]}
    (ha : A * D = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1)
    (hG : G * H = (1 + Polynomial.X^n * s) • 1)
    (hM : ∀ v, M.mulVec v ∈ x.U)
    (hs : ∀ y ∈ x.U, ∃ v, ∃ z ∈ x.U, y = M.mulVec v + (Polynomial.X : B[X])^n • z)
    (U : Submodule B[X] (Fin r → B[X]))
    (hlow : ∀ v, P^(2*N) • v ∈ U)
    (hmap : ∀ v ∈ x.U, A.mulVec v ∈ U) (hback : ∀ v ∈ U, D.mulVec v ∈ x.U) :
    ∀ y ∈ U, ∃ v, ∃ z ∈ U, y = (A * M * G).mulVec v + (Polynomial.X : B[X])^n • z := by
  intro y hy
  obtain ⟨v, z, hz, he⟩ := hs _ (hback _ hy)
  refine ⟨H.mulVec v, A.mulVec z - P^(2*N) • (d • y) - s • A.mulVec (M.mulVec v),
    U.sub_mem (U.sub_mem (hmap z hz) (hlow _)) (U.smul_mem s (hmap _ (hM v))), ?_⟩
  have e := jet_mul_inverse ha y
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, mul_smul] at e
  rw [← Matrix.mulVec_mulVec, jet_mul_inverse hG, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub, smul_sub]
  exact (eq_sub_of_add_eq e.symm).trans (by abel)

private theorem jet_frame_inject (x : BoundedFrame P N n r)
    {A D G H M : Mat B[X] r} {d s : B[X]}
    (hd : D * A = (1 + Polynomial.X^n * (P^(2*N) * d)) • 1)
    (hH : H * G = (1 + Polynomial.X^n * s) • 1)
    (hi : ∀ v, (∃ z ∈ x.U, M.mulVec v = (Polynomial.X : B[X])^n • z) →
      ∀ i, Polynomial.X^n ∣ v i) (v : Fin r → B[X])
    (hv : ∃ z ∈ x.U.comap D.mulVecLin, (A * M * G).mulVec v = (Polynomial.X : B[X])^n • z) :
    ∀ i, Polynomial.X^n ∣ v i := by
  obtain ⟨z, hz, he⟩ := hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
  have h := jet_mul_inverse hd (M.mulVec (G.mulVec v))
  rw [he, Matrix.mulVec_smul, mul_smul] at h
  have hgv := hi (G.mulVec v) ⟨D.mulVec z - P^(2*N) • (d • M.mulVec (G.mulVec v)),
    x.U.sub_mem hz (x.lower _), by rw [smul_sub]; exact eq_sub_of_add_eq h.symm⟩
  choose w hw using hgv
  have hw' : G.mulVec v = (Polynomial.X : B[X])^n • w := funext hw
  have e := jet_mul_inverse hH v
  rw [hw', Matrix.mulVec_smul] at e
  have he' : v = (Polynomial.X : B[X])^n • (H.mulVec w - s • v) := by
    rw [smul_sub]
    exact eq_sub_of_add_eq e.symm
  exact fun i => ⟨_, congrFun he' i⟩

private theorem jet_frame_eqn (x : BoundedFrame P N n r)
    {A G H M : Mat B[X] r} {s : B[X]}
    (hG : G * H = (1 + Polynomial.X^n * s) • 1)
    (hM : ∀ v, M.mulVec v ∈ x.U)
    (U : Submodule B[X] (Fin r → B[X])) (hmap : ∀ v ∈ x.U, A.mulVec v ∈ U)
    {K L : Mat B[X] r}
    (hK : ∀ v, ∃ z ∈ x.U, (K - M).mulVec v = (Polynomial.X : B[X])^n • z)
    (hL : ∀ v, ∃ z ∈ U, (L - A*M*G).mulVec v = (Polynomial.X : B[X])^n • z)
    (v : Fin r → B[X]) :
    ∃ z ∈ U, (L * H - A * K).mulVec v = (Polynomial.X : B[X])^n • z := by
  obtain ⟨a, ha, ea⟩ := hK v
  obtain ⟨b, hb, eb⟩ := hL (H.mulVec v)
  rw [Matrix.sub_mulVec] at ea
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, jet_mul_inverse hG,
    ← Matrix.mulVec_mulVec] at eb
  refine ⟨b + s • A.mulVec (M.mulVec v) - A.mulVec a,
    U.sub_mem (U.add_mem hb (U.smul_mem _ (hmap _ (hM _)))) (hmap _ ha), ?_⟩
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sub_eq_iff_eq_add.mp eb, sub_eq_iff_eq_add.mp ea]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_add]
  abel

private theorem jet_action_exists (σ : B →+* B) (hd : (Polynomial.X : B[X])^n * P^(2*N) ∣ Ψ^n)
    (g : BasisJet B n r) (x : BoundedFrame P N n r) :
    ∃ y, jetActionGraph σ Ψ g x y := by
  let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ)
  obtain ⟨G, s, hG, hg⟩ := jet_inverse g
  obtain ⟨D, d, hD, ha⟩ := jet_inverse_eval σ hd g
  let U := x.U.comap D.mulVecLin
  obtain ⟨hlow, hmap, hu⟩ := jet_image_lattice x hD ha
  obtain ⟨hfin, hproj⟩ := jet_quotient x hD
  obtain ⟨M, hM, hs, hi, he⟩ := x.basis
  let β := {L : Mat B[X] r | ∀ v, ∃ z ∈ U, (L - A*M*G).mulVec v = (Polynomial.X : B[X])^n • z}
  have hb : frameModulo n U β := by
    refine ⟨A*M*G, ?_, jet_frame_surject x ha hG hM hs U hlow hmap (fun _ h => h),
      jet_frame_inject x hD hg hi, rfl⟩
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hmap _ (hM _)
  refine ⟨⟨U, hlow, hfin, hproj, β, hb⟩, hu, ?_⟩
  intro K hK L hL v
  rw [he] at hK
  exact jet_frame_eqn x hG hM U hmap hK hL v

private theorem jet_action_subset (σ : B →+* B) (g : BasisJet B n r)
    {x y z : BoundedFrame P N n r} (hy : jetActionGraph σ Ψ g x y)
    (hz : jetActionGraph σ Ψ g x z) (hu : y.U = z.U) : y.β ⊆ z.β := by
  intro L hL
  obtain ⟨G, s, _, hg⟩ := jet_inverse g
  obtain ⟨M, hM, _⟩ := jet_frame_rep x
  obtain ⟨K, hK, _, _, hβ⟩ := z.basis
  have hk : K ∈ z.β := by
    rw [hβ]
    intro v
    exact ⟨0, z.U.zero_mem, by rw [sub_self, Matrix.zero_mulVec, smul_zero]⟩
  rw [hβ]
  intro v
  obtain ⟨a, ha, ea⟩ := hy.2 M hM L hL (G.mulVec v)
  obtain ⟨b, hb, eb⟩ := hz.2 M hM K hk (G.mulVec v)
  have hL' := jet_frame_mem y hL v
  rw [hu] at ha hL'
  refine ⟨a - b - s • (L - K).mulVec v, z.U.sub_mem (z.U.sub_mem ha hb)
    (z.U.smul_mem _ (by rw [Matrix.sub_mulVec]; exact z.U.sub_mem hL' (hK v))), ?_⟩
  rw [smul_sub, smul_sub, ← ea, ← eb, ← Matrix.sub_mulVec, sub_sub_sub_cancel_right,
    ← sub_mul, ← Matrix.mulVec_mulVec, jet_mul_inverse hg, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, add_sub_cancel_right]

private theorem jet_action (σ : B →+* B) (hd : (Polynomial.X : B[X])^n * P^(2*N) ∣ Ψ^n)
    (g : BasisJet B n r) (x : BoundedFrame P N n r) :
    ∃! y, jetActionGraph σ Ψ g x y := by
  obtain ⟨y, hy⟩ := jet_action_exists σ hd g x
  refine ⟨y, hy, fun z hz => ?_⟩
  have hu : z.U = y.U := Submodule.ext fun v => (hz.1 v).trans (hy.1 v).symm
  have hb : z.β = y.β :=
    Set.Subset.antisymm (jet_action_subset σ g hz hy hu) (jet_action_subset σ g hy hz hu.symm)
  cases z
  cases y
  congr
end PolynomialAction

section Arrow
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MP" => Matrix (Fin r) (Fin r) B[X]
local notation "MS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "GLS" => GL (Fin r) (PowerSeries B)

private theorem lift_polynomial_jet {n : ℕ} (g : BasisJet B n r) :
    ∃ u : GLS, u.val = g.M.map i₀ ∧ u.val.map (PowerSeries.trunc n) = g.M := by
  have h : IsUnit (g.M.map i₀) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_map]
    have he : (PowerSeries.constantCoeff : PowerSeries B → B) ∘ i₀ =
        Polynomial.constantCoeff := funext Polynomial.constantCoeff_coe
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.unit
  refine ⟨h.unit, h.unit_spec, ?_⟩
  rw [h.unit_spec]
  ext i j k
  simp only [Matrix.map_apply, PowerSeries.coeff_trunc]
  split
  · exact Polynomial.coeff_coe _ _
  · exact (g.trunc i j k (by omega)).symm

private theorem ordinary_orbit_from_graph {P Ψ : B[X]} {N n : ℕ} (hn : 0 < n)
    {t : PowerSeries B} (ht : Associated t (P : PowerSeries B)) (hreg : IsRegular t)
    (σ : B →+* B) (φ : PowerSeries B →+* PowerSeries B) (hφX : φ sX = sX*t)
    (hφC : ∀ b, φ (PowerSeries.C b) = PowerSeries.C (σ b))
    (hrem : sX^n * (P : PowerSeries B)^(2*N) ∣ sX*t - (Ψ : PowerSeries B))
    (C D : GL (Fin r) (Localization.Away t)) (hD : adicBound t N D)
    (x y : BoundedFrame P N n r) (hx : presentsComparison C x)
    (hy : presentsComparison D y)
    (g : BasisJet B n r) (hg : jetActionGraph σ Ψ g x y)
    (u : GLS) (hu : u.val = g.M.map i₀) :
    ∃ w : GLS, inJetKernel sX n (w * u⁻¹) ∧
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries B) (Localization.Away t)) w * C =
        D * Matrix.GeneralLinearGroup.map ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ) u := by
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  let G := Matrix.GeneralLinearGroup.map (n := Fin r) i
  let j := Matrix.GeneralLinearGroup.map (n := Fin r) (i.comp φ)
  let T := (P : PowerSeries B)^(2*N)
  obtain ⟨A, hA, hAx⟩ := hx
  obtain ⟨L, hL, hLy⟩ := hy
  obtain ⟨L', E, hL', _, hLE, _⟩ := bound_integral_factorization ht hreg N r D hD
  have hi : Function.Injective i := IsLocalization.injectiveₛ (M := Submonoid.powers t)
    (Localization.Away t) (fun z hz => by
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff z t).mp hz
      exact hreg.pow k)
  have hLL : L' = L := Matrix.ext fun a b =>
    hi (congrArg (fun M : Matrix (Fin r) (Fin r) _ => M a b) (hL'.trans hL.symm))
  subst L'
  obtain ⟨M, hM, _, _⟩ := jet_frame_rep x
  obtain ⟨M', hM', _, _⟩ := jet_frame_rep y
  obtain ⟨Z₁, hZ₁⟩ := (hAx.2 M).mp hM
  obtain ⟨Z₂, hZ₂⟩ := (hLy.2 M').mp hM'
  obtain ⟨v, hv, hkv⟩ := jet_kernel_unit n hn Z₁
  obtain ⟨v', hv', hkv'⟩ := jet_kernel_unit n hn Z₂
  rw [← hv] at hZ₁
  rw [← hv'] at hZ₂
  let F := u.val.map φ
  let H := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ)
  obtain ⟨Q, hQ⟩ := matrix_sub_divisibility (sX^n*T) F (H.map i₀) (by
    intro a b
    simp only [F, H, Matrix.sub_apply, Matrix.map_apply, hu]
    exact substitution_polynomial_error σ Ψ φ hφX hφC _ hrem _)
  obtain ⟨Z, hZ⟩ := (polynomial_frame_matrix_error hLy.1 n (M' * g.M - H * M)).mp
    (hg.2 M hM M' hM')
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← hu, hZ₁, hZ₂] at hZ
  have hH : H.map i₀ = F - (sX^n*T) • Q := by
    rw [← hQ, sub_sub_cancel]
  have hLE' : L * E = T • 1 := hLE
  rw [hH, Matrix.sub_mul, Matrix.smul_mul, ← smul_smul] at hZ
  have herr : T • (Q * (A * v.val)) = L * (E * Q * (A * v.val)) := by
    rw [← Matrix.mul_assoc L (E * Q), ← Matrix.mul_assoc L E, hLE', Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul]
  rw [herr] at hZ
  have hmain : F * A * v.val = L * (v'.val * u.val + sX^n • (E * Q * (A * v.val) - Z)) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc L v'.val,
      Matrix.mul_assoc F A, smul_sub, ← hZ]
    abel
  let W := v'.val * u.val + sX^n • (E * Q * (A * v.val) - Z)
  have hW : IsUnit W := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    dsimp only [W]
    rw [Matrix.map_add _ (map_add _), Matrix.map_smulₛₗ PowerSeries.constantCoeff
      PowerSeries.constantCoeff _ (fun _ => map_mul _ _ _), map_pow,
      PowerSeries.constantCoeff_X, zero_pow hn.ne', zero_smul, add_zero,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (v'.isUnit.mul u.isUnit)).map _
  let w := hW.unit * v⁻¹
  have hw : w.val = W * v⁻¹.val := by rw [Units.val_mul, hW.unit_spec]
  have hFw : F * A = L * w.val := by
    rw [hw, ← Matrix.mul_assoc, ← hmain, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  let q := Ideal.Quotient.mk (Ideal.span {sX^n})
  let red := Matrix.GeneralLinearGroup.map (n := Fin r) q
  have hq : q (sX^n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hkvq : red v = 1 := (jet_kernel_quotient n v).mp hkv
  have hkvq' : red v' = 1 := (jet_kernel_quotient n v').mp hkv'
  have hWq : red hW.unit = red (v' * u) := by
    apply Units.ext
    change hW.unit.val.map q = (v'.val * u.val).map q
    rw [hW.unit_spec]
    dsimp only [W]
    rw [Matrix.map_add _ (map_add _), Matrix.map_smulₛₗ q q _ (fun _ => map_mul q _ _),
      hq, zero_smul, add_zero]
  have hkernel : inJetKernel sX n (w * u⁻¹) := by
    apply (jet_kernel_quotient n _).mpr
    change red ((hW.unit * v⁻¹) * u⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, hWq, map_mul, hkvq, hkvq',
      one_mul, inv_one, mul_one, mul_inv_cancel]
  refine ⟨w, hkernel, ?_⟩
  have hP : IsUnit (i (P : PowerSeries B)) := by
    obtain ⟨a, ha⟩ := ht
    rw [← ha, map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit t).mul (a.isUnit.map i)
  have hloc := congrArg (fun M : MS => M.map i) hFw
  rw [Matrix.map_mul, Matrix.map_mul, hA, hL, Matrix.mul_smul, Matrix.smul_mul] at hloc
  have he : j u * C⁻¹ = D⁻¹ * G w := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact (hP.pow N).mul_right_inj.mp (congrArg (fun M : Matrix (Fin r) (Fin r) _ => M a b) hloc)
  change G w * C = D * j u
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_assoc, inv_mul_cancel, mul_one]

end Arrow

section OrbitInvariance
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "GLS" => GL (Fin r) (PowerSeries B)

private theorem jet_kernel_matrix {n : ℕ} (k : GLS) (hk : inJetKernel sX n k) :
    ∃ Z : MS, k.val = 1 + sX^n • Z := by
  obtain ⟨Z, hZ⟩ := matrix_sub_divisibility (sX^n) k.val 1 hk
  exact ⟨Z, eq_add_of_sub_eq' hZ⟩

private theorem frame_kernel_invariant {P : B[X]} {N n : ℕ} (hn : 0 < n)
    (A : MS) (x : BoundedFrame P N n r) (hx : presentsFrame A x)
    (k : GLS) (hk : inJetKernel sX n k) : presentsFrame (A * k.val) x := by
  constructor
  · intro z
    rw [hx.1]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨k⁻¹.val.mulVec v, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Units.mul_inv, Matrix.mul_one, hv]⟩
    · rintro ⟨v, hv⟩
      exact ⟨k.val.mulVec v, by rw [Matrix.mulVec_mulVec, hv]⟩
  · intro M
    rw [hx.2]
    constructor
    · rintro ⟨Z, hZ⟩
      obtain ⟨v, hv, hkv⟩ := jet_kernel_unit n hn Z
      have hkv' : inJetKernel sX n (k⁻¹ * v) := by
        rw [jet_kernel_quotient] at hk hkv ⊢
        rw [map_mul, map_inv, hk, hkv, inv_one, mul_one]
      obtain ⟨W, hW⟩ := jet_kernel_matrix _ hkv'
      refine ⟨W, ?_⟩
      rw [← hW, Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A,
        Units.mul_inv, Matrix.mul_one, hv, hZ]
    · rintro ⟨Z, hZ⟩
      obtain ⟨v, hv, hkv⟩ := jet_kernel_unit n hn Z
      have hkv' : inJetKernel sX n (k * v) := by
        rw [jet_kernel_quotient] at hk hkv ⊢
        rw [map_mul, hk, hkv, mul_one]
      obtain ⟨W, hW⟩ := jet_kernel_matrix _ hkv'
      exact ⟨W, by rw [← hW, Units.val_mul, hv, ← Matrix.mul_assoc, hZ]⟩

private theorem comparison_kernel_invariant {P : B[X]} {N n : ℕ} (hn : 0 < n)
    {t : PowerSeries B} (C : GL (Fin r) (Localization.Away t))
    (x : BoundedFrame P N n r) (hx : presentsComparison C x)
    (k : GLS) (hk : inJetKernel sX n k) :
    presentsComparison (Matrix.GeneralLinearGroup.map
      (algebraMap (PowerSeries B) (Localization.Away t)) k * C) x := by
  obtain ⟨A, hA, hAx⟩ := hx
  let i := algebraMap (PowerSeries B) (Localization.Away t)
  let G := Matrix.GeneralLinearGroup.map (n := Fin r) i
  have hki : inJetKernel sX n k⁻¹ := by
    rw [jet_kernel_quotient] at hk ⊢
    rw [map_inv, hk, inv_one]
  refine ⟨A * k⁻¹.val, ?_, frame_kernel_invariant hn A x hAx _ hki⟩
  rw [Matrix.map_mul, hA, Matrix.smul_mul, mul_inv_rev, ← map_inv, Units.val_mul]
  rfl

end OrbitInvariance

section TwistedArrow
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "GLS" => GL (Fin r) (PowerSeries B)

private theorem same_jet_iff {n : ℕ} (u v : GLS) :
    u.val.map (PowerSeries.trunc n) = v.val.map (PowerSeries.trunc n) ↔
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {sX^n})) u =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {sX^n})) v := by
  let q := Ideal.Quotient.mk (Ideal.span {sX^n})
  rw [Matrix.GeneralLinearGroup.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  change PowerSeries.trunc n (u.val a b) = PowerSeries.trunc n (v.val a b) ↔
    q (u.val a b) = q (v.val a b)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h k hk
    have he := congrArg (fun p : B[X] => p.coeff k) h
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk] at he
    rw [map_sub, he, sub_self]
  · intro h
    ext k
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split
    · exact sub_eq_zero.mp (by rw [← map_sub]; exact h k ‹k < n›)
    · rfl

private theorem bound_twist {t : PowerSeries B} {N : ℕ}
    (φ : PowerSeries B →+* PowerSeries B)
    (C : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C) (u : GLS) :
    let i := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap (PowerSeries B) (Localization.Away t))
    let j := Matrix.GeneralLinearGroup.map (n := Fin r) ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ)
    adicBound t N (i u * C * (j u)⁻¹) := by
  intro i j
  obtain ⟨A, E, hA, hE⟩ := hC
  let v := Matrix.GeneralLinearGroup.map φ u
  refine ⟨u.val * A * v⁻¹.val, v.val * E * u⁻¹.val, ?_, ?_⟩
  · rw [Matrix.map_mul, Matrix.map_mul, hA, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · rw [Matrix.map_mul, Matrix.map_mul, hE, Matrix.mul_smul, Matrix.smul_mul,
      mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    rfl

private theorem graph_arrow_lift {P Ψ : B[X]} {N n : ℕ} (hn : 2*N < n)
    {t : PowerSeries B} (ht : Associated t (P : PowerSeries B)) (hreg : IsRegular t)
    (σ : B →+* B) (φ : PowerSeries B →+* PowerSeries B) (hφX : φ sX = sX*t)
    (hφC : ∀ b, φ (PowerSeries.C b) = PowerSeries.C (σ b))
    (hrem : sX^n * (P : PowerSeries B)^(2*N) ∣ sX*t - (Ψ : PowerSeries B))
    (I : Ideal (PowerSeries B)) [IsAdicComplete I (PowerSeries B)]
    (hX : sX ∈ I) (htI : t ∈ I) (hI : I.map φ ≤ I)
    (C D : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C) (hD : adicBound t N D)
    (x y : BoundedFrame P N n r) (hx : presentsComparison C x) (hy : presentsComparison D y)
    (g : BasisJet B n r) (hg : jetActionGraph σ Ψ g x y) :
    ∃ u : GLS, u.val.map (PowerSeries.trunc n) = g.M ∧
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries B) (Localization.Away t)) u * C =
      D * Matrix.GeneralLinearGroup.map ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ) u := by
  have hn' : 0 < n := by omega
  obtain ⟨u, hu, hut⟩ := lift_polynomial_jet g
  obtain ⟨w, hw, he⟩ := ordinary_orbit_from_graph hn' ht hreg σ φ hφX hφC hrem C D hD x y hx hy g hg u hu
  let i := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap (PowerSeries B) (Localization.Away t))
  let j := Matrix.GeneralLinearGroup.map (n := Fin r) ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ)
  let C₀ := i u * C * (j u)⁻¹
  have hb : adicBound t N C₀ := bound_twist φ C hC u
  have ho : i (w * u⁻¹) * C₀ = D := by
    dsimp only [C₀]
    rw [map_mul, map_inv, mul_assoc, ← mul_assoc (i u)⁻¹, ← mul_assoc (i u)⁻¹,
      inv_mul_cancel, one_mul, ← mul_assoc, he, mul_inv_cancel_right]
  obtain ⟨k, hk, hke⟩ := (adic_kernel_orbits φ sX t I hX htI hφX hI hreg N n hn C₀ D hb).2.mpr
    ⟨w * u⁻¹, hw, ho⟩
  change i k * C₀ * (j k)⁻¹ = D at hke
  have hku : i (k * u) * C = D * j (k * u) := by
    rw [map_mul, map_mul, ← hke]
    simp only [C₀, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  refine ⟨k*u, ?_, hku⟩
  rw [← hut, same_jet_iff, map_mul, (jet_kernel_quotient n k).mp hk, one_mul]

end TwistedArrow

section ChartAssembly
open scoped Matrix
variable {B : Type*} [CommRing B] {r N n : ℕ}
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "GLS" => GL (Fin r) (PowerSeries B)

private theorem lift_jet_action_graph {P Ψ : B[X]} (hn : 2*N < n) (a : B)
    (ha : IsNilpotent a) (hp : P.IsDistinguishedAt (Ideal.span {a}))
    {t : PowerSeries B} (ht : Associated t (P : PowerSeries B)) (hreg : IsRegular t)
    (σ : B →+* B) (φ : PowerSeries B →+* PowerSeries B) (hφX : φ sX = sX*t)
    (hφC : ∀ b, φ (PowerSeries.C b) = PowerSeries.C (σ b))
    (hrem : sX^n * (P : PowerSeries B)^(2*N) ∣ sX*t - (Ψ : PowerSeries B))
    (hd : Polynomial.X^n * P^(2*N) ∣ Ψ^n)
    (I : Ideal (PowerSeries B)) [IsAdicComplete I (PowerSeries B)]
    (hX : sX ∈ I) (htI : t ∈ I) (hI : I.map φ ≤ I)
    (C D : GL (Fin r) (Localization.Away t)) (hC : adicBound t N C) (_hD : adicBound t N D)
    (x y : BoundedFrame P N n r) (hx : presentsComparison C x) (hy : presentsComparison D y)
    (g : BasisJet B n r) (u : GLS) (hut : u.val.map (PowerSeries.trunc n) = g.M)
    (hu : Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries B) (Localization.Away t)) u * C =
      D * Matrix.GeneralLinearGroup.map ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ) u) :
    jetActionGraph σ Ψ g x y := by
  have hn' : 0 < n := by omega
  obtain ⟨z, hz, _⟩ := jet_action σ hd g x
  obtain ⟨E, hE, hEz⟩ := comparison_frame_surjective a ha hp ht hn' z
  obtain ⟨v, hvt, hv⟩ := graph_arrow_lift hn ht hreg σ φ hφX hφC hrem I hX htI hI
    C E hC hE x z hx hEz g hz
  let i := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap (PowerSeries B) (Localization.Away t))
  let j := Matrix.GeneralLinearGroup.map (n := Fin r) ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ)
  let k := u * v⁻¹
  have hk : inJetKernel sX n k := by
    have he := same_jet_iff u v |>.mp (hut.trans hvt.symm)
    rw [jet_kernel_quotient]
    dsimp only [k]
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have hkv : i k * E * (j k)⁻¹ = D := by
    have hv' : (i v)⁻¹ * E = C * (j v)⁻¹ := by
      change i v * C = E * j v at hv
      calc
        _ = (i v)⁻¹ * (E * j v) * (j v)⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = _ := by rw [← hv, inv_mul_cancel_left]
    change i u * C = D * j u at hu
    dsimp only [k]
    calc
      _ = i u * C * (j u)⁻¹ := by
        rw [map_mul, map_inv, map_mul, map_inv, mul_inv_rev, inv_inv,
          mul_assoc (i u), hv']
        simp only [mul_assoc, inv_mul_cancel_left]
      _ = D := by rw [hu, mul_inv_cancel_right]
  obtain ⟨w, hw, he⟩ := (adic_kernel_orbits φ sX t I hX htI hφX hI hreg N n hn E D hE).2.mp
    ⟨k, hk, hkv⟩
  have hDz := comparison_kernel_invariant hn' E z hEz w hw
  rw [he] at hDz
  have hyz := comparison_frame_unique hreg D y z hy hDz
  rw [hyz]
  exact hz

private theorem nilpotent_bounded_chart (a : B) (ha : IsNilpotent a)
    (P Ψ : B[X]) (hp : P.IsDistinguishedAt (Ideal.span {a}))
    (h₀ : a ∣ P.coeff 0) {t : PowerSeries B} (ht : Associated t (P : PowerSeries B))
    (σ : B →+* B) (hσ : σ a = a) (hn : 2*N < n)
    (hΨ : Polynomial.X * P ∣ Ψ)
    (hrem : sX^n * (P : PowerSeries B)^(2*N) ∣ sX*t - (Ψ : PowerSeries B)) :
    boundedChart P Ψ t σ N n r := by
  obtain ⟨φ, hφ, hcom, hX, htI, hφX, hI, hreg⟩ := nilpotent_chart_data a ha P hp h₀ t ht σ hσ
  let I := (Ideal.span {a}).comap PowerSeries.constantCoeff
  let : IsAdicComplete I (PowerSeries B) := hcom
  have hn' : 0 < n := by omega
  have hd : Polynomial.X^n * P^(2*N) ∣ Ψ^n := by
    obtain ⟨v, hv⟩ := hΨ
    exact bounded_jet_substitution _ _ v hv N n hn
  have hφC (b : B) : φ (PowerSeries.C b) = PowerSeries.C (σ b) := by
    rw [hφ, PowerSeries.map_C, PowerSeries.subst_C]
    rfl
  refine ⟨comparison_frame_existsUnique a ha hp ht N n r, comparison_frame_surjective a ha hp ht hn', ?_⟩
  intro C D x y hc hD hx hy g
  have hφ' : (fun f : PowerSeries B => PowerSeries.subst (sX*t) (PowerSeries.map σ f)) = φ :=
    funext fun f => (hφ f).symm
  dsimp only
  rw [hφ']
  have hconvert (u : GLS) :
      u.val.map (algebraMap (PowerSeries B) (Localization.Away t)) * C.val =
        D.val * (u.val.map φ).map (algebraMap (PowerSeries B) (Localization.Away t)) ↔
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries B) (Localization.Away t)) u * C =
      D * Matrix.GeneralLinearGroup.map ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ) u := by
    rw [Matrix.map_map]
    let i := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap (PowerSeries B) (Localization.Away t))
    let j := Matrix.GeneralLinearGroup.map (n := Fin r) ((algebraMap (PowerSeries B) (Localization.Away t)).comp φ)
    change (i u * C).val = (D * j u).val ↔ i u * C = D * j u
    exact ⟨fun h => Units.ext h, congrArg Units.val⟩
  constructor
  · constructor
    · intro hg
      obtain ⟨u, hut, hu⟩ := graph_arrow_lift hn ht hreg σ φ hφX hφC hrem I hX htI hI
        C D hc hD x y hx hy g hg
      exact ⟨u, hut, (hconvert u).mpr hu⟩
    · rintro ⟨u, hut, hu⟩
      exact lift_jet_action_graph hn a ha hp ht hreg σ φ hφX hφC hrem hd I hX htI hI
        C D hc hD x y hx hy g u hut ((hconvert u).mp hu)
  · intro u v hu hv
    exact twisted_jet_lift_unique φ t I hX htI hφX hI hreg hn C D hc u v
      (hu.1.trans hv.1.symm) ((hconvert u).mp hu.2) ((hconvert v).mp hv.2)

end ChartAssembly

section TensorCompletion
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

private theorem bounded_tensor_completion (π : O) (σ : V ≃ₐ[O] V)
    (P Ψ : V[X]) (hp : P.Monic) (hd : 0 < P.natDegree)
    (he : ∀ i < P.natDegree, algebraMap O V π ∣ P.coeff i)
    (t : PowerSeries V) (ht : Associated t (P : PowerSeries V))
    (N n r : ℕ) (hn : 2*N < n)
    (hΨ : Polynomial.X * P ∣ Ψ)
    (hrem : (PowerSeries.X : PowerSeries V)^n * (P : PowerSeries V)^(2*N) ∣
      PowerSeries.X*t - (Ψ : PowerSeries V))
    (R : Type u) [CommRing R] [Algebra O R] (nil : IsNilpotent (algebraMap O R π)) :
    let i := algebraMap V (V ⊗[O] R)
    boundedChart (P.map i) (Ψ.map i) (PowerSeries.map i t)
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)).toRingHom N n r := by
  intro i
  let B := V ⊗[O] R
  let a := algebraMap O B π
  let f := Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R)
  have ha : IsNilpotent a := by
    have h := nil.map (Algebra.TensorProduct.includeRight (A := V) (R := O) (B := R))
    rw [AlgHom.commutes] at h
    exact h
  have hπ : i (algebraMap O V π) = a := (IsScalarTower.algebraMap_apply O V B π).symm
  have hP : P.IsDistinguishedAt (Ideal.span {algebraMap O V π}) :=
    ⟨⟨fun {k} hk => Ideal.mem_span_singleton.mpr (he k hk)⟩, hp⟩
  have hPm := distinguished_polynomial_map i hP
  rw [Ideal.map_span, Set.image_singleton, hπ] at hPm
  have h₀ : a ∣ (P.map i).coeff 0 := by
    rw [Polynomial.coeff_map, ← hπ]
    exact map_dvd i (he 0 hd)
  have htm : Associated (PowerSeries.map i t) ((P.map i : B[X]) : PowerSeries B) := by
    obtain ⟨v, hv⟩ := ht
    refine ⟨Units.map (PowerSeries.map i).toMonoidHom v, ?_⟩
    change (PowerSeries.map i) t * (PowerSeries.map i) v.val = ((P.map i : B[X]) : PowerSeries B)
    rw [← map_mul, hv, Polynomial.polynomial_map_coe]
  have hf : f a = a := f.commutes π
  have hΨm : Polynomial.X * P.map i ∣ Ψ.map i := by
    have h := map_dvd (Polynomial.mapRingHom i) hΨ
    change (Polynomial.X * P).map i ∣ Ψ.map i at h
    simpa only [Polynomial.map_mul, Polynomial.map_X] using h
  have hremm := map_dvd (PowerSeries.map i) hrem
  rw [map_mul, map_pow, map_pow, PowerSeries.map_X, map_sub, map_mul, PowerSeries.map_X,
    ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at hremm
  exact nilpotent_bounded_chart a ha _ _ hPm h₀ htm f.toRingHom hf hn hΨm hremm

end TensorCompletion

section Assemble
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

private theorem jet_subst_base (P Ψ : V[X]) (hΨ : Polynomial.X * P ∣ Ψ)
    (N n : ℕ) (hn : 2*N < n) (R : Type u) [CommRing R] [Algebra O R] :
    let i := algebraMap V (V ⊗[O] R)
    Polynomial.X^n * (P.map i)^(2*N) ∣ (Ψ.map i)^n := by
  intro i
  obtain ⟨w, rfl⟩ := hΨ
  exact bounded_jet_substitution _ _ (w.map i) (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X]) _ _ hn

private theorem bounded_presentation_of_models (π : O) [IsAdicComplete (Ideal.span {π}) O]
    [Module.Finite O V] [Algebra.Etale O V] (σ : V ≃ₐ[O] V)
    (P : V[X]) (hp : P.Monic) (hd : 0 < P.natDegree)
    (he : ∀ i < P.natDegree, algebraMap O V π ∣ P.coeff i)
    (t : PowerSeries V) (ht : Associated t (P : PowerSeries V))
    (N n r : ℕ) (hn : 2*N < n)
    (Y : FiniteModel O (fun R _ _ =>
      BoundedFrame (P.map (algebraMap V (V ⊗[O] R))) N n r))
    (J : FiniteModel O (fun R _ _ => BasisJet (V ⊗[O] R) n r))
    (smooth : Smooth J.π) (separated : IsSeparated Y.π) (affine : IsAffineHom J.π)
    (jets : ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) g h,
      (J.pt S h).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (J.pt R g).val ↔
        h.M = g.M.map (Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom))
    (pairs : ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
      (f : R →ₐ[O] S) x y,
      let p := Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom
      (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
        y.U = Submodule.span _ ((fun z => p ∘ z) '' (x.U : Set (Fin r → (V ⊗[O] R)[X]))) ∧
        ∀ M ∈ x.β, M.map p ∈ y.β) :
    ∃ Ψ : V[X], Polynomial.X * P ∣ Ψ ∧ ((PowerSeries.X : PowerSeries V)^n * (P : PowerSeries V)^(2*N)) ∣
      PowerSeries.X*t - (Ψ : PowerSeries V) ∧
      Nonempty (JetPresentation π P Ψ t σ N n r) := by
  obtain ⟨Ψ, hΨ, hrem⟩ := bounded_frobenius_remainder π P hp he t ht N n (by omega)
  refine ⟨Ψ, hΨ, hrem, ⟨⟨Y, J, smooth, separated, affine, jets, pairs, ?_, ?_, ?_⟩⟩⟩
  · intro R _ _ g x
    exact jet_action _ (jet_subst_base (O := O) P Ψ hΨ N n hn R) g x
  · intro R _ _
    exact ⟨jet_action_id _ _, jet_action_mul _ (jet_subst_base (O := O) P Ψ hΨ N n hn R)⟩
  · exact bounded_tensor_completion π σ P Ψ hp hd he t ht N n r hn hΨ hrem
end Assemble

section JetCoordinates
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

local notation "Idx" n:max r:max => (Fin r × Fin r × Fin (n+1))

private def jetCoordinates {R : Type u} [CommRing R] [Algebra O R] {n r : ℕ}
    (g : BasisJet (V ⊗[O] R) (n+1) r) :
    {v : Idx n r → R ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))} :=
  ⟨fun (i,j,k) => Algebra.TensorProduct.comm O V R ((g.M i j).coeff k),
    by
      have hu := g.unit.map (Algebra.TensorProduct.comm O V R).toRingHom.mapMatrix
      exact hu⟩

private theorem jetCoordinates_bijective {R : Type u} [CommRing R] [Algebra O R]
    (n r : ℕ) : Function.Bijective (jetCoordinates (O := O) (V := V) (R := R) (n := n) (r := r)) := by
  constructor
  · intro g h he
    have hm : g.M = h.M := by
      ext i j k
      by_cases hk : k < n+1
      · apply (Algebra.TensorProduct.comm O V R).injective
        exact congrArg (fun x => x.val (i,j,⟨k,hk⟩)) he
      · rw [g.trunc i j k (Nat.le_of_not_gt hk), h.trunc i j k (Nat.le_of_not_gt hk)]
    cases g
    cases h
    cases hm
    rfl
  · intro a
    let e := Algebra.TensorProduct.comm O V R
    let M : Mat (V ⊗[O] R)[X] r :=
      Matrix.of fun i j => ∑ k : Fin (n+1), Polynomial.monomial (k : ℕ) (e.symm (a.val (i,j,k)))
    have hc (i j : Fin r) (k : ℕ) : (M i j).coeff k =
        if hk : k < n+1 then e.symm (a.val (i,j,⟨k,hk⟩)) else 0 := by
      simp only [M, Matrix.of_apply]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
      by_cases hk : k < n+1
      · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k,hk⟩ : Fin (n+1))]
        · exact ite_eq_left rfl
        · intro b _ hb
          exact ite_eq_right (fun eq => hb (Fin.ext eq))
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      · rw [dite_eq_right hk]
        apply Finset.sum_eq_zero
        intro b _
        rw [ite_eq_right (show (b : ℕ) ≠ k from fun eq => hk (eq ▸ b.isLt))]
    have h0 : M.map Polynomial.constantCoeff =
        (Matrix.of fun i j : Fin r => a.val (i,j,0)).map e.symm := by
      ext i j
      exact (hc i j 0).trans (dite_eq_left (Nat.zero_lt_succ n))
    let g : BasisJet (V ⊗[O] R) (n+1) r :=
      ⟨M, fun i j k hk => (hc i j k).trans (dite_eq_right (Nat.not_lt_of_ge hk)),
        h0.symm ▸ a.property.map e.symm.toRingHom.mapMatrix⟩
    refine ⟨g, Subtype.ext ?_⟩
    funext p
    obtain ⟨i,j,k⟩ := p
    change e ((M i j).coeff k) = a.val (i,j,k)
    rw [hc, dite_eq_left k.isLt, e.apply_symm_apply]

private theorem jetCoordinates_natural {R S : Type u} [CommRing R] [Algebra O R]
    [CommRing S] [Algebra O S] (f : R →ₐ[O] S) {n r : ℕ}
    (g : BasisJet (V ⊗[O] R) (n+1) r) (h : BasisJet (V ⊗[O] S) (n+1) r) :
    (jetCoordinates h).val = (fun i =>
      Algebra.TensorProduct.map f (AlgHom.id O V) ((jetCoordinates g).val i)) ↔
      h.M = g.M.map (Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom) := by
  have hc (x : V ⊗[O] R) :
      Algebra.TensorProduct.map f (AlgHom.id O V) (Algebra.TensorProduct.comm O V R x) =
        Algebra.TensorProduct.comm O V S (Algebra.TensorProduct.map (AlgHom.id O V) f x) := by
    induction x using TensorProduct.inductionOn with
    | tmul v r => simp only [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro e
    ext i j k
    rw [Matrix.map_apply, Polynomial.coeff_map]
    by_cases hk : k < n+1
    · apply (Algebra.TensorProduct.comm O V S).injective
      exact (congrFun e (i,j,⟨k,hk⟩)).trans (hc _)
    · rw [h.trunc i j k (Nat.le_of_not_gt hk), g.trunc i j k (Nat.le_of_not_gt hk), map_zero]
  · intro e
    funext p
    obtain ⟨i,j,k⟩ := p
    change Algebra.TensorProduct.comm O V S ((h.M i j).coeff k) =
      Algebra.TensorProduct.map f (AlgHom.id O V) (Algebra.TensorProduct.comm O V R ((g.M i j).coeff k))
    rw [e, Matrix.map_apply, Polynomial.coeff_map, hc]
    rfl
end JetCoordinates

section JetModel
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

private theorem bounded_jet_model [Module.Finite O V] [Algebra.Etale O V]
    (n r : ℕ) (hn : 0 < n) :
    ∃ J : FiniteModel O (fun R _ _ => BasisJet (V ⊗[O] R) n r),
      Smooth J.π ∧ IsAffineHom J.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) g h,
        (J.pt S h).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (J.pt R g).val ↔
          h.M = g.M.map (Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom) := by
  have : Module.FinitePresentation O V := Module.FinitePresentation.of_finite_of_finitePresentation O V
  have : Module.Projective O V := Module.Flat.projective_of_finitePresentation
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨G, hs, ha, hnat⟩ := matrix_coefficient_model (O := O) (V := V) m r
  let e (R : Type u) [CommRing R] [Algebra O R] :=
    Equiv.ofBijective (jetCoordinates (O := O) (V := V) (R := R)) (jetCoordinates_bijective m r)
  let J : FiniteModel O (fun R _ _ => BasisJet (V ⊗[O] R) (m+1) r) :=
    ⟨G.X, G.π, G.ft, G.qc, fun R _ _ => (e R).trans (G.pt R)⟩
  refine ⟨J, hs, ha, ?_⟩
  intro R S _ _ _ _ f g h
  exact (hnat f (jetCoordinates g) (jetCoordinates h)).trans (jetCoordinates_natural f g h)

end JetModel

section PolynomialWindow
variable {B : Type u} [CommRing B]

local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)

private theorem boundedFrame_to_window {P : B[X]} {N n r : ℕ}
    (x : BoundedFrame P N n r) :
    ∃ y : WindowFrame (P^(2*N)) n r,
      (∀ v, v ∈ x.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ y.W) ∧
      (∀ M, M ∈ x.β ↔ M.map (AdjoinRoot.mk _) ∈ y.β) :=
  frame_to_window x.U x.β x.lower x.finite x.flat x.basis

private theorem boundedFrame_from_window {P : B[X]} {N n r : ℕ}
    (y : WindowFrame (P^(2*N)) n r) :
    ∃ x : BoundedFrame P N n r,
      (∀ v, v ∈ x.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ y.W) ∧
      (∀ M, M ∈ x.β ↔ M.map (AdjoinRoot.mk _) ∈ y.β) := by
  obtain ⟨U, β, hl, hf, hp, hb, hU, hβ⟩ := frame_from_window y
  exact ⟨⟨U,hl,hf,hp,β,hb⟩, hU,hβ⟩

private theorem boundedFrame_window_equiv (P : B[X]) (N n r : ℕ) :
    ∃ e : BoundedFrame P N n r ≃ WindowFrame (P^(2*N)) n r,
      ∀ x, (∀ v, v ∈ x.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ (e x).W) ∧
      (∀ M, M ∈ x.β ↔ M.map (AdjoinRoot.mk _) ∈ (e x).β) := by
  classical
  let T := P^(2*N)
  let q := AdjoinRoot.mk (Polynomial.X^n * T)
  let f := fun x : BoundedFrame P N n r => Classical.choose (boundedFrame_to_window x)
  have hf (x : BoundedFrame P N n r) :
      (∀ v, v ∈ x.U ↔ vectorMap q v ∈ (f x).W) ∧
      (∀ M, M ∈ x.β ↔ M.map q ∈ (f x).β) := Classical.choose_spec (boundedFrame_to_window x)
  have hinj : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    have hU : x.U = y.U := Submodule.ext fun v => (hx.1 v).trans ((hf y).1 v).symm
    have hβ : x.β = y.β := Set.ext fun M => (hx.2 M).trans ((hf y).2 M).symm
    cases x
    cases y
    cases hU
    cases hβ
    rfl
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x, hU, hβ⟩ := boundedFrame_from_window (P := P) (N := N) y
    have hW : (f x).W = y.W := by
      ext v
      obtain ⟨v,rfl⟩ := vectorMap_surjective q AdjoinRoot.mk_surjective v
      exact ((hf x).1 v).symm.trans (hU v)
    have hB : (f x).β = y.β := by
      ext M
      obtain ⟨M,rfl⟩ := matrixMap_surjective q AdjoinRoot.mk_surjective M
      exact ((hf x).2 M).symm.trans (hβ M)
    refine ⟨x, ?_⟩
    generalize f x = w at hW hB ⊢
    cases w
    cases y
    cases hW
    cases hB
    rfl
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩, hf⟩

end PolynomialWindow

section WindowNaturality
variable {B C : Type u} [CommRing B] [CommRing C]
local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)

private theorem window_frame_natural {P : B[X]} {P' : C[X]} {N n r : ℕ}
    (f : B →+* C) (h : P.map f = P')
    (x : BoundedFrame P N n r) (y : BoundedFrame P' N n r)
    (x' : WindowFrame (P^(2*N)) n r) (y' : WindowFrame (P'^(2*N)) n r)
    (hx : (∀ v, v ∈ x.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ x'.W) ∧
      (∀ M, M ∈ x.β ↔ M.map (AdjoinRoot.mk _) ∈ x'.β))
    (hy : (∀ v, v ∈ y.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ y'.W) ∧
      (∀ M, M ∈ y.β ↔ M.map (AdjoinRoot.mk _) ∈ y'.β)) :
    let g := windowMap f (T := P^(2*N)) (T' := P'^(2*N)) (by rw [Polynomial.map_pow, h]) n
    (y'.W = Submodule.span _ ((fun z => g ∘ z) '' (x'.W : Set (Fin r → Window (P^(2*N)) n))) ∧
      ∀ M ∈ x'.β, M.map g ∈ y'.β) ↔
    (y.U = Submodule.span _ ((fun z => Polynomial.map f ∘ z) '' (x.U : Set (Fin r → B[X]))) ∧
      ∀ M ∈ x.β, M.map (Polynomial.map f) ∈ y.β) := by
  intro g
  have ht : (P^(2*N)).map f = P'^(2*N) := by rw [Polynomial.map_pow, h]
  refine and_congr (window_span_iff f ht x.U y.U x.lower y.lower x'.W y'.W hx.1 hy.1) ?_
  have hm (M : Matrix (Fin r) (Fin r) B[X]) :
      (M.map (AdjoinRoot.mk _)).map g =
        (M.map (Polynomial.map f)).map (AdjoinRoot.mk _) :=
    Matrix.ext fun i j => windowMap_mk f ht n (M i j)
  constructor
  · intro hM M hmem
    apply (hy.2 _).mpr
    rw [← hm]
    exact hM _ ((hx.2 _).mp hmem)
  · intro hM M hmem
    obtain ⟨M,rfl⟩ := matrixMap_surjective (AdjoinRoot.mk _) AdjoinRoot.mk_surjective M
    rw [hm]
    exact (hy.2 _).mp (hM _ ((hx.2 _).mpr hmem))

end WindowNaturality

section WindowModel
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
local notation "B" R:max => V ⊗[O] R

private theorem bounded_atlas_model [Module.Finite O V] [Algebra.Etale O V]
    (P : V[X]) (hp : P.Monic) (N n r : ℕ) (hn : 0 < n) :
    ∃ Y : FiniteModel O (fun R _ _ => BoundedFrame (P.map (algebraMap V (B R))) N n r),
      IsSeparated Y.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) x y,
        let p := Polynomial.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.U = Submodule.span _ ((fun z => p ∘ z) '' (x.U : Set (Fin r → (B R)[X]))) ∧
          ∀ M ∈ x.β, M.map p ∈ y.β := by
  obtain ⟨G, hsep, hnat⟩ := finite_window_atlas (O := O) P hp N n r hn
  let e (R : Type u) [CommRing R] [Algebra O R] := Classical.choose
    (boundedFrame_window_equiv (P.map (algebraMap V (B R))) N n r)
  have he (R : Type u) [CommRing R] [Algebra O R]
      (x : BoundedFrame (P.map (algebraMap V (B R))) N n r) :
      (∀ v, v ∈ x.U ↔ vectorMap (AdjoinRoot.mk _) v ∈ (e R x).W) ∧
      (∀ M, M ∈ x.β ↔ M.map (AdjoinRoot.mk _) ∈ (e R x).β) :=
    Classical.choose_spec (boundedFrame_window_equiv _ N n r) x
  let Y : FiniteModel O (fun R _ _ => BoundedFrame (P.map (algebraMap V (B R))) N n r) :=
    ⟨G.X, G.π, G.ft, G.qc, fun R _ _ => (e R).trans (G.pt R)⟩
  refine ⟨Y,hsep,?_⟩
  intro R S _ _ _ _ f x y
  exact (hnat f (e R x) (e S y)).trans
    (window_frame_natural _ (tensor_polynomial_map P f) x y (e R x) (e S y) (he R x) (he S y))

end WindowModel

section Quotient
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Finite type quotient for
one place over v. Ψ is the polynomial remainder of Φ(h) over V.
The product over w is finite. -/
theorem bounded_presentation (π : O) [IsAdicComplete (Ideal.span {π}) O]
    [Module.Finite O V] [Algebra.Etale O V] (σ : V ≃ₐ[O] V)
    (P : V[X]) (hp : P.Monic) (hd : 0 < P.natDegree)
    (he : ∀ i < P.natDegree, algebraMap O V π ∣ P.coeff i)
    (t : PowerSeries V) (ht : Associated t (P : PowerSeries V))
    (N n r : ℕ) (hn : 2*N < n) :
    ∃ Ψ : V[X], Polynomial.X * P ∣ Ψ ∧ ((PowerSeries.X : PowerSeries V)^n * (P : PowerSeries V)^(2*N)) ∣
      PowerSeries.X*t - (Ψ : PowerSeries V) ∧
      Nonempty (JetPresentation π P Ψ t σ N n r) := by
  have hn' : 0 < n := by omega
  obtain ⟨Y, hsep, hpairs⟩ := bounded_atlas_model (O := O) P hp N n r hn'
  obtain ⟨J, hsm, haff, hjets⟩ := bounded_jet_model (O := O) (V := V) n r hn'
  exact bounded_presentation_of_models π σ P hp hd he t ht N n r hn Y J hsm hsep haff hjets hpairs
end Quotient

section Local
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

section NilpotentTensor
open Algebra.TensorProduct

private theorem bounded_tensor_left_zero {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (a : A) (ha : algebraMap A R a = 0) :
    (algebraMap A S a) ⊗ₜ[A] (1 : R) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
    ha, TensorProduct.tmul_zero]

private def bounded_tensor_quotient {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (J : Ideal S)
    (hJ : J ≤ RingHom.ker (algebraMap S (S ⊗[A] R))) :
    S ⊗[A] R ≃ₐ[A] (S ⧸ J) ⊗[A] R :=
  (AlgEquiv.quotientBot A _).symm.trans
    ((Ideal.quotientEquivAlgOfEq A ((Ideal.map_eq_bot_iff_le_ker _).mpr hJ).symm).trans
      (quotientTensorEquiv (R := A) A R S J).symm)

private theorem bounded_tensor_quotient_tmul {A S R : Type*} [CommRing A] [CommRing S]
    [CommRing R] [Algebra A S] [Algebra A R] (J : Ideal S)
    (hJ : J ≤ RingHom.ker (algebraMap S (S ⊗[A] R))) (s : S) (r : R) :
    bounded_tensor_quotient J hJ (s ⊗ₜ[A] r) = (Ideal.Quotient.mk J s) ⊗ₜ[A] r := by
  rw [bounded_tensor_quotient, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.quotientBot_symm_mk, Ideal.quotientEquivAlgOfEq_mk, quotientTensorEquiv_symm_apply_tmul]

/- Density modulo a power of the uniformizer makes every tensor a scalar from R. -/
private theorem bounded_nilpotent_base_tensor (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    ∃ e : v.adicCompletionIntegers F ⊗[𝓞 F] R ≃ₐ[𝓞 F] R,
      ∀ b : R, e.symm b = 1 ⊗ₜ[𝓞 F] b := by
  let O : Type u := v.adicCompletionIntegers F
  let a := canonicalGlobalUniformizer v
  obtain ⟨l, hl⟩ := nil
  have hkill : algebraMap (𝓞 F) R (a^l) = 0 := by
    rw [map_pow, IsScalarTower.algebraMap_apply (𝓞 F) O R]
    exact hl
  let J := IsLocalRing.maximalIdeal O ^ l
  have hJ : J ≤ RingHom.ker (algebraMap O (O ⊗[𝓞 F] R)) := by
    dsimp only [J]
    rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem]
    exact (map_pow (algebraMap (𝓞 F) O) a l) ▸ bounded_tensor_left_zero (S := O) (a^l) hkill
  let q := bounded_tensor_quotient J hJ
  let j : R →ₐ[𝓞 F] O ⊗[𝓞 F] R := includeRight
  let p : O ⊗[𝓞 F] R →ₐ[𝓞 F] R :=
    lift (IsScalarTower.toAlgHom (𝓞 F) O R) (AlgHom.id (𝓞 F) R) (fun _ _ => .all _ _)
  have hp : p.comp j = AlgHom.id _ _ := by
    ext b
    change p (1 ⊗ₜ[𝓞 F] b) = b
    rw [lift_tmul, map_one, AlgHom.id_apply, one_mul]
  have hj : Function.Surjective j := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨b+b', map_add j b b'⟩
    | tmul x b =>
      obtain ⟨c, hc⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) x l
      have hq : (Ideal.Quotient.mk J) (algebraMap (𝓞 F) O c) = (Ideal.Quotient.mk J) x :=
        Ideal.Quotient.eq.mpr hc
      have he : (algebraMap (𝓞 F) O c) ⊗ₜ[𝓞 F] b = x ⊗ₜ[𝓞 F] b := by
        apply q.injective
        simp only [q, bounded_tensor_quotient_tmul, hq]
      refine ⟨algebraMap (𝓞 F) R c * b, ?_⟩
      change (1 : O) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R c * b) = _
      rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
      simpa only [Algebra.algebraMap_eq_smul_one] using he
  have hleft : Function.LeftInverse p j := fun b => AlgHom.congr_fun hp b
  let e := AlgEquiv.ofBijective j ⟨hleft.injective, hj⟩
  exact ⟨e.symm, fun _ => rfl⟩

/- A map to a tower limit is bijective if all sufficiently late projections are bijective. -/
private theorem bounded_tower_bijective {S L : Type*} [Ring S] [Ring L]
    {T : ℕ → Type*} [∀ k, Ring (T k)] {τ : ∀ k, T (k+1) →+* T k}
    {π : ∀ k, L →+* T k} (hL : TauCeti.IsRingTowerLimit τ π)
    (f : S →+* L) (l : ℕ) (hb : ∀ k, l ≤ k → Function.Bijective ((π k).comp f)) :
    Function.Bijective f := by
  constructor
  · exact fun _ _ h => (hb l le_rfl).1 (congrArg (π l) h)
  intro x
  obtain ⟨z, hz⟩ := (hb l le_rfl).2 (π l x)
  refine ⟨z, hL.ext fun k => ?_⟩
  have descend (j m : ℕ) (hm : j ≤ m) (y : L) :
      π m y = π m x → π j y = π j x := by
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ m hm ih =>
      intro he
      apply ih
      rw [← hL.τ_π m y, ← hL.τ_π m x, he]
  obtain ⟨y, hy⟩ := (hb (max k l) (le_max_right ..)).2 (π (max k l) x)
  have e : z = y := (hb l le_rfl).1
    (hz.trans (descend l (max k l) (le_max_right ..) (f y) hy).symm)
  rw [e]
  exact descend k (max k l) (le_max_left ..) (f y) hy

/- A nonzero global element killing R generates a power of the maximal ideal in V.
   From that level onwards quotienting V has no effect after tensoring with R. -/
private theorem bounded_local_tensor (w : HeightOneSpectrum (𝓞 H)) (R : Type u)
    [CommRing R] [Algebra (𝓞 F) R] (a : 𝓞 F) (ha : algebraMap (𝓞 F) R a = 0)
    (hw : algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a) ≠ 0) :
    letI := ((algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
    ∃ e : w.adicCompletionIntegers H ⊗[𝓞 F] R ≃+* LocalCoeffRing F H w R,
      ∀ b c, e (b ⊗ₜ[𝓞 F] c) = LocalCoeffRing.fromInt F H w R b *
        LocalCoeffRing.fromParam F H w R c := by
  let V : Type u := w.adicCompletionIntegers H
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  let J := IsLocalRing.maximalIdeal V
  let hL := LocalCoeffRing.isRingTowerLimit F H w R
  let q (k : ℕ) : V →ₐ[𝓞 F] LocalCoeffQuot H w k :=
    { toRingHom := algebraMap V (LocalCoeffQuot H w k), commutes' := fun _ => rfl }
  let p (k : ℕ) := (Algebra.TensorProduct.map (q k) (AlgHom.id (𝓞 F) R)).toRingHom
  have hp : ∀ k, (localCoeffTowerStep F H w R k).comp (p (k+1)) = p k := by
    intro k
    apply Algebra.TensorProduct.ringHom_ext <;> ext x <;> rfl
  let f := hL.liftRingHom p hp
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨l, hl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr hw) hu
  have hJl : J^l = Ideal.span {algebraMap (𝓞 F) V a} := by
    dsimp only [J]
    rw [hu.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact hl.symm
  have hb : Function.Bijective f := by
    apply bounded_tower_bijective hL f l
    intro k hk
    rw [hL.comp_liftRingHom]
    have hJ : J^k ≤ RingHom.ker (algebraMap V (V ⊗[𝓞 F] R)) := by
      apply (Ideal.pow_le_pow_right hk).trans
      rw [hJl, Ideal.span_singleton_le_iff_mem]
      exact bounded_tensor_left_zero a ha
    have he : p k = (bounded_tensor_quotient (J^k) hJ).toRingEquiv.toRingHom := by
      apply RingHom.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b c => exact (bounded_tensor_quotient_tmul (J^k) hJ b c).symm
      | add x y hx hy =>
        rw [map_add, hx, hy]
        exact (map_add (bounded_tensor_quotient (J^k) hJ) x y).symm
    rw [he]
    exact (bounded_tensor_quotient (J^k) hJ).bijective
  refine ⟨RingEquiv.ofBijective f hb, fun b c => hL.ext fun k => ?_⟩
  rw [map_mul, LocalCoeffRing.π_fromInt, LocalCoeffRing.π_fromParam,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact hL.π_liftRingHom p hp k (b ⊗ₜ[𝓞 F] c)
end NilpotentTensor

section TensorProductComparison
open Algebra.TensorProduct

/- Insert the completed base O next to R, apply the semilocal decomposition to O ⊗ B,
   and distribute the tensor product over the finite set of places. -/
private theorem bounded_tensor_product {A B O R : Type u} [CommRing A] [CommRing B]
    [CommRing O] [CommRing R] [Algebra A B] [Algebra A O] [Algebra A R]
    {W : Type u} [Fintype W] [DecidableEq W] {V : W → Type u}
    [∀ w, CommRing (V w)] [∀ w, Algebra A (V w)]
    (eO : O ⊗[A] R ≃ₐ[A] R) (heO : ∀ c, eO.symm c = 1 ⊗ₜ[A] c)
    (eP : O ⊗[A] B ≃ₐ[A] (∀ w, V w)) :
    ∃ e : B ⊗[A] R ≃+* (∀ w, V w ⊗[A] R),
      ∀ b c w, e (b ⊗ₜ[A] c) w = eP (1 ⊗ₜ[A] b) w ⊗ₜ[A] c := by
  let e₁ : B ⊗[A] R ≃ₐ[A] B ⊗[A] (O ⊗[A] R) := Algebra.TensorProduct.congr AlgEquiv.refl eO.symm
  let e₂ : B ⊗[A] (O ⊗[A] R) ≃ₐ[A] (∀ w, R ⊗[A] V w) :=
    (Algebra.TensorProduct.assoc A A A B O R).symm.trans
      ((Algebra.TensorProduct.congr ((Algebra.TensorProduct.comm A B O).trans eP)
        (AlgEquiv.refl (R := A) (A₁ := R))).trans
        ((Algebra.TensorProduct.comm A (∀ w, V w) R).trans (piRight A A R V)))
  refine ⟨(e₁.trans e₂).toRingEquiv.trans
    (RingEquiv.piCongrRight fun w => (Algebra.TensorProduct.comm A R (V w)).toRingEquiv), ?_⟩
  intro b c w
  have h : e₁ (b ⊗ₜ[A] c) = b ⊗ₜ[A] ((1 : O) ⊗ₜ[A] c) :=
    congrArg (fun z => b ⊗ₜ[A] z) (heO c)
  rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, h]
  rfl
private theorem bounded_nilpotent_tensor (w : HeightOneSpectrum (𝓞 H))
    (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    letI := ((algebraMap (𝓞 H) (w.adicCompletionIntegers H)).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
    ∃ e : w.adicCompletionIntegers H ⊗[𝓞 F] R ≃+* LocalCoeffRing F H w R,
      ∀ b c, e (b ⊗ₜ[𝓞 F] c) = LocalCoeffRing.fromInt F H w R b *
        LocalCoeffRing.fromParam F H w R c := by
  let A := 𝓞 F
  let B := 𝓞 H
  let O : Type u := v.adicCompletionIntegers F
  obtain ⟨l, hl⟩ := nil
  let a := canonicalGlobalUniformizer v ^ l
  have ha : algebraMap A R a = 0 := by
    dsimp only [a]
    rw [map_pow, IsScalarTower.algebraMap_apply A O R]
    exact hl
  have hne : a ≠ 0 := pow_ne_zero _ (fun h => (canonicalLocalUniformizer_irreducible v).ne_zero
    (by rw [canonicalLocalUniformizer_eq, h, map_zero]))
  exact bounded_local_tensor w R a ha
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B (w.adicCompletionIntegers H))).2
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).2 hne))

open scoped AdicCompletionExtension in
private theorem bounded_coeff_product (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let W := {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
    Finite W ∧ ∃ e : (𝓞 H) ⊗[𝓞 F] R ≃+* (∀ w : W, LocalCoeffRing F H w.val R),
      ∀ z w, e z w = LocalCoeffRing.fromBaseTensor F H w.val R z := by
  classical
  intro W
  let A := 𝓞 F
  let B := 𝓞 H
  let O : Type u := v.adicCompletionIntegers F
  let V (w : W) : Type u := w.val.adicCompletionIntegers H
  let (w : W) : Algebra A (V w) := ((algebraMap B (V w)).comp (algebraMap A B)).toAlgebra
  let hOver (w : W) : w.val.asIdeal.LiesOver v.asIdeal := w.property
  have hfin : Finite W := Finite.of_injective
    (fun w : W => (⟨w.val.asIdeal, w.val.isPrime, w.property⟩ : v.asIdeal.primesOver B))
    (fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h)))
  let := Fintype.ofFinite W
  obtain ⟨eO, heO⟩ := bounded_nilpotent_base_tensor v R nil
  choose eV heV using (fun w : W => bounded_nilpotent_tensor w.val v R nil)
  let tower (w : W) : IsScalarTower A O (V w) := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra]
    exact (HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap F H v w.val x).symm)
  let eP : O ⊗[A] B ≃ₐ[A] (∀ w : W, V w) :=
    (v.adicCompletionIntegersSemilocalEquiv F B H).restrictScalars A
  obtain ⟨eB, heB⟩ := bounded_tensor_product eO heO eP
  let e := eB.trans (RingEquiv.piCongrRight eV)
  have he (z : B ⊗[A] R) (w : W) : e z w = LocalCoeffRing.fromBaseTensor F H w.val R z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
    | tmul b c =>
      have hP : eP (1 ⊗ₜ[A] b) w = algebraMap B (V w) b := by
        exact (v.adicCompletionIntegersSemilocalEquiv_tmul (K := F) (L := H) 1 b w).trans
          (by rw [map_one, one_mul])
      rw [RingEquiv.trans_apply, RingEquiv.piCongrRight_apply, heB, hP, heV]
      exact (LocalCoeffRing.fromBaseTensor_tmul F H w.val R b c).symm
  exact ⟨hfin, e, he⟩
end TensorProductComparison

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. On a nilpotent test the
global ring is the finite product of the surviving discs, by the restriction maps.
All completions over other places vanish. -/
theorem bounded_disc_product (v : HeightOneSpectrum (𝓞 F))
    (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let W := {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
    Finite W ∧ Function.Bijective (fun a : GlobalDisc F H R => fun w : W =>
      localFamilyDiscMap F H w.val R a) ∧
    ∀ w : HeightOneSpectrum (𝓞 H), ¬ w.asIdeal.LiesOver v.asIdeal →
      Subsingleton (LocalCoeffRing F H w R) := by
  intro W
  let A := 𝓞 F
  let O : Type u := v.adicCompletionIntegers F
  obtain ⟨hfin, e, he⟩ := bounded_coeff_product (H := H) v R nil
  refine ⟨hfin, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    apply PowerSeries.ext
    intro k
    apply e.injective
    funext w
    rw [he, he]
    exact congrArg (PowerSeries.coeff k) (congrFun hxy w)
  · intro x
    refine ⟨PowerSeries.mk (fun k => e.symm (fun w => PowerSeries.coeff k (x w))), ?_⟩
    funext w
    apply PowerSeries.ext
    intro k
    change PowerSeries.coeff k (PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w.val R) _) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, ← he, e.apply_symm_apply]
  · intro w hw
    let v' := w.under A
    have hv' : w.asIdeal.LiesOver v'.asIdeal := inferInstance
    have hne : v' ≠ v := fun h => hw (h ▸ hv')
    obtain ⟨d, hd, hd'⟩ : ∃ d ∈ v'.asIdeal, d ∉ v.asIdeal := by
      by_contra! h
      exact hne (HeightOneSpectrum.ext (v'.isMaximal.eq_of_le v.isPrime.ne_top h))
    have hd_unit : IsUnit (algebraMap A R d) := by
      rw [IsScalarTower.algebraMap_apply A O R]
      exact ((v.isUnit_algebraMap_adicCompletionIntegers_iff d).mpr hd').map (algebraMap O R)
    exact LocalCoeffRing.subsingleton_of_ideal_map_top hv' R
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hd) hd_unit)

section FinitePlace
open IsLocalRing

private theorem bounded_etale_of_residue {O V : Type u} [CommRing O] [CommRing V]
    [Algebra O V] [IsLocalRing O] [IsLocalRing V] [IsNoetherianRing O]
    [IsLocalHom (algebraMap O V)] [Module.Finite O V] [Module.Free O V]
    [Finite (ResidueField O)] [Finite (ResidueField V)]
    (hm : (maximalIdeal O).map (algebraMap O V) = maximalIdeal V) :
    Algebra.Etale O V := by
  have : Module.Finite (ResidueField O) (ResidueField V) := Module.Finite.of_finite
  have : Algebra.IsSeparable (ResidueField O) (ResidueField V) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified O V := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  have : Algebra.FinitePresentation O V := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

open scoped AdicCompletionExtension in
private theorem bounded_local_etale {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) :
    letI := s.intMap.toAlgebra
    Module.Finite (v.adicCompletionIntegers F) (w.adicCompletionIntegers H) ∧
      Algebra.Etale (v.adicCompletionIntegers F) (w.adicCompletionIntegers H) := by
  let := s.liesOver
  let O : Type u := v.adicCompletionIntegers F
  let V : Type u := w.adicCompletionIntegers H
  have he : s.intMap = algebraMap O V := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra]
    have hc : Continuous (HeightOneSpectrum.adicCompletionIntegersExtension F H v w) := by
      refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
      have hc' : Continuous ((HeightOneSpectrum.adicCompletionExtension F H v w) ∘
          (Subtype.val : O → v.adicCompletion F)) :=
        (HeightOneSpectrum.continuous_adicCompletionExtension F H v w).comp continuous_subtypeVal
      exact hc'.congr fun x =>
        (HeightOneSpectrum.coe_adicCompletionIntegersExtension F H v w x).symm
    apply RingHom.ext
    intro x
    refine congrFun ((v.denseRange_algebraMap_adicCompletionIntegers (K := F)).equalizer
      s.intMap_continuous hc ?_) x
    funext a
    exact (s.intMap_extends a).trans
      (HeightOneSpectrum.adicCompletionIntegersExtension_algebraMap F H v w a).symm
  have hAlg : s.intMap.toAlgebra = (inferInstance : Algebra O V) :=
    Algebra.algebra_ext _ _ (fun x => RingHom.congr_fun he x)
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [hAlg]
  refine ⟨inferInstance, bounded_etale_of_residue ?_⟩
  rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton]
  have h := localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)
  rw [he] at h
  exact h

/- Upgrade the inverse of the scalar inclusion to an O-algebra map to change tensor bases. -/
private theorem bounded_tensor_change {A O V R : Type u} [CommRing A] [CommRing O]
    [CommRing V] [CommRing R] [Algebra A O] [Algebra A V] [Algebra A R]
    [Algebra O V] [Algebra O R] [IsScalarTower A O V] [IsScalarTower A O R]
    (e : O ⊗[A] R ≃ₐ[A] R) (he : ∀ b, e.symm b = 1 ⊗ₜ[A] b) :
    ∃ f : V ⊗[O] R ≃+* V ⊗[A] R, ∀ a b, f (a ⊗ₜ[O] b) = a ⊗ₜ[A] b := by
  let p : O ⊗[A] R →ₐ[O] R :=
    Algebra.TensorProduct.lift (Algebra.ofId O R) (AlgHom.id A R) (fun _ _ => .all _ _)
  have hp (z) : e z = p z := by
    obtain ⟨b, rfl⟩ := e.symm.surjective z
    rw [e.apply_symm_apply, he, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.id_apply]
  let e' : O ⊗[A] R ≃ₐ[O] R := AlgEquiv.ofCommutes e.toRingEquiv
    (fun x => (hp _).trans (p.commutes x))
  let i : V ⊗[O] R ≃ₐ[O] V ⊗[O] (O ⊗[A] R) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e'.symm
  let j := Algebra.TensorProduct.cancelBaseChange A O O V R
  refine ⟨(i.trans j).toRingEquiv, fun a b => ?_⟩
  have hi : i (a ⊗ₜ[O] b) = a ⊗ₜ[O] ((1 : O) ⊗ₜ[A] b) :=
    congrArg (fun z => a ⊗ₜ[O] z) (he b)
  rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, hi,
    Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

private theorem bounded_family_tensor {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (R : Type u) [CommRing R] [Algebra (v.adicCompletionIntegers F) R]
    [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]
    (nil : IsNilpotent (algebraMap _ R (canonicalLocalUniformizer v))) :
    let O := v.adicCompletionIntegers F
    let V := w.adicCompletionIntegers H
    letI := s.intMap.toAlgebra
    ∃ e : V ⊗[O] R ≃+* LocalCoeffRing F H w R,
      ∀ a b, e (a ⊗ₜ[O] b) = LocalCoeffRing.fromInt F H w R a *
        LocalCoeffRing.fromParam F H w R b := by
  intro O V
  let := s.intMap.toAlgebra
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  have : IsScalarTower (𝓞 F) O V := IsScalarTower.of_algebraMap_eq
    (fun x => (s.intMap_extends x).symm)
  obtain ⟨e, he⟩ := bounded_nilpotent_base_tensor v R nil
  obtain ⟨f, hf⟩ := bounded_tensor_change (V := V) e he
  obtain ⟨j, hj⟩ := bounded_nilpotent_tensor w v R nil
  refine ⟨f.trans j, fun a b => ?_⟩
  rw [RingEquiv.trans_apply, hf]
  exact hj a b
end FinitePlace

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. The formal quotient at w,
including restriction of scalars. Its completion uses the actual family coefficients
and the prescribed Frobenius. The smooth atlas is quasi-compact and the diagonal
quasi-compact by separatedness of Y and affineness of J. -/
theorem bounded_finite_place {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (N n r : ℕ) (hn : 2*N < n) :
    let O := v.adicCompletionIntegers F
    let V := w.adicCompletionIntegers H
    letI := s.intMap.toAlgebra
    let π := canonicalLocalUniformizer v
    let t := G.localDivisionFactor v w 1
    Module.Finite O V ∧ Algebra.Etale O V ∧
    ∃ (σ : V ≃ₐ[O] V) (P Ψ : V[X]), σ.toRingEquiv = s.tauInt ∧ P.Monic ∧
      P.IsEisensteinAt (IsLocalRing.maximalIdeal V) ∧ P.natDegree = v.asIdeal.absNorm - 1 ∧
      Associated t (P : PowerSeries V) ∧ Polynomial.X * P ∣ Ψ ∧
      (PowerSeries.X^n * (P : PowerSeries V)^(2*N)) ∣ PowerSeries.X*t - (Ψ : PowerSeries V) ∧
      Nonempty (JetPresentation π P Ψ t σ N n r) ∧
      ∀ (R : Type u) [CommRing R] [Algebra O R] [Algebra (𝓞 F) R]
        [IsScalarTower (𝓞 F) O R], IsNilpotent (algebraMap O R π) →
        ∃ e : V ⊗[O] R ≃+* LocalCoeffRing F H w R,
          (∀ a b, e (a ⊗ₜ[O] b) = LocalCoeffRing.fromInt F H w R a *
            LocalCoeffRing.fromParam F H w R b) ∧
          ∀ z, e (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id O R) z) =
            LocalCoeffRing.frob s R (e z) := by
  intro O V π t
  let := s.intMap.toAlgebra
  obtain ⟨hfin, het⟩ := bounded_local_etale s
  let σ : V ≃ₐ[O] V := AlgEquiv.ofCommutes s.tauInt s.tauInt_intMap
  obtain ⟨P, u, hp, he, hd, ht⟩ := G.localDivisionFactor_exists_eisenstein s.liesOver 0
  rw [pow_zero, one_mul] at hd
  have hq : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  have hpos : 0 < P.natDegree := hd.symm ▸ Nat.sub_pos_of_lt hq
  have hass : Associated t (P : PowerSeries V) :=
    Associated.symm ⟨u, (mul_comm _ _).trans ht.symm⟩
  have hirr : Irreducible π := canonicalLocalUniformizer_irreducible v
  have : IsAdicComplete (Ideal.span {π}) O := by
    rw [← hirr.maximalIdeal_eq]
    infer_instance
  have hc (i : ℕ) (hi : i < P.natDegree) : algebraMap O V π ∣ P.coeff i := by
    have h := he.mem hi
    rw [← localUniformizer_span_eq_maximalIdeal s π hirr, Ideal.mem_span_singleton] at h
    exact h
  obtain ⟨Ψ, hΨ, hdvd, hpres⟩ := bounded_presentation π σ P hp hpos hc t hass N n r hn
  refine ⟨hfin, het, σ, P, Ψ, rfl, hp, he, hd, hass, hΨ, hdvd, hpres, ?_⟩
  intro R _ _ _ _ nil
  obtain ⟨e, he⟩ := bounded_family_tensor s R nil
  refine ⟨e, he, ?_⟩
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he, he, map_mul,
      LocalCoeffRing.frob_fromInt, LocalCoeffRing.frob_fromParam]
    rfl
end Local

section Complete
variable {D : Type u} [CommRing D] {d : ℕ}

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Integral maps on a projective
given by an idempotent e. A = t^N C and B = t^N C⁻¹ are supported on the indicated
summands, with both inverse identities after clearing poles. -/
@[expose] def boundedIdempotent (φ : D →+* D) (t : D) (N : ℕ) (e A B : Mat D d) : Prop :=
  e*e = e ∧ e*A*e.map φ = A ∧ e.map φ*B*e = B ∧
    A*B = t^(2*N) • e ∧ B*A = t^(2*N) • e.map φ

section AdicCompatibleMatrices
private theorem adic_compatible_matrix (I : Ideal D) [IsAdicComplete I D] (p : ℕ → Mat D d)
    (hp : ∀ m, let q := Ideal.Quotient.mk (I^(m+1)); (p (m+1)).map q = (p m).map q) :
    ∃ X : Mat D d, ∀ m, X.map (Ideal.Quotient.mk (I^(m+1))) =
      (p m).map (Ideal.Quotient.mk (I^(m+1))) := by
  have hs (m i j) : (p (m+1) - p m) i j ∈ I^(m+1) :=
    Ideal.Quotient.eq.mp (congrArg (fun M : Mat (D ⧸ I^(m+1)) d => M i j) (hp m))
  obtain ⟨X, hX⟩ := adic_matrix_limit I p
    (fun m i j => Ideal.pow_le_pow_right (Nat.le_succ m) (hs m i j))
  refine ⟨X, fun m => Matrix.ext fun i j => Ideal.Quotient.eq.mpr ?_⟩
  have h := (I^(m+1)).add_mem (hX (m+1) i j) (hs m i j)
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using h

private theorem adic_matrix_eq_of_quotient (I : Ideal D) [IsAdicComplete I D] {X Y : Mat D d}
    (h : ∀ m, X.map (Ideal.Quotient.mk (I^(m+1))) = Y.map (Ideal.Quotient.mk (I^(m+1)))) :
    X = Y := by
  ext i j
  apply adic_eq_of_mem_powers I
  intro m
  exact Ideal.pow_le_pow_right (Nat.le_succ m)
    (Ideal.Quotient.eq.mp (congrArg (fun M : Mat (D ⧸ I^(m+1)) d => M i j) (h m)))

private theorem adic_idempotent_of_quotient (I : Ideal D) [IsAdicComplete I D] (φ : D →+* D)
    (t : D) (N : ℕ) (E C K : Mat D d)
    (h : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
      ∃ f : (D ⧸ I^(m+1)) →+* (D ⧸ I^(m+1)), f.comp q = q.comp φ ∧
        boundedIdempotent f (q t) N (E.map q) (C.map q) (K.map q)) :
    boundedIdempotent φ t N E C K := by
  refine ⟨adic_matrix_eq_of_quotient I ?_, adic_matrix_eq_of_quotient I ?_,
    adic_matrix_eq_of_quotient I ?_, adic_matrix_eq_of_quotient I ?_,
    adic_matrix_eq_of_quotient I ?_⟩
  all_goals
    intro m
    obtain ⟨f, hf, h1, h2, h3, h4, h5⟩ := h m
    let q := Ideal.Quotient.mk (I^(m+1))
    have hcomm : (E.map φ).map (Ideal.Quotient.mk (I^(m+1))) =
        (E.map (Ideal.Quotient.mk (I^(m+1)))).map f := by
      rw [Matrix.map_map, Matrix.map_map]
      exact congrArg (fun g : D →+* (D ⧸ I^(m+1)) => E.map g) hf.symm
    have hs (s : D) (M : Mat D d) : (s • M).map (Ideal.Quotient.mk (I^(m+1))) =
        (Ideal.Quotient.mk (I^(m+1))) s • M.map (Ideal.Quotient.mk (I^(m+1))) :=
      Matrix.map_smulₛₗ q q s (fun _ => map_mul q _ _) M
    first
    | simpa only [Matrix.map_mul] using h1
    | simpa only [Matrix.map_mul, hcomm] using h2
    | simpa only [Matrix.map_mul, hcomm] using h3
    | simpa only [Matrix.map_mul, hs, map_pow] using h4
    | simpa only [Matrix.map_mul, hs, map_pow, hcomm] using h5
end AdicCompatibleMatrices

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Passage to the limit with
one fixed bound, using compatible representatives for the idempotents and maps.
The ideal in the formal application is generated by the uniformizer. -/
theorem bounded_complete (I : Ideal D) [IsAdicComplete I D] (φ : D →+* D)
    (hi : I.map φ ≤ I) (t : D) (N : ℕ) (e A B : ℕ → Mat D d)
    (compat : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
                   (e (m+1)).map q = (e m).map q ∧ (A (m+1)).map q = (A m).map q ∧
                     (B (m+1)).map q = (B m).map q)
    (level : ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
                  ∃ f : (D ⧸ I^(m+1)) →+* (D ⧸ I^(m+1)), f.comp q = q.comp φ ∧
                    boundedIdempotent f (q t) N ((e m).map q) ((A m).map q) ((B m).map q)) :
    ∃! x : Mat D d × Mat D d × Mat D d,
      boundedIdempotent φ t N x.1 x.2.1 x.2.2 ∧
      ∀ m, let q := Ideal.Quotient.mk (I^(m+1))
           x.1.map q = (e m).map q ∧ x.2.1.map q = (A m).map q ∧ x.2.2.map q = (B m).map q :=
  by
  obtain ⟨E, hE⟩ := adic_compatible_matrix I e (fun m => (compat m).1)
  obtain ⟨C, hC⟩ := adic_compatible_matrix I A (fun m => (compat m).2.1)
  obtain ⟨K, hK⟩ := adic_compatible_matrix I B (fun m => (compat m).2.2)
  have he : boundedIdempotent φ t N E C K := by
    apply adic_idempotent_of_quotient I
    intro m
    simpa only [hE m, hC m, hK m] using level m
  refine ⟨⟨E, C, K⟩, ⟨he, fun m => ⟨hE m, hC m, hK m⟩⟩, ?_⟩
  rintro ⟨E', C', K'⟩ ⟨_, hm⟩
  exact Prod.ext
    (adic_matrix_eq_of_quotient I (fun m => (hm m).1.trans (hE m).symm))
    (Prod.ext
      (adic_matrix_eq_of_quotient I (fun m => (hm m).2.1.trans (hC m).symm))
      (adic_matrix_eq_of_quotient I (fun m => (hm m).2.2.trans (hK m).symm)))

section WitnessTransport
variable {K L : Type u} [Field K] [Field L] {N n r : ℕ}

private def witnessVec {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (Fin r → A) ≃ (Fin r → B) := (Equiv.refl _).arrowCongr e.toEquiv

private theorem witness_mulVec {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (M : Mat A r) (v : Fin r → A) :
    witnessVec e (M.mulVec v) = (e.mapMatrix M).mulVec (witnessVec e v) :=
  funext (RingHom.map_mulVec e.toRingHom M v)

private theorem witness_smul {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (a : A) (v : Fin r → A) :
    witnessVec e (a • v) = e a • witnessVec e v :=
  funext fun i => map_mul e a (v i)

private theorem witness_add {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (v w : Fin r → A) : witnessVec e (v+w) = witnessVec e v + witnessVec e w :=
  funext fun i => map_add e (v i) (w i)

private theorem witness_X (e : K ≃+* L) :
    Polynomial.mapEquiv e Polynomial.X = Polynomial.X :=
  Polynomial.map_X e.toRingHom

private theorem witness_frameModulo (e : K ≃+* L)
    {U : Submodule K[X] (Fin r → K[X])} {V : Submodule L[X] (Fin r → L[X])}
    {β : Set (Mat K[X] r)} {γ : Set (Mat L[X] r)}
    (hu : ∀ v, v ∈ U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ V)
    (hb : ∀ M, M ∈ β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ γ)
    (h : frameModulo n U β) : frameModulo n V γ := by
  let p := Polynomial.mapEquiv e
  have hp : p Polynomial.X = Polynomial.X := witness_X e
  obtain ⟨M, hM, hs, hi, he⟩ := h
  refine ⟨p.mapMatrix M, ?_, ?_, ?_, ?_⟩
  · refine (witnessVec p).forall_congr_right.mp fun v => ?_
    rw [← witness_mulVec]
    exact (hu _).mp (hM v)
  · refine (witnessVec p).forall_congr_right.mp fun v hv => ?_
    obtain ⟨x, z, hz, rfl⟩ := hs v ((hu _).mpr hv)
    refine ⟨witnessVec p x, witnessVec p z, (hu _).mp hz, ?_⟩
    rw [witness_add, witness_mulVec, witness_smul, map_pow, hp]
  · refine (witnessVec p).forall_congr_right.mp fun v hmem i => ?_
    obtain ⟨z, hz, heq⟩ := hmem
    obtain ⟨z, rfl⟩ := (witnessVec p).surjective z
    have hd := hi v ⟨z, (hu _).mpr hz, (witnessVec p).injective (by
      rw [witness_mulVec, witness_smul, map_pow, hp, heq])⟩ i
    obtain ⟨b, hb⟩ := hd
    refine ⟨p b, ?_⟩
    exact (congrArg p hb).trans (by rw [map_mul, map_pow, hp])
  · apply Set.ext
    refine p.mapMatrix.toEquiv.forall_congr_right.mp fun T => ?_
    refine (hb T).symm.trans ?_
    rw [he]
    refine (witnessVec p).forall_congr fun v =>
      (witnessVec p).exists_congr fun z => and_congr (hu z) ?_
    rw [← (witnessVec p).injective.eq_iff, witness_mulVec, map_sub, witness_smul, map_pow, hp]
    rfl

/- Pull back the submodule and the set of lifts along the inverse coefficient map.
   The induced semilinear surjection on quotients transfers finiteness. -/
private theorem witness_frame_map (e : K ≃+* L)
    (x : BoundedFrame Polynomial.X N n r (B := K)) :
    ∃ y : BoundedFrame Polynomial.X N n r (B := L),
      (∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y.U) ∧
      ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y.β := by
  let p := Polynomial.mapEquiv e
  let f : (Fin r → L[X]) →ₛₗ[p.symm.toRingHom] (Fin r → K[X]) :=
    { toFun := witnessVec p.symm
      map_add' := witness_add p.symm
      map_smul' := witness_smul p.symm }
  let V := x.U.comap f
  let γ := p.mapMatrix.symm ⁻¹' x.β
  have hu (v) : v ∈ x.U ↔ witnessVec p v ∈ V := by
    change v ∈ x.U ↔ (witnessVec p).symm (witnessVec p v) ∈ x.U
    rw [Equiv.symm_apply_apply]
  have hb (M) : M ∈ x.β ↔ p.mapMatrix M ∈ γ := by
    rw [Set.mem_preimage, RingEquiv.symm_apply_apply]
  have hlow (v) : (Polynomial.X : L[X])^(2*N) • v ∈ V := by
    obtain ⟨v, rfl⟩ := (witnessVec p).surjective v
    have hh := (hu _).mp (x.lower v)
    rw [witness_smul, map_pow, witness_X] at hh
    exact hh
  have hfin : Module.Finite L ((Fin r → L[X]) ⧸ V.restrictScalars L) := by
    let g : (Fin r → K[X]) →ₛₗ[e.toRingHom] (Fin r → L[X]) :=
      { toFun := witnessVec p
        map_add' := witness_add p
        map_smul' := fun c v => by
          funext i
          exact (Polynomial.map_smul (p := v i) e.toRingHom c) }
    have := x.finite
    apply Module.Finite.of_surjective ((x.U.restrictScalars K).mapQ (V.restrictScalars L) g
      (fun v hv => (hu v).mp hv))
    intro z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨v, rfl⟩ := (witnessVec p).surjective v
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  exact ⟨⟨V, hlow, hfin, Module.Projective.of_free, γ, witness_frameModulo e hu hb x.basis⟩, hu, hb⟩

private theorem witness_frame_ext {x y : BoundedFrame (Polynomial.X : K[X]) N n r}
    (hu : ∀ v, v ∈ x.U ↔ v ∈ y.U) (hb : ∀ M, M ∈ x.β ↔ M ∈ y.β) : x = y := by
  have h₁ : x.U = y.U := Submodule.ext hu
  have h₂ : x.β = y.β := Set.ext hb
  cases x
  cases y
  congr

private theorem witness_frames (e : K ≃+* L) (N n r : ℕ) :
    ∃ E : BoundedFrame (Polynomial.X : K[X]) N n r ≃ BoundedFrame (Polynomial.X : L[X]) N n r,
      (∀ x v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ (E x).U) ∧
      ∀ x M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ (E x).β := by
  choose f hf using (witness_frame_map (N := N) (n := n) (r := r) e)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      apply witness_frame_ext
      · intro v
        rw [(hf x).1, (hf y).1, h]
      · intro M
        rw [(hf x).2, (hf y).2, h]
    · intro y
      obtain ⟨x, hu, hb⟩ := witness_frame_map e.symm y
      refine ⟨x, witness_frame_ext (fun v => ?_) (fun M => ?_)⟩
      · let E := witnessVec (r := r) (Polynomial.mapEquiv e)
        have h : v ∈ y.U ↔ E (E.symm v) ∈ (f x).U := (hu v).trans ((hf x).1 _)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      · let E := (Polynomial.mapEquiv e).mapMatrix (m := Fin r)
        have h : M ∈ y.β ↔ E (E.symm M) ∈ (f x).β := (hb M).trans ((hf x).2 _)
        rw [RingEquiv.apply_symm_apply] at h
        exact h.symm
  exact ⟨Equiv.ofBijective f hbij, fun x => (hf x).1, fun x => (hf x).2⟩

/- Changing the substitution by a multiple of X^(n+2N) changes the lattice equation
   by a vector in X^(2N)L and the frame equation by a vector in X^n U′. -/
private theorem witness_graph_change {K : Type u} [CommRing K] {Ψ Θ : K[X]}
    (hd : Polynomial.X^n * Polynomial.X^(2*N) ∣ Θ - Ψ)
    (g : BasisJet K n r) (x y : BoundedFrame (Polynomial.X : K[X]) N n r)
    (h : jetActionGraph (RingHom.id K) Ψ g x y) :
    jetActionGraph (RingHom.id K) Θ g x y := by
  let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Ψ)
  let B := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Θ)
  have hdiff (i j) : Polynomial.X^n * Polynomial.X^(2*N) ∣ (B - A) i j := by
    have he (p q : K[X]) : p.comp q = (p.map Polynomial.C).eval q :=
      Polynomial.eval₂_eq_eval_map _
    change _ ∣ (g.M i j).comp Θ - (g.M i j).comp Ψ
    rw [he, he]
    exact hd.trans (Polynomial.sub_dvd_eval_sub _ _ _)
  choose Z hZ using hdiff
  let T : Mat K[X] r := Matrix.of Z
  let X : K[X] := Polynomial.X
  have hBA : B = A + X^n • (X^(2*N) • T) := by
    rw [add_comm, ← sub_eq_iff_eq_add, smul_smul]
    exact Matrix.ext hZ
  have hdv (v) : B.mulVec v = A.mulVec v + X^(2*N) • (X^n • T.mulVec v) := by
    rw [hBA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_comm]
  obtain ⟨hu, hb⟩ := h
  constructor
  · intro v
    rw [hu]
    constructor
    · rintro ⟨u, h, z, rfl⟩
      refine ⟨u, h, z - X^n • T.mulVec u, ?_⟩
      rw [hdv, smul_sub, add_assoc, add_sub_cancel]
    · rintro ⟨u, h, z, rfl⟩
      refine ⟨u, h, X^n • T.mulVec u + z, ?_⟩
      rw [hdv, smul_add, add_assoc]
  · intro M hM M' hM' v
    obtain ⟨z, hz, he⟩ := hb M hM M' hM' v
    let u := T.mulVec (M.mulVec v)
    refine ⟨z - X^(2*N) • u, y.U.sub_mem hz (y.lower u), ?_⟩
    change (M' * g.M - B * M).mulVec v = X^n • (z - X^(2*N) • u)
    rw [hBA, Matrix.add_mul, ← sub_sub, Matrix.sub_mulVec, smul_sub, ← he,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]

private theorem witness_graph_map (e : K ≃+* L) (Ψ : K[X])
    (g : BasisJet K n r) (g' : BasisJet L n r)
    (x y : BoundedFrame (Polynomial.X : K[X]) N n r)
    (x' y' : BoundedFrame (Polynomial.X : L[X]) N n r)
    (hg : g'.M = (Polynomial.mapEquiv e).mapMatrix g.M)
    (hx : ∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ x'.U)
    (hy : ∀ v, v ∈ y.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y'.U)
    (hβ : ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ x'.β)
    (hγ : ∀ M, M ∈ y.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y'.β) :
    jetActionGraph (RingHom.id K) Ψ g x y ↔
      jetActionGraph (RingHom.id L) (Polynomial.mapEquiv e Ψ) g' x' y' := by
  let p := Polynomial.mapEquiv e
  let A := g.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id K)) Ψ)
  have hA : g'.M.map (Polynomial.eval₂RingHom (Polynomial.C.comp (RingHom.id L)) (p Ψ)) =
      p.mapMatrix A := by
    rw [hg]
    apply Matrix.ext
    intro i j
    exact (Polynomial.map_comp e.toRingHom (g.M i j) Ψ).symm
  dsimp only [jetActionGraph]
  rw [hA, hg]
  apply and_congr
  · refine (witnessVec p).forall_congr fun v => iff_congr (hy v) ?_
    refine (witnessVec p).exists_congr fun u => and_congr (hx u)
      ((witnessVec p).exists_congr fun z => ?_)
    rw [← (witnessVec p).injective.eq_iff, witness_add, witness_mulVec,
      witness_smul, map_pow, witness_X]
  · refine p.mapMatrix.toEquiv.forall_congr fun M => imp_congr (hβ M) ?_
    refine p.mapMatrix.toEquiv.forall_congr fun M' => imp_congr (hγ M') ?_
    refine (witnessVec p).forall_congr fun v =>
      (witnessVec p).exists_congr fun z => and_congr (hy z) ?_
    rw [← (witnessVec p).injective.eq_iff, witness_mulVec, map_sub, map_mul, map_mul,
      witness_smul, map_pow, witness_X]
    rfl

private theorem witness_jet (e : K ≃+* L) (g : BasisJet K n r) :
    ∃ g' : BasisJet L n r, g'.M = (Polynomial.mapEquiv e).mapMatrix g.M := by
  let p := Polynomial.mapEquiv e
  refine ⟨⟨p.mapMatrix g.M, ?_, ?_⟩, rfl⟩
  · intro i j k hk
    change ((g.M i j).map e.toRingHom).coeff k = 0
    rw [Polynomial.coeff_map, g.trunc i j k hk, map_zero]
  · have he : (p.mapMatrix g.M).map Polynomial.constantCoeff =
        e.mapMatrix (g.M.map Polynomial.constantCoeff) := by
      ext i j
      exact Polynomial.coeff_map e.toRingHom 0
    rw [he]
    exact g.unit.map e.mapMatrix

private theorem witness_matrix_smul {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) (M : Mat A r) :
    e.mapMatrix (a • M) = e a • e.mapMatrix M :=
  Matrix.ext fun i j => map_mul e a (M i j)

private theorem witness_series (e : K ≃+* L) :
    ∃ d : PowerSeries K ≃+* PowerSeries L,
      d PowerSeries.X = PowerSeries.X ∧
      (∀ b : K[X], d (b : PowerSeries K) = (Polynomial.mapEquiv e b : PowerSeries L)) ∧
      (∀ m a, Polynomial.mapEquiv e (PowerSeries.trunc m a) = PowerSeries.trunc m (d a)) ∧
      ∀ a, d (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2) a) =
        PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2) (d a) := by
  let f := PowerSeries.map e.toRingHom
  let d : PowerSeries K ≃+* PowerSeries L := RingEquiv.ofBijective f
    ⟨PowerSeries.map_injective _ e.injective, PowerSeries.map_surjective _ e.surjective⟩
  have hcoeff (i : ℕ) (a : PowerSeries K) :
      PowerSeries.coeff i (d a) = e.toRingHom (PowerSeries.coeff i a) :=
    PowerSeries.coeff_map e.toRingHom i a
  refine ⟨d, PowerSeries.map_X e.toRingHom, ?_, ?_, ?_⟩
  · intro b
    apply PowerSeries.ext
    intro i
    rw [Polynomial.mapEquiv_apply, Polynomial.coeff_coe, Polynomial.coeff_map,
      hcoeff, Polynomial.coeff_coe]
    rfl
  · intro m a
    ext i
    rw [Polynomial.mapEquiv_apply, Polynomial.coeff_map, PowerSeries.coeff_trunc,
      PowerSeries.coeff_trunc, hcoeff]
    split
    · rfl
    · exact map_zero _
  · intro a
    apply PowerSeries.ext
    intro i
    rw [hcoeff,
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0), hcoeff,
      Algebra.algebraMap_self, Algebra.algebraMap_self]
    split
    · rfl
    · exact map_zero _

local notation "LocX" k:max => Localization.Away (PowerSeries.X : PowerSeries k)

private theorem witness_localization (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) :
    ∃ l : LocX K ≃+* LocX L, ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a) := by
  have h : (Submonoid.powers (PowerSeries.X : PowerSeries K)).map d.toMonoidHom =
      Submonoid.powers (PowerSeries.X : PowerSeries L) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hd
  exact ⟨IsLocalization.ringEquivOfRingEquiv _ _ d h, IsLocalization.ringEquivOfRingEquiv_eq h⟩

private theorem witness_clear (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (N : ℕ) (A : Mat (PowerSeries K) r) (C : GLr (LocX K) r) :
    A.map (algebraMap _ (LocX K)) =
      (algebraMap (PowerSeries K) (LocX K) PowerSeries.X)^N • C.val ↔
    (d.mapMatrix A).map (algebraMap _ (LocX L)) =
      (algebraMap (PowerSeries L) (LocX L) PowerSeries.X)^N •
        (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C).val := by
  have h : l.mapMatrix (A.map (algebraMap _ (LocX K))) =
      (d.mapMatrix A).map (algebraMap _ (LocX L)) := Matrix.ext fun i j => hl (A i j)
  rw [← l.mapMatrix.injective.eq_iff, h, witness_matrix_smul, map_pow, hl, hd,
    Matrix.GeneralLinearGroup.coe_mapEquiv_apply]

private theorem witness_bound (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X) (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (N : ℕ) (C : GLr (LocX K) r) :
    adicBound (PowerSeries.X : PowerSeries K) N C ↔
    adicBound (PowerSeries.X : PowerSeries L) N (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C) := by
  refine d.mapMatrix.toEquiv.exists_congr fun A => d.mapMatrix.toEquiv.exists_congr fun B =>
    and_congr (witness_clear d hd l hl N A C) ?_
  rw [← map_inv]
  exact witness_clear d hd l hl N B C⁻¹

private theorem witness_presents (e : K ≃+* L) (d : PowerSeries K ≃+* PowerSeries L)
    (hd : d PowerSeries.X = PowerSeries.X)
    (hc : ∀ b : K[X], d (b : PowerSeries K) = (Polynomial.mapEquiv e b : PowerSeries L))
    (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (C : GLr (LocX K) r) (x : BoundedFrame (Polynomial.X : K[X]) N n r)
    (y : BoundedFrame (Polynomial.X : L[X]) N n r)
    (hu : ∀ v, v ∈ x.U ↔ witnessVec (Polynomial.mapEquiv e) v ∈ y.U)
    (hb : ∀ M, M ∈ x.β ↔ (Polynomial.mapEquiv e).mapMatrix M ∈ y.β) :
    presentsComparison C x ↔
      presentsComparison (Matrix.GeneralLinearGroup.mapEquiv (Fin r) l C) y := by
  let p := Polynomial.mapEquiv e
  let i := Polynomial.coeToPowerSeries.ringHom (R := K)
  let j := Polynomial.coeToPowerSeries.ringHom (R := L)
  dsimp only [presentsComparison]
  refine d.mapMatrix.toEquiv.exists_congr fun A => and_congr ?_ ?_
  · rw [Polynomial.coe_X, Polynomial.coe_X, ← map_inv]
    exact witness_clear d hd l hl N A C⁻¹
  · apply and_congr
    · refine (witnessVec p).forall_congr fun u => iff_congr (hu u)
        ((witnessVec d).exists_congr fun v => ?_)
      have he : witnessVec d (i ∘ u) = j ∘ witnessVec p u := funext fun a => hc (u a)
      rw [← (witnessVec d).injective.eq_iff, he, witness_mulVec]
      rfl
    · refine p.mapMatrix.toEquiv.forall_congr fun M => iff_congr (hb M)
        (d.mapMatrix.toEquiv.exists_congr fun Z => ?_)
      have he : d.mapMatrix (M.map i) = (p.mapMatrix M).map j :=
        Matrix.ext fun a b => hc (M a b)
      rw [← d.mapMatrix.injective.eq_iff, he, map_mul, map_add, map_one,
        witness_matrix_smul, map_pow, hd]
      rfl

private theorem witness_lifts (e : K ≃+* L) (d : PowerSeries K ≃+* PowerSeries L)
    (ht : ∀ m a, Polynomial.mapEquiv e (PowerSeries.trunc m a) = PowerSeries.trunc m (d a))
    (hs : ∀ a, d (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2) a) =
      PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2) (d a))
    (l : LocX K ≃+* LocX L)
    (hl : ∀ a, l (algebraMap _ (LocX K) a) = algebraMap _ (LocX L) (d a))
    (C D : GLr (LocX K) r) (g : BasisJet K n r) (g' : BasisJet L n r)
    (hg : g'.M = (Polynomial.mapEquiv e).mapMatrix g.M) (u : GLr (PowerSeries K) r) :
    let i := algebraMap (PowerSeries K) (LocX K)
    let j := algebraMap (PowerSeries L) (LocX L)
    let F := Matrix.GeneralLinearGroup.mapEquiv (Fin r) l
    let v := Matrix.GeneralLinearGroup.mapEquiv (Fin r) d u
    (u.val.map (PowerSeries.trunc n) = g.M ∧ u.val.map i * C.val =
      D.val * (u.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2))).map i) ↔
    (v.val.map (PowerSeries.trunc n) = g'.M ∧ v.val.map j * (F C).val =
      (F D).val * (v.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2))).map j) := by
  intro i j F v
  let p := Polynomial.mapEquiv e
  have h₁ : p.mapMatrix (u.val.map (PowerSeries.trunc n)) = v.val.map (PowerSeries.trunc n) :=
    Matrix.ext fun a b => ht n (u.val a b)
  have h₂ : l.mapMatrix (u.val.map i) = v.val.map j := Matrix.ext fun a b => hl (u.val a b)
  have h₃ : l.mapMatrix ((u.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries K)^2))).map i) =
      (v.val.map (PowerSeries.subst ((PowerSeries.X : PowerSeries L)^2))).map j :=
    Matrix.ext fun a b => (hl _).trans (congrArg j (hs (u.val a b)))
  apply and_congr
  · rw [← p.mapMatrix.injective.eq_iff, h₁, hg]
  · rw [← l.mapMatrix.injective.eq_iff, map_mul, map_mul, h₂, h₃]
    rfl

/- Transport the three chart conditions along a field isomorphism. -/
private theorem witness_chart_transport (e : K ≃+* L)
    (h : boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id L) N n r) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id K) N n r := by
  obtain ⟨d, hd, hc, ht, hs⟩ := witness_series e
  obtain ⟨l, hl⟩ := witness_localization d hd
  obtain ⟨E, hu, hb⟩ := witness_frames e N n r
  let F := Matrix.GeneralLinearGroup.mapEquiv (Fin r) l
  let G := Matrix.GeneralLinearGroup.mapEquiv (Fin r) d
  have hB := witness_bound (r := r) d hd l hl N
  have hP (C : GLr (LocX K) r) (x) : presentsComparison C x ↔ presentsComparison (F C) (E x) :=
    witness_presents e d hd hc l hl C x (E x) (hu x) (hb x)
  simp only [boundedChart, PowerSeries.map_id, id_eq, ← pow_two] at h ⊢
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun C hC => ?_, fun x => ?_, ?_⟩
  · exact (E.existsUnique_congr (hP C)).mpr (h₁ (F C) ((hB C).mp hC))
  · refine (F.toEquiv.exists_congr fun C => and_congr (hB C) (hP C x)).mpr (h₂ (E x))
  · intro C D x y hC hD hx hy g
    obtain ⟨g', hg⟩ := witness_jet e g
    obtain ⟨ha, huniq⟩ := h₃ (F C) (F D) (E x) (E y) ((hB C).mp hC) ((hB D).mp hD)
      ((hP C x).mp hx) ((hP D y).mp hy) g'
    have hG := witness_graph_map e (Polynomial.X^2) g g' x y (E x) (E y) hg
      (hu x) (hu y) (hb x) (hb y)
    rw [map_pow, witness_X] at hG
    have hL := witness_lifts e d ht hs l hl C D g g' hg
    refine ⟨hG.trans (ha.trans (G.toEquiv.exists_congr hL).symm), ?_⟩
    intro a b ha hb
    exact G.injective (huniq (G a) (G b) ((hL a).mp ha) ((hL b).mp hb))

private theorem witness_chart_remainder {B : Type u} [CommRing B] (Ψ : B[X])
    (hd : (PowerSeries.X : PowerSeries B)^n * PowerSeries.X^(2*N) ∣
      PowerSeries.X * PowerSeries.X - (Ψ : PowerSeries B))
    (h : boundedChart Polynomial.X Ψ PowerSeries.X (RingHom.id B) N n r) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id B) N n r := by
  have hdiv : Polynomial.X^n * Polynomial.X^(2*N) ∣ Polynomial.X^2 - Ψ := by
    rw [← pow_add, Polynomial.X_pow_dvd_iff]
    have hs : (PowerSeries.X : PowerSeries B)^(n+2*N) ∣
        ((Polynomial.X^2 - Ψ : B[X]) : PowerSeries B) := by
      rw [pow_add, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, pow_two]
      exact hd
    rw [PowerSeries.X_pow_dvd_iff] at hs
    simpa only [Polynomial.coeff_coe] using hs
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  intro C D x y hC hD hx hy g
  obtain ⟨ha, hu⟩ := h₃ C D x y hC hD hx hy g
  have rev : Polynomial.X^n * Polynomial.X^(2*N) ∣ Ψ - Polynomial.X^2 := by
    rw [← neg_sub]
    exact dvd_neg.mpr hdiv
  exact ⟨Iff.trans ⟨witness_graph_change rev g x y, witness_graph_change hdiv g x y⟩ ha, hu⟩

/- Specialize the presentation at π = 0, then identify k ⊗[k] k with k.
   The remainder only agrees with X² modulo X^(n+2N), which suffices for the graph. -/
private theorem witness_chart (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    boundedChart Polynomial.X (Polynomial.X^2) PowerSeries.X (RingHom.id k) N n 1 := by
  have : IsAdicComplete (Ideal.span {(0 : k)}) k := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  have hc : ∀ i < (Polynomial.X : k[X]).natDegree,
      algebraMap k k 0 ∣ (Polynomial.X : k[X]).coeff i := by
    intro i hi
    rw [Polynomial.natDegree_X] at hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), Polynomial.coeff_X_zero]
    exact dvd_zero _
  obtain ⟨Ψ, _, hd, ⟨J⟩⟩ := bounded_presentation (0 : k) (AlgEquiv.refl (R := k) (A₁ := k))
    Polynomial.X Polynomial.monic_X (by rw [Polynomial.natDegree_X]; exact Nat.zero_lt_one)
    hc PowerSeries.X (by rw [Polynomial.coe_X]) N n 1 hn
  have hj := J.completion k (by rw [map_zero]; exact ⟨1, pow_one _⟩)
  let i := algebraMap k (k ⊗[k] k)
  have hσ : (Algebra.TensorProduct.map (AlgHom.id k k) (AlgHom.id k k)).toRingHom =
      RingHom.id (k ⊗[k] k) := by rw [Algebra.TensorProduct.map_id]; rfl
  dsimp only at hj
  rw [Polynomial.map_X, PowerSeries.map_X] at hj
  have hchart : boundedChart Polynomial.X (Ψ.map i) PowerSeries.X
      (RingHom.id (k ⊗[k] k)) N n 1 := by
    rw [← hσ]
    exact hj
  have he : (PowerSeries.X : PowerSeries k)^n * PowerSeries.X^(2*N) ∣
      PowerSeries.X * PowerSeries.X - (Ψ : PowerSeries k) := by
    rw [Polynomial.coe_X] at hd
    exact hd
  have hd' := map_dvd (PowerSeries.map i) he
  have hm : PowerSeries.map i (Ψ : PowerSeries k) = (Ψ.map i : PowerSeries (k ⊗[k] k)) := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  rw [map_mul, map_pow, map_pow, map_sub, map_mul, PowerSeries.map_X, hm] at hd'
  let e := (Algebra.TensorProduct.lid k k).symm.toRingEquiv
  let hL : Field (k ⊗[k] k) := (MulEquiv.isField (Field.toIsField k) e.symm.toMulEquiv).toField
  exact witness_chart_transport e (witness_chart_remainder _ hd' hchart)

private theorem witness_substitution (k : Type u) [Field k] :
    let h := (PowerSeries.X : PowerSeries k)
    ∃ φ : PowerSeries k →+* PowerSeries k,
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h := by
  intro h
  let I := Ideal.span {h}
  have hI : I = (⊥ : Ideal k).comap PowerSeries.constantCoeff := by
    ext y
    simp only [I, Ideal.mem_span_singleton, Ideal.mem_comap, Ideal.mem_bot, h,
      PowerSeries.X_dvd_iff]
  have hcomplete : IsAdicComplete I (PowerSeries k) := by
    rw [hI]
    exact PowerSeries.isAdicComplete_comap_constantCoeff (⊥ : Ideal k)
  have hs : PowerSeries.HasSubst (h^2) := PowerSeries.HasSubst.X_pow (by decide)
  let φ := (PowerSeries.substAlgHom hs (R := k)).toRingHom
  have hφ : φ h = h*h := by
    change PowerSeries.substAlgHom hs h = h*h
    rw [PowerSeries.substAlgHom_X, pow_two]
  have hmap : I.map φ ≤ I := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, hφ,
      Ideal.mem_span_singleton]
    exact dvd_mul_right h h
  exact ⟨φ, hcomplete, hmap, hφ⟩

private theorem witness_algebra (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    let h := (PowerSeries.X : PowerSeries k)
    let U := Localization.Away h
    ∃ (φ : PowerSeries k →+* PowerSeries k) (u : GL (Fin 1) (PowerSeries k)),
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧ IsRegular h ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h ∧ u.val 0 0 = 1+h^n ∧ u ≠ 1 ∧
      inJetKernel h n u ∧ adicBound h N (1 : GL (Fin 1) U) ∧
      boundedIdempotent φ h N (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k)) (h^N • 1) (h^N • 1) := by
  intro h U
  obtain ⟨φ, hcomplete, hmap, hφ⟩ := witness_substitution k
  have hne : h ≠ 0 := PowerSeries.X_ne_zero
  have hreg : IsRegular h := IsRegular.of_ne_zero hne
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hz : PowerSeries.constantCoeff (h^n) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn0.ne']
  have hu : IsUnit (1+h^n) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add, map_one, hz, add_zero]
    exact isUnit_one)
  let u : GL (Fin 1) (PowerSeries k) := Units.map (Matrix.scalar (Fin 1)).toMonoidHom hu.unit
  have huv : u.val = Matrix.scalar (Fin 1) (1+h^n) :=
    congrArg (Matrix.scalar (Fin 1)) hu.unit_spec
  have hu0 : u.val 0 0 = 1+h^n := by rw [huv, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  refine ⟨φ, u, hcomplete, hreg, hmap, hφ, hu0, ?_, ?_, ?_, ?_⟩
  · intro he
    apply pow_ne_zero n hne
    apply add_left_cancel (a := (1 : PowerSeries k))
    rw [add_zero, ← hu0, he]
    exact Matrix.one_apply_eq (0 : Fin 1)
  · intro i j
    have hi : i = 0 := Fin.fin_one_eq_zero i
    have hj : j = 0 := Fin.fin_one_eq_zero j
    rw [hi, hj, Matrix.sub_apply, hu0, Matrix.one_apply_eq, add_sub_cancel_left]
  · let f := algebraMap (PowerSeries k) U
    refine ⟨h^N • 1, h^N • 1, ?_, ?_⟩
    all_goals
      change ((h^N • (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k))).map f) =
        (f h)^N • (1 : Matrix (Fin 1) (Fin 1) U)
      rw [Matrix.map_smulₛₗ f f _ (fun _ => map_mul f _ _), map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  · have h1 : (1 : Matrix (Fin 1) (Fin 1) (PowerSeries k)).map φ = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    refine ⟨Matrix.one_mul _, ?_, ?_, ?_, ?_⟩
    · rw [h1, Matrix.one_mul, Matrix.mul_one]
    · rw [h1, Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_add, two_mul]
    · rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_add, two_mul]

end WitnessTransport

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Joint witness with t = h,
φ(h) = h², and nonidentity kernel element 1+h^n on the closed fibre. -/
theorem bounded_witness (k : Type u) [Field k] (N n : ℕ) (hn : 2*N < n) :
    let h := (PowerSeries.X : PowerSeries k)
    let U := Localization.Away h
    ∃ (φ : PowerSeries k →+* PowerSeries k) (u : GLr (PowerSeries k) 1)
      (x : BoundedFrame Polynomial.X N n 1),
      IsAdicComplete (Ideal.span {h}) (PowerSeries k) ∧ IsRegular h ∧
      (Ideal.span {h}).map φ ≤ Ideal.span {h} ∧ φ h = h*h ∧ u.val 0 0 = 1+h^n ∧ u ≠ 1 ∧ inJetKernel h n u ∧
      adicBound h N (1 : GLr U 1) ∧ presentsComparison (1 : GLr U 1) x ∧
      boundedIdempotent φ h N (1 : Mat (PowerSeries k) 1) (h^N • 1) (h^N • 1) ∧
      boundedChart Polynomial.X (Polynomial.X^2) h (RingHom.id k) N n 1 := by
  intro h U
  obtain ⟨φ, u, hI, hr, hi, hφ, hu, hne, hk, hb, he⟩ := witness_algebra k N n hn
  have hc := witness_chart k N n hn
  obtain ⟨x, hx, _⟩ := hc.1 1 hb
  exact ⟨φ, u, x, hI, hr, hi, hφ, hu, hne, hk, hb, hx, he, hc⟩
end Complete

end Masullo.PartIV.Shtukas
