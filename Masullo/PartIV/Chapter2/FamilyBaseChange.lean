module

public import Masullo.PartIV.Chapter2.Shtukas
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation

/-! Functorial base-change homomorphisms along an `A = 𝓞 F`-algebra homomorphism `f : R →ₐ[A] R'`
for all family coefficient and local disc rings of Complete IV.2.1.1–IV.2.1.2 (`S_R`, `V_{w,R}`,
`D_{w,R}`, `U_{w,R}`, `D_{w,R}[1/ϖ]`, `P^+_{w,j,R}`, `P_{w,j,R}`), together with compatibility
with `i_w`, `φ_w`, and `f_{j+1}^*` (used throughout Complete IV.2.2, pp. 413–416). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section FamilyBaseChange

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-! ### Global formal disc `S_R` -/

section GlobalDiscBC

variable (F H)

/-- Paper: Complete IV.2.1.1, (IV.2.1.1.2), p. 411. The parameter inclusion `R →+* S_R` sending
`r` to the constant series `1 ⊗ r`. -/
@[expose] def GlobalDisc.fromParam (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    R →+* GlobalDisc F H R :=
  PowerSeries.C.comp (Algebra.TensorProduct.includeRight (R := 𝓞 F) (A := 𝓞 H) (B := R)).toRingHom

/-- Functoriality of `GlobalDisc.baseChange` on the identity `A`-algebra homomorphism. -/
@[simp] theorem GlobalDisc.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    GlobalDisc.baseChange F H (AlgHom.id (𝓞 F) R) = RingHom.id (GlobalDisc F H R) := by
  have h : (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) (AlgHom.id (𝓞 F) R)).toRingHom =
      RingHom.id ((𝓞 H) ⊗[𝓞 F] R) := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b r => rfl
    | add x y hx hy => simp only [map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
  change PowerSeries.map _ = RingHom.id _
  rw [h]
  exact RingHom.ext fun p => congrFun PowerSeries.map_id p

/-- Functoriality of `GlobalDisc.baseChange` under composition `R → R' → R''`. -/
theorem GlobalDisc.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    GlobalDisc.baseChange F H (g.comp f) =
      (GlobalDisc.baseChange F H g).comp (GlobalDisc.baseChange F H f) := by
  have h : (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) (g.comp f)).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) g).toRingHom.comp
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b r => rfl
    | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  change PowerSeries.map _ = (PowerSeries.map _).comp (PowerSeries.map _)
  rw [h, PowerSeries.map_comp]

/-- `GlobalDisc.baseChange f` commutes with `GlobalDisc.fromBase : S → S_R`. -/
theorem GlobalDisc.baseChange_comp_fromBase {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (GlobalDisc.baseChange F H f).comp (GlobalDisc.fromBase F H R) =
      GlobalDisc.fromBase F H R' := by
  change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
  rw [← PowerSeries.map_comp]
  congr 1
  ext b
  simp

end GlobalDiscBC

/-! ### Local coefficient ring `V_{w,R}` and local formal disc `D_{w,R}` -/

section LocalCoeffBC

variable (F H) (w : HeightOneSpectrum (𝓞 H))

/-- Paper: Complete IV.2.2.1, p. 413; IV.2.2.2, p. 414. Functoriality `V_{w,R} →+* V_{w,R'}`
induced by an `A`-algebra homomorphism `f : R →ₐ[A] R'`. -/
def LocalCoeffRing.baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalCoeffRing F H w R →+* LocalCoeffRing F H w R' :=
  (LocalCoeffRing.isRingTowerLimit F H w R').liftRingHom
    (fun m =>
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f).toRingHom.comp
        (LocalCoeffRing.π F H w R m))
    (fun m => by
      have hsq :
          (localCoeffTowerStep F H w R' m).comp
              (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w (m + 1))) f).toRingHom =
            (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f).toRingHom.comp
              (localCoeffTowerStep F H w R m) := by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a r => rfl
        | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
      rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
        (LocalCoeffRing.isRingTowerLimit F H w R).comp_eq m])

/-- Characterizing projection equation for `LocalCoeffRing.baseChange`. -/
@[simp] theorem LocalCoeffRing.π_baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (m : ℕ)
    (x : LocalCoeffRing F H w R) :
    LocalCoeffRing.π F H w R' m (LocalCoeffRing.baseChange F H w f x) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (LocalCoeffQuot H w m)) f
        (LocalCoeffRing.π F H w R m x) :=
  (LocalCoeffRing.isRingTowerLimit F H w R').π_liftRingHom _ _ m x

@[simp] theorem LocalCoeffRing.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalCoeffRing.baseChange F H w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalCoeffRing F H w R) := by
  apply RingHom.ext
  intro x
  apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
  intro m
  rw [LocalCoeffRing.π_baseChange, RingHom.id_apply]
  induction LocalCoeffRing.π F H w R m x using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]

theorem LocalCoeffRing.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalCoeffRing.baseChange F H w (g.comp f) =
      (LocalCoeffRing.baseChange F H w g).comp (LocalCoeffRing.baseChange F H w f) := by
  apply RingHom.ext
  intro x
  apply (LocalCoeffRing.isRingTowerLimit F H w R'').ext
  intro m
  rw [RingHom.comp_apply, LocalCoeffRing.π_baseChange, LocalCoeffRing.π_baseChange,
    LocalCoeffRing.π_baseChange]
  induction LocalCoeffRing.π F H w R m x using TensorProduct.inductionOn with
  | tmul a r => rfl
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]

theorem LocalCoeffRing.baseChange_comp_fromInt {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.fromInt F H w R) =
      LocalCoeffRing.fromInt F H w R' := by
  apply RingHom.ext
  intro b
  apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
  intro m
  rw [RingHom.comp_apply, LocalCoeffRing.π_baseChange, LocalCoeffRing.π_fromInt,
    LocalCoeffRing.π_fromInt]
  simp

theorem LocalCoeffRing.baseChange_comp_fromBaseTensor {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.fromBaseTensor F H w R) =
      (LocalCoeffRing.fromBaseTensor F H w R').comp
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (𝓞 H)) f).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b r =>
    apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
    intro m
    simp
  | add y z hy hz => simp only [RingHom.comp_apply, map_add] at hy hz ⊢; rw [hy, hz]

section
open AdicCompletion

-- A compatible identification of the levels gives a surjection from the adic completion.
private theorem fbc345_cover {S L : Type*} [CommRing S] [CommRing L] (I : Ideal S)
    {A : ℕ → Type*} [∀ n, CommRing (A n)] {τ : ∀ n, A (n + 1) →+* A n}
    {π : ∀ n, L →+* A n} (lim : TauCeti.IsRingTowerLimit τ π)
    (e : ∀ n, (S ⧸ I ^ n) ≃+* A n)
    (he : ∀ n y, τ n (e (n + 1) (Ideal.Quotient.mk _ y)) = e n (Ideal.Quotient.mk _ y)) :
    ∃ d : AdicCompletion I S →+* L, Function.Surjective d ∧
      ∀ n y, π n (d (algebraMap S _ y)) = e n (Ideal.Quotient.mk _ y) := by
  let p n := (e n).toRingHom.comp (evalₐ I n).toRingHom
  have hp (n : ℕ) : (τ n).comp (p (n + 1)) = p n := by
    apply RingHom.ext
    intro x
    change τ n (e (n + 1) (evalₐ I (n + 1) x)) = e n (evalₐ I n x)
    rw [← factor_evalₐTC n.le_succ x]
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
    rw [← hy, Ideal.Quotient.factor_mk, he]
  let d := lim.liftRingHom p hp
  have hd n x : π n (d x) = e n (evalₐ I n x) := lim.π_liftRingHom p hp n x
  refine ⟨d, ?_, fun n y => (hd n _).trans (congrArg (e n) (evalₐ_of I n y))⟩
  intro x
  choose y hy using fun n => Ideal.Quotient.mk_surjective ((e n).symm (π n x))
  have h n : e n (Ideal.Quotient.mk _ (y n)) = π n x := by
    rw [hy, RingEquiv.apply_symm_apply]
  let z := AdicCauchySequence.mk I S y fun n => by
    rw [smul_eq_mul, Ideal.mul_top]
    apply (e n).injective
    exact (h n).trans ((lim.τ_π n x).symm.trans
      ((congrArg (τ n) (h (n + 1)).symm).trans (he n (y (n + 1)))))
  refine ⟨AdicCompletion.mk I S z, lim.ext fun n => ?_⟩
  rw [hd, evalₐ_mk]
  exact h n

-- At a target level killing I^m, equality on both factors extends to the completed tensor.
private theorem fbc345_tensor_ext {A V B L T : Type*} [CommRing A] [CommRing V] [CommRing B]
    [CommRing L] [CommRing T] [Algebra A V] [Algebra A B] {I : Ideal V} (fg : I.FG)
    {Q : ℕ → Type*} [∀ n, CommRing (Q n)] [∀ n, Algebra A (Q n)]
    (u : ∀ n, (V ⧸ I ^ n) ≃ₐ[A] Q n)
    {τ : ∀ n, Q (n + 1) ⊗[A] B →+* Q n ⊗[A] B} {π : ∀ n, L →+* Q n ⊗[A] B}
    (lim : TauCeti.IsRingTowerLimit (A := fun n => Q n ⊗[A] B) τ π)
    (l : V →+* L) (r : B →+* L)
    (hl : ∀ n v, π n (l v) = u n (Ideal.Quotient.mk _ v) ⊗ₜ[A] (1 : B))
    (hr : ∀ n b, π n (r b) = (1 : Q n) ⊗ₜ[A] b) (g h : L →+* T)
    (hv : ∀ v, g (l v) = h (l v)) (hb : ∀ b, g (r b) = h (r b))
    (m : ℕ) (hz : I ^ m ≤ RingHom.ker (g.comp l)) : g = h := by
  let i := algebraMap V (V ⊗[A] B)
  let J := I.map i
  let e (n : ℕ) : ((V ⊗[A] B) ⧸ J ^ n) ≃+* Q n ⊗[A] B :=
    ((Ideal.quotEquivOfEq (Ideal.map_pow i I n).symm).trans
      (Algebra.TensorProduct.quotientTensorEquiv (R := A) A B V (I ^ n)).symm.toRingEquiv).trans
      (Algebra.TensorProduct.congr (u n) (AlgEquiv.refl : B ≃ₐ[A] B)).toRingEquiv
  have he (n : ℕ) (v : V) (b : B) :
      e n (Ideal.Quotient.mk _ (v ⊗ₜ[A] b)) = π n (l v * r b) := by
    rw [map_mul, hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have ht (n : ℕ) (s : V ⊗[A] B) :
      τ n (e (n + 1) (Ideal.Quotient.mk _ s)) = e n (Ideal.Quotient.mk _ s) := by
    induction s using TensorProduct.inductionOn with
    | tmul v b => rw [he, he, lim.τ_π]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨d, surj, hd⟩ := fbc345_cover J lim e ht
  let a := algebraMap (V ⊗[A] B) (AdicCompletion J (V ⊗[A] B))
  have hd' (v : V) (b : B) : d (a (v ⊗ₜ[A] b)) = l v * r b :=
    lim.ext fun n => (hd n _).trans (he n v b)
  have hdi (v : V) : d (a (i v)) = l v := (hd' v 1).trans (by rw [map_one, mul_one])
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := surj x
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow (Ideal.FG.map fg i) m z
  have hk (k : L →+* T) (hkl : ∀ v, k (l v) = g (l v)) : k (d z) = k (d (a y)) := by
    have H : (J ^ m).map a ≤ RingHom.ker (k.comp d) := by
      dsimp only [J]
      rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro v hv'
      simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hdi, hkl]
      exact hz hv'
    exact sub_eq_zero.mp ((map_sub (k.comp d) z (a y)).symm.trans (RingHom.mem_ker.mp (H hy)))
  rw [hk g (fun _ => rfl), hk h (fun v => (hv v).symm)]
  clear hk hy
  induction y using TensorProduct.inductionOn with
  | tmul v b => rw [hd', map_mul, map_mul, hv, hb]
  | add x y hx hy => simp only [map_add, hx, hy]

end

/-- Paper: Complete IV.2.2.1, p. 413. Because `σ_v` fixes the parameters, `LocalCoeffRing.frob`
commutes with base change along `f : R →ₐ[A] R'`. -/
theorem LocalCoeffRing.baseChange_comp_frob {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)}
    (s : LocalGround g v w) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalCoeffRing.baseChange F H w f).comp (LocalCoeffRing.frob s R) =
      (LocalCoeffRing.frob s R').comp (LocalCoeffRing.baseChange F H w f) := by
  let V := w.adicCompletionIntegers H
  let := ((algebraMap (𝓞 H) V).comp (algebraMap (𝓞 F) (𝓞 H))).toAlgebra
  let I := IsLocalRing.maximalIdeal V
  have fg : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H)).FG := by
    rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)]
    exact Submodule.fg_span_singleton _
  have hInt (b : V) : LocalCoeffRing.baseChange F H w f (LocalCoeffRing.fromInt F H w R b) =
      LocalCoeffRing.fromInt F H w R' b :=
    RingHom.congr_fun (LocalCoeffRing.baseChange_comp_fromInt F H w f) b
  have hParam (r : R) : LocalCoeffRing.baseChange F H w f (LocalCoeffRing.fromParam F H w R r) =
      LocalCoeffRing.fromParam F H w R' (f r) := by
    apply (LocalCoeffRing.isRingTowerLimit F H w R').ext
    intro n
    rw [LocalCoeffRing.π_baseChange, LocalCoeffRing.π_fromParam, LocalCoeffRing.π_fromParam,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  apply (LocalCoeffRing.isRingTowerLimit F H w R').ringHom_ext
  intro m
  refine fbc345_tensor_ext (A := 𝓞 F) (B := R) (Q := LocalCoeffQuot H w)
    (I := I) fg
    (fun _ => AlgEquiv.ofCommutes (RingEquiv.refl _) (fun _ => rfl))
    (LocalCoeffRing.isRingTowerLimit F H w R) (LocalCoeffRing.fromInt F H w R)
    (LocalCoeffRing.fromParam F H w R) (LocalCoeffRing.π_fromInt F H w R)
    (LocalCoeffRing.π_fromParam F H w R) _ _ ?_ ?_ m ?_
  · intro b
    simp only [RingHom.comp_apply]
    rw [LocalCoeffRing.frob_fromInt s R b, hInt, hInt, LocalCoeffRing.frob_fromInt s R' b]
  · intro r
    simp only [RingHom.comp_apply, LocalCoeffRing.frob_fromParam, hParam]
  · intro b hb
    have hτ : I.map s.tauInt.toRingHom = I := IsLocalRing.map_ringEquiv_maximalIdeal s.tauInt
    have hz : algebraMap V (LocalCoeffQuot H w m) (s.tauInt b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.map_mem_pow_of_le_comap s.tauInt.toRingHom
          (Ideal.map_le_iff_le_comap.mp hτ.le) hb)
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      LocalCoeffRing.frob_fromInt, hInt, LocalCoeffRing.π_fromInt, hz, TensorProduct.zero_tmul]

/-- Paper: Complete IV.2.2.1, p. 413; IV.2.2.2, p. 414. Functoriality `D_{w,R} →+* D_{w,R'}`
induced by `f : R →ₐ[A] R'`. -/
@[expose] def LocalDisc.baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDisc F H w R →+* LocalDisc F H w R' :=
  PowerSeries.map (LocalCoeffRing.baseChange F H w f)

@[simp] theorem LocalDisc.baseChange_id (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalDisc.baseChange F H w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalDisc F H w R) := by
  change PowerSeries.map _ = RingHom.id _
  rw [LocalCoeffRing.baseChange_id]
  exact RingHom.ext fun p => congrFun PowerSeries.map_id p

theorem LocalDisc.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalDisc.baseChange F H w (g.comp f) =
      (LocalDisc.baseChange F H w g).comp (LocalDisc.baseChange F H w f) := by
  change PowerSeries.map _ = (PowerSeries.map _).comp (PowerSeries.map _)
  rw [LocalCoeffRing.baseChange_comp, PowerSeries.map_comp]

theorem LocalDisc.baseChange_comp_localFamilyDiscMap {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (localFamilyDiscMap F H w R) =
      (localFamilyDiscMap F H w R').comp (GlobalDisc.baseChange F H f) := by
  change (PowerSeries.map _).comp (PowerSeries.map _) =
    (PowerSeries.map _).comp (PowerSeries.map _)
  rw [← PowerSeries.map_comp, ← PowerSeries.map_comp,
    LocalCoeffRing.baseChange_comp_fromBaseTensor]

section
open PowerSeries

-- The image of X is a series from the base with zero constant coefficient.
private theorem fbc345_series {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    (i : V →+* A) (j : V →+* B) (f : A →+* B) (σ : A →+* A) (τ : B →+* B)
    (φ : PowerSeries A →+* PowerSeries A) (ψ : PowerSeries B →+* PowerSeries B)
    (P : PowerSeries V) (hP : constantCoeff P = 0)
    (hi : f.comp i = j) (hσ : f.comp σ = τ.comp f)
    (hφ : ∀ a, φ (C a) = C (σ a)) (hψ : ∀ b, ψ (C b) = C (τ b))
    (hx : φ X = map i P) (hy : ψ X = map j P) :
    (map f).comp φ = ψ.comp (map f) := by
  apply ringHom_ext_of_mem (I := Ideal.span {(X : PowerSeries B)})
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, hφ, hψ, map_C]
    exact congrArg C (RingHom.congr_fun hσ a)
  · rw [RingHom.comp_apply, RingHom.comp_apply, hx, map_X, hy, ← RingHom.comp_apply,
      ← PowerSeries.map_comp, hi]
  · rw [RingHom.comp_apply, hx, Ideal.mem_span_singleton, X_dvd_iff, constantCoeff_map,
      constantCoeff_map, hP, map_zero, map_zero]

end

/-- Paper: Complete IV.2.2.1, p. 413. Because (IV.2.1.1.1) fixes the parameters, the family
local Frobenius `φ_w` commutes with base change `D_{w,R} →+* D_{w,R'}`. -/
theorem LocalDisc.baseChange_comp_familyLocalFrobenius {g : Ground F H} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)} (s : LocalGround g v w)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (familyLocalFrobenius G s R) =
      (familyLocalFrobenius G s R').comp (LocalDisc.baseChange F H w f) := by
  refine fbc345_series (LocalCoeffRing.fromInt F H w R) (LocalCoeffRing.fromInt F H w R')
    (LocalCoeffRing.baseChange F H w f) (LocalCoeffRing.frob s R) (LocalCoeffRing.frob s R')
    (familyLocalFrobenius G s R) (familyLocalFrobenius G s R')
    (localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries) ?_
    (LocalCoeffRing.baseChange_comp_fromInt F H w f) (LocalCoeffRing.baseChange_comp_frob F H w s f)
    (familyLocalFrobenius_C G s R) (familyLocalFrobenius_C G s R')
    (familyLocalFrobenius_X G s R) (familyLocalFrobenius_X G s R')
  rw [localDiscMap, PowerSeries.constantCoeff_map,
    (G.idealHom (primeIdeal v)).zero_constantCoeff, map_zero]

end LocalCoeffBC

/-! ### Adic local ring `U_{w,R}`, `D_{w,R}[1/ϖ]`, `P^+_{w,j,R}`, and `P_{w,j,R}` -/

section LocalRingsBC

variable {g : Ground F H} {c : CoherentGenerators g}

section
private lemma localDisc_baseChange_comp_fromBase {w : HeightOneSpectrum (𝓞 H)}
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (LocalDisc.baseChange F H w f).comp (LocalDisc.fromBase F H w R) =
      LocalDisc.fromBase F H w R' := by
  change (PowerSeries.map _).comp (PowerSeries.map _) = PowerSeries.map _
  rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
end

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `U_{w,R} →+* U_{w,R'}` induced by
`f : R →ₐ[A] R'`. -/
def AdicLocalRing.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    AdicLocalRing G v w R →+* AdicLocalRing G v w R' :=
  IsLocalization.Away.lift (familyDivisionFactor G v w R 1)
    (g := (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')).comp
      (LocalDisc.baseChange F H w f))
    (by
      rw [RingHom.comp_apply]
      have h : LocalDisc.baseChange F H w f (familyDivisionFactor G v w R 1) =
          familyDivisionFactor G v w R' 1 :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w 1)
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (familyDivisionFactor G v w R' 1))

@[simp] theorem AdicLocalRing.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R')
    (x : LocalDisc F H w R) :
    AdicLocalRing.baseChange G v w f (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R) x) =
      algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R') (LocalDisc.baseChange F H w f x) :=
  IsLocalization.Away.lift_eq (familyDivisionFactor G v w R 1) _ x

@[simp] theorem AdicLocalRing.baseChange_id (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    AdicLocalRing.baseChange G v w (AlgHom.id (𝓞 F) R) = RingHom.id (AdicLocalRing G v w R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (familyDivisionFactor G v w R 1))
  ext x
  simp [AdicLocalRing.baseChange_algebraMap, LocalDisc.baseChange_id]

theorem AdicLocalRing.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    AdicLocalRing.baseChange G v w (g'.comp f) =
      (AdicLocalRing.baseChange G v w g').comp (AdicLocalRing.baseChange G v w f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (familyDivisionFactor G v w R 1))
  ext x
  simp [AdicLocalRing.baseChange_algebraMap, LocalDisc.baseChange_comp]

/-- Paper: Complete IV.2.2.1, p. 413. `AdicLocalRing.baseChange` intertwines the Frobenius legs
`legMap ... a` (`a = 0, 1`) with `GlobalDisc.baseChange`. -/
theorem AdicLocalRing.baseChange_comp_legMap (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (a : ℕ) :
    (AdicLocalRing.baseChange G v w f).comp
        (legMap G s R (algebraMap (LocalDisc F H w R) (AdicLocalRing G v w R)) a) =
      (legMap G s R' (algebraMap (LocalDisc F H w R') (AdicLocalRing G v w R')) a).comp
        (GlobalDisc.baseChange F H f) := by
  ext x
  simp only [legMap, RingHom.comp_apply, AdicLocalRing.baseChange_algebraMap]
  congr 1
  have hpow : ∀ n : ℕ,
      (LocalDisc.baseChange F H w f).comp ((familyLocalFrobenius G s R) ^ n) =
        ((familyLocalFrobenius G s R') ^ n).comp (LocalDisc.baseChange F H w f) := by
    intro n
    induction n with
    | zero =>
      ext y
      rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (LocalDisc.baseChange F H w f).comp
          ((familyLocalFrobenius G s R).comp ((familyLocalFrobenius G s R) ^ k)) =
        ((familyLocalFrobenius G s R').comp ((familyLocalFrobenius G s R') ^ k)).comp
          (LocalDisc.baseChange F H w f)
      rw [← RingHom.comp_assoc, LocalDisc.baseChange_comp_familyLocalFrobenius F H w G s f,
        RingHom.comp_assoc, ih, ← RingHom.comp_assoc]
  have h1 := RingHom.congr_fun (hpow a) (localFamilyDiscMap F H w R x)
  have h2 := RingHom.congr_fun (LocalDisc.baseChange_comp_localFamilyDiscMap F H w f) x
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- Functoriality `D_{w,R}[1/ϖ] →+* D_{w,R'}[1/ϖ]` induced by `f : R →ₐ[A] R'`. -/
def LocalDiscInv.baseChange (F H) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R]
    [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    LocalDiscInv F H v w R →+* LocalDiscInv F H v w R' :=
  IsLocalization.Away.lift (localDiscUniformizer F H v w R)
    (g := (algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R')).comp
      (LocalDisc.baseChange F H w f))
    (by
      rw [RingHom.comp_apply]
      have h : LocalDisc.baseChange F H w f (localDiscUniformizer F H v w R) =
          localDiscUniformizer F H v w R' :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) _
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (localDiscUniformizer F H v w R'))

@[simp] theorem LocalDiscInv.baseChange_algebraMap (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (x : LocalDisc F H w R) :
    LocalDiscInv.baseChange F H v w f
        (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) x) =
      algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R')
        (LocalDisc.baseChange F H w f x) :=
  IsLocalization.Away.lift_eq (localDiscUniformizer F H v w R) _ x

@[simp] theorem LocalDiscInv.baseChange_id (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    LocalDiscInv.baseChange F H v w (AlgHom.id (𝓞 F) R) = RingHom.id (LocalDiscInv F H v w R) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (localDiscUniformizer F H v w R))
  ext x
  simp [LocalDiscInv.baseChange_algebraMap, LocalDisc.baseChange_id]

theorem LocalDiscInv.baseChange_comp (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    [CommRing R''] [Algebra (𝓞 F) R''] (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    LocalDiscInv.baseChange F H v w (g'.comp f) =
      (LocalDiscInv.baseChange F H v w g').comp (LocalDiscInv.baseChange F H v w f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (localDiscUniformizer F H v w R))
  ext x
  simp [LocalDiscInv.baseChange_algebraMap, LocalDisc.baseChange_comp]

section
private lemma localDiscInv_baseChange_divisionFactor_le (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    Ideal.span {divisionFactorInv G v w R j} ≤
      (Ideal.span {divisionFactorInv G v w R' j}).comap
        (LocalDiscInv.baseChange F H v w f).toIntAlgHom := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  change LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w R j) ∈
    Ideal.span {divisionFactorInv G v w R' j}
  have h : LocalDiscInv.baseChange F H v w f (divisionFactorInv G v w R j) =
      divisionFactorInv G v w R' j := by
    change LocalDiscInv.baseChange F H v w f
      (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R) (familyDivisionFactor G v w R j)) = _
    rw [LocalDiscInv.baseChange_algebraMap]
    congr 1
    exact RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w j)
  rw [h]
  exact Ideal.subset_span (Set.mem_singleton _)
end

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `P^+_{w,j,R} →+* P^+_{w,j,R'}` induced by
`f : R →ₐ[A] R'`. -/
def DivisionDisc.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    DivisionDisc G v w R j →+* DivisionDisc G v w R' j :=
  (AdicCompletion.mapₐ (LocalDiscInv.baseChange F H v w f).toIntAlgHom
    (localDiscInv_baseChange_divisionFactor_le G v w j f)).toRingHom

@[simp] theorem DivisionDisc.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : LocalDiscInv F H v w R) :
    DivisionDisc.baseChange G v w j f
        (algebraMap (LocalDiscInv F H v w R) (DivisionDisc G v w R j) x) =
      algebraMap (LocalDiscInv F H v w R') (DivisionDisc G v w R' j)
        (LocalDiscInv.baseChange F H v w f x) :=
  AdicCompletion.mapₐ_of (LocalDiscInv.baseChange F H v w f).toIntAlgHom
    (localDiscInv_baseChange_divisionFactor_le G v w j f) x

@[simp] theorem DivisionDisc.baseChange_id (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    DivisionDisc.baseChange G v w j (AlgHom.id (𝓞 F) R) =
      RingHom.id (DivisionDisc G v w R j) := by
  ext x
  let x' : AdicCompletion (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R) := x
  have h1 : (LocalDiscInv.baseChange F H v w (AlgHom.id (𝓞 F) R)).toIntAlgHom =
      AlgHom.id ℤ (LocalDiscInv F H v w R) := by
    ext y
    exact RingHom.congr_fun (LocalDiscInv.baseChange_id v w R) y
  change AdicCompletion.mapₐ _ _ x' = x'
  simp only [h1, AdicCompletion.mapₐ_id]
  rfl

theorem DivisionDisc.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    DivisionDisc.baseChange G v w j (g'.comp f) =
      (DivisionDisc.baseChange G v w j g').comp (DivisionDisc.baseChange G v w j f) := by
  ext x
  let x' : AdicCompletion (Ideal.span {divisionFactorInv G v w R j}) (LocalDiscInv F H v w R) := x
  have h1 : (LocalDiscInv.baseChange F H v w (g'.comp f)).toIntAlgHom =
      (LocalDiscInv.baseChange F H v w g').toIntAlgHom.comp
        (LocalDiscInv.baseChange F H v w f).toIntAlgHom := by
    ext y
    exact RingHom.congr_fun (LocalDiscInv.baseChange_comp v w g' f) y
  change AdicCompletion.mapₐ _ _ x' = AdicCompletion.mapₐ _ _ (AdicCompletion.mapₐ _ _ x')
  rw [AdicCompletion.mapₐ_mapₐ]
  exact AdicCompletion.mapₐ_congr (fun y => AlgHom.congr_fun h1 y) x'

theorem DivisionDisc.baseChange_comp_toDivisionDisc (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (DivisionDisc.baseChange G v w j f).comp (toDivisionDisc G v w R j) =
      (toDivisionDisc G v w R' j).comp (LocalDisc.baseChange F H w f) := by
  ext x
  simp only [toDivisionDisc, RingHom.comp_apply, DivisionDisc.baseChange_algebraMap,
    LocalDiscInv.baseChange_algebraMap]

section
open AdicCompletion

-- After projecting the target to level n, agreement on the original ring suffices.
private theorem fbc342_completion_ext {S T : Type*} [CommRing S] [CommRing T]
    {I : Ideal S} (fg : I.FG) (n : ℕ) {g h : AdicCompletion I S →+* T}
    (he : g.comp (algebraMap S _) = h.comp (algebraMap S _))
    (hz : I ^ n ≤ RingHom.ker (g.comp (algebraMap S _))) : g = h := by
  have hk (k : AdicCompletion I S →+* T) (hk : I ^ n ≤ RingHom.ker (k.comp (algebraMap S _))) :
      (I ^ n).map (algebraMap S (AdicCompletion I S)) ≤ RingHom.ker k :=
    Ideal.map_le_iff_le_comap.mpr hk
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_map_pow fg n x
  have hg := RingHom.mem_ker.mp (hk g hz hy)
  have hh := RingHom.mem_ker.mp (hk h (he ▸ hz) hy)
  rw [map_sub, sub_eq_zero] at hg hh
  exact hg.trans ((RingHom.congr_fun he y).trans hh.symm)

private theorem fbc342_map_ext {S T : Type*} [CommRing S] [CommRing T]
    {I : Ideal S} {J : Ideal T} (fg : I.FG) (u : S →+* T) (hu : I ≤ J.comap u)
    {g h : AdicCompletion I S →+* AdicCompletion J T}
    (hg : ∀ y, g (algebraMap S _ y) = algebraMap T _ (u y))
    (hh : ∀ y, h (algebraMap S _ y) = algebraMap T _ (u y)) : g = h := by
  apply RingHom.ext
  intro x
  apply ext_evalₐ
  intro n
  let p := (evalₐ J n).toRingHom
  refine RingHom.congr_fun (fbc342_completion_ext fg n (g := p.comp g) (h := p.comp h)
    ?_ ?_) x
  · exact RingHom.ext fun y => congrArg p ((hg y).trans (hh y).symm)
  · intro y hy
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, hg]
    exact (evalₐ_of J n (u y)).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_mem_pow_of_le_comap u hu hy))

end

theorem DivisionDisc.baseChange_comp_divisionDiscFrob (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (DivisionDisc.baseChange G v w (j + 1) f).comp (divisionDiscFrob G R s j) =
      (divisionDiscFrob G R' s j).comp (DivisionDisc.baseChange G v w j f) := by
  have hs : (LocalDiscInv.baseChange F H v w f).comp (localDiscInvFrobenius G s R) =
      (localDiscInvFrobenius G s R').comp (LocalDiscInv.baseChange F H v w f) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (localDiscUniformizer F H v w R))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, localDiscInvFrobenius_algebraMap,
      LocalDiscInv.baseChange_algebraMap]
    exact congrArg (algebraMap (LocalDisc F H w R') (LocalDiscInv F H v w R'))
      (RingHom.congr_fun (LocalDisc.baseChange_comp_familyLocalFrobenius F H w G s f) x)
  have hleft (y : LocalDiscInv F H v w R) :=
    (congrArg (DivisionDisc.baseChange G v w (j + 1) f)
      (divisionDiscFrob_algebraMap G R s j y)).trans
        (DivisionDisc.baseChange_algebraMap G v w (j + 1) f _)
  have hright (y : LocalDiscInv F H v w R) :=
    (congrArg (divisionDiscFrob G R' s j)
      (DivisionDisc.baseChange_algebraMap G v w j f y)).trans
        (divisionDiscFrob_algebraMap G R' s j _)
  refine fbc342_map_ext (J := Ideal.span {divisionFactorInv G v w R' (j + 1)})
    (Submodule.fg_span_singleton (divisionFactorInv G v w R j))
    ((LocalDiscInv.baseChange F H v w f).comp (localDiscInvFrobenius G s R)) ?_ hleft ?_
  · exact fun _ hx => localDiscInv_baseChange_divisionFactor_le G v w (j + 1) f
      (localDiscInvFrobenius_divisionFactor_mem_span G R s j hx)
  · intro y
    exact (hright y).trans (congrArg
      (algebraMap (LocalDiscInv F H v w R') (DivisionDisc G v w R' (j + 1)))
      (RingHom.congr_fun hs.symm y))

/-- Paper: Complete IV.2.2.1, p. 413. Functoriality `P_{w,j,R} →+* P_{w,j,R'}` induced by
`f : R →ₐ[A] R'`. -/
def PuncturedDivisionDisc.baseChange (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    PuncturedDivisionDisc G v w R j →+* PuncturedDivisionDisc G v w R' j :=
  IsLocalization.Away.lift (divisionFactorDisc G v w R j)
    (g := (algebraMap (DivisionDisc G v w R' j) (PuncturedDivisionDisc G v w R' j)).comp
      (DivisionDisc.baseChange G v w j f))
    (by
      rw [RingHom.comp_apply]
      have h1 : LocalDisc.baseChange F H w f (familyDivisionFactor G v w R j) =
          familyDivisionFactor G v w R' j :=
        RingHom.congr_fun (localDisc_baseChange_comp_fromBase f) (G.localDivisionFactor v w j)
      have h : DivisionDisc.baseChange G v w j f (divisionFactorDisc G v w R j) =
          divisionFactorDisc G v w R' j := by
        change (DivisionDisc.baseChange G v w j f).comp (toDivisionDisc G v w R j)
            (familyDivisionFactor G v w R j) =
          toDivisionDisc G v w R' j (familyDivisionFactor G v w R' j)
        rw [DivisionDisc.baseChange_comp_toDivisionDisc, RingHom.comp_apply, h1]
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w R' j))

@[simp] theorem PuncturedDivisionDisc.baseChange_algebraMap (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (x : DivisionDisc G v w R j) :
    PuncturedDivisionDisc.baseChange G v w j f
        (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j) x) =
      algebraMap (DivisionDisc G v w R' j) (PuncturedDivisionDisc G v w R' j)
        (DivisionDisc.baseChange G v w j f x) :=
  IsLocalization.Away.lift_eq (divisionFactorDisc G v w R j) _ x

@[simp] theorem PuncturedDivisionDisc.baseChange_id (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    (R : Type*) [CommRing R] [Algebra (𝓞 F) R] :
    PuncturedDivisionDisc.baseChange G v w j (AlgHom.id (𝓞 F) R) =
      RingHom.id (PuncturedDivisionDisc G v w R j) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp [PuncturedDivisionDisc.baseChange_algebraMap, DivisionDisc.baseChange_id]

theorem PuncturedDivisionDisc.baseChange_comp (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ) {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    PuncturedDivisionDisc.baseChange G v w j (g'.comp f) =
      (PuncturedDivisionDisc.baseChange G v w j g').comp
        (PuncturedDivisionDisc.baseChange G v w j f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp [PuncturedDivisionDisc.baseChange_algebraMap, DivisionDisc.baseChange_comp]

theorem PuncturedDivisionDisc.baseChange_comp_globalToPuncturedDisc (G : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (PuncturedDivisionDisc.baseChange G v w j f).comp (globalToPuncturedDisc G v w R j) =
      (globalToPuncturedDisc G v w R' j).comp (GlobalDisc.baseChange F H f) := by
  ext x
  simp only [globalToPuncturedDisc, globalToDivisionDisc, RingHom.comp_apply,
    PuncturedDivisionDisc.baseChange_algebraMap]
  congr 1
  rw [← RingHom.comp_apply, DivisionDisc.baseChange_comp_toDivisionDisc, RingHom.comp_apply]
  congr 1
  exact RingHom.congr_fun (LocalDisc.baseChange_comp_localFamilyDiscMap F H w f) x

theorem PuncturedDivisionDisc.baseChange_comp_puncturedDiscFrob (G : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w) (j : ℕ)
    {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R] [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    (PuncturedDivisionDisc.baseChange G v w (j + 1) f).comp (puncturedDiscFrob G R s j) =
      (puncturedDiscFrob G R' s j).comp (PuncturedDivisionDisc.baseChange G v w j f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (divisionFactorDisc G v w R j))
  ext x
  simp only [RingHom.comp_apply, PuncturedDivisionDisc.baseChange_algebraMap]
  have h1 := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G R s j) x
  have h2 := RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G R' s j)
    (DivisionDisc.baseChange G v w j f x)
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2, PuncturedDivisionDisc.baseChange_algebraMap]
  congr 1
  exact RingHom.congr_fun (DivisionDisc.baseChange_comp_divisionDiscFrob G s j f) x

end LocalRingsBC

end FamilyBaseChange

end Masullo.PartIV.Shtukas
