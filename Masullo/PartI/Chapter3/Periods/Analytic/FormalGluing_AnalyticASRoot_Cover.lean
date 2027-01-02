module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Plus

/-!
# The limit ring of a tower and of its base change along a finite étale algebra

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `K` be a tower of finite étale
algebras `B₀ → B₁ → ⋯` over the ring of an affinoid `D`.

* `LimitRing K p T`: a ring `T` with compatible maps `Bₙ → T`, a subring `T⁺` of integral elements,
  and retractions `T → Bₙ`, such that the union of the `Bₙ` is `p`-adically dense in `T` for the
  topology defined by `T⁺`.
* `coverInto`: for a finite étale algebra `B` over `Bₘ` and a `T`-algebra `U` identified with
  `T ⊗ B`, the maps from the levels `B_{m+k} ⊗ B` of the base change to `U`.
* `coverInto_mem_iff`: an element of a level is integral exactly if its image in `U` is integral over
  `T⁺`.
* `cover_dense`: the elements of `U` integral over `T⁺` are approximated modulo `p` by integral
  elements of the levels.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open KummerCircle AnalyticCover
open scoped TensorProduct

private theorem tensor_power {L T B : Type} [CommRing L] [CommRing T] [CommRing B] [Algebra L T]
    [Algebra L B] (p N : ℕ) (w : T) (b : B) :
    (p : T ⊗[L] B) * (algebraMap T (T ⊗[L] B) w * ((1 : T) ⊗ₜ[L] ((p : B) ^ N * b))) =
      ((p : T) ^ (N + 1) * w) ⊗ₜ[L] b := by
  have h₁ : (1 : T) ⊗ₜ[L] ((p : B) ^ N * b) = (p : T ⊗[L] B) ^ N * (1 : T) ⊗ₜ[L] b := by
    have h := map_mul (Algebra.TensorProduct.includeRight : B →ₐ[L] T ⊗[L] B) ((p : B) ^ N) b
    rwa [map_pow, map_natCast] at h
  have h₂ : ((p : T) ^ (N + 1) * w) ⊗ₜ[L] b =
      algebraMap T (T ⊗[L] B) ((p : T) ^ (N + 1) * w) * (1 : T) ⊗ₜ[L] b := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h₁, h₂, map_mul, map_pow, map_natCast]
  ring

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. A ring `T` which is the limit of a
tower of finite étale algebras, up to `p`-adic completion with respect to a subring `plus` of
integral elements. The maps `back n` are retractions onto the levels. -/
structure LimitRing {D : Test} (K : RingTower D) (p : ℕ) (T : Type) [CommRing T] where
  /-- The map from a level to the limit. -/
  into (n : ℕ) : K.level n →+* T
  into_step {m n : ℕ} (h : m ≤ n) (x : K.level m) : into n (K.levelHom h x) = into m x
  /-- The integral elements of the limit. -/
  plus : Subring T
  into_mem (n : ℕ) (x : K.level n) : x ∈ integralPart D (K.level n) → into n x ∈ plus
  /-- The retraction of the limit onto a level. -/
  back (n : ℕ) : T →+ K.level n
  back_mul (n : ℕ) (a : K.level n) (x : T) : back n (into n a * x) = a * back n x
  back_one (n : ℕ) : back n 1 = 1
  back_mem (n : ℕ) (x : T) : x ∈ plus → back n x ∈ integralPart D (K.level n)
  isUnit : IsUnit (p : D.R)
  bounded (r : D.R) : ∃ k : ℕ, (p : D.R) ^ k * r ∈ D.pair.plus
  approx (k : ℕ) (t : T) : ∃ (n : ℕ) (x : K.level n), ∃ w ∈ plus, t - into n x = (p : T) ^ k * w

namespace LimitRing
variable {D : Test} {K : RingTower D} {p : ℕ} {T : Type} [CommRing T] (I : LimitRing K p T)

theorem back_into (n : ℕ) (a : K.level n) : I.back n (I.into n a) = a := by
  have h := I.back_mul n a 1
  rwa [mul_one, I.back_one, mul_one] at h

theorem into_injective (n : ℕ) : Function.Injective (I.into n) :=
  Function.LeftInverse.injective (I.back_into n)

/-- An element of a level is integral exactly if its image in the limit is. -/
theorem into_mem_iff (n : ℕ) (x : K.level n) :
    I.into n x ∈ I.plus ↔ x ∈ integralPart D (K.level n) :=
  ⟨fun h ↦ I.back_into n x ▸ I.back_mem n _ h, I.into_mem n x⟩

include I in
/-- The prime `p` is invertible in the limit ring. -/
theorem isUnit_natCast : IsUnit (p : T) := by
  have h := (I.isUnit.map (algebraMap D.R (K.level 0))).map (I.into 0)
  rwa [map_natCast, map_natCast] at h

/-- An approximation can be moved to a later level. -/
theorem approx_after (m k : ℕ) (t : T) : ∃ (l : ℕ) (x : K.level (m + l)), ∃ w ∈ I.plus,
    t - I.into (m + l) x = (p : T) ^ k * w := by
  obtain ⟨n, x, w, hw, h⟩ := I.approx k t
  exact ⟨n, K.levelHom (Nat.le_add_left n m) x, w, hw, by rw [I.into_step]; exact h⟩

/-- Divisibility by `p` of integral elements descends along an injective map which reflects
integrality. -/
theorem dvd_of_map {S U : Type} [CommRing S] [Algebra D.R S] [CommRing U]
    (hp : IsUnit (p : D.R)) (Φ : S →+* U) (W : Subring U)
    (hW : ∀ x, Φ x ∈ W → x ∈ integralPart D S) (k : ℕ) (x : integralPart D S) (w : W)
    (h : Φ x.val = (p : U) ^ k * w.val) : (p : integralPart D S) ^ k ∣ x := by
  have hu : IsUnit ((p : S) ^ k) := by
    have h := (hp.map (algebraMap D.R S)).pow k
    rwa [map_natCast] at h
  obtain ⟨y, hy⟩ : ∃ y : S, x.val = (p : S) ^ k * y :=
    ⟨↑hu.unit⁻¹ * x.val, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  have hU : IsUnit ((p : U) ^ k) := by
    have h := hu.map Φ
    rwa [map_pow, map_natCast] at h
  have hv : Φ y = w.val := hU.mul_left_cancel (by rw [← h, hy, map_mul, map_pow, map_natCast])
  exact ⟨⟨y, hW y (hv ▸ w.property)⟩, Subtype.ext hy⟩

section Cover
variable {m : ℕ} [Algebra (K.level m) T]
  {B : Type} [CommRing B] [Algebra (K.level m) B] {U : Type} [CommRing U] [Algebra T U]

variable (U) in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The elements of an algebra over the
limit ring which are integral over its integral elements. -/
@[expose] def coverPlus : Subring U := (integralClosure I.plus U).toSubring

variable {I} in
theorem mem_coverPlus {u : U} :
    u ∈ I.coverPlus U ↔ ((algebraMap T U).comp I.plus.subtype).IsIntegralElem u := Iff.rfl

theorem algebraMap_mem_coverPlus {t : T} (h : t ∈ I.plus) : algebraMap T U t ∈ I.coverPlus U :=
  RingHom.isIntegralElem_map ((algebraMap T U).comp I.plus.subtype) (x := ⟨t, h⟩)

/-- The map from the level `m + k`, linear over the level `m`. -/
@[expose] def intoStep (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : StepRing K m k →ₐ[K.level m] T where
  toRingHom := I.into (m + k)
  commutes' x := (I.into_step (Nat.le_add_right m k) x).trans (DFunLike.congr_fun hT x).symm

/-- The retraction onto the level `m + k`, linear over the level `m`. -/
@[expose] def backStep (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : T →ₗ[K.level m] StepRing K m k where
  toFun := I.back (m + k)
  map_add' := map_add _
  map_smul' a x := by
    have h : a • x = I.into (m + k) (K.levelHom (Nat.le_add_right m k) a) * x :=
      (Algebra.smul_def a x).trans (congrArg (· * x)
        ((DFunLike.congr_fun hT a).trans (I.into_step (Nat.le_add_right m k) a).symm))
    exact (congrArg (I.back (m + k)) h).trans (I.back_mul (m + k) _ x)

variable (e : T ⊗[K.level m] B ≃ₐ[T] U)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The map from the level
`B_{m+k} ⊗ B` of the base change of the tower to `U = T ⊗ B`. -/
@[expose] def coverInto (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : CoverRing K m B k →+* U :=
  e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.map (I.intoStep hT k) (AlgHom.id (K.level m) B)).toRingHom

theorem coverInto_tmul (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) (x : StepRing K m k) (b : B) :
    I.coverInto e hT k (x ⊗ₜ[K.level m] b : StepRing K m k ⊗[K.level m] B) =
      e (I.into (m + k) x ⊗ₜ[K.level m] b) := rfl

theorem coverInto_step (hT : algebraMap (K.level m) T = I.into m)
    {k l : ℕ} (h : k ≤ l) (x : CoverRing K m B k) :
    I.coverInto e hT l (coverStep K m B h x) = I.coverInto e hT k x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg _ (map_add (coverStep K m B h) x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (I.coverInto e hT k) x y).symm))
  | tmul x b =>
    exact congrArg (fun t ↦ e (t ⊗ₜ[K.level m] b)) (I.into_step (Nat.add_le_add_left h m) x)

/-- On the image of the level `m + k` of the tower the map to `U` is the structure map. -/
theorem coverInto_left (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) (x : StepRing K m k) :
    I.coverInto e hT k (coverLeft K m B k x) = algebraMap T U (I.into (m + k) x) :=
  e.commutes (I.into (m + k) x)

private theorem tensorInto_injective (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : Function.Injective
    (Algebra.TensorProduct.map (I.intoStep hT k) (AlgHom.id (K.level m) B)) :=
  Function.LeftInverse.injective (retract_map (I.intoStep hT k) (I.backStep hT k)
    (I.back_mul (m + k)) (I.back_one (m + k)))

theorem coverInto_injective (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) : Function.Injective (I.coverInto e hT k) :=
  e.injective.comp (I.tensorInto_injective hT k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. An element of a level of the base
change of the tower is integral exactly if its image in `U` is integral over the integral elements of
the limit. -/
theorem coverInto_mem_iff (hT : algebraMap (K.level m) T = I.into m)
    (k : ℕ) (x : CoverRing K m B k) :
    I.coverInto e hT k x ∈ I.coverPlus U ↔ x ∈ integralPart D (CoverRing K m B k) := by
  constructor
  · intro h
    have h₁ : ((algebraMap T (T ⊗[K.level m] B)).comp I.plus.subtype).IsIntegralElem
        (Algebra.TensorProduct.map (I.intoStep hT k) (AlgHom.id (K.level m) B) x) := by
      refine integral_of_map _ e.toRingEquiv.toRingHom e.injective ?_
      have hc : e.toRingEquiv.toRingHom.comp ((algebraMap T (T ⊗[K.level m] B)).comp
          I.plus.subtype) = (algebraMap T U).comp I.plus.subtype :=
        RingHom.ext fun t ↦ e.commutes t.val
      rw [hc]
      exact h
    have h₂ := integral_descent (I.intoStep hT k) (I.backStep hT k)
      (I.back_mul (m + k)) (I.back_one (m + k)) I.plus (integralPart D (StepRing K m k))
      (fun s hs ↦ I.back_mem (m + k) s hs) x h₁
    let f : D.pair.plus →+* integralPart D (StepRing K m k) :=
      ((algebraMap D.R (StepRing K m k)).comp D.pair.plus.subtype).codRestrict _
        fun r ↦ RingHom.isIntegralElem_map (algebraMap D.pair.plus (StepRing K m k))
    exact integral_trans f _ (fun a ↦ integral_of_map f (integralPart D (StepRing K m k)).subtype
      Subtype.val_injective a.property) h₂
  · intro h
    have h₁ := integral_map (algebraMap D.pair.plus (CoverRing K m B k)) (I.coverInto e hT k) h
    let f : D.pair.plus →+* I.plus :=
      ((I.into (m + k)).comp ((algebraMap D.R (K.level (m + k))).comp
        D.pair.plus.subtype)).codRestrict _ fun r ↦ I.into_mem (m + k) _
          (RingHom.isIntegralElem_map (algebraMap D.pair.plus (K.level (m + k))))
    have hf : (I.coverInto e hT k).comp (algebraMap D.pair.plus (CoverRing K m B k)) =
        ((algebraMap T U).comp I.plus.subtype).comp f :=
      RingHom.ext fun r ↦ I.coverInto_left e hT k (algebraMap D.R (StepRing K m k) r.val)
    exact integral_of_comp f _ (hf ▸ h₁)

variable [Module.Finite (K.level m) B] [Algebra.Etale (K.level m) B]

/-- A multiple of every element of `B` by a power of `p` is integral. -/
private theorem exists_multiple (hT : algebraMap (K.level m) T = I.into m)
    (b : B) :
    ∃ N : ℕ, e ((1 : T) ⊗ₜ[K.level m] ((p : B) ^ N * b)) ∈ I.coverPlus U := by
  let b' : BaseRing K m B := b
  have hb : (algebraMap D.R (BaseRing K m B)).IsIntegralElem b' :=
    Algebra.IsIntegral.isIntegral (R := D.R) (A := BaseRing K m B) b'
  obtain ⟨N, hN⟩ := integral_multiple D.pair.plus.subtype (algebraMap D.R (BaseRing K m B))
    (p : D.pair.plus) (fun r ↦ (I.bounded r).imp fun n hn ↦ by
      rw [map_natCast]
      exact D.pair.plus.subtype.isIntegralElem_map (x := ⟨_, hn⟩)) hb
  rw [map_natCast, map_natCast] at hN
  have h := map_mem_integralPart (coverRight K m B 0) (x := (p : BaseRing K m B) ^ N * b') hN
  have h' := (I.coverInto_mem_iff e hT 0 _).mpr h
  have hc : I.coverInto e hT 0 (coverRight K m B 0 ((p : BaseRing K m B) ^ N * b')) =
      e ((1 : T) ⊗ₜ[K.level m] ((p : B) ^ N * b)) :=
    congrArg (fun t ↦ e (t ⊗ₜ[K.level m] ((p : B) ^ N * b))) (map_one (I.into (m + 0)))
  exact ⟨N, hc ▸ h'⟩

private theorem dense_aux (hT : algebraMap (K.level m) T = I.into m)
    (t : T ⊗[K.level m] B) : ∃ (k : ℕ) (x : CoverRing K m B k),
    ∃ w ∈ I.coverPlus U, e t - I.coverInto e hT k x = (p : U) * w := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨k, x, v, hv, h⟩ := hs
    obtain ⟨l, y, w, hw, h'⟩ := ht
    refine ⟨max k l, coverStep K m B (le_max_left k l) x + coverStep K m B (le_max_right k l) y,
      v + w, add_mem hv hw, ?_⟩
    rw [map_add, map_add, coverInto_step, coverInto_step, add_sub_add_comm, h, h', mul_add]
  | tmul s b =>
    obtain ⟨N, hN⟩ := I.exists_multiple e hT b
    obtain ⟨l, x, w, hw, h⟩ := I.approx_after m (N + 1) s
    refine ⟨l, (x ⊗ₜ[K.level m] b : StepRing K m l ⊗[K.level m] B), algebraMap T U w *
      e ((1 : T) ⊗ₜ[K.level m] ((p : B) ^ N * b)),
        mul_mem (I.algebraMap_mem_coverPlus hw) hN, ?_⟩
    have h₁ := tensor_power (L := K.level m) p N w b
    have h₂ : e (s ⊗ₜ[K.level m] b) - e (I.into (m + l) x ⊗ₜ[K.level m] b) =
        (p : U) * (algebraMap T U w * e ((1 : T) ⊗ₜ[K.level m] ((p : B) ^ N * b))) := by
      rw [← map_sub, ← TensorProduct.sub_tmul, h, ← h₁, map_mul, map_natCast, map_mul]
      exact congrArg (fun z ↦ (p : U) * (z * _)) (e.commutes w)
    exact h₂

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The integral elements of `U` are
approximated modulo `p` by integral elements of the levels of the base change of the tower. -/
theorem cover_dense (hT : algebraMap (K.level m) T = I.into m)
    (u : I.coverPlus U) : ∃ (k : ℕ) (x : integralPart D (CoverRing K m B k))
    (w : I.coverPlus U), u.val - I.coverInto e hT k x.val = (p : U) * w.val := by
  obtain ⟨k, x, w, hw, h⟩ := I.dense_aux e hT (e.symm u.val)
  rw [e.apply_symm_apply] at h
  refine ⟨k, ⟨x, (I.coverInto_mem_iff e hT k x).mp ?_⟩, ⟨w, hw⟩, h⟩
  rw [← sub_sub_cancel u.val (I.coverInto e hT k x), h]
  exact sub_mem u.property (mul_mem (natCast_mem _ p) hw)

end Cover
end LimitRing

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
