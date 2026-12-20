module

public import Masullo.PartIV.Chapter2.StrataGrassmannian
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartIV.Chapter2.BoundedFormalStack_WindowGeometry_Imports

/-! Complete IV.2.4.4. The finite polynomial windows for the framed atlas. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory AlgebraicGeometry
open scoped Polynomial TensorProduct Matrix

section FrameTransport
universe v
variable {D E : Type v} [CommRing D] [CommRing E] {r : ℕ}
local notation "Mat" D:max => Matrix (Fin r) (Fin r) D

/-- The coordinatewise semilinear map on finite free modules. -/
@[expose] def vectorMap (q : D →+* E) : (Fin r → D) →ₛₗ[q] (Fin r → E) where
  toFun x := q ∘ x
  map_add' x y := funext fun i => map_add q (x i) (y i)
  map_smul' a x := funext fun i => map_mul q a (x i)

theorem vectorMap_surjective (q : D →+* E) (hq : Function.Surjective q) :
    Function.Surjective (vectorMap (r := r) q) := by
  intro x
  choose y hy using fun i => hq (x i)
  exact ⟨y, funext hy⟩

theorem matrixMap_surjective (q : D →+* E) (hq : Function.Surjective q) :
    Function.Surjective (fun M : Mat D => M.map q) := by
  intro M
  choose a ha using fun i j => hq (M i j)
  exact ⟨Matrix.of a, Matrix.ext ha⟩

private def frameRepresentative (a : D) (U : Submodule D (Fin r → D)) (M : Mat D) : Prop :=
  (∀ x, M.mulVec x ∈ U) ∧
    (∀ y ∈ U, ∃ x, ∃ z ∈ U, y = M.mulVec x + a • z) ∧
    (∀ x, (∃ z ∈ U, M.mulVec x = a • z) → ∀ i, a ∣ x i)

private def frameCoset (a : D) (U : Submodule D (Fin r → D)) (M : Mat D) : Set (Mat D) :=
  {L | ∀ x, ∃ z ∈ U, (L - M).mulVec x = a • z}

/-- The frame condition for a scalar in a finite polynomial window. -/
@[expose] def windowFrameModulo (a : D) (U : Submodule D (Fin r → D)) (β : Set (Mat D)) : Prop :=
  ∃ M : Mat D,
    (∀ x, M.mulVec x ∈ U) ∧
    (∀ y ∈ U, ∃ x, ∃ z ∈ U, y = M.mulVec x + a • z) ∧
    (∀ x, (∃ z ∈ U, M.mulVec x = a • z) → ∀ i, a ∣ x i) ∧
    β = {L | ∀ x, ∃ z ∈ U, (L - M).mulVec x = a • z}

private theorem frame_smul_iff (q : D →+* E) (hq : Function.Surjective q) (a : D)
    (U : Submodule D (Fin r → D)) (W : Submodule E (Fin r → E))
    (hU : ∀ x, x ∈ U ↔ vectorMap q x ∈ W)
    (hk : ∀ x, vectorMap q x = 0 → ∃ z ∈ U, x = a • z) (x : Fin r → D) :
    (∃ z ∈ U, x = a • z) ↔ ∃ z ∈ W, vectorMap q x = q a • z := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨vectorMap q z, (hU _).mp hz, map_smulₛₗ (vectorMap q) _ _⟩
  · rintro ⟨z, hz, he⟩
    obtain ⟨w, hw⟩ := vectorMap_surjective q hq z
    have hzero : vectorMap q (x - a • w) = 0 := by
      rw [map_sub, map_smulₛₗ, he, hw, sub_self]
    obtain ⟨v, hv, hv'⟩ := hk _ hzero
    refine ⟨v+w, U.add_mem hv ((hU _).mpr (hw.symm ▸ hz)), ?_⟩
    rw [smul_add, ← hv', sub_add_cancel]

private theorem frame_dvd_iff (q : D →+* E) (hq : Function.Surjective q) (a : D)
    (U : Submodule D (Fin r → D))
    (hk : ∀ x, vectorMap q x = 0 → ∃ z ∈ U, x = a • z) (x : Fin r → D) :
    (∀ i, a ∣ x i) ↔ ∀ i, q a ∣ vectorMap q x i := by
  constructor
  · intro h i
    exact map_dvd q (h i)
  · intro h
    choose y hy using h
    have hz : ∃ z ∈ (⊤ : Submodule E (Fin r → E)), vectorMap q x = q a • z :=
      ⟨y, Submodule.mem_top, funext hy⟩
    obtain ⟨z, _, rfl⟩ := (frame_smul_iff q hq a (⊤ : Submodule D (Fin r → D))
      (⊤ : Submodule E (Fin r → E)) (fun _ => iff_of_true Submodule.mem_top Submodule.mem_top)
      (fun v hv => by obtain ⟨z, _, hz⟩ := hk v hv; exact ⟨z, Submodule.mem_top, hz⟩) x).mpr hz
    exact fun i => ⟨z i, rfl⟩

private theorem frameRepresentative_map_iff (q : D →+* E) (hq : Function.Surjective q) (a : D)
    (U : Submodule D (Fin r → D)) (W : Submodule E (Fin r → E))
    (hU : ∀ x, x ∈ U ↔ vectorMap q x ∈ W)
    (hk : ∀ x, vectorMap q x = 0 → ∃ z ∈ U, x = a • z) (M : Mat D) :
    frameRepresentative a U M ↔ frameRepresentative (q a) W (M.map q) := by
  have hM (x : Fin r → D) : vectorMap q (M.mulVec x) = (M.map q).mulVec (vectorMap q x) :=
    funext (RingHom.map_mulVec q M x)
  have hs (x : Fin r → D) := frame_smul_iff q hq a U W hU hk x
  constructor
  · rintro ⟨hm, hsur, hinj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := vectorMap_surjective q hq x
      rw [← hM]
      exact (hU _).mp (hm x)
    · intro y hy
      obtain ⟨y,rfl⟩ := vectorMap_surjective q hq y
      obtain ⟨x,z,hz,he⟩ := hsur y ((hU _).mpr hy)
      exact ⟨vectorMap q x, vectorMap q z, (hU _).mp hz, by
        rw [← hM, ← map_smulₛₗ, ← map_add, he]⟩
    · intro x hx
      obtain ⟨x,rfl⟩ := vectorMap_surjective q hq x
      apply (frame_dvd_iff q hq a U hk x).mp
      apply hinj
      apply (hs (M.mulVec x)).mpr
      rwa [hM]
  · rintro ⟨hm, hsur, hinj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      apply (hU _).mpr
      rw [hM]
      exact hm _
    · intro y hy
      obtain ⟨x,z,hz,he⟩ := hsur (vectorMap q y) ((hU _).mp hy)
      obtain ⟨x, rfl⟩ := vectorMap_surjective q hq x
      have he' : vectorMap q (y - M.mulVec x) = q a • z := by
        rw [map_sub, hM, he, add_sub_cancel_left]
      obtain ⟨w, hw, hw'⟩ := (hs (y - M.mulVec x)).mpr ⟨z,hz,he'⟩
      exact ⟨x,w,hw,sub_eq_iff_eq_add'.mp hw'⟩
    · intro x hx
      apply (frame_dvd_iff q hq a U hk x).mpr
      apply hinj
      rw [← hM]
      exact (hs _).mp hx

private theorem frameCoset_map_iff (q : D →+* E) (hq : Function.Surjective q) (a : D)
    (U : Submodule D (Fin r → D)) (W : Submodule E (Fin r → E))
    (hU : ∀ x, x ∈ U ↔ vectorMap q x ∈ W)
    (hk : ∀ x, vectorMap q x = 0 → ∃ z ∈ U, x = a • z) (M L : Mat D) :
    L ∈ frameCoset a U M ↔ L.map q ∈ frameCoset (q a) W (M.map q) := by
  have hM (x : Fin r → D) : vectorMap q ((L-M).mulVec x) =
      (L.map q - M.map q).mulVec (vectorMap q x) := by
    rw [← Matrix.map_sub q (map_sub q)]
    exact funext (RingHom.map_mulVec q (L-M) x)
  constructor
  · intro h x
    obtain ⟨x,rfl⟩ := vectorMap_surjective q hq x
    rw [← hM]
    exact (frame_smul_iff q hq a U W hU hk _).mp (h x)
  · intro h x
    apply (frame_smul_iff q hq a U W hU hk _).mpr
    rw [hM]
    exact h _

private def quotient_equiv_of_vectorMap {B : Type v} [CommRing B] [Algebra B D] [Algebra B E]
    (q : D →ₐ[B] E) (hq : Function.Surjective q)
    (U : Submodule D (Fin r → D)) (W : Submodule E (Fin r → E))
    (hU : ∀ x, x ∈ U ↔ vectorMap q.toRingHom x ∈ W) :
    ((Fin r → D) ⧸ U.restrictScalars B) ≃ₗ[B] ((Fin r → E) ⧸ W.restrictScalars B) := by
  let l : (Fin r → D) →ₗ[B] (Fin r → E) := LinearMap.pi fun j => q.toLinearMap.comp (LinearMap.proj j)
  let p := (W.restrictScalars B).mkQ.comp l
  have hp : Function.Surjective p := (Submodule.mkQ_surjective _).comp (vectorMap_surjective q.toRingHom hq)
  have hker : LinearMap.ker p = U.restrictScalars B := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hU x).symm
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective p hp)
end FrameTransport

section PolynomialWindow
universe u
variable {B : Type u} [CommRing B]

local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Frame data in the finite free
window modulo X^n T. The submodule contains the image of T times the ambient
module, so its quotient is also computed modulo T. -/
structure WindowFrame (T : B[X]) (n r : ℕ) where
  W : Submodule (Window T n) (Fin r → Window T n)
  lower (x : Fin r → Window T n) : AdjoinRoot.mk (Polynomial.X^n * T) T • x ∈ W
  finite : Module.Finite B ((Fin r → Window T n) ⧸ W.restrictScalars B)
  projective : Module.Projective B ((Fin r → Window T n) ⧸ W.restrictScalars B)
  β : Set (Matrix (Fin r) (Fin r) (Window T n))
  basis : windowFrameModulo (AdjoinRoot.mk (Polynomial.X^n * T) (Polynomial.X^n)) W β

private theorem window_kernel {T : B[X]} {n r : ℕ}
    (U : Submodule B[X] (Fin r → B[X])) (hT : ∀ x, T • x ∈ U)
    (x : Fin r → B[X]) (hx : vectorMap (AdjoinRoot.mk (Polynomial.X^n * T)) x = 0) :
    ∃ z ∈ U, x = (Polynomial.X : B[X])^n • z := by
  have hdiv (i : Fin r) : Polynomial.X^n * T ∣ x i :=
    AdjoinRoot.mk_eq_zero.mp (congrFun hx i)
  choose z hz using hdiv
  refine ⟨T • z, hT z, ?_⟩
  rw [smul_smul]
  exact funext hz

private theorem window_image_iff {T : B[X]} {n r : ℕ}
    (U : Submodule B[X] (Fin r → B[X])) (hT : ∀ x, T • x ∈ U) :
    let q := AdjoinRoot.mk (Polynomial.X^n * T)
    letI : RingHomSurjective q := ⟨AdjoinRoot.mk_surjective⟩
    ∀ x, x ∈ U ↔ vectorMap q x ∈ U.map (vectorMap q) := by
  intro q x
  let : RingHomSurjective q := ⟨AdjoinRoot.mk_surjective⟩
  have hker : LinearMap.ker (vectorMap (r := r) q) ≤ U := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := window_kernel U hT y (LinearMap.mem_ker.mp hy)
    exact U.smul_mem _ hz
  rw [← Submodule.mem_comap, Submodule.comap_map_eq_self hker]

/-- Lattice and frame lifts pass to the finite window with all their membership predicates. -/
theorem frame_to_window {T : B[X]} {n r : ℕ}
    (U : Submodule B[X] (Fin r → B[X])) (β₀ : Set (Matrix (Fin r) (Fin r) B[X]))
    (hl : ∀ x, T • x ∈ U)
    (hf : Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B))
    (hp : Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B))
    (hb : windowFrameModulo (Polynomial.X^n) U β₀) :
    ∃ y : WindowFrame T n r,
      (∀ v, v ∈ U ↔ vectorMap (AdjoinRoot.mk _) v ∈ y.W) ∧
      (∀ M, M ∈ β₀ ↔ M.map (AdjoinRoot.mk _) ∈ y.β) := by
  let q := AdjoinRoot.mk (Polynomial.X^n * T)
  have hq : Function.Surjective q := AdjoinRoot.mk_surjective
  let : RingHomSurjective q := ⟨hq⟩
  let W := U.map (vectorMap q)
  have hU (v : Fin r → B[X]) : v ∈ U ↔ vectorMap q v ∈ W :=
    window_image_iff U hl v
  have hk (v : Fin r → B[X]) (hv : vectorMap q v = 0) :=
    window_kernel U hl v hv
  let e := quotient_equiv_of_vectorMap (AdjoinRoot.mkₐ (Polynomial.X^n * T)) hq U W hU
  let β := (fun M : Matrix (Fin r) (Fin r) B[X] => M.map q) '' β₀
  obtain ⟨M, hM, hsur, hinj, hβ⟩ := hb
  have hrep : frameRepresentative (Polynomial.X^n) U M := ⟨hM, hsur, hinj⟩
  have hrep' := (frameRepresentative_map_iff q hq (Polynomial.X^n) U W hU hk M).mp hrep
  have hcos (L : Matrix (Fin r) (Fin r) B[X]) :
      L ∈ β₀ ↔ L.map q ∈ frameCoset (q (Polynomial.X^n)) W (M.map q) := by
    rw [hβ]
    exact frameCoset_map_iff q hq (Polynomial.X^n) U W hU hk M L
  have heq : β = frameCoset (q (Polynomial.X^n)) W (M.map q) := by
    ext L
    obtain ⟨L,rfl⟩ := matrixMap_surjective q hq L
    constructor
    · rintro ⟨L', hL', he⟩
      rw [← he]
      exact (hcos L').mp hL'
    · intro hL
      exact ⟨L, (hcos L).mpr hL, rfl⟩
  have hlower (v : Fin r → Window T n) : q T • v ∈ W := by
    obtain ⟨v,rfl⟩ := vectorMap_surjective q hq v
    rw [← map_smulₛₗ]
    exact (hU _).mp (hl v)
  have := hf
  have := hp
  let y : WindowFrame T n r :=
    ⟨W, hlower, Module.Finite.of_surjective e.toLinearMap e.surjective,
      Module.Projective.of_equiv' e, β, ⟨M.map q, hrep'.1, hrep'.2.1, hrep'.2.2, heq⟩⟩
  refine ⟨y, hU, ?_⟩
  intro L
  change L ∈ β₀ ↔ L.map q ∈ β
  rw [heq]
  exact hcos L

/-- Recover the polynomial lattice and the entire set of frame lifts from the window. -/
theorem frame_from_window {T : B[X]} {n r : ℕ}
    (y : WindowFrame T n r) :
    ∃ (U : Submodule B[X] (Fin r → B[X])) (β : Set (Matrix (Fin r) (Fin r) B[X])),
      (∀ x, T • x ∈ U) ∧
      Module.Finite B ((Fin r → B[X]) ⧸ U.restrictScalars B) ∧
      Module.Projective B ((Fin r → B[X]) ⧸ U.restrictScalars B) ∧
      windowFrameModulo (Polynomial.X^n) U β ∧
      (∀ v, v ∈ U ↔ vectorMap (AdjoinRoot.mk _) v ∈ y.W) ∧
      (∀ M, M ∈ β ↔ M.map (AdjoinRoot.mk _) ∈ y.β) := by
  let q := AdjoinRoot.mk (Polynomial.X^n * T)
  have hq : Function.Surjective q := AdjoinRoot.mk_surjective
  let U := y.W.comap (vectorMap q)
  have hU (v : Fin r → B[X]) : v ∈ U ↔ vectorMap q v ∈ y.W := Iff.rfl
  have hlower (v : Fin r → B[X]) : T • v ∈ U := by
    apply (hU _).mpr
    rw [map_smulₛₗ]
    exact y.lower _
  have hk (v : Fin r → B[X]) (hv : vectorMap q v = 0) :=
    window_kernel U hlower v hv
  let e := quotient_equiv_of_vectorMap (AdjoinRoot.mkₐ (Polynomial.X^n * T)) hq U y.W hU
  let β := (fun M : Matrix (Fin r) (Fin r) B[X] => M.map q) ⁻¹' y.β
  obtain ⟨M, hM, hsur, hinj, hβ⟩ := y.basis
  have hrep : frameRepresentative (q (Polynomial.X^n)) y.W M := ⟨hM, hsur, hinj⟩
  obtain ⟨M,rfl⟩ := matrixMap_surjective q hq M
  have hrep' := (frameRepresentative_map_iff q hq (Polynomial.X^n) U y.W hU hk M).mpr hrep
  have hcos (L : Matrix (Fin r) (Fin r) B[X]) : L ∈ β ↔ L ∈ frameCoset (Polynomial.X^n) U M := by
    change L.map q ∈ y.β ↔ _
    rw [hβ]
    exact (frameCoset_map_iff q hq (Polynomial.X^n) U y.W hU hk M L).symm
  obtain ⟨hM', hsur', hinj'⟩ := hrep'
  have := y.finite
  have := y.projective
  exact ⟨U, β, hlower, Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Module.Projective.of_equiv' e.symm, ⟨M, hM', hsur', hinj', Set.ext hcos⟩, hU, fun _ => Iff.rfl⟩

end PolynomialWindow

section WindowNaturality
universe u
variable {B C : Type u} [CommRing B] [CommRing C]
local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)

/-- The map of finite polynomial windows induced by a coefficient homomorphism. -/
def windowMap (f : B →+* C) {T : B[X]} {T' : C[X]} (h : T.map f = T') (n : ℕ) :
    Window T n →+* Window T' n :=
  AdjoinRoot.map f _ _ (by rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, h])

theorem windowMap_mk (f : B →+* C) {T : B[X]} {T' : C[X]} (h : T.map f = T')
    (n : ℕ) (x : B[X]) :
    windowMap f h n (AdjoinRoot.mk _ x) = AdjoinRoot.mk _ (x.map f) := by
  have hc : (windowMap f h n).comp (AdjoinRoot.mk (Polynomial.X^n * T)) =
      (AdjoinRoot.mk (Polynomial.X^n * T')).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro b
      change windowMap f h n (AdjoinRoot.mk _ (Polynomial.C b)) = AdjoinRoot.mk _ ((Polynomial.C b).map f)
      rw [Polynomial.map_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
      exact AdjoinRoot.map_of f _ _ _ b
    · change windowMap f h n (AdjoinRoot.mk _ Polynomial.X) = AdjoinRoot.mk _ (Polynomial.X.map f)
      rw [Polynomial.map_X, AdjoinRoot.mk_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root f _ _ _
  exact DFunLike.congr_fun hc x

private theorem span_lower_of_map {T : B[X]} {T' : C[X]} {r : ℕ}
    (f : B →+* C) (h : T.map f = T') (U : Submodule B[X] (Fin r → B[X]))
    (hlower : ∀ x, T • x ∈ U) (v : Fin r → C[X]) :
    T' • v ∈ Submodule.span C[X] ((fun z => Polynomial.map f ∘ z) '' (U : Set (Fin r → B[X]))) := by
  let W := Submodule.span C[X] ((fun z => Polynomial.map f ∘ z) '' (U : Set (Fin r → B[X])))
  have hsingle (i : Fin r) : T' • Pi.single i 1 ∈ W := by
    apply Submodule.subset_span
    refine ⟨T • Pi.single i 1, hlower _, ?_⟩
    funext j
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Polynomial.map_mul, h,
      Pi.single_apply]
    split <;> simp only [Polynomial.map_one, Polynomial.map_zero]
  have hv : v = ∑ i, v i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hv, Finset.smul_sum]
  exact Submodule.sum_mem W fun i _ => by
    rw [smul_comm T']
    exact W.smul_mem (v i) (hsingle i)

/-- Equality after extending scalars can be tested in the finite window. -/
theorem window_span_iff {T : B[X]} {T' : C[X]} {n r : ℕ}
    (f : B →+* C) (h : T.map f = T')
    (U : Submodule B[X] (Fin r → B[X])) (U' : Submodule C[X] (Fin r → C[X]))
    (hlower : ∀ v, T • v ∈ U) (hlower' : ∀ v, T' • v ∈ U')
    (W : Submodule (Window T n) (Fin r → Window T n))
    (W' : Submodule (Window T' n) (Fin r → Window T' n))
    (hU : ∀ v, v ∈ U ↔ vectorMap (AdjoinRoot.mk _) v ∈ W)
    (hU' : ∀ v, v ∈ U' ↔ vectorMap (AdjoinRoot.mk _) v ∈ W') :
    W' = Submodule.span _ ((fun z => windowMap f h n ∘ z) '' (W : Set (Fin r → Window T n))) ↔
      U' = Submodule.span _ ((fun z => Polynomial.map f ∘ z) '' (U : Set (Fin r → B[X]))) := by
  let q := AdjoinRoot.mk (Polynomial.X^n * T)
  let q' := AdjoinRoot.mk (Polynomial.X^n * T')
  let g := windowMap f h n
  let : RingHomSurjective q' := ⟨AdjoinRoot.mk_surjective⟩
  let U₀ := Submodule.span C[X] ((fun z => Polynomial.map f ∘ z) '' (U : Set (Fin r → B[X])))
  let W₀ := Submodule.span (Window T' n) ((fun z => g ∘ z) '' (W : Set (Fin r → Window T n)))
  have hmap : U'.map (vectorMap q') = W' := by
    ext z
    obtain ⟨z,rfl⟩ := vectorMap_surjective q' AdjoinRoot.mk_surjective z
    exact ((window_image_iff U' hlower' z).symm.trans (hU' z))
  have hmap₀ : U₀.map (vectorMap q') = W₀ := by
    dsimp only [U₀,W₀]
    rw [Submodule.map_span, Set.image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨vectorMap q x, (hU x).mp hx, ?_⟩
      funext i
      exact windowMap_mk f h n (x i)
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨x,rfl⟩ := vectorMap_surjective q AdjoinRoot.mk_surjective x
      refine ⟨x,(hU x).mpr hx, ?_⟩
      funext i
      exact (windowMap_mk f h n (x i)).symm
  change W' = W₀ ↔ U' = U₀
  rw [← hmap, ← hmap₀]
  constructor
  · intro he
    have hk (L : Submodule C[X] (Fin r → C[X])) (hL : ∀ v, T' • v ∈ L) :
        LinearMap.ker (vectorMap (r := r) q') ≤ L := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := window_kernel L hL v (LinearMap.mem_ker.mp hv)
      exact L.smul_mem _ hz
    have hh := congrArg (Submodule.comap (vectorMap q')) he
    rwa [Submodule.comap_map_eq_self (hk U' hlower'),
      Submodule.comap_map_eq_self (hk U₀ (span_lower_of_map f h U hlower))] at hh
  · exact congrArg (Submodule.map (vectorMap q'))

end WindowNaturality

section WindowModel
universe u
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
local notation "B" R:max => V ⊗[O] R

theorem tensor_polynomial_map (P : V[X]) {R S : Type u}
    [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (f : R →ₐ[O] S) :
    (P.map (algebraMap V (B R))).map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom =
      P.map (algebraMap V (B S)) := by
  rw [Polynomial.map_map]
  congr 1
  ext v
  simp only [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. The stable-summand
Grassmannians with frame bundles, computed entirely in the finite free window
modulo X^n P^(2N), after finite étale restriction of scalars. -/
theorem finite_window_atlas [Module.Finite O V] [Algebra.Etale O V]
    (P : V[X]) (hp : P.Monic) (N n r : ℕ) (hn : 0 < n) :
    ∃ Y : FiniteModel O (fun R _ _ =>
      WindowFrame ((P.map (algebraMap V (B R)))^(2*N)) n r),
      IsSeparated Y.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) x y,
        let i := Algebra.TensorProduct.map (AlgHom.id O V) f
        let g := windowMap i.toRingHom
          (T := (P.map (algebraMap V (B R)))^(2*N))
          (T' := (P.map (algebraMap V (B S)))^(2*N))
          (by rw [Polynomial.map_pow, tensor_polynomial_map P f]) n
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.W = Submodule.span _ ((fun z => g ∘ z) '' (x.W : Set (Fin r → _))) ∧
          ∀ M ∈ x.β, M.map g ∈ y.β := by sorry

end WindowModel

end Masullo.PartIV.Shtukas
