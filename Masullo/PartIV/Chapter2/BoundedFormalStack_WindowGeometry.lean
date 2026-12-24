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

section FrameGraphAlgebra

universe v
variable {D E : Type v} [CommRing D] [CommRing E] {r : ℕ}
local notation "Vec" D:max => (Fin r → D)
local notation "Mat" D:max => Matrix (Fin r) (Fin r) D

/-- Multiplication by the framing modulus on a submodule. -/
private def scalarImage (a : D) (W : Submodule D (Vec D)) : Submodule D (Vec D) :=
  W.map (a • LinearMap.id)

private theorem mem_scalarImage (a : D) (W : Submodule D (Vec D)) (x : Vec D) :
    x ∈ scalarImage a W ↔ ∃ z ∈ W, x = a • z := by
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, hz, e.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

private theorem mem_scalarImage_top (a : D) (x : Vec D) :
    x ∈ scalarImage a ⊤ ↔ ∀ i, a ∣ x i := by
  rw [mem_scalarImage]
  constructor
  · rintro ⟨z, -, rfl⟩ i
    exact ⟨z i, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, Submodule.mem_top, funext hz⟩

/-- The inverse image of the graph of a frame on the quotients by the framing modulus. -/
private def frameGraph (a : D) (W : Submodule D (Vec D)) (M : Mat D) :
    Submodule D (Vec D × Vec D) :=
  (scalarImage a W).comap (LinearMap.snd D (Vec D) (Vec D) -
    M.mulVecLin.comp (LinearMap.fst D (Vec D) (Vec D)))

private theorem mem_frameGraph (a : D) (W : Submodule D (Vec D)) (M : Mat D)
    (x y : Vec D) : (x,y) ∈ frameGraph a W M ↔ ∃ z ∈ W, y = M.mulVec x + a • z := by
  change y - M.mulVec x ∈ scalarImage a W ↔ _
  rw [mem_scalarImage]
  exact exists_congr fun z => and_congr_right' (sub_eq_iff_eq_add'.trans (by rw [add_comm]))

private theorem frameGraph_first (a : D) (W : Submodule D (Vec D)) (M : Mat D)
    (x : Vec D) : (x, M.mulVec x) ∈ frameGraph a W M := by
  exact (mem_frameGraph a W M _ _).2 ⟨0, W.zero_mem, by rw [smul_zero, add_zero]⟩

private theorem frameGraph_second (a : D) (W : Submodule D (Vec D)) (M : Mat D)
    (hM : frameRepresentative a W M) (y : Vec D) :
    (∃ x, (x,y) ∈ frameGraph a W M) ↔ y ∈ W := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, rfl⟩ := (mem_frameGraph a W M x y).1 hx
    exact W.add_mem (hM.1 x) (W.smul_mem a hz)
  · intro hy
    obtain ⟨x,z,hz,he⟩ := hM.2.1 y hy
    exact ⟨x, (mem_frameGraph a W M x y).2 ⟨z,hz,he⟩⟩

private theorem frameGraph_vertical (a : D) (W : Submodule D (Vec D)) (M : Mat D)
    (y : Vec D) : (0,y) ∈ frameGraph a W M ↔ y ∈ scalarImage a W := by
  simp only [mem_frameGraph, mem_scalarImage, Matrix.mulVec_zero, zero_add]

private theorem frameGraph_horizontal (a : D) (W : Submodule D (Vec D)) (M : Mat D)
    (hM : frameRepresentative a W M) (x : Vec D) :
    (x,0) ∈ frameGraph a W M ↔ x ∈ scalarImage a ⊤ := by
  rw [mem_frameGraph, mem_scalarImage_top]
  constructor
  · rintro ⟨z,hz,he⟩
    apply hM.2.2
    refine ⟨-z, W.neg_mem hz, ?_⟩
    rw [smul_neg]
    exact (eq_neg_of_add_eq_zero_left he.symm)
  · intro hx
    obtain ⟨z, -, rfl⟩ := (mem_scalarImage a ⊤ x).1 ((mem_scalarImage_top a x).2 hx)
    refine ⟨-M.mulVec z, W.neg_mem (hM.1 z), ?_⟩
    rw [Matrix.mulVec_smul, smul_neg, add_neg_cancel]

private theorem frameCoset_graph (a : D) (W : Submodule D (Vec D)) (M L : Mat D) :
    L ∈ frameCoset a W M ↔ ∀ x, (x, L.mulVec x) ∈ frameGraph a W M := by
  change (∀ x, ∃ z ∈ W, (L - M).mulVec x = a • z) ↔ _
  simp only [mem_frameGraph, Matrix.sub_mulVec, sub_eq_iff_eq_add']

private theorem frameGraph_of_coset (a : D) (W : Submodule D (Vec D)) (M L : Mat D)
    (h : L ∈ frameCoset a W M) : frameGraph a W L = frameGraph a W M := by
  have hL := (frameCoset_graph a W M L).1 h
  ext ⟨x,y⟩
  constructor
  · intro hy
    obtain ⟨z,hz,he⟩ := (mem_frameGraph a W L x y).1 hy
    have hv := (frameGraph_vertical a W M (a • z)).2
      ((mem_scalarImage a W _).2 ⟨z,hz,rfl⟩)
    have hs := (frameGraph a W M).add_mem (hL x) hv
    simpa only [Prod.mk_add_mk, add_zero, ← he] using hs
  · intro hy
    have hs := (frameGraph a W M).sub_mem hy (hL x)
    rw [Prod.mk_sub_mk, sub_self, frameGraph_vertical, mem_scalarImage] at hs
    obtain ⟨z,hz,he⟩ := hs
    exact (mem_frameGraph a W L x y).2 ⟨z,hz,sub_eq_iff_eq_add'.mp he⟩

private theorem eq_frameGraph_of_points (a : D) (W : Submodule D (Vec D))
    (G : Submodule D (Vec D × Vec D)) (M : Mat D)
    (hvertical : ∀ y, (0,y) ∈ G ↔ y ∈ scalarImage a W)
    (hpoint : ∀ x, (x, M.mulVec x) ∈ G) : G = frameGraph a W M := by
  ext ⟨x,y⟩
  constructor
  · intro hy
    have hz := G.sub_mem hy (hpoint x)
    rw [Prod.mk_sub_mk, sub_self, hvertical, mem_scalarImage] at hz
    obtain ⟨z,hz,h⟩ := hz
    exact (mem_frameGraph a W M x y).2 ⟨z,hz,sub_eq_iff_eq_add'.mp h⟩
  · intro hy
    obtain ⟨z,hz,he⟩ := (mem_frameGraph a W M x y).1 hy
    have hv := (hvertical (a • z)).2 ((mem_scalarImage a W _).2 ⟨z,hz,rfl⟩)
    have hh := G.add_mem (hpoint x) hv
    simpa only [Prod.mk_add_mk, add_zero, ← he] using hh

/-- The exactness conditions on a linear relation reconstruct a representative matrix. -/
private theorem frameGraph_reconstruct (a : D) (W : Submodule D (Vec D))
    (G : Submodule D (Vec D × Vec D))
    (hfirst : ∀ x, ∃ y, (x,y) ∈ G)
    (hsecond : ∀ y, (∃ x, (x,y) ∈ G) ↔ y ∈ W)
    (hvertical : ∀ y, (0,y) ∈ G ↔ y ∈ scalarImage a W)
    (hhorizontal : ∀ x, (x,0) ∈ G ↔ x ∈ scalarImage a ⊤) :
    ∃ M, frameRepresentative a W M ∧ G = frameGraph a W M := by
  classical
  let p := (LinearMap.fst D (Vec D) (Vec D)).comp G.subtype
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y,hy⟩ := hfirst x
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let l := ((LinearMap.snd D (Vec D) (Vec D)).comp G.subtype).comp s
  let M : Mat D := Matrix.toLin'.symm l
  have hM : M.mulVecLin = l := Matrix.toLin'.apply_symm_apply l
  have hpoint (x : Vec D) : (x, M.mulVec x) ∈ G := by
    have hx := DFunLike.congr_fun hs x
    change (s x).val.1 = x at hx
    have hy : M.mulVec x = (s x).val.2 := DFunLike.congr_fun hM x
    rw [show (x, M.mulVec x) = (s x).val from Prod.ext hx.symm hy]
    exact (s x).property
  have he := eq_frameGraph_of_points a W G M hvertical hpoint
  refine ⟨M, ⟨fun x => (hsecond _).1 ⟨x,hpoint x⟩, ?_, ?_⟩, he⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (hsecond y).2 hy
    rw [he] at hx
    obtain ⟨z,hz,h⟩ := (mem_frameGraph a W M x y).1 hx
    exact ⟨x,z,hz,h⟩
  · rintro x ⟨z,hz,h⟩
    have hx : (x,0) ∈ G := by
      rw [he]
      exact (mem_frameGraph a W M x 0).2 ⟨-z,W.neg_mem hz,by rw [h, smul_neg, add_neg_cancel]⟩
    exact (mem_scalarImage_top a x).1 ((hhorizontal x).1 hx)

private theorem graph_quotient_projective {B : Type v} [CommRing B] [Algebra B D]
    (a : D) (W : Submodule D (Vec D)) (G : Submodule D (Vec D × Vec D))
    [Module.Projective B ((Vec D) ⧸ W.restrictScalars B)]
    [Module.Projective B ((Vec D) ⧸ (scalarImage a ⊤).restrictScalars B)]
    (hsecond : ∀ y, (∃ x, (x,y) ∈ G) ↔ y ∈ W)
    (hhorizontal : ∀ x, (x,0) ∈ G ↔ x ∈ scalarImage a ⊤) :
    Module.Projective B ((Vec D × Vec D) ⧸ G.restrictScalars B) := by
  let U := W.restrictScalars B
  let K := (scalarImage (r := r) a ⊤).restrictScalars B
  let H := G.restrictScalars B
  obtain ⟨s, hs⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U))
  have hs' (q : (Vec D) ⧸ U) : U.mkQ (s q) = q := DFunLike.congr_fun hs q
  let i := H.mkQ.comp (LinearMap.inl B (Vec D) (Vec D))
  have hi : K ≤ LinearMap.ker i := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero H).2 ((hhorizontal x).2 hx)
  let e := (K.liftQ i hi).coprod (H.mkQ.comp ((LinearMap.inr B (Vec D) (Vec D)).comp s))
  have he (x : Vec D) (q : (Vec D) ⧸ U) : e (K.mkQ x, q) = H.mkQ (x, s q) := by
    simp only [e, LinearMap.coprod_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      i, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    change H.mkQ (x,0) + H.mkQ (0,s q) = H.mkQ (x,s q)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).2
    rintro ⟨v,q⟩ hv
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective K v
    rw [he] at hv
    have hg : (x,s q) ∈ G := (Submodule.Quotient.mk_eq_zero H).1 hv
    have hq : q = 0 :=
      (hs' q).symm.trans ((Submodule.Quotient.mk_eq_zero U).2 ((hsecond _).1 ⟨x,hg⟩))
    subst q
    rw [map_zero] at hg
    have hx : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).2 ((hhorizontal _).1 hg)
    exact Prod.ext hx rfl
  have hsurj : Function.Surjective e := by
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := Submodule.mkQ_surjective H v
    let q := U.mkQ y
    have hw : y - s q ∈ W := by
      apply (Submodule.Quotient.mk_eq_zero U).1
      change U.mkQ (y - s q) = 0
      rw [map_sub, hs', sub_self]
    obtain ⟨z,hz⟩ := (hsecond _).2 hw
    refine ⟨(K.mkQ (x-z),q), ?_⟩
    rw [he, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero H).2
    change (x - z, s q) - (x,y) ∈ G
    have hd : (x - z, s q) - (x,y) = -(z,y - s q) := by
      rw [Prod.mk_sub_mk, Prod.neg_mk, sub_sub_cancel_left, neg_sub]
    rw [hd]
    exact G.neg_mem hz
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective e ⟨hinj,hsurj⟩)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421.
Reconstruction: The frame as a linear relation with two surjective projections
and the specified kernels. Both ambient quotients
are projective over the base of the coefficients. -/
private structure FrameGraphData (B D : Type v) [CommRing B] [CommRing D] [Algebra B D]
    (a t : D) (r : ℕ) where
  W : Submodule D ((Fin r → D))
  G : Submodule D ((Fin r → D) × (Fin r → D))
  lower (x : (Fin r → D)) : t • x ∈ W
  wp : Module.Projective B (((Fin r → D)) ⧸ W.restrictScalars B)
  gp : Module.Projective B (((Fin r → D) × (Fin r → D)) ⧸ G.restrictScalars B)
  first (x : (Fin r → D)) : ∃ y, (x,y) ∈ G
  second (y : (Fin r → D)) : (∃ x, (x,y) ∈ G) ↔ y ∈ W
  vertical (y : (Fin r → D)) : (0,y) ∈ G ↔ y ∈ scalarImage a W
  horizontal (x : (Fin r → D)) : (x,0) ∈ G ↔ x ∈ scalarImage a ⊤

private def pairMap (g : D →+* E) (p : Vec D × Vec D) : Vec E × Vec E :=
  (vectorMap g p.1, vectorMap g p.2)

/-- Formation of the relation generated by a representative and the vertical
submodule commutes with extension of scalars, even for nonflat coefficient maps. -/
private theorem frameGraph_span (g : D →+* E) (a : D) (W : Submodule D (Vec D))
    (M : Mat D) :
    Submodule.span E (pairMap g '' (frameGraph a W M : Set (Vec D × Vec D))) =
      frameGraph (g a) (Submodule.span E (vectorMap g '' (W : Set (Vec D)))) (M.map g) := by
  let U := Submodule.span E (vectorMap g '' (W : Set (Vec D)))
  let H := Submodule.span E (pairMap g '' (frameGraph a W M : Set (Vec D × Vec D)))
  have hM (x : Vec D) : vectorMap g (M.mulVec x) = (M.map g).mulVec (vectorMap g x) :=
    funext (RingHom.map_mulVec g M x)
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨⟨x,y⟩,hp,rfl⟩
    obtain ⟨z,hz,he⟩ := (mem_frameGraph a W M x y).1 hp
    apply (mem_frameGraph (g a) U (M.map g) _ _).2
    exact ⟨vectorMap g z, Submodule.subset_span ⟨z,hz,rfl⟩, by
      rw [he, map_add, hM, map_smulₛₗ]⟩
  · have hgraph (x : Vec E) : (x, (M.map g).mulVec x) ∈ H := by
      classical
      let l := (LinearMap.id : Vec E →ₗ[E] Vec E).prod (M.map g).mulVecLin
      have hl : (⊤ : Submodule E (Vec E)) ≤ H.comap l := by
        rw [← (Pi.basisFun E (Fin r)).span_eq]
        apply Submodule.span_le.2
        rintro _ ⟨j,rfl⟩
        have hb : vectorMap g (Pi.basisFun D (Fin r) j) = Pi.basisFun E (Fin r) j := by
          ext i
          simp only [Pi.basisFun_apply, vectorMap, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
            Pi.single_apply]
          split <;> simp only [map_zero, map_one]
        have hm := frameGraph_first a W M (Pi.basisFun D (Fin r) j)
        have hs : pairMap g (_, M.mulVec (Pi.basisFun D (Fin r) j)) ∈ H :=
          Submodule.subset_span ⟨_,hm,rfl⟩
        change (vectorMap g (Pi.basisFun D (Fin r) j), vectorMap g
          (M.mulVec (Pi.basisFun D (Fin r) j))) ∈ H at hs
        rw [hM, hb] at hs
        exact hs
      exact hl (Submodule.mem_top (x := x))
    have hvert (z : Vec E) (hz : z ∈ U) : (0, g a • z) ∈ H := by
      let l := (LinearMap.inr E (Vec E) (Vec E)).comp ((g a) • LinearMap.id)
      have hl : U ≤ H.comap l := by
        apply Submodule.span_le.2
        rintro _ ⟨w,hw,rfl⟩
        have hw' := (frameGraph_vertical a W M (a • w)).2 ((mem_scalarImage a W _).2 ⟨w,hw,rfl⟩)
        have hh : pairMap g (0,a • w) ∈ H := Submodule.subset_span ⟨_,hw',rfl⟩
        change (vectorMap g 0, vectorMap g (a • w)) ∈ H at hh
        rw [map_zero, map_smulₛₗ] at hh
        exact hh
      exact hl hz
    rintro ⟨x,y⟩ hxy
    obtain ⟨z,hz,he⟩ := (mem_frameGraph (g a) U (M.map g) x y).1 hxy
    have hh := H.add_mem (hgraph x) (hvert z hz)
    simpa only [Prod.mk_add_mk, add_zero, ← he] using hh

private theorem graph_span_iff {B C : Type v} [CommRing B] [CommRing C]
    [Algebra B D] [Algebra C E] {a t : D} {a' t' : E}
    (g : D →+* E) (ha : g a = a')
    (X : FrameGraphData B D a t r) (Y : FrameGraphData C E a' t' r)
    (β : Set (Mat D)) (β' : Set (Mat E)) (hne : β.Nonempty)
    (hb : ∀ M, M ∈ β ↔ ∀ v, (v,M.mulVec v) ∈ X.G)
    (hb' : ∀ M, M ∈ β' ↔ ∀ v, (v,M.mulVec v) ∈ Y.G) :
    (Y.W = Submodule.span E (vectorMap g '' (X.W : Set (Vec D))) ∧
      Y.G = Submodule.span E (pairMap g '' (X.G : Set (Vec D × Vec D)))) ↔
    (Y.W = Submodule.span E (vectorMap g '' (X.W : Set (Vec D))) ∧
      ∀ M ∈ β, M.map g ∈ β') := by
  constructor
  · rintro ⟨hw,hg⟩
    refine ⟨hw,fun M hm => (hb' _).2 ?_⟩
    have hX := eq_frameGraph_of_points a X.W X.G M X.vertical ((hb _).1 hm)
    rw [hX, frameGraph_span, ← hw, ha] at hg
    rw [hg]
    exact frameGraph_first a' Y.W (M.map g)
  · rintro ⟨hw,hg⟩
    obtain ⟨M,hm⟩ := hne
    have hX := eq_frameGraph_of_points a X.W X.G M X.vertical ((hb _).1 hm)
    have hY := eq_frameGraph_of_points a' Y.W Y.G (M.map g) Y.vertical ((hb' _).1 (hg M hm))
    refine ⟨hw,?_⟩
    rw [hX,hY,frameGraph_span,ha,hw]

private def pairLinearMap (g : D →+* E) : (Vec D × Vec D) →ₛₗ[g] (Vec E × Vec E) where
  toFun := pairMap g
  map_add' x y := Prod.ext (map_add (vectorMap g) x.1 y.1) (map_add (vectorMap g) x.2 y.2)
  map_smul' c x := Prod.ext (map_smulₛₗ (vectorMap g) c x.1) (map_smulₛₗ (vectorMap g) c x.2)

private theorem vectorMap_bijective (g : D →+* E) (hg : Function.Bijective g) :
    Function.Bijective (vectorMap (r := r) g) := by
  refine ⟨?_,vectorMap_surjective g hg.2⟩
  intro x y h
  exact funext fun i => hg.1 (congrFun h i)

private theorem pairLinearMap_bijective (g : D →+* E) (hg : Function.Bijective g) :
    Function.Bijective (pairLinearMap (r := r) g) := by
  have hv := vectorMap_bijective (r := r) g hg
  constructor
  · intro x y h
    exact Prod.ext (hv.1 (congrArg Prod.fst h)) (hv.1 (congrArg Prod.snd h))
  · rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := hv.2 x
    obtain ⟨v,hv⟩ := hv.2 y
    exact ⟨(u,v),Prod.ext hu hv⟩

private theorem graph_transport_exists {B : Type v} [CommRing B] [Algebra B D] [Algebra B E]
    {a t : D} {a' t' : E} (e : D ≃ₐ[B] E) (ha : e a = a') (ht : e t = t')
    (x : FrameGraphData B D a t r) :
    ∃ y : FrameGraphData B E a' t' r,
      (∀ v, v ∈ x.W ↔ vectorMap e.toRingHom v ∈ y.W) ∧
      (∀ p, p ∈ x.G ↔ pairMap e.toRingHom p ∈ y.G) := by
  let q := vectorMap (r := r) e.toRingHom
  let p := vectorMap (r := r) e.symm.toRingHom
  have hpq (z : Vec D) : p (q z) = z := funext fun i => e.symm_apply_apply (z i)
  have hqp (z : Vec E) : q (p z) = z := funext fun i => e.apply_symm_apply (z i)
  let W := x.W.comap p
  let H := x.G.comap (pairLinearMap e.symm.toRingHom)
  have hW (z : Vec D) : z ∈ x.W ↔ q z ∈ W := by
    change z ∈ x.W ↔ p (q z) ∈ x.W
    rw [hpq]
  have hH (z : Vec D × Vec D) : z ∈ x.G ↔ pairMap e.toRingHom z ∈ H := by
    change z ∈ x.G ↔ (p (q z.1), p (q z.2)) ∈ x.G
    rw [hpq,hpq]
  let l : Vec D ≃ₗ[B] Vec E := LinearEquiv.piCongrRight fun _ => e.toLinearEquiv
  have hl : (x.W.restrictScalars B).map l.toLinearMap = W.restrictScalars B := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have hl' : (x.G.restrictScalars B).map (l.prodCongr l).toLinearMap = H.restrictScalars B := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  have : Module.Projective B ((Vec D) ⧸ x.W.restrictScalars B) := x.wp
  have : Module.Projective B ((Vec D × Vec D) ⧸ x.G.restrictScalars B) := x.gp
  have hscalar (L : Submodule D (Vec D)) (v : Vec D) :
      v ∈ scalarImage a L ↔ q v ∈ scalarImage a' (L.comap p) := by
    rw [mem_scalarImage,mem_scalarImage]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨q z,by change p (q z) ∈ L; rwa [hpq],by rw [map_smulₛₗ]; exact congrArg (· • q z) ha⟩
    · rintro ⟨z,hz,hz'⟩
      refine ⟨p z,hz,?_⟩
      have hh := congrArg p hz'
      rw [hpq,map_smulₛₗ] at hh
      rw [← ha] at hh
      change v = e.symm (e a) • p z at hh
      rwa [e.symm_apply_apply] at hh
  have htop : (⊤ : Submodule D (Vec D)).comap p = ⊤ := Submodule.comap_top _
  refine ⟨{
      W := W
      G := H
      lower := ?_
      wp := Module.Projective.of_equiv (Submodule.Quotient.equiv _ _ l hl)
      gp := Module.Projective.of_equiv (Submodule.Quotient.equiv _ _ (l.prodCongr l) hl')
      first := ?_
      second := ?_
      vertical := ?_
      horizontal := ?_ },hW,hH⟩
  · intro z
    rw [← hqp z, ← ht]
    change e.toRingHom t • q (p z) ∈ W
    rw [← map_smulₛₗ q]
    exact (hW _).1 (x.lower _)
  · intro z
    obtain ⟨w,hw⟩ := x.first (p z)
    refine ⟨q w,?_⟩
    have hh := (hH (p z,w)).1 hw
    change (q (p z),q w) ∈ H at hh
    simpa only [hqp] using hh
  · intro z
    rw [← hqp z]
    constructor
    · rintro ⟨v,hv⟩
      rw [← hqp v] at hv
      exact (hW _).1 ((x.second _).1 ⟨p v,(hH (p v,p z)).2 hv⟩)
    · intro hz
      obtain ⟨v,hv⟩ := (x.second _).2 ((hW _).2 hz)
      exact ⟨q v,(hH (v,p z)).1 hv⟩
  · intro z
    rw [← hqp z, ← hscalar x.W, ← x.vertical]
    simpa only [pairMap,map_zero] using (hH (0,p z)).symm
  · intro z
    rw [← hqp z, ← htop, ← hscalar ⊤, ← x.horizontal]
    simpa only [pairMap,map_zero] using (hH (p z,0)).symm

private theorem graph_data_ext {A D : Type v} [CommRing A] [CommRing D] [Algebra A D]
    {a t : D} {r : ℕ} {x y : FrameGraphData A D a t r}
    (hw : x.W = y.W) (hg : x.G = y.G) : x = y := by
  cases x
  cases y
  cases hw
  cases hg
  rfl

private theorem graph_transport_equiv {B : Type v} [CommRing B] [Algebra B D] [Algebra B E]
    {a t : D} {a' t' : E} (e : D ≃ₐ[B] E) (ha : e a = a') (ht : e t = t') :
    ∃ F : FrameGraphData B D a t r ≃ FrameGraphData B E a' t' r,
      ∀ x, (∀ z, z ∈ x.W ↔ vectorMap e.toRingHom z ∈ (F x).W) ∧
        (∀ z, z ∈ x.G ↔ pairMap e.toRingHom z ∈ (F x).G) := by
  classical
  let F (x : FrameGraphData B D a t r) := (graph_transport_exists e ha ht x).choose
  have hF (x : FrameGraphData B D a t r) :
      (∀ z, z ∈ x.W ↔ vectorMap e.toRingHom z ∈ (F x).W) ∧
        (∀ z, z ∈ x.G ↔ pairMap e.toRingHom z ∈ (F x).G) :=
    (graph_transport_exists e ha ht x).choose_spec
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      apply graph_data_ext
      · ext z
        rw [(hF x).1,(hF y).1,h]
      · ext z
        rw [(hF x).2,(hF y).2,h]
    · intro y
      have ha' : e.symm a' = a := by rw [← ha,e.symm_apply_apply]
      have ht' : e.symm t' = t := by rw [← ht,e.symm_apply_apply]
      obtain ⟨x,hw,hg⟩ := graph_transport_exists e.symm ha' ht' y
      have hqp (z : Vec E) : vectorMap e.toRingHom (vectorMap e.symm.toRingHom z) = z :=
        funext fun i => e.apply_symm_apply (z i)
      refine ⟨x,graph_data_ext ?_ ?_⟩
      · ext z
        rw [hw,(hF x).1,hqp]
      · ext ⟨z,w⟩
        rw [hg,(hF x).2]
        change _ ↔ (vectorMap e.toRingHom (vectorMap e.symm.toRingHom z),
          vectorMap e.toRingHom (vectorMap e.symm.toRingHom w)) ∈ (F x).G
        rw [hqp,hqp]
  exact ⟨Equiv.ofBijective F hbij,hF⟩

end FrameGraphAlgebra

section LinearSpanTransport

universe v
variable {A B C D M N M' N' : Type v}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module A M] [Module B N] [Module C M'] [Module D N']
  {i : A →+* B} {j : C →+* D} {p : A →+* C} {q : B →+* D}
  [RingHomSurjective p] [RingHomSurjective q]

private theorem transport_span_iff
    (f : M →ₛₗ[i] N) (g : M' →ₛₗ[j] N')
    (l : M →ₛₗ[p] M') (k : N →ₛₗ[q] N')
    (hl : Function.Bijective l) (hk : Function.Bijective k)
    (hc : ∀ z, k (f z) = g (l z))
    (W : Submodule A M) (W' : Submodule C M')
    (U : Submodule B N) (U' : Submodule D N')
    (hw : ∀ z, z ∈ W ↔ l z ∈ W') (hu : ∀ z, z ∈ U ↔ k z ∈ U') :
    U = Submodule.span B (f '' (W : Set M)) ↔
      U' = Submodule.span D (g '' (W' : Set M')) := by
  have hw' : l '' (W : Set M) = W' := by
    ext z
    obtain ⟨v,rfl⟩ := hl.2 z
    constructor
    · rintro ⟨w,hw₀,he⟩
      exact (hw v).1 (hl.1 he ▸ hw₀)
    · intro hz
      exact ⟨v,(hw v).2 hz,rfl⟩
  have hu' : U.map k = U' := by
    ext z
    obtain ⟨v,rfl⟩ := hk.2 z
    constructor
    · rintro ⟨w,hw₀,he⟩
      exact (hu v).1 (hk.1 he ▸ hw₀)
    · intro hz
      exact ⟨v,(hu v).2 hz,rfl⟩
  have hset : k '' (f '' (W : Set M)) = g '' (W' : Set M') := by
    rw [Set.image_image, ← hw', Set.image_image]
    exact congrArg (fun h : M → N' => h '' (W : Set M)) (funext hc)
  rw [← (Submodule.map_injective_of_injective hk.1).eq_iff, hu', Submodule.map_span, hset]

end LinearSpanTransport

section PolynomialGraph

universe u
variable {B : Type u} [CommRing B]
local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)
private theorem window_modulus_quotient_projective (T : B[X]) (n r : ℕ) :
    let K : Submodule (Window T n) (Fin r → Window T n) :=
      scalarImage (AdjoinRoot.mk (Polynomial.X^n * T) (Polynomial.X^n)) ⊤
    Module.Projective B ((Fin r → Window T n) ⧸ K.restrictScalars B) := by
  dsimp only
  let D := Window T n
  let J := AdjoinRoot ((Polynomial.X : B[X])^n)
  let a := AdjoinRoot.mk (Polynomial.X^n * T) (Polynomial.X^n)
  have hd : (Polynomial.X : B[X])^n ∣ (Polynomial.X^n * T).map (RingHom.id B) := by
    rw [Polynomial.map_id]
    exact dvd_mul_right _ _
  let q : D →ₐ[B] J := AdjoinRoot.mapAlgHom (AlgHom.id B B) _ _ hd
  have hcomp : q.toRingHom.comp (AdjoinRoot.mk (Polynomial.X^n * T)) =
      AdjoinRoot.mk ((Polynomial.X : B[X])^n) := by
    apply Polynomial.ringHom_ext
    · intro z
      change q (AdjoinRoot.mk _ (Polynomial.C z)) = AdjoinRoot.mk _ (Polynomial.C z)
      rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C]
      exact AdjoinRoot.map_of (RingHom.id B) _ _ hd z
    · change q (AdjoinRoot.mk _ Polynomial.X) = AdjoinRoot.mk _ Polynomial.X
      rw [AdjoinRoot.mk_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root (RingHom.id B) _ _ hd
  have hq (p : B[X]) : q (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ p :=
    DFunLike.congr_fun hcomp p
  have hqa : q a = 0 := by rw [hq, AdjoinRoot.mk_self]
  have hker (x : D) : q x = 0 ↔ a ∣ x := by
    constructor
    · intro hx
      obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hq, AdjoinRoot.mk_eq_zero] at hx
      obtain ⟨z,rfl⟩ := hx
      exact ⟨AdjoinRoot.mk _ z, map_mul _ _ _⟩
    · rintro ⟨z,rfl⟩
      rw [map_mul,hqa,zero_mul]
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨AdjoinRoot.mk _ p,hq p⟩
  let l : (Fin r → D) →ₗ[B] (Fin r → J) :=
    LinearMap.pi fun j => q.toLinearMap.comp (LinearMap.proj j)
  have hl : Function.Surjective l := vectorMap_surjective q.toRingHom hsurj
  have hk : LinearMap.ker l = (scalarImage a ⊤).restrictScalars B := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i, q (x i) = 0) ↔ x ∈ scalarImage a ⊤
    rw [mem_scalarImage_top]
    exact forall_congr' fun i => hker (x i)
  let : Module.Free B J := (Polynomial.monic_X.pow n).free_adjoinRoot
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans (l.quotKerEquivOfSurjective hl)
  exact Module.Projective.of_equiv e.symm

private theorem window_mul_kernel (T : B[X]) (n : ℕ) (z : Window T n) :
    AdjoinRoot.mk (Polynomial.X^n*T) (Polynomial.X^n) * z = 0 ↔
      AdjoinRoot.mk (Polynomial.X^n*T) T ∣ z := by
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← map_mul, AdjoinRoot.mk_eq_zero] at hz
    obtain ⟨q,hq⟩ := hz
    have hreg := (Polynomial.monic_X.pow (R := B) n).isRegular.1
    have he : p = T*q := hreg (by
      change Polynomial.X^n * p = Polynomial.X^n * (T*q)
      rwa [← mul_assoc])
    exact ⟨AdjoinRoot.mk _ q,by rw [he,map_mul]⟩
  · rintro ⟨q,rfl⟩
    rw [← mul_assoc, ← map_mul, AdjoinRoot.mk_self,zero_mul]

private theorem frame_data_ext {T : B[X]} {n r : ℕ} {x y : WindowFrame T n r}
    (hw : x.W = y.W) (hb : x.β = y.β) : x = y := by
  cases x
  cases y
  cases hw
  cases hb
  rfl

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421. Frames in the finite window
are equivalent to projective linear relations with prescribed projection images
and kernels. Projectivity can be tested after restriction along a finite étale
coefficient extension. -/
private theorem windowFrame_graph_equiv {A : Type u} [CommRing A] [Algebra A B]
    [Module.Projective A B] [Algebra.Etale A B]
    (T : B[X]) (ht : T.Monic) (n r : ℕ) :
    ∃ e : WindowFrame T n r ≃ FrameGraphData A (Window T n)
        (AdjoinRoot.mk _ (Polynomial.X^n)) (AdjoinRoot.mk _ T) r,
      ∀ x, (e x).W = x.W ∧
        ∀ M, M ∈ x.β ↔ ∀ v, (v,M.mulVec v) ∈ (e x).G := by
  classical
  let D := Window T n
  let a := AdjoinRoot.mk (Polynomial.X^n * T) (Polynomial.X^n)
  let t := AdjoinRoot.mk (Polynomial.X^n * T) T
  let G := FrameGraphData A D a t r
  let : Module.Finite B D := ((Polynomial.monic_X.pow n).mul ht).finite_adjoinRoot
  have hproj (W : Submodule D (Fin r → D)) :
      Module.Projective A ((Fin r → D) ⧸ W.restrictScalars A) ↔
        Module.Projective B ((Fin r → D) ⧸ W.restrictScalars B) := by
    let e : ((Fin r → D) ⧸ W.restrictScalars A) ≃ₗ[A] ((Fin r → D) ⧸ W.restrictScalars B) :=
      Submodule.Quotient.restrictScalarsEquiv A (W.restrictScalars B)
    constructor
    · intro h
      have : Module.Projective A ((Fin r → D) ⧸ W.restrictScalars B) := Module.Projective.of_equiv e
      exact Algebra.FormallyUnramified.projective_of_restrictScalars A B _
    · intro h
      have : Module.Projective A ((Fin r → D) ⧸ W.restrictScalars B) :=
        Module.Projective.trans A B _
      exact Module.Projective.of_equiv e.symm
  let M (x : WindowFrame T n r) := x.basis.choose
  have hM (x : WindowFrame T n r) : frameRepresentative a x.W (M x) :=
    ⟨x.basis.choose_spec.1,x.basis.choose_spec.2.1,x.basis.choose_spec.2.2.1⟩
  have hβ (x : WindowFrame T n r) : x.β = frameCoset a x.W (M x) :=
    x.basis.choose_spec.2.2.2
  let F (x : WindowFrame T n r) : G :=
    { W := x.W
      G := frameGraph a x.W (M x)
      lower := x.lower
      wp := (hproj _).2 x.projective
      gp := by
        have : Module.Projective A ((Fin r → D) ⧸ x.W.restrictScalars A) := (hproj _).2 x.projective
        have : Module.Projective A ((Fin r → D) ⧸ (scalarImage a ⊤).restrictScalars A) :=
          (hproj _).2 (window_modulus_quotient_projective T n r)
        exact graph_quotient_projective a x.W _ (frameGraph_second a x.W (M x) (hM x))
          (frameGraph_horizontal a x.W (M x) (hM x))
      first := fun v => ⟨_,frameGraph_first a x.W (M x) v⟩
      second := frameGraph_second a x.W (M x) (hM x)
      vertical := frameGraph_vertical a x.W (M x)
      horizontal := frameGraph_horizontal a x.W (M x) (hM x) }
  have hF (x : WindowFrame T n r) (L : Matrix (Fin r) (Fin r) D) :
      L ∈ x.β ↔ ∀ v, (v,L.mulVec v) ∈ (F x).G := by
    rw [hβ]
    exact frameCoset_graph a x.W (M x) L
  have hbij : Function.Bijective F := by
    constructor
    · intro x y he
      refine frame_data_ext (congrArg FrameGraphData.W he) ?_
      ext L
      rw [hF, hF, he]
    · intro y
      obtain ⟨L,hL,he⟩ := frameGraph_reconstruct a y.W y.G y.first y.second y.vertical y.horizontal
      let x : WindowFrame T n r :=
        { W := y.W
          lower := y.lower
          finite := inferInstance
          projective := (hproj _).1 y.wp
          β := frameCoset a y.W L
          basis := ⟨L,hL.1,hL.2.1,hL.2.2,rfl⟩ }
      refine ⟨x, graph_data_ext rfl ?_⟩
      have hx : M x ∈ x.β := by
        rw [hβ]
        intro v
        exact ⟨0, x.W.zero_mem, by rw [sub_self,Matrix.zero_mulVec,smul_zero]⟩
      have hg : frameGraph a x.W (M x) = frameGraph a x.W L :=
        frameGraph_of_coset a y.W L (M x) hx
      exact hg.trans he.symm
  exact ⟨Equiv.ofBijective F hbij,fun x => ⟨rfl,hF x⟩⟩

end PolynomialGraph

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

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section WindowTensorEquiv

local notation "Window" T:max n:max => AdjoinRoot (Polynomial.X^n * T)

private def windowTensorEquiv (T : V[X]) (n : ℕ) (R : Type u)
    [CommRing R] [Algebra O R] (T' : (B R)[X])
    (hT : T.map (algebraMap V (B R)) = T') :
    (Window T n ⊗[O] R) ≃ₐ[R] Window T' n := by
  let p := (Polynomial.X : V[X])^n * T
  let q := p.map (Algebra.TensorProduct.includeRight : V →ₐ[O] R ⊗[O] V).toRingHom
  let c := Algebra.TensorProduct.commRight O R V
  have hq : q.map c.toRingHom = Polynomial.X^n*T' := by
    rw [Polynomial.map_map]
    have hc : c.toRingHom.comp
        (Algebra.TensorProduct.includeRight : V →ₐ[O] R ⊗[O] V).toRingHom =
          algebraMap V (B R) := by
      ext x
      rfl
    rw [hc, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hT]
  exact (Algebra.TensorProduct.commRight O R (Window T n)).symm.trans
    ((AdjoinRoot.tensorAlgEquiv p q rfl).trans (AdjoinRoot.mapAlgEquiv c q _ (hq ▸ Associated.refl _)))

private theorem windowTensorEquiv_base (T : V[X]) (n : ℕ) (R : Type u)
    [CommRing R] [Algebra O R] (T' : (B R)[X])
    (hT : T.map (algebraMap V (B R)) = T') (z : Window T n) :
    windowTensorEquiv T n R T' hT (z ⊗ₜ[O] 1) =
      windowMap (algebraMap V (B R)) hT n z := by
  let e := windowTensorEquiv T n R T' hT
  have he : e.toRingHom.comp (Algebra.TensorProduct.includeLeft : Window T n →ₐ[O]
      Window T n ⊗[O] R).toRingHom = windowMap (algebraMap V (B R)) hT n := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      change e (AdjoinRoot.of _ x ⊗ₜ[O] 1) = windowMap (algebraMap V (B R)) hT n (AdjoinRoot.of _ x)
      simp only [e, windowTensorEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.commRight_symm_tmul,
        AdjoinRoot.tensorAlgEquiv_of, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of,
        windowMap]
      rfl
    · change e (AdjoinRoot.root _ ⊗ₜ[O] 1) = windowMap (algebraMap V (B R)) hT n (AdjoinRoot.root _)
      simp only [e, windowTensorEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.commRight_symm_tmul,
        AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root, windowMap]
  exact DFunLike.congr_fun he z

private theorem windowTensorEquiv_tmul (T : V[X]) (n : ℕ) (R : Type u)
    [CommRing R] [Algebra O R] (T' : (B R)[X])
    (hT : T.map (algebraMap V (B R)) = T') (z : Window T n) (b : R) :
    windowTensorEquiv T n R T' hT (z ⊗ₜ[O] b) =
      windowMap (algebraMap V (B R)) hT n z * algebraMap R (Window T' n) b := by
  rw [show z ⊗ₜ[O] b = (z ⊗ₜ[O] (1 : R)) * ((1 : Window T n) ⊗ₜ[O] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, windowTensorEquiv_base]
  exact congrArg (windowMap (algebraMap V (B R)) hT n z * ·)
    ((windowTensorEquiv T n R T' hT).commutes b)

private theorem windowTensorEquiv_natural (T : V[X]) (n : ℕ) {R S : Type u}
    [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (f : R →ₐ[O] S)
    (T' : (B R)[X]) (T'' : (B S)[X])
    (hT' : T.map (algebraMap V (B R)) = T')
    (hT'' : T.map (algebraMap V (B S)) = T'')
    (h : T'.map (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom = T'')
    (z : Window T n ⊗[O] R) :
    windowMap (Algebra.TensorProduct.map (AlgHom.id O V) f).toRingHom h n
      (windowTensorEquiv T n R T' hT' z) =
      windowTensorEquiv T n S T'' hT''
        (Algebra.TensorProduct.map (AlgHom.id O (Window T n)) f z) := by
  let i := Algebra.TensorProduct.map (AlgHom.id O V) f
  let g := windowMap i.toRingHom h n
  have hi : i.toRingHom.comp (algebraMap V (B R)) = algebraMap V (B S) := by
    ext x
    simp [i, Algebra.TensorProduct.algebraMap_apply]
  have hc : g.comp (windowMap (algebraMap V (B R)) hT' n) =
      windowMap (algebraMap V (B S)) hT'' n := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      simp only [RingHom.comp_apply,g,windowMap,AdjoinRoot.map_of]
      exact congrArg (AdjoinRoot.of _) (DFunLike.congr_fun hi x)
    · simp only [RingHom.comp_apply,g,windowMap,AdjoinRoot.map_root]
  have hf (b : R) : g (algebraMap R (Window T' n) b) = algebraMap S (Window T'' n) (f b) := by
    rw [AdjoinRoot.algebraMap_eq',AdjoinRoot.algebraMap_eq']
    change g (AdjoinRoot.of _ (1 ⊗ₜ[O] b)) = AdjoinRoot.of _ (1 ⊗ₜ[O] f b)
    rw [show g (AdjoinRoot.of _ (1 ⊗ₜ[O] b)) = AdjoinRoot.of _ (i (1 ⊗ₜ[O] b)) from
      AdjoinRoot.map_of _ _ _ _ _]
    simp only [i, Algebra.TensorProduct.map_tmul, map_one]
  induction z using TensorProduct.inductionOn with
  | tmul z b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, windowTensorEquiv_tmul,
      windowTensorEquiv_tmul,map_mul,hf]
    exact congrArg (· * algebraMap S (Window T'' n) (f b)) (DFunLike.congr_fun hc z)
  | add x y hx hy => simp only [map_add,hx,hy]

end WindowTensorEquiv

section TensorGraph

variable {D : Type u} [CommRing D] [Algebra O D] (a t : D) (r : ℕ)
local notation "T" R:max => D ⊗[O] R
local notation "E" R:max => (Fin r → T R)
local notation "Graph" R:max =>
  FrameGraphData R (T R) (a ⊗ₜ[O] (1 : R)) (t ⊗ₜ[O] (1 : R)) r
local notation "Pair" R:max =>
  WindowLocus.LinearPair R (E R) (WindowLocus.action (O := O) r R) a t

/-- Forgetting to base modules turns the two algebra submodules into stable summands. -/
private def restrictGraph (R : Type u) [CommRing R] [Algebra O R] (x : Graph R) : Pair R where
  W := x.W.restrictScalars R
  G := x.G.restrictScalars R
  wp := x.wp
  gp := x.gp
  sw d _ h := x.W.smul_mem (d ⊗ₜ[O] (1 : R)) h
  sg d _ h := x.G.smul_mem (d ⊗ₜ[O] (1 : R)) h
  lower := x.lower
  firstImage := x.first
  secondImage := x.second
  vertical y := (x.vertical y).trans (mem_scalarImage _ _ _)
  horizontal z := (x.horizontal z).trans ((mem_scalarImage _ _ _).trans
    ⟨fun ⟨v,_,h⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,Submodule.mem_top,h⟩⟩)

private theorem restrictGraph_bijective (R : Type u) [CommRing R] [Algebra O R] :
    Function.Bijective (restrictGraph (O := O) a t r R) := by
  constructor
  · intro x y h
    exact graph_data_ext
      (Submodule.restrictScalars_injective R _ _ (congrArg WindowLocus.LinearPair.W h))
      (Submodule.restrictScalars_injective R _ _ (congrArg WindowLocus.LinearPair.G h))
  · rintro ⟨U,H,wp,gp,sw,sg,hl,h₁,h₂,hv,hh⟩
    obtain ⟨W,rfl⟩ := WindowLocus.stable (O := O) (D := D) U sw
    obtain ⟨G,rfl⟩ := WindowLocus.stable (O := O) (D := D) H sg
    refine ⟨⟨W,G,hl,wp,gp,h₁,h₂,fun y => ?_,fun z => ?_⟩,rfl⟩
    · exact (hv y).trans (mem_scalarImage _ _ _).symm
    · exact (hh z).trans (Iff.trans
        ⟨fun ⟨v,h⟩ => ⟨v,Submodule.mem_top,h⟩,fun ⟨v,_,h⟩ => ⟨v,h⟩⟩
        (mem_scalarImage _ _ _).symm)

/-- Stability also identifies the two possible spans under change of the test algebra. -/
private theorem restrictGraph_natural {R S : Type u}
    [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (f : R →ₐ[O] S)
    (x : Graph R) (y : Graph S) :
    let g := (Algebra.TensorProduct.map (AlgHom.id O D) f).toRingHom
    let i := vectorMap (r := r) g
    ((restrictGraph a t r S y).W = Submodule.span S (i '' ((restrictGraph a t r R x).W :
        Set (E R))) ∧
      (restrictGraph a t r S y).G = Submodule.span S
        (Prod.map i i '' ((restrictGraph a t r R x).G : Set (E R × E R)))) ↔
      y.W = Submodule.span _ (i '' (x.W : Set (E R))) ∧
      y.G = Submodule.span _ (pairMap g '' (x.G : Set (E R × E R))) := by
  intro g i
  have hi (d : D) (z : E R) :
      (d ⊗ₜ[O] (1 : S)) • i z = i ((d ⊗ₜ[O] (1 : R)) • z) := by
    rw [map_smulₛₗ]
    have he : g (d ⊗ₜ[O] (1 : R)) = d ⊗ₜ[O] (1 : S) := by
      simp only [g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
    rw [he]
  have hw := WindowLocus.tensor_span (O := O) (S := S) i x.W hi
  have hg := WindowLocus.tensor_span (O := O) (S := S) (pairMap g) x.G
    (fun d z => Prod.ext (hi d z.1) (hi d z.2))
  apply and_congr
  · change y.W.restrictScalars S = Submodule.span S (i '' (x.W : Set (E R))) ↔ _
    rw [← hw]
    exact (Submodule.restrictScalars_injective S _ _).eq_iff
  · change y.G.restrictScalars S =
      Submodule.span S (pairMap g '' (x.G : Set (E R × E R))) ↔ _
    rw [← hg]
    exact (Submodule.restrictScalars_injective S _ _).eq_iff

end TensorGraph

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421.
Reconstruction: The finite linear incidence scheme for a finite projective algebra
over the base.
The scalar image of the framing modulus is a direct summand, and its kernel is
the image of the lower scalar. On the product of summand Grassmannians, stability
under the algebra and the prescribed inclusions are closed conditions. The two
projection sequences are split exactness conditions between locally free modules. -/
private theorem finite_projective_relation_atlas {D : Type u} [CommRing D] [Algebra O D]
    [Module.Finite O D] [Module.Projective O D] (a t : D) (r : ℕ)
    (hmod : let K : Submodule D (Fin r → D) := scalarImage a ⊤
            Module.Projective O ((Fin r → D) ⧸ K.restrictScalars O))
    (hker : ∀ z : D, a * z = 0 ↔ t ∣ z) :
    ∃ Y : FiniteModel O (fun R _ _ =>
      FrameGraphData R (D ⊗[O] R) (a ⊗ₜ[O] 1) (t ⊗ₜ[O] 1) r),
      IsSeparated Y.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) x y,
        let g := (Algebra.TensorProduct.map (AlgHom.id O D) f).toRingHom
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.W = Submodule.span _ (vectorMap g '' (x.W : Set (Fin r → _))) ∧
          y.G = Submodule.span _ (pairMap g '' (x.G : Set ((Fin r → _) × (Fin r → _)))) := by
  -- The kernels split once the images are prescribed and projective. Testing
  -- generation of those kernels works even without the two modulus hypotheses.
  clear hmod hker
  obtain ⟨Y,hs,hn⟩ := WindowLocus.tensor_pair_rep (O := O) a t r
  let e (R : Type u) [CommRing R] [Algebra O R] :=
    Equiv.ofBijective _ (restrictGraph_bijective (O := O) a t r R)
  refine ⟨⟨Y.X,Y.π,Y.ft,Y.qc,fun R _ _ => (e R).trans (Y.pt R)⟩,hs,?_⟩
  intro R S _ _ _ _ f x y
  exact (hn f (e R x) (e S y)).trans (restrictGraph_natural a t r f x y)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 421.
The finite scheme of linear incidence diagrams in the polynomial window.
It parametrizes the two projective-quotient submodules and the prescribed
images and kernels of the projections using linear submodule data. -/
private theorem finite_window_relation_atlas [Module.Finite O V] [Algebra.Etale O V]
    (P : V[X]) (hp : P.Monic) (N n r : ℕ) :
    ∃ Y : FiniteModel O (fun R _ _ =>
      let T := (P.map (algebraMap V (B R)))^(2*N)
      FrameGraphData R (AdjoinRoot (Polynomial.X^n*T))
        (AdjoinRoot.mk _ (Polynomial.X^n)) (AdjoinRoot.mk _ T) r),
      IsSeparated Y.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) x y,
        let i := Algebra.TensorProduct.map (AlgHom.id O V) f
        let g := windowMap i.toRingHom
          (T := (P.map (algebraMap V (B R)))^(2*N))
          (T' := (P.map (algebraMap V (B S)))^(2*N))
          (by rw [Polynomial.map_pow, tensor_polynomial_map P f]) n
        (Y.pt S y).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (Y.pt R x).val ↔
          y.W = Submodule.span _ (vectorMap g '' (x.W : Set (Fin r → _))) ∧
          y.G = Submodule.span _ (pairMap g '' (x.G : Set ((Fin r → _) × (Fin r → _)))) := by
  classical
  let T₀ := P^(2*N)
  let D := AdjoinRoot (Polynomial.X^n*T₀)
  let a := AdjoinRoot.mk (Polynomial.X^n*T₀) (Polynomial.X^n)
  let t := AdjoinRoot.mk (Polynomial.X^n*T₀) T₀
  have : Module.FinitePresentation O V := Module.FinitePresentation.of_finite_of_finitePresentation O V
  have : Module.Projective O V := Module.Flat.projective_of_finitePresentation
  have : Module.Finite V D := ((Polynomial.monic_X.pow n).mul (hp.pow _)).finite_adjoinRoot
  have : Module.Free V D := ((Polynomial.monic_X.pow n).mul (hp.pow _)).free_adjoinRoot
  have : Module.Finite O D := Module.Finite.trans V D
  have : Module.Projective O D := Module.Projective.trans O V D
  let K : Submodule D (Fin r → D) := scalarImage a ⊤
  have : Module.Projective V ((Fin r → D) ⧸ K.restrictScalars V) :=
    window_modulus_quotient_projective T₀ n r
  have : Module.Projective O ((Fin r → D) ⧸ K.restrictScalars V) := Module.Projective.trans O V _
  have hk : Module.Projective O ((Fin r → D) ⧸ K.restrictScalars O) :=
    Module.Projective.of_equiv (Submodule.Quotient.restrictScalarsEquiv O (K.restrictScalars V)).symm
  obtain ⟨Z,hsep,hnat⟩ := finite_projective_relation_atlas a t r hk (window_mul_kernel T₀ n)
  let T (R : Type u) [CommRing R] [Algebra O R] := (P.map (algebraMap V (B R)))^(2*N)
  let G (R : Type u) [CommRing R] [Algebra O R] :=
    FrameGraphData R (AdjoinRoot (Polynomial.X^n*T R))
      (AdjoinRoot.mk _ (Polynomial.X^n)) (AdjoinRoot.mk _ (T R)) r
  have hT (R : Type u) [CommRing R] [Algebra O R] : T₀.map (algebraMap V (B R)) = T R :=
    Polynomial.map_pow _ _
  let e (R : Type u) [CommRing R] [Algebra O R] := windowTensorEquiv T₀ n R (T R) (hT R)
  have ha (R : Type u) [CommRing R] [Algebra O R] :
      e R (a ⊗ₜ[O] 1) = AdjoinRoot.mk (Polynomial.X^n*T R) (Polynomial.X^n) := by
    rw [windowTensorEquiv_base,windowMap_mk,Polynomial.map_pow,Polynomial.map_X]
  have ht (R : Type u) [CommRing R] [Algebra O R] :
      e R (t ⊗ₜ[O] 1) = AdjoinRoot.mk (Polynomial.X^n*T R) (T R) := by
    rw [windowTensorEquiv_base,windowMap_mk,hT]
  have he (R : Type u) [CommRing R] [Algebra O R] :=
    graph_transport_equiv (r := r) (e R) (ha R) (ht R)
  let F (R : Type u) [CommRing R] [Algebra O R] := (he R).choose
  let Y : FiniteModel O (fun R _ _ => G R) :=
    ⟨Z.X,Z.π,Z.ft,Z.qc,fun R _ _ => (F R).symm.trans (Z.pt R)⟩
  refine ⟨Y,hsep,?_⟩
  intro R S _ _ _ _ f x y
  dsimp only
  let i := Algebra.TensorProduct.map (AlgHom.id O V) f
  let g := windowMap i.toRingHom (T := T R) (T' := T S)
    (by rw [Polynomial.map_pow,tensor_polynomial_map P f]) n
  let j := (Algebra.TensorProduct.map (AlgHom.id O D) f).toRingHom
  let x₀ := (F R).symm x
  let y₀ := (F S).symm y
  have hx := (he R).choose_spec x₀
  have hy := (he S).choose_spec y₀
  change (∀ z, z ∈ x₀.W ↔ vectorMap (e R).toRingHom z ∈ (F R x₀).W) ∧
    (∀ z, z ∈ x₀.G ↔ pairMap (e R).toRingHom z ∈ (F R x₀).G) at hx
  change (∀ z, z ∈ y₀.W ↔ vectorMap (e S).toRingHom z ∈ (F S y₀).W) ∧
    (∀ z, z ∈ y₀.G ↔ pairMap (e S).toRingHom z ∈ (F S y₀).G) at hy
  rw [show F R x₀ = x from (F R).apply_symm_apply x] at hx
  rw [show F S y₀ = y from (F S).apply_symm_apply y] at hy
  have hc (z : D ⊗[O] R) : (e S) (j z) = g (e R z) :=
    (windowTensorEquiv_natural T₀ n f (T R) (T S) (hT R) (hT S)
      (by rw [Polynomial.map_pow,tensor_polynomial_map P f]) z).symm
  have hv (z : Fin r → D ⊗[O] R) :
      vectorMap (e S).toRingHom (vectorMap j z) = vectorMap g (vectorMap (e R).toRingHom z) :=
    funext fun k => hc (z k)
  have : RingHomSurjective (e R).toRingHom := ⟨(e R).surjective⟩
  have : RingHomSurjective (e S).toRingHom := ⟨(e S).surjective⟩
  have hW := transport_span_iff (vectorMap j) (vectorMap g)
    (vectorMap (e R).toRingHom) (vectorMap (e S).toRingHom)
    (vectorMap_bijective _ (e R).bijective) (vectorMap_bijective _ (e S).bijective)
    hv x₀.W x.W y₀.W y.W hx.1 hy.1
  have hG := transport_span_iff (pairLinearMap j) (pairLinearMap g)
    (pairLinearMap (e R).toRingHom) (pairLinearMap (e S).toRingHom)
    (pairLinearMap_bijective _ (e R).bijective) (pairLinearMap_bijective _ (e S).bijective)
    (fun z => Prod.ext (hv z.1) (hv z.2)) x₀.G x.G y₀.G y.G hx.2 hy.2
  exact (hnat f x₀ y₀).trans (and_congr hW hG)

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
          ∀ M ∈ x.β, M.map g ∈ y.β := by
  classical
  have : Module.FinitePresentation O V := Module.FinitePresentation.of_finite_of_finitePresentation O V
  have : Module.Projective O V := Module.Flat.projective_of_finitePresentation
  let T (R : Type u) [CommRing R] [Algebra O R] := (P.map (algebraMap V (B R)))^(2*N)
  let A (R : Type u) [CommRing R] [Algebra O R] := WindowFrame (T R) n r
  let G (R : Type u) [CommRing R] [Algebra O R] :=
    FrameGraphData R (AdjoinRoot (Polynomial.X^n*T R))
      (AdjoinRoot.mk _ (Polynomial.X^n)) (AdjoinRoot.mk _ (T R)) r
  have he (R : Type u) [CommRing R] [Algebra O R] :
      ∃ e : A R ≃ G R, ∀ x, (e x).W = x.W ∧
        ∀ M, M ∈ x.β ↔ ∀ v, (v,M.mulVec v) ∈ (e x).G := by
    have : Algebra.Etale R (B R) :=
      Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight O R V)
    have : Module.Projective R (B R) :=
      Module.Projective.of_equiv (Algebra.TensorProduct.commRight O R V).toLinearEquiv
    exact windowFrame_graph_equiv (T R) ((hp.map _).pow _) n r
  let e (R : Type u) [CommRing R] [Algebra O R] := (he R).choose
  obtain ⟨F,hsep,hnat⟩ := finite_window_relation_atlas (O := O) P hp N n r
  let Y : FiniteModel O (fun R _ _ => A R) :=
    ⟨F.X,F.π,F.ft,F.qc,fun R _ _ => (e R).trans (F.pt R)⟩
  refine ⟨Y,hsep,?_⟩
  intro R S _ _ _ _ f x y
  dsimp only
  let i := Algebra.TensorProduct.map (AlgHom.id O V) f
  let g := windowMap i.toRingHom (T := T R) (T' := T S)
    (by rw [Polynomial.map_pow, tensor_polynomial_map P f]) n
  have ha : g (AdjoinRoot.mk (Polynomial.X^n*T R) (Polynomial.X^n)) =
      AdjoinRoot.mk (Polynomial.X^n*T S) (Polynomial.X^n) := by
    rw [windowMap_mk,Polynomial.map_pow,Polynomial.map_X]
  change (F.pt S (e S y)).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (F.pt R (e R x)).val ↔ _
  have hnat' := hnat f (e R x) (e S y)
  have hne : x.β.Nonempty := by
    obtain ⟨M,hm,hgen,hinj,hβ⟩ := x.basis
    refine ⟨M,?_⟩
    rw [hβ]
    intro v
    exact ⟨0,x.W.zero_mem,by rw [sub_self,Matrix.zero_mulVec,smul_zero]⟩
  have h := graph_span_iff g ha (e R x) (e S y) x.β y.β hne
    ((he R).choose_spec x).2 ((he S).choose_spec y).2
  rw [((he R).choose_spec x).1, ((he S).choose_spec y).1] at hnat' h
  exact hnat'.trans h

end WindowModel

end Masullo.PartIV.Shtukas
