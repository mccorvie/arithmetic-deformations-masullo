module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorSeries

/-! The cocycle and the differential equation in vertex coordinates.
All maps act on algebraic tensors with the actual completed rings. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

local notation "U(" F "," M ")" => B(F,2) ⊗[A(F)] M
open TensorProduct

section Extension
variable {R S C V W : Type} [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module C W]

/-- Extend the values on generators along a change of the coefficient ring. -/
def extend (p : S →+* C) (f : V →+ W)
    (h : ∀ a v, f (a • v) = p (algebraMap R S a) • f v) : S ⊗[R] V →+ W :=
  let b : S →+ V →+ W := AddMonoidHom.mk' (fun s => p s • f)
    (fun x y => by rw [map_add, add_smul])
  TensorProduct.liftAddHom b (by
    intro a s v
    change p (a • s) • f v = p s • f (a • v)
    rw [Algebra.smul_def, map_mul, h, mul_smul, smul_comm])

theorem extend_tmul (p : S →+* C) (f : V →+ W)
    (h : ∀ a v, f (a • v) = p (algebraMap R S a) • f v) (s : S) (v : V) :
    extend p f h (s ⊗ₜ[R] v) = p s • f v := by rfl

theorem extend_smul (p : S →+* C) (f : V →+ W)
    (h : ∀ a v, f (a • v) = p (algebraMap R S a) • f v) (s : S) (x : S ⊗[R] V) :
    extend p f h (s • x) = p s • extend p f h x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [smul_tmul', smul_eq_mul, extend_tmul, map_mul, mul_smul, extend_tmul]
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end Extension

section Faces
variable {n m : ℕ} {M : Type} [AddCommGroup M] [Module A(F) M]

/-- Substitution fixing position zero. -/
def base (θ : Fin (n+1) → Fin (m+1)) (h : θ 0 = 0) : B(F,n) →ₗ[A(F)] B(F,m) where
  toFun := F.reindexBlocks θ
  map_add' := map_add _
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
      ← powerEndpoint_zero, reindexBlocks_endpoint, h]

theorem base_tmul (θ : Fin (n+1) → Fin (m+1)) (h : θ 0 = 0) (x : B(F,n)) (v : M) :
    (base θ h).rTensor M (x ⊗ₜ[A(F)] v) = F.reindexBlocks θ x ⊗ₜ[A(F)] v := by
  rw [LinearMap.rTensor_tmul]; rfl

theorem base_smul (θ : Fin (n+1) → Fin (m+1)) (h : θ 0 = 0) (x : B(F,n))
    (z : B(F,n) ⊗[A(F)] M) :
    (base θ h).rTensor M (x • z) = F.reindexBlocks θ x • (base θ h).rTensor M z := by
  induction z using TensorProduct.inductionOn with
  | tmul b v => rw [smul_tmul', smul_eq_mul, base_tmul, map_mul, base_tmul, smul_tmul', smul_eq_mul]
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The three inclusions of an edge in a triangle. -/
@[expose] def face (k : Fin 3) : Fin 2 → Fin 3 := (SimplexCategory.δ k).toOrderHom

/-- Values of a map from position one to position zero on 1 ⊗ v. -/
structure Edge (F : Frame) (M : Type) [AddCommGroup M] [Module A(F) M] where
  val : M →+ T(F,M)
  scalar : ∀ a : A(F), ∀ v : M, val (a • v) = F.pLast 0 a • val v

namespace Edge

variable (L : Edge F M)

/-- Value along the initial edge, in the first module on the triangle. -/
def first : M →+ U(F,M) :=
  ((base (face 2) (by decide)).rTensor M).toAddMonoidHom.comp L.val

theorem first_apply (v : M) :
    L.first v = (base (face 2) (by decide)).rTensor M (L.val v) := by rfl

private theorem first_scalar (a : A(F)) (v : M) :
    L.first (a • v) = F.reindexBlocks (face 0) (algebraMap A(F) B(F,1) a) • L.first v := by
  rw [first_apply, scalar, base_smul (face 2) (by decide), first_apply, pLast_apply, RingHom.algebraMap_toAlgebra,
    ← powerEndpoint_zero, reindexBlocks_endpoint, reindexBlocks_endpoint]
  rfl

/-- Extension along the last edge, followed by the initial edge. -/
def via : T(F,M) →+ U(F,M) := extend (F.reindexBlocks (face 0)) L.first L.first_scalar

theorem via_tmul (b : B(F,1)) (v : M) :
    L.via (b ⊗ₜ[A(F)] v) = F.reindexBlocks (face 0) b • L.first v := by rfl

/-- The triangle equation on generators. -/
@[expose] def Triangle : Prop := ∀ v : M,
  L.via (L.val v) = (base (face 1) (by decide)).rTensor M (L.val v)

/-- The equal-position equation. -/
@[expose] def Normal : Prop := ∀ v : M, coeff₀ (L.val v) 0 = v

/-- First Jackson coefficient of an edge. -/
def op (i : Fin F.dim) : M →+ M :=
  AddMonoidHom.mk' (fun v => coeff₀ (diff i (L.val v)) 0)
    (fun v w => by rw [map_add, map_add, coeff_add])

theorem op_apply (i : Fin F.dim) (v : M) :
    L.op i v = coeff₀ (diff i (L.val v)) 0 := by rfl

private theorem repeat_direct (x : T(F,M)) :
    (base repeatLast (by decide)).rTensor M ((base (face 1) (by decide)).rTensor M x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [base_tmul (face 1) (by decide), base_tmul repeatLast (by decide), blocks_comp _ _ id (by decide), blocks_id]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem repeat_first (v : M) :
    (base repeatLast (by decide)).rTensor M (L.first v) = L.val v := by
  rw [first_apply]
  generalize L.val v = x
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [base_tmul (face 2) (by decide), base_tmul repeatLast (by decide), blocks_comp _ _ id (by decide), blocks_id]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

theorem repeat_scalar (x : B(F,1)) :
    F.reindexBlocks repeatLast (F.reindexBlocks (face 0) x) = F.pLast 0 (ev F x) := by
  rw [blocks_comp _ _ (fun _ => (1 : Fin 2)) (by decide)]
  let c : Fin 1 → Fin 2 := fun _ => 1
  rw [← blocks_comp (fun _ : Fin 2 => (0 : Fin 1)) c _ (fun _ => rfl) x,
    taylorCoeff_zero, ← powerEndpoint_zero, reindexBlocks_endpoint, ev_def, taylorCoeff_zero,
    vertex_anchor, pLast_apply]
  rfl

private theorem repeat_via (x : T(F,M)) :
    (base repeatLast (by decide)).rTensor M (L.via x) = L.val (coeff₀ x 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [via_tmul, base_smul repeatLast (by decide), repeat_first, repeat_scalar, eval_tmul, scalar]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, coeff_add, map_add]

private theorem diff_direct (i : Fin F.dim) (x : T(F,M)) :
    (lastDLinear 1 i).rTensor M ((base (face 1) (by decide)).rTensor M x) =
      (base (face 1) (by decide)).rTensor M (diff i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [base_tmul (face 1) (by decide), LinearMap.rTensor_tmul, lastDLinear_apply,
      diff_blocks i (face 1) (by decide), diff_tmul, base_tmul (face 1) (by decide)]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem diff_first_mul (i : Fin F.dim) (b : B(F,2)) (x : T(F,M)) :
    (lastDLinear 1 i).rTensor M (b • (base (face 2) (by decide)).rTensor M x) =
      lastD 1 i b • (base (face 2) (by decide)).rTensor M x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [base_tmul (face 2) (by decide), smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, lastDLinear_apply,
      lastD_leibniz, lastD_previous_blocks 1 i (face 2) (by decide), mul_zero, add_zero,
      smul_tmul', smul_eq_mul]
  | add _ _ hx hy => rw [map_add, smul_add, map_add, hx, hy, smul_add]

private theorem diff_via (i : Fin F.dim) (x : T(F,M)) :
    (lastDLinear 1 i).rTensor M (L.via x) = L.via (diff i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [via_tmul, first_apply, diff_first_mul, diff_blocks i (face 0) (by decide),
      diff_tmul, via_tmul, first_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Differentiate the triangle in its
last variable, then identify the last two positions. -/
theorem differential (h : L.Triangle) (i : Fin F.dim) (v : M) :
    diff i (L.val v) = L.val (L.op i v) := by
  have e := congrArg (fun z => (base repeatLast (by decide)).rTensor M
    ((lastDLinear 1 i).rTensor M z)) (h v)
  rw [diff_via, diff_direct, repeat_via, repeat_direct] at e
  exact e.symm

private theorem test_tensor (φ : M →ₗ[A(F)] A(F)) (l : B(F,2) →ₗ[A(F)] B(F,n))
    (x : U(F,M)) : test φ (l.rTensor M x) = l (test φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [LinearMap.rTensor_tmul, test_tmul, test_tmul, map_smul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem test_diff (φ : M →ₗ[A(F)] A(F)) (i : Fin F.dim) (x : U(F,M)) :
    lastD 1 i (test φ x) = test φ ((lastDLinear 1 i).rTensor M x) := by
  rw [test_tensor, lastDLinear_apply]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The differential equation and
normalization imply the cocycle, tested on linear forms of the finite projective. -/
theorem triangle_of_diff [Module.Finite A(F) M] [Module.Projective A(F) M]
    (h : L.Normal) (D : Fin F.dim → M →+ M)
    (hd : ∀ i v, diff i (L.val v) = L.val (D i v)) : L.Triangle := by
  intro v
  apply test_ext
  intro φ
  refine triple_ext (fun i => D i) (fun w => test φ (L.via (L.val w)))
    (fun w => test φ ((base (face 1) (by decide)).rTensor M (L.val w))) ?_ ?_ ?_ v
  · intro i w
    rw [test_diff, diff_via, hd]
  · intro i w
    rw [test_diff, diff_direct, hd]
  · intro w
    have he := L.repeat_via (L.val w)
    rw [h w] at he
    have he := he.trans (repeat_direct (L.val w)).symm
    exact (test_tensor φ (base repeatLast (by decide)) _).symm.trans
      ((congrArg (test φ) he).trans (test_tensor φ (base repeatLast (by decide)) _))

theorem op_commute (h : L.Triangle) (i j : Fin F.dim) :
    Function.Commute (L.op i) (L.op j) := by
  intro v
  rw [op_apply, ← differential L h, diff_commute, differential L h, ← op_apply]

theorem op_leibniz (h : L.Normal) (i : Fin F.dim) (a : A(F)) (v : M) :
    L.op i (a • v) = F.partialOp i a • v + F.shift i a • L.op i v := by
  rw [op_apply, scalar, diff_mul, lastD_endpoint, lastShift_endpoint, coeff_add, eval_smul,
    eval_smul, pLast_apply, pLast_apply, ev_endpoint, ev_endpoint, h v, op_apply]

theorem coefficient (h : L.Normal) (t : L.Triangle) (v : M) (ν : I(F)) :
    coeff₀ (L.val v) ν = ordered L.op ν v := by
  suffices ∀ μ : Fin 1 → I(F), ∀ w : M, coeff₀ (L.val w) (μ 0) = ordered L.op (μ 0) w from
    this (fun _ => ν) v
  intro μ
  induction μ using row_induction (F := F) with
  | zero μ hz => intro w; rw [show μ 0 = 0 from hz, ordered_zero, h w]
  | step i μ ih =>
    intro w
    rw [← coeff_diff, differential L t, ih, ordered_step L.op (L.op_commute t)]

private def axis (i : Fin F.dim) : ℕ → Fin 1 → I(F)
  | 0 => 0
  | n+1 => lastSucc i (axis i n)

private theorem axis_apply (i : Fin F.dim) (n : ℕ) : axis i n 0 i = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axis, lastSucc, show Fin.last 0 = 0 from rfl, ite_eq_left rfl, ih]

private theorem axis_coeff (h : L.Normal) (t : L.Triangle) (i : Fin F.dim) (n : ℕ) (v : M) :
    coeff₀ (L.val v) (axis i n 0) = (L.op i)^[n] v := by
  induction n generalizing v with
  | zero => exact h v
  | succ n ih => rw [axis, ← coeff_diff, differential L t, ih, Function.iterate_succ_apply]

end Edge
end Faces

section Constants
open PowerSeries
/-- Ring maps of power series fixing `X` are determined by the constants. -/
private theorem series_ext {R S : Type*} [CommRing R] [CommRing S]
    (g₁ g₂ : PowerSeries R →+* PowerSeries S) (h₁ : g₁ X = X) (h₂ : g₂ X = X)
    (hC : ∀ r, g₁ (C r) = g₂ (C r)) : g₁ = g₂ := by
  have hpoly : g₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      g₂.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, h₁, h₂]
  ext f n
  have key : (X : PowerSeries S) ^ (n + 1) ∣ g₁ f - g₂ f := by
    obtain ⟨b, hb⟩ : (X : PowerSeries R) ^ (n + 1) ∣ f - (PowerSeries.trunc (n + 1) f : PowerSeries R) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp only [hm, ↓reduceIte, sub_self]
    have hf : f = (PowerSeries.trunc (n + 1) f : PowerSeries R) + X ^ (n + 1) * b := by
      rw [← hb]; ring
    have ht := RingHom.congr_fun hpoly (PowerSeries.trunc (n + 1) f)
    simp only [RingHom.coe_comp, Function.comp_apply,
      Polynomial.coeToPowerSeries.ringHom_apply] at ht
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂, ht]
    exact ⟨g₁ b - g₂ b, by ring⟩
  rw [X_pow_dvd_iff] at key
  have := key n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

private theorem shift_constant (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.shift i (PowerSeries.map (Int.castRingHom F.R.obj) c) =
      PowerSeries.map (Int.castRingHom F.R.obj) c := by
  have hX : ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj))) PowerSeries.X =
      PowerSeries.X := by
    rw [RingHom.comp_apply, PowerSeries.map_X]
    exact (F.shift_spec i).1
  have h := series_ext ((F.shift i).comp (PowerSeries.map (Int.castRingHom F.R.obj)))
    (PowerSeries.map (Int.castRingHom F.R.obj)) hX (PowerSeries.map_X _) (fun n => by
      rw [RingHom.comp_apply, PowerSeries.map_C, eq_intCast, map_intCast, map_intCast])
  exact RingHom.congr_fun h c

private theorem partial_constant (i : Fin F.dim) (c : PowerSeries ℤ) :
    F.partialOp i (PowerSeries.map (Int.castRingHom F.R.obj) c) = 0 := by
  let z := F.partialOp i (PowerSeries.map (Int.castRingHom F.R.obj) c)
  have hz : X * F.x i * z = 0 := by
    unfold z
    rw [partial_spec, shift_constant, sub_self]
  have he : F.partialOp i + AddMonoidHom.mulRight z = F.partialOp i :=
    (F.exists_partial i).unique (fun a => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, mul_add, F.partial_spec,
        mul_left_comm, hz, mul_zero, add_zero]) (fun a => F.partial_spec i a)
  have h := congrArg (fun D : A(F) →+ A(F) => D 1) he
  simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, one_mul, add_eq_left] at h
  exact h

end Constants

namespace Edge
variable {M : ModuleCat.{0} A(F)} (L : Edge F M)

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. At parameter precision one the
restriction condition along each axis gives the special-fibre factorial bound. -/
theorem qn [Module.Finite A(F) M] [Module.Projective A(F) M] (h : L.Normal)
    (t : L.Triangle) : F.FactorialQN M L.op := by
  intro v i n
  have ht := coeff_restricted (L.val v) ⟨n.val.factorial,Nat.factorial_pos _⟩ 1
  obtain ⟨b,hb⟩ := (ht.image (fun ν => ν 0 i)).bddAbove
  refine ⟨b+1,fun k hk => ?_⟩
  have he : ∃ w z : M, coeff₀ (L.val v) (axis i k 0) =
      n.val.factorial • w + (PowerSeries.X ^ (1 : ℕ+).val : A(F)) • z := by
    by_contra hn
    have e := hb (Set.mem_image_of_mem (fun ν : Fin 1 → I(F) => ν 0 i) (show axis i k ∈ _ from hn))
    rw [axis_apply] at e
    exact (Nat.not_le_of_lt hk) e
  rw [axis_coeff L h t, PNat.one_coe, pow_one] at he
  exact he

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Differentiate a normalized edge
satisfying the triangle. -/
@[expose] def connection (fin : Module.Finite A(F) M) (proj : Module.Projective A(F) M)
    (h : L.Normal) (t : L.Triangle) : F.Connection where
  M := M
  finite := fin
  projective := proj
  D := L.op
  scalar i c v := by
    rw [L.op_leibniz h, partial_constant, shift_constant, zero_smul, zero_add]
  leibniz := L.op_leibniz h
  commute := L.op_commute t
  quasiNilpotent := L.qn h t

theorem recover (fin : Module.Finite A(F) M) (proj : Module.Projective A(F) M)
    (h : L.Normal) (t : L.Triangle) (v : M) : E (L.connection fin proj h t) v = L.val v := by
  exact @coeff_ext F M _ _ fin proj (E (L.connection fin proj h t) v) (L.val v) fun ν =>
    (E_coeff (L.connection fin proj h t) v ν).trans
    (L.coefficient h t v ν).symm

end Edge

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The Taylor sum as an edge. -/
def taylorEdge (M : F.Connection) : Edge F M.M := ⟨series M, fun a v => by rw [series_apply, series_apply, E_smul]⟩

theorem taylorEdge_val (M : F.Connection) (v : M.M) : (taylorEdge M).val v = E M v := by exact series_apply M v

theorem taylorEdge_normal (M : F.Connection) : (taylorEdge M).Normal := by
  intro v
  rw [taylorEdge_val, E_eval]

theorem taylorEdge_triangle (M : F.Connection) : (taylorEdge M).Triangle := by
  have := M.finite
  have := M.projective
  exact (taylorEdge M).triangle_of_diff (taylorEdge_normal M) M.D (fun i v => by
    rw [taylorEdge_val, taylorEdge_val, E_diff])

end Masullo.ADII.Site.Frame.TaylorEquivalence
