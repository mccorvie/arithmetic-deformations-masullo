module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorJets
public import Masullo.PartI.Chapter3.CompletedCrystals.TaylorTransport

/-! The Taylor sum on the first completed diagonal and its differential equation. -/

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


section Coefficients
open TensorProduct

/-- Setting the endpoints equal, in the vertex coordinates. -/
def ev (F : Frame) : B(F,1) →+* A(F) :=
  F.vertexIso.toRingHom.comp (F.reindexBlocks (fun _ : Fin 2 => (0 : Fin 1)))

theorem ev_def (x : B(F,1)) :
    ev F x = F.vertexIso (F.reindexBlocks (fun _ : Fin 2 => (0 : Fin 1)) x) := by rfl

theorem vertex_anchor (f : A(F)) : F.vertexIso (F.powerAnchor ⦋0⦌ f) = f := by
  rw [← vertexIso_symm_apply, RingEquiv.apply_symm_apply]

theorem ev_endpoint (j : Fin 2) (a : A(F)) : ev F (F.powerEndpoint ⦋1⦌ j a) = a := by
  rw [ev_def, reindexBlocks_endpoint, powerEndpoint_zero, vertex_anchor]

private def scalarCoeff (F : Frame) (ν : I(F)) : B(F,1) →ₗ[A(F)] A(F) where
  toFun x := F.taylorCoeff 1 x (fun _ => ν)
  map_add' x y := by
    apply congrFun ((F.completedExpansion ⦋1⦌ _).unique (sums_taylorCoeff 1 (x+y))
      (show CompletedSums (x+y) (fun μ => F.taylorCoeff 1 x μ + F.taylorCoeff 1 y μ) from ?_))
    intro s r
    obtain ⟨L,hL⟩ := sums_taylorCoeff 1 x s r
    obtain ⟨K,hK⟩ := sums_taylorCoeff 1 y s r
    refine ⟨L ∪ K, fun U hU => ?_⟩
    obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hU
    simp only [map_add, add_mul, Finset.sum_add_distrib, hL U h₁, hK U h₂]
  map_smul' a x := congrFun ((F.completedExpansion ⦋1⦌ _).unique (sums_taylorCoeff 1 _)
    ((sums_taylorCoeff 1 x).anchor_mul a)) _

variable {M : Type} [AddCommGroup M] [Module A(F) M]

/-- Paper: Complete (I.3.4.2.4), p. 94. Newton coefficient with the module
based at position zero. -/
def coeff₀ (x : T(F,M)) (ν : I(F)) : M :=
  TensorProduct.lid A(F) M ((scalarCoeff F ν).rTensor M x)

theorem coeff_tmul (x : B(F,1)) (v : M) (ν : I(F)) :
    coeff₀ (x ⊗ₜ[A(F)] v) ν = F.taylorCoeff 1 x (fun _ => ν) • v := by
  rw [coeff₀, LinearMap.rTensor_tmul, lid_tmul]
  rfl

theorem coeff_add (x y : T(F,M)) (ν : I(F)) :
    coeff₀ (x+y) ν = coeff₀ x ν + coeff₀ y ν := by rw [coeff₀, map_add, map_add]; rfl

theorem coeff_zero (ν : I(F)) : coeff₀ (0 : T(F,M)) ν = 0 := by
  rw [coeff₀, map_zero, map_zero]

theorem eval_tmul (x : B(F,1)) (v : M) : coeff₀ (x ⊗ₜ[A(F)] v) 0 = ev F x • v := by
  rw [coeff_tmul, ev_def, taylorCoeff_zero, vertex_anchor]; rfl

theorem eval_smul (b : B(F,1)) (z : T(F,M)) :
    coeff₀ (b • z) 0 = ev F b • coeff₀ z 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul x v => rw [smul_tmul', smul_eq_mul, eval_tmul, map_mul, mul_smul, eval_tmul]
  | add _ _ hx hy => rw [smul_add, coeff_add, hx, hy, coeff_add, smul_add]

theorem coeff_sums (x : T(F,M)) :
    CompletedModuleSums x (fun ν => coeff₀ x (ν 0)) := by
  intro s r
  induction x using TensorProduct.inductionOn with
  | tmul x v =>
    obtain ⟨L,hL⟩ := sums_taylorCoeff 1 x s r
    refine ⟨L,fun K hK => ?_⟩
    rw [LinearMap.rTensor_tmul, completedProjLinear_apply, ← ρ_toQx, ← hL K hK, sum_tmul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have he : (fun _ : Fin 1 => ν 0) = ν := funext fun j => congrArg ν (Subsingleton.elim 0 j)
    dsimp only
    rw [coeff_tmul, he, ← smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      RingHom.comp_apply]
  | add _ _ hx hy =>
    obtain ⟨L,hL⟩ := hx
    obtain ⟨K,hK⟩ := hy
    refine ⟨L ∪ K,fun U hU => ?_⟩
    obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hU
    simp only [coeff_add, tmul_add, Finset.sum_add_distrib, hL U h₁, hK U h₂, map_add]

/-- Testing a section of the extended module on a linear functional. -/
def test {R V W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V]
    [Module R W] (φ : W →ₗ[R] R) : V ⊗[R] W →ₗ[R] V :=
  (TensorProduct.rid R V).toLinearMap.comp (φ.lTensor V)

theorem test_tmul {R V W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V]
    [Module R W] (φ : W →ₗ[R] R) (x : V) (v : W) : test φ (x ⊗ₜ[R] v) = φ v • x := by
  rw [test, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, rid_tmul]

theorem test_ext {R V W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V]
    [Module R W] [Module.Finite R W] [Module.Projective R W]
    {x y : V ⊗[R] W} (h : ∀ φ : W →ₗ[R] R, test φ x = test φ y) : x = y := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R W
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p LinearMap.id hp
  let b := Pi.basisFun R (Fin n)
  let φ := fun i => (b.coord i).comp j
  have hv (v : W) : ∑ i, φ i v • p (b i) = v := by
    have e := congrArg p (b.sum_repr (j v))
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e.trans (LinearMap.congr_fun hj v)
  have he (z : V ⊗[R] W) : ∑ i, test (φ i) z ⊗ₜ[R] p (b i) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x v => simp only [test_tmul, smul_tmul, ← tmul_sum, hv]
    | add _ _ hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]
  exact (he x).symm.trans ((Finset.sum_congr rfl fun i _ => by rw [h]).trans (he y))

private theorem test_coeff (φ : M →ₗ[A(F)] A(F)) (x : T(F,M)) (ν : I(F)) :
    scalarCoeff F ν (test φ x) = φ (coeff₀ x ν) := by
  induction x using TensorProduct.inductionOn with
  | tmul x v => rw [test_tmul, map_smul, coeff_tmul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, coeff_add, map_add]

theorem coeff_ext [Module.Finite A(F) M] [Module.Projective A(F) M] {x y : T(F,M)}
    (h : ∀ ν, coeff₀ x ν = coeff₀ y ν) : x = y := by
  apply test_ext
  intro φ
  have he : F.taylorCoeff 1 (test φ x) = F.taylorCoeff 1 (test φ y) := by
    funext μ
    have e := (test_coeff φ x (μ 0)).trans ((congrArg φ (h _)).trans (test_coeff φ y _).symm)
    have hm : μ = fun _ => μ 0 := funext fun j => congrArg μ (Subsingleton.elim j 0)
    rw [hm]
    exact e
  have hx := sums_taylorCoeff 1 (test φ x)
  rw [he] at hx
  apply F.completed_ext
  intro s r
  rw [← ρ_toQx, ← ρ_toQx, F.sums_unique _ s _ (hx s) (sums_taylorCoeff 1 (test φ y) s)]

theorem coeff_restricted [Module.Finite A(F) M] [Module.Projective A(F) M] (x : T(F,M)) :
    F.CompletedModuleRestricted (fun ν : Fin 1 → I(F) => coeff₀ x (ν 0)) := by
  apply (F.completedModuleSummable_iff ⦋1⦌ _).mp
  refine ⟨x, coeff_sums x, fun y hy => coeff_ext fun ν => ?_⟩
  exact congrFun ((F.completedModuleExpansion ⦋1⦌ y).unique (coeff_sums y) hy) (fun _ => ν)

end Coefficients

section Differential
open TensorProduct
variable {M : Type} [AddCommGroup M] [Module A(F) M]

/-- The last derivative on a section, holding its coefficient module fixed. -/
def diff (i : Fin F.dim) : T(F,M) →ₗ[A(F)] T(F,M) := (lastDLinear 0 i).rTensor M

theorem diff_tmul (i : Fin F.dim) (x : B(F,1)) (v : M) :
    diff i (x ⊗ₜ[A(F)] v) = lastD 0 i x ⊗ₜ[A(F)] v := by
  rw [diff, LinearMap.rTensor_tmul, lastDLinear_apply]

theorem diff_mul (i : Fin F.dim) (b : B(F,1)) (x : T(F,M)) :
    diff i (b • x) = lastD 0 i b • x + lastShift 0 i b • diff i x := by
  induction x using TensorProduct.inductionOn with
  | tmul x v =>
    rw [smul_tmul', smul_eq_mul, diff_tmul, lastD_leibniz, add_tmul, diff_tmul,
      smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul]
  | add x y hx hy =>
    rw [smul_add, map_add, hx, hy, smul_add, map_add, smul_add, add_add_add_comm]

theorem diff_commute (i j : Fin F.dim) (x : T(F,M)) :
    diff i (diff j x) = diff j (diff i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x v => rw [diff_tmul, diff_tmul, diff_tmul, diff_tmul, lastD_commute 0 i j x]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coeff_diff (i : Fin F.dim) (x : T(F,M)) (ν : Fin 1 → I(F)) :
    coeff₀ (diff i x) (ν 0) = coeff₀ x (lastSucc i ν 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul x v =>
    have h (μ : Fin 1 → I(F)) : (fun _ : Fin 1 => μ 0) = μ := by
      funext j
      exact congrArg μ (Subsingleton.elim _ _)
    rw [diff_tmul, coeff_tmul, coeff_tmul, h, h, taylorCoeff_lastD]
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, coeff_add]

theorem coeff_map {N : Type} [AddCommGroup N] [Module A(F) N] (f : M →ₗ[A(F)] N)
    (x : T(F,M)) (ν : I(F)) :
    coeff₀ (f.lTensor B(F,1) x) ν = f (coeff₀ x ν) := by
  induction x using TensorProduct.inductionOn with
  | tmul x v => rw [LinearMap.lTensor_tmul, coeff_tmul, coeff_tmul, map_smul]
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, coeff_add, map_add]

end Differential

section Ordered
variable {d : ℕ} {M : Type} [AddCommGroup M] (D : Fin d → M →+ M)

/-- Ordered product of the operators before the quasi-nilpotence check. -/
def ordered (ν : Fin d → ℕ) (v : M) : M :=
  (List.finRange d).foldr (fun i w => (D i)^[ν i] w) v

theorem ordered_zero (v : M) : ordered D 0 v = v := by
  unfold ordered
  induction List.finRange d with
  | nil => rfl
  | cons i L ih => exact ih

theorem ordered_add (ν : Fin d → ℕ) (v w : M) :
    ordered D ν (v+w) = ordered D ν v + ordered D ν w := by
  unfold ordered
  induction List.finRange d with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    generalize ν i = n
    induction n with
    | zero => rfl
    | succ n h => simp only [Function.iterate_succ_apply', h, map_add]

theorem ordered_map {N : Type} [AddCommGroup N] (D' : Fin d → N →+ N)
    (f : M → N) (h : ∀ i v, f (D i v) = D' i (f v)) (ν : Fin d → ℕ) (v : M) :
    f (ordered D ν v) = ordered D' ν (f v) := by
  unfold ordered
  induction List.finRange d with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    exact (Function.Semiconj.iterate_right (h i) (ν i)) _

private theorem fold_without (i : Fin d) (ν μ : Fin d → ℕ) (he : ∀ j, j ≠ i → ν j = μ j)
    (L : List (Fin d)) (hi : i ∉ L) (v : M) :
    L.foldr (fun j w => (D j)^[ν j] w) v = L.foldr (fun j w => (D j)^[μ j] w) v := by
  apply List.foldr_ext
  intro j hj w
  rw [he j (by rintro rfl; exact hi hj)]

theorem ordered_step (hc : ∀ i j, Function.Commute (D i) (D j))
    (i : Fin d) (ν : Fin 1 → Fin d → ℕ) (v : M) :
    ordered D (lastSucc i ν 0) v = ordered D (ν 0) (D i v) := by
  have hw (j) (hj : j ≠ i) : lastSucc i ν 0 j = ν 0 j := by simp [lastSucc, hj]
  have ht (L : List (Fin d)) (a : M) :
      L.foldr (fun j w => (D j)^[ν 0 j] w) (D i a) =
      D i (L.foldr (fun j w => (D j)^[ν 0 j] w) a) := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      exact (hc j i).iterate_left _ _
  unfold ordered
  suffices ∀ L : List (Fin d), L.Nodup → i ∈ L →
      L.foldr (fun j w => (D j)^[lastSucc i ν 0 j] w) v =
      L.foldr (fun j w => (D j)^[ν 0 j] w) (D i v) from
    this _ (List.nodup_finRange _) (List.mem_finRange i)
  intro L hL hi
  induction L with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨hj,hL⟩ := List.nodup_cons.mp hL
    rw [List.foldr_cons, List.foldr_cons]
    by_cases h : j = i
    · subst j
      rw [fold_without D i _ _ hw L hj, ht, show lastSucc i ν 0 i = ν 0 i + 1 by
        rw [lastSucc, show Fin.last 0 = 0 from rfl, ite_eq_left rfl], Function.iterate_succ_apply]
    rw [hw j h, ih hL ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]

end Ordered

section Taylor
variable (M : F.Connection)

/-- Paper: Complete (I.3.4.2.4), p. 94. The unique sum with the ordered iterates
as coefficients, viewed at the first endpoint. -/
def E (v : M.M) : T(F,M.M) := (iterate_summable M v).exists.choose

theorem E_sums (v : M.M) : CompletedModuleSums (E M v) (fun ν => M.iterate (ν 0) v) := by
  simp only [Connection.iterate_apply]
  exact (iterate_summable M v).exists.choose_spec

/-- Paper: Complete (I.3.4.2.4), p. 94. The full factorial is in Γ, so the
coefficient of the Taylor isomorphism on 1 ⊗ v is the unscaled iterate. -/
theorem taylor_coeff (v : M.M) (ν : I(F)) : coeff₀ (E M v) ν = M.iterate ν v := by
  have := M.finite
  have := M.projective
  exact congrFun ((F.completedModuleExpansion ⦋1⦌ (E M v)).unique
    (coeff_sums _) (E_sums M v)) (fun _ => ν)

theorem E_coeff (v : M.M) (ν : I(F)) : coeff₀ (E M v) ν = ordered M.D ν v := by
  rw [taylor_coeff, Connection.iterate_apply]
  rfl

theorem E_eval (v : M.M) : coeff₀ (E M v) 0 = v := by rw [E_coeff, ordered_zero]

theorem E_add (v w : M.M) : E M (v+w) = E M v + E M w := by
  have := M.finite
  have := M.projective
  apply coeff_ext
  intro ν
  rw [coeff_add, E_coeff, E_coeff, E_coeff, ordered_add]

theorem E_diff (i : Fin F.dim) (v : M.M) : diff i (E M v) = E M (M.D i v) := by
  have := M.finite
  have := M.projective
  apply coeff_ext
  intro ν
  rw [coeff_diff i _ (fun _ => ν), E_coeff, E_coeff]
  exact ordered_step M.D M.commute i (fun _ => ν) v

theorem diff_last (i : Fin F.dim) (a : A(F)) (x : T(F,M.M)) :
    diff i (F.pLast 0 a • x) =
      F.pLast 0 (F.partialOp i a) • x + F.pLast 0 (F.shift i a) • diff i x := by
  rw [diff_mul, lastD_endpoint, lastShift_endpoint]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Twisted Leibniz compares every
ordered derivative at equal positions, giving linearity over position one. -/
theorem E_smul (a : A(F)) (v : M.M) : E M (a • v) = F.pLast 0 a • E M v := by
  have := M.finite
  have := M.projective
  apply coeff_ext
  intro ν
  suffices ∀ μ : Fin 1 → I(F), ∀ a : A(F), ∀ v : M.M,
      coeff₀ (E M (a • v)) (μ 0) = coeff₀ (F.pLast 0 a • E M v) (μ 0) from
    this (fun _ => ν) a v
  intro μ
  induction μ using row_induction (F := F) with
  | zero μ h =>
    intro a v
    rw [show μ 0 = 0 from h, E_eval, eval_smul, pLast_apply, ev_endpoint, E_eval]
  | step i μ ih =>
    intro a v
    rw [← coeff_diff, ← coeff_diff, E_diff, M.leibniz, E_add, diff_last M, E_diff,
      coeff_add, coeff_add, ih, ih]

/-- The additive map on generators of the scalar extension. -/
def series : M.M →+ T(F,M.M) := AddMonoidHom.mk' (E M) (E_add M)

theorem series_apply (v : M.M) : series M v = E M v := by rfl

end Taylor
end Masullo.ADII.Site.Frame.TaylorEquivalence
