module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalenceClosure_Jets

/-! # The Taylor series of an ordinary connection

We sum the iterates in the Newton basis acting on a module annihilated by h.
Its image in the PD diagonal is the divided-power Taylor series. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped Simplicial TensorProduct NewtonTensor
open ModuleCat PowerSeries TensorProduct
namespace ClassicalSite

variable {F : Frame}

local notation "R(" F ")" => (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "A(" F ")" => PowerSeries R(F)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "cc(" F ")" => constantCoeff (R := ↑R(F))
local notation "V(" F "," M ")" => (Functor.obj (restrictScalars cc(F)) M : ModuleCat A(F))
local notation "T(" F "," n "," M ")" => B(F,n) ⊗[A(F)] V(F,M)

section Convergence

variable (M : F.Ordinary)

private theorem remove_axis (ν : Fin 1 → I(F)) (i : Fin F.dim) (k : ℕ) (hk : k ≤ ν 0 i) :
    ∃ μ, ∀ x, ordered M.nabla (ν 0) x = ordered M.nabla μ ((M.nabla i)^[k] x) := by
  induction k generalizing ν with
  | zero => exact ⟨ν 0, fun _ => rfl⟩
  | succ k ih =>
    let t := lastPred ν i
    have ht : t 0 i = ν 0 i - 1 := by
      unfold t
      rw [lastPred, show Fin.last 0 = 0 from rfl, ite_eq_left rfl]
    obtain ⟨μ,hμ⟩ := ih t (by omega)
    have he : lastSucc i t = ν := lastSucc_lastPred (F := F) i ν (by change ν 0 i ≠ 0; omega)
    refine ⟨μ, fun x => ?_⟩
    rw [← he, ordered_step M.nabla M.commute, hμ, Function.iterate_succ_apply]

private theorem restrict_iterates (x : M.M) :
    ModuleRestricted (fun ν : Fin 1 → I(F) => ordered M.nabla (ν 0) x) := by
  intro k
  choose b hb using fun i => M.quasiNilpotent i x k
  refine (Set.finite_range (fun t : (j : Fin 1) → (i : Fin F.dim) → Fin (b i) =>
    fun j i => (t j i).val)).subset ?_
  intro ν hν
  refine ⟨fun j i => ⟨ν j i, ?_⟩, rfl⟩
  rw [Subsingleton.elim j 0]
  by_contra! hi
  obtain ⟨v,hv⟩ := hb i (ν 0 i) hi
  obtain ⟨μ,hμ⟩ := remove_axis M ν i _ (le_refl _)
  obtain ⟨d,hd⟩ := Nat.dvd_factorial k.pos (le_refl k.val)
  apply hν
  refine ⟨ordered M.nabla μ (d • v), ?_⟩
  dsimp only
  rw [hμ, hv, hd, mul_smul]
  exact (ordered_map M.nabla M.nabla (fun z => k.val • z)
    (fun j z => (map_nsmul (M.nabla j) _ _).symm) μ _).symm

private theorem sum_scalar (x : M.M) (φ : M.M →ₗ[R(F)] R(F)) :
    ∃ b : B(F,1), ∀ ν : I(F), F.taylorCoeff 1 b (fun _ => ν) = C (φ (ordered M.nabla ν x)) := by
  let c := fun ν : Fin 1 → I(F) => C (φ (ordered M.nabla (ν 0) x))
  have hr : ∀ s, Restricted (fun ν => F.truncSeries s (c ν)) := by
    intro s k
    apply (restrict_iterates M x k).subset
    intro ν hn he
    obtain ⟨v,hv⟩ := he
    apply hn
    refine ⟨F.truncSeries s (C (φ v)), ?_⟩
    dsimp only [c] at hv ⊢
    rw [hv, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul]
  obtain ⟨b,hb⟩ := ((F.completedSummable_iff ⦋1⦌ c).mpr hr).exists
  exact ⟨b, fun ν => congrFun ((F.completedExpansion ⦋1⦌ b).unique (sums_taylorCoeff 1 b) hb)
    (fun _ => ν)⟩

private theorem coeff_sum {d : ℕ} (z : Fin d → T(F,1,M.M)) (ν : I(F)) :
    coeff₀ (∑ i, z i) ν = ∑ i, coeff₀ (z i) ν :=
  map_sum (AddMonoidHom.mk' (fun u : T(F,1,M.M) => coeff₀ u ν)
    (fun u v => coeff_add u v ν)) _ _

/-- A vector regarded as supported at h = 0. -/
@[expose] def pdVector (x : M.M) : V(F,M.M) := x

private theorem sum_exists (x : M.M) :
    ∃ z : T(F,1,M.M), ∀ ν, coeff₀ z ν = ordered M.nabla ν x := by
  have := M.finite
  have := M.projective
  obtain ⟨d,v,φ,hv⟩ := pdDual (F := F) M.M
  choose b hb using fun i => sum_scalar M x (φ i)
  refine ⟨∑ i, b i ⊗ₜ[A(F)] pdVector M (v i), fun ν => ?_⟩
  rw [coeff_sum]
  refine Eq.trans ?_ (hv (ordered M.nabla ν x))
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_tmul, hb, restrictScalars.smul_def, constantCoeff_C]
  rfl

/-- Paper: Complete (I.3.4.2.4), p. 94, at h = 0. The Taylor sum on the
module with scalars restricted along the constant coefficient. -/
def pdSeries (x : M.M) : T(F,1,M.M) := (sum_exists M x).choose

theorem pdSeries_coeff (x : M.M) (ν : I(F)) :
    coeff₀ (pdSeries M x) ν = ordered M.nabla ν x := (sum_exists M x).choose_spec ν

/-- The series converges at every factorial precision, with unscaled
iterates as coefficients of the divided powers. -/
theorem pdSeries_sums (x : M.M) :
    CompletedModuleSums (pdSeries M x) (fun ν => pdVector M (ordered M.nabla (ν 0) x)) := by
  have he : (fun ν : Fin 1 → I(F) => pdVector M (ordered M.nabla (ν 0) x)) =
      fun ν => coeff₀ (pdSeries M x) (ν 0) := funext fun ν => (pdSeries_coeff M x _).symm
  rw [he]
  exact coeff_sums _

end Convergence

section Linearity

private theorem hx_regular (i : Fin F.dim) :
    IsSMulRegular A(F) (PowerSeries.X * F.x i) := by
  intro a b hab
  have hD : F.partialOp i + AddMonoidHom.mulRight (a - b) = F.partialOp i :=
    (F.exists_partial i).unique (fun t => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, mul_add, F.partial_spec,
        mul_left_comm, mul_sub, show PowerSeries.X * F.x i * a =
          PowerSeries.X * F.x i * b from hab, sub_self, mul_zero, add_zero]) (F.partial_spec i)
  have h := DFunLike.congr_fun hD 1
  simpa only [AddMonoidHom.add_apply, AddMonoidHom.coe_mulRight, one_mul, add_eq_left,
    sub_eq_zero] using h

private theorem partial_mod (i : Fin F.dim) (a : A(F)) :
    constantCoeff (F.partialOp i a) = constantCoeff (F.partialOp i (C (constantCoeff a))) := by
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show constantCoeff (a - C (constantCoeff a)) = 0 by
    rw [map_sub, constantCoeff_C, sub_self])
  have he : F.partialOp i (PowerSeries.X * b) = PowerSeries.X * F.partialOp i b := by
    apply hx_regular i
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, partial_spec, map_mul, (F.shift_spec i).1, ← mul_sub,
      mul_left_comm, partial_spec]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hb, he, map_mul, constantCoeff_X, zero_mul]

variable (M : F.Ordinary)

private def op (i : Fin F.dim) : V(F,M.M) →+ V(F,M.M) := M.nabla i

private def back (v : V(F,M.M)) : M.M := v

private theorem leibniz (i : Fin F.dim) (a : A(F)) (v : V(F,M.M)) :
    op M i (a • v) = F.partialOp i a • v + F.shift i a • op M i v := by
  change M.nabla i (constantCoeff a • (back M v)) =
    constantCoeff (F.partialOp i a) • (back M v) + constantCoeff (F.shift i a) • M.nabla i (back M v)
  rw [M.leibniz, partial_mod i a, (F.shift_spec i).2.1]

private def value (v : V(F,M.M)) : T(F,1,M.M) := pdSeries M v

private theorem value_coeff (v : V(F,M.M)) (ν : I(F)) :
    coeff₀ (value M v) ν = ordered (op M) ν v := pdSeries_coeff M v ν

private theorem value_eval (v : V(F,M.M)) : coeff₀ (value M v) 0 = v := by rw [value_coeff, ordered_zero]

private theorem value_add (v w : V(F,M.M)) : value M (v+w) = value M v + value M w := by
  have := M.finite
  have := M.projective
  apply pdCoeff_ext
  intro ν
  rw [coeff_add, value_coeff, value_coeff, value_coeff, ordered_add]

private theorem value_diff (i : Fin F.dim) (v : V(F,M.M)) : diff i (value M v) = value M (op M i v) := by
  have := M.finite
  have := M.projective
  apply pdCoeff_ext
  intro ν
  rw [coeff_diff i _ (fun _ => ν), value_coeff, value_coeff]
  exact ordered_step (op M) M.commute i (fun _ => ν) v

private theorem diff_last (i : Fin F.dim) (a : A(F)) (x : T(F,1,M.M)) :
    diff i (F.pLast 0 a • x) =
      F.pLast 0 (F.partialOp i a) • x + F.pLast 0 (F.shift i a) • diff i x := by
  rw [diff_mul, lastD_endpoint, lastShift_endpoint]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. Twisted Leibniz compares every
ordered derivative at equal positions, giving linearity over position one. -/
private theorem value_smul (a : A(F)) (v : V(F,M.M)) : value M (a • v) = F.pLast 0 a • value M v := by
  have := M.finite
  have := M.projective
  apply pdCoeff_ext
  intro ν
  suffices ∀ μ : Fin 1 → I(F), ∀ a : A(F), ∀ v : V(F,M.M),
      coeff₀ (value M (a • v)) (μ 0) = coeff₀ (F.pLast 0 a • value M v) (μ 0) from
    this (fun _ => ν) a v
  intro μ
  induction μ using row_induction (F := F) with
  | zero μ h =>
    intro a v
    rw [show μ 0 = 0 from h, value_eval, eval_smul, pLast_apply, ev_endpoint, value_eval]
  | step i μ ih =>
    intro a v
    rw [← coeff_diff, ← coeff_diff, value_diff, leibniz M, value_add, diff_last (M := M), value_diff,
      coeff_add, coeff_add, ih, ih]

/-- The edge on generators, before identifying the quotient with the PD nerve. -/
def pdEdge : Edge F V(F,M.M) where
  val := AddMonoidHom.mk' (value M) (value_add M)
  scalar := value_smul M

theorem pdEdge_coeff (v : V(F,M.M)) (ν : I(F)) :
    coeff₀ ((pdEdge M).val v) ν = ordered M.nabla ν v := pdSeries_coeff M v ν

theorem pdEdge_normal : (pdEdge M).Normal := value_eval M

theorem pdEdge_triangle : (pdEdge M).Triangle := by
  have := M.finite
  have := M.projective
  exact pdTriangle (pdEdge M) (pdEdge_normal M) (op M) (value_diff M)

end Linearity
end ClassicalSite
end Masullo.Complete.Crystals
