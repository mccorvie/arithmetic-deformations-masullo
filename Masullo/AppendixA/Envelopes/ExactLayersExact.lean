module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Masullo.AppendixA.Envelopes.ExactLayersExact_Imports

/-! The named arrows of the successive-layer sequence and the quotient projection. -/

public section
noncomputable section
namespace Masullo.ADI.Presentation

open Masullo.ADII (h)
open scoped Classical Pointwise

local notation "S" => Polynomial ℤ
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R)
local notation "hA" => algebraMap S A h
local notation "V" => (Fin U.arity → ℕ) →₀ A
local notation "M" => U.completedModule

/-- Paper: Complete Lemma A.3.3.7, p. 472. At each diagonal cutoff, multiplication
by h descends from the quotient at precision m to the quotient at precision m+1. -/
theorem weightedLevel_mulH (hr : U.RegularEquations) (m : ℕ+) (n : ℕ) :
    U.weightedLevel m (n+1) (n+1) ≤
      (U.weightedLevel (m+1) (n+1) (n+1)).comap (hA • (LinearMap.id : V →ₗ[A] V)) := by
  obtain ⟨i, _, _, _, _, hi, _⟩ := U.exact_weighted_sections hr m (U.weightedLevel_precision m)
  intro v hv
  let x : U.layer m := ⟨fun k ↦ (U.weightedLevel m (k+1) (k+1)).mkQ v, fun _ ↦ rfl⟩
  have hz : x.val n = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
  have he := (hi x n v rfl).symm.trans (hi x n 0 (by simpa only [map_zero] using hz))
  rw [smul_zero, map_zero] at he
  change hA • v ∈ U.weightedLevel (m+1) (n+1) (n+1)
  exact (Submodule.Quotient.mk_eq_zero _).1 he

/-- Paper: Complete Lemma A.3.3.7, p. 472. The left arrow of (A.3.3.11) multiplies
each residue by h at the next h-precision. Here the target precision is m+1. -/
def layerMulH (hr : U.RegularEquations) (m : ℕ+) : U.layer m →ₗ[A] U.layer (m+1) where
  toFun x := ⟨fun n ↦ Submodule.mapQ _ _ (hA • LinearMap.id)
    (U.weightedLevel_mulH hr m n) (x.val n), fun n ↦ by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val (n+1))
      have hn := x.property n
      rw [← hv, Submodule.factor_mk] at hn
      beta_reduce
      rw [← hv, ← hn]
      rfl⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add _ (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n ↦ map_smul _ a (x.val n))

/-- Paper: Complete Lemma A.3.3.7, p. 472. Multiplication by h is computed on each
component by the finite quotient map induced by that scalar. -/
theorem layerMulH_val (hr : U.RegularEquations) (m : ℕ+) (x : U.layer m) (n : ℕ) :
    (U.layerMulH hr m x).val n = Submodule.mapQ _ _ (hA • LinearMap.id)
      (U.weightedLevel_mulH hr m n) (x.val n) := by rfl

/-- Paper: Complete Lemma A.3.3.7, p. 472. The right arrow of (A.3.3.11) reduces
each residue from h-precision m+1 to h-precision one. -/
def layerReduceToOne (m : ℕ+) : U.layer (m+1) →ₗ[A] U.layer 1 where
  toFun x := ⟨fun n ↦ Submodule.factor (U.weightedLevel_precision m n) (x.val n), fun n ↦ by
    beta_reduce
    rw [Submodule.factor_comp_apply, ← x.property n, Submodule.factor_comp_apply]⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add _ (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n ↦ map_smul _ a (x.val n))

/-- Paper: Complete Lemma A.3.3.7, p. 472. Reduction to h-precision one is given
on each component by the weighted quotient map. -/
theorem layerReduceToOne_val (m : ℕ+) (x : U.layer (m+1)) (n : ℕ) :
    (U.layerReduceToOne m x).val n = Submodule.factor (U.weightedLevel_precision m n) (x.val n) := by
  rfl

/-- Paper: Complete Lemma A.3.3.7, p. 472. Clause c1, short exactness of (A.3.3.11)
with the named multiplication and reduction maps for every target precision m+1 ≥ 2. -/
theorem layerMulH_reduceToOne_shortExact (hr : U.RegularEquations) (m : ℕ+) :
    Function.Injective (U.layerMulH hr m) ∧
    Function.Exact (U.layerMulH hr m) (U.layerReduceToOne m) ∧
    Function.Surjective (U.layerReduceToOne m) := by
  obtain ⟨i, p, hinj, hex, hsurj, hi, hp⟩ := U.exact_weighted_sections hr m (U.weightedLevel_precision m)
  have hi' : i = U.layerMulH hr m := LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ by
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val n)
    rw [hi x n v hv.symm, layerMulH_val, ← hv]
    rfl)
  have hp' : p = U.layerReduceToOne m :=
    LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ hp x n)
  rw [← hi', ← hp']
  exact ⟨hinj, hex, hsurj⟩

/-- Paper: Complete Lemma A.3.3.7, p. 472. The projection of the two-precision limit
to h-precision m+1 is evaluation at m in the cofinal tower of positive layers. -/
def completedLayerProjection (hr : U.RegularEquations) (m : ℕ) : M →ₗ[A] U.layer (m+1) :=
  (LinearMap.proj m).comp
    ((U.layerLimit).subtype.comp (U.completedModule_equiv_layerLimit hr).choose.toLinearMap)

/-- Paper: Complete Lemma A.3.3.7, p. 472. The projection is the indicated component
of the cofinal identification in Lemma A.3.3.5. -/
theorem completedLayerProjection_apply (hr : U.RegularEquations) (m : ℕ) (x : M) :
    U.completedLayerProjection hr m x = ((U.completedModule_equiv_layerLimit hr).choose x).val m := by
  rfl

/-- Paper: Complete Lemma A.3.3.7, p. 472. For any element of the two-precision limit,
a representative of a sufficiently fine diagonal residue computes the projected residue. -/
theorem completedLayerProjection_residue (hr : U.RegularEquations) (m n : ℕ) (x : M) :
    ∃ k, ∀ v : V, x.val k = (U.level (k+1) (k+1)).mkQ (U.realize v) →
      (U.completedLayerProjection hr m x).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v :=
  (U.completedModule_equiv_layerLimit hr).choose_spec x m n

/-- Paper: Complete Lemma A.3.3.7, p. 472. The canonical projection to the
layer at precision m+1 descends to the quotient of the completion by h^(m+1). -/
def completedLayerQuotientMap (hr : U.RegularEquations) (m : ℕ) :
    (M ⧸ (hA ^ (m+1) • (⊤ : Submodule A M))) →ₗ[A] U.layer (m+1) :=
  (hA ^ (m+1) • (⊤ : Submodule A M)).liftQ (U.completedLayerProjection hr m) (by
    intro y hy
    obtain ⟨x, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [LinearMap.mem_ker, map_smul]
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ ((U.completedLayerProjection hr m x).val n)
    change hA ^ (m+1) • (U.completedLayerProjection hr m x).val n = _
    rw [← hv, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))))

/-- Paper: Complete Lemma A.3.3.7, p. 472. Applying the descended map to a quotient
class gives the projection of any representative. -/
theorem completedLayerQuotientMap_mkQ (hr : U.RegularEquations) (m : ℕ) (x : M) :
    U.completedLayerQuotientMap hr m ((hA ^ (m+1) • (⊤ : Submodule A M)).mkQ x) =
      U.completedLayerProjection hr m x := by rfl

section

-- Use natural tower indices for rewriting with layer transitions.
private def ele337_mulH (hr : U.RegularEquations) (m : ℕ) : U.layer (m+1) →ₗ[A] U.layer (m+2) :=
  U.layerMulH hr m.succPNat

private def ele337_reduceToOne (m : ℕ) : U.layer (m+2) →ₗ[A] U.layer 1 :=
  U.layerReduceToOne m.succPNat

private theorem ele337_layer_exact (hr : U.RegularEquations) (m : ℕ) :
    Function.Injective (ele337_mulH U hr m) ∧
      Function.Exact (ele337_mulH U hr m) (ele337_reduceToOne U m) ∧
      Function.Surjective (ele337_reduceToOne U m) :=
  U.layerMulH_reduceToOne_shortExact hr m.succPNat

private theorem ele337_reduceToOne_val (m : ℕ) (x : U.layer (m+2)) (n : ℕ) :
    (ele337_reduceToOne U m x).val n = Submodule.factor
      (show U.weightedLevel (m+2) (n+1) (n+1) ≤ U.weightedLevel 1 (n+1) (n+1) from
        U.weightedLevel_precision m.succPNat n) (x.val n) :=
  U.layerReduceToOne_val m.succPNat x n

private theorem ele337_realize_surjective : Function.Surjective U.realize := by
  rw [← LinearMap.range_eq_top, realize, Finsupp.range_linearCombination]
  have hgen : Set.range U.generator =
      ((↑) : U.mixedSpan → Localization (scalarDenoms A)) ⁻¹' Set.range U.mixed := by
    ext x
    constructor
    · rintro ⟨ν, rfl⟩
      exact ⟨ν, rfl⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, Subtype.ext hν⟩
  rw [hgen]
  exact Submodule.span_span_coe_preimage

private theorem ele337_diagonal_residue (x : M) {j k : ℕ} (hjk : j ≤ k) (v : V)
    (hv : x.val k = (U.level (k+1) (k+1)).mkQ (U.realize v)) :
    x.val j = (U.level (j+1) (j+1)).mkQ (U.realize v) := by
  induction k, hjk using Nat.le_induction with
  | base => exact hv
  | succ k _ ih => exact ih (by rw [← x.property k, hv, Submodule.factor_mk])

private theorem ele337_mulH_residue (hr : U.RegularEquations) (m : ℕ) (x : U.layer (m+1))
    (n : ℕ) (v : V) (hv : x.val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ v) :
    (ele337_mulH U hr m x).val n = (U.weightedLevel (m+2) (n+1) (n+1)).mkQ (hA • v) := by
  let q : (V ⧸ U.weightedLevel (m+1) (n+1) (n+1)) →ₗ[A] (V ⧸ U.weightedLevel (m+2) (n+1) (n+1)) :=
    Submodule.mapQ _ _ (hA • LinearMap.id) (U.weightedLevel_mulH hr m.succPNat n)
  exact (U.layerMulH_val hr m.succPNat x n).trans ((congrArg q hv).trans (by rfl))

private theorem ele337_step_mulH (hr : U.RegularEquations) (m : ℕ) (x : U.layer (m+2)) :
    U.layerStep (m+2) (ele337_mulH U hr (m+1) x) = ele337_mulH U hr m (U.layerStep (m+1) x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val n)
  rw [layerStep_val, ele337_mulH_residue U hr (m+1) x n v hv.symm, Submodule.factor_mk]
  exact (ele337_mulH_residue U hr m _ n v (by rw [layerStep_val, ← hv, Submodule.factor_mk])).symm

private theorem ele337_step_reduceToOne (m : ℕ) (x : U.layer (m+3)) :
    ele337_reduceToOne U m (U.layerStep (m+2) x) = ele337_reduceToOne U (m+1) x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [ele337_reduceToOne_val, layerStep_val, Submodule.factor_comp_apply, ele337_reduceToOne_val]

private theorem ele337_step_surjective (hr : U.RegularEquations) (m : ℕ) :
    Function.Surjective (U.layerStep (m+1)) := by
  induction m with
  | zero => exact (ele337_layer_exact U hr 0).2.2
  | succ m ih =>
    intro x
    obtain ⟨y, hy⟩ := (ele337_layer_exact U hr (m+1)).2.2 (ele337_reduceToOne U m x)
    have hd : ele337_reduceToOne U m (x - U.layerStep (m+2) y) = 0 := by
      rw [map_sub, ele337_step_reduceToOne, hy, sub_self]
    obtain ⟨z, hz⟩ := ((ele337_layer_exact U hr m).2.1 _).1 hd
    obtain ⟨w, hw⟩ := ih z
    refine ⟨ele337_mulH U hr (m+1) w + y, ?_⟩
    rw [map_add, ele337_step_mulH, hw, hz, sub_add_cancel]

private theorem ele337_projection_step (hr : U.RegularEquations) (x : M) (m : ℕ) :
    U.layerStep (m+1) (U.completedLayerProjection hr (m+1) x) =
      U.completedLayerProjection hr m x := by
  simp only [completedLayerProjection_apply]
  exact (U.mem_layerLimit_iff _).1 ((U.completedModule_equiv_layerLimit hr).choose x).property m

private theorem ele337_projection_reduceToOne (hr : U.RegularEquations) (x : M) (m : ℕ) :
    ele337_reduceToOne U m (U.completedLayerProjection hr (m+1) x) =
      U.completedLayerProjection hr 0 x := by
  induction m with
  | zero => exact ele337_projection_step U hr x 0
  | succ m ih => rw [← ele337_step_reduceToOne, ele337_projection_step, ih]

private theorem ele337_projection_mulH (hr : U.RegularEquations) (x : M) (m : ℕ) :
    U.completedLayerProjection hr (m+1) (hA • x) =
      ele337_mulH U hr m (U.completedLayerProjection hr m x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨j, hj⟩ := U.completedLayerProjection_residue hr m n x
  obtain ⟨k, hk⟩ := U.completedLayerProjection_residue hr (m+1) n (hA • x)
  obtain ⟨d, hd⟩ := Submodule.mkQ_surjective _ (x.val (max j k))
  obtain ⟨v, rfl⟩ := ele337_realize_surjective U d
  have hvj := ele337_diagonal_residue U x (le_max_left j k) v hd.symm
  have hvk := ele337_diagonal_residue U x (le_max_right j k) v hd.symm
  have hsmul : (hA • x).val k = (U.level (k+1) (k+1)).mkQ (U.realize (hA • v)) := by
    rw [map_smul, map_smul, ← hvk]
    rfl
  exact (hk _ hsmul).trans (ele337_mulH_residue U hr m _ n v (hj v hvj)).symm

private theorem ele337_projection_surjective (hr : U.RegularEquations) (m : ℕ) :
    Function.Surjective (U.completedLayerProjection hr m) := by
  have hzero : Function.Surjective (U.completedLayerProjection hr 0) := by
    intro x
    choose lift hlift using fun n ↦ ele337_step_surjective U hr n
    let f : (n : ℕ) → U.layer (n+1) := Nat.rec x fun n y ↦ lift n y
    have hf : f ∈ U.layerLimit := (U.mem_layerLimit_iff f).2 fun n ↦ hlift n (f n)
    obtain ⟨y, hy⟩ := (U.completedModule_equiv_layerLimit hr).choose.surjective ⟨f, hf⟩
    exact ⟨y, by rw [completedLayerProjection_apply, hy]; rfl⟩
  induction m with
  | zero => exact hzero
  | succ m ih =>
    intro x
    obtain ⟨y, hy⟩ := hzero (ele337_reduceToOne U m x)
    have hd : ele337_reduceToOne U m (x - U.completedLayerProjection hr (m+1) y) = 0 := by
      rw [map_sub, ele337_projection_reduceToOne, hy, sub_self]
    obtain ⟨z, hz⟩ := ((ele337_layer_exact U hr m).2.1 _).1 hd
    obtain ⟨w, hw⟩ := ih z
    refine ⟨hA • w + y, ?_⟩
    rw [map_add, ele337_projection_mulH, hw, hz, sub_add_cancel]

private theorem ele337_projection_divide (hr : U.RegularEquations) (x : M)
    (hx : U.completedLayerProjection hr 0 x = 0) : ∃ y : M, x = hA • y := by
  have hpre (m : ℕ) : ∃ z : U.layer (m+1),
      ele337_mulH U hr m z = U.completedLayerProjection hr (m+1) x := by
    apply ((ele337_layer_exact U hr m).2.1 _).1
    rw [ele337_projection_reduceToOne, hx]
  choose z hz using hpre
  have hmem : z ∈ U.layerLimit := (U.mem_layerLimit_iff z).2 fun m ↦ by
    apply (ele337_layer_exact U hr m).1
    rw [← ele337_step_mulH, hz, ele337_projection_step, hz]
  obtain ⟨y, hy⟩ := (U.completedModule_equiv_layerLimit hr).choose.surjective ⟨z, hmem⟩
  have heq (m : ℕ) : U.completedLayerProjection hr m x = U.completedLayerProjection hr m (hA • y) := by
    cases m with
    | zero =>
      let Q := hA ^ (0+1) • (⊤ : Submodule A M)
      have hq : Q.mkQ (hA • y) = 0 := (Submodule.Quotient.mk_eq_zero Q).2 (by
        dsimp only [Q, Nat.zero_add]
        rw [pow_one]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
      calc
        U.completedLayerProjection hr 0 x = 0 := hx
        _ = U.completedLayerQuotientMap hr 0 0 := (map_zero _).symm
        _ = U.completedLayerQuotientMap hr 0 (Q.mkQ (hA • y)) := congrArg _ hq.symm
        _ = U.completedLayerProjection hr 0 (hA • y) := U.completedLayerQuotientMap_mkQ hr 0 _
    | succ m =>
      rw [ele337_projection_mulH, completedLayerProjection_apply U hr m y, hy]
      exact (hz m).symm
  exact ⟨y, (U.completedModule_equiv_layerLimit hr).choose.injective
    (Subtype.ext (funext heq))⟩

private theorem ele337_projection_kernel (hr : U.RegularEquations) (m : ℕ) (x : M)
    (hx : U.completedLayerProjection hr m x = 0) : ∃ y : M, x = hA ^ (m+1) • y := by
  induction m generalizing x with
  | zero => simpa only [Nat.zero_add, pow_one] using ele337_projection_divide U hr x hx
  | succ m ih =>
    have hx0 : U.completedLayerProjection hr 0 x = 0 := by
      rw [← ele337_projection_reduceToOne U hr x m, hx, map_zero]
    obtain ⟨y, rfl⟩ := ele337_projection_divide U hr x hx0
    rw [ele337_projection_mulH] at hx
    have hy := (ele337_layer_exact U hr m).1 (hx.trans (map_zero _).symm)
    obtain ⟨z, rfl⟩ := ih y hy
    exact ⟨z, by rw [← mul_smul]; exact congrArg (fun a : A ↦ a • z) (pow_succ' hA (m+1)).symm⟩

end

/-- Paper: Complete Lemma A.3.3.7, p. 472. Clause c3, the projection identifies the
h^(m+1) quotient of the two-precision completion with the layer at precision m+1. -/
theorem completedLayerQuotientMap_isIso (hr : U.RegularEquations) (m : ℕ) :
    CategoryTheory.IsIso (ModuleCat.ofHom (U.completedLayerQuotientMap hr m)) := by
  apply (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).2
  let Q := hA ^ (m+1) • (⊤ : Submodule A M)
  have hmap (x : M) : U.completedLayerQuotientMap hr m (Q.mkQ x) =
      U.completedLayerProjection hr m x := U.completedLayerQuotientMap_mkQ hr m x
  refine ⟨?_, fun z ↦ ?_⟩
  · apply (LinearMap.ker_eq_bot (f := U.completedLayerQuotientMap hr m)).1
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
    rw [LinearMap.mem_ker, hmap] at hz
    obtain ⟨y, rfl⟩ := ele337_projection_kernel U hr m x hz
    exact (Submodule.mem_bot A).2 ((Submodule.Quotient.mk_eq_zero Q).2
      (Submodule.smul_mem_pointwise_smul y (hA ^ (m+1)) ⊤ Submodule.mem_top))
  · obtain ⟨x, hx⟩ := ele337_projection_surjective U hr m z
    exact ⟨Q.mkQ x, (hmap x).trans hx⟩

/-- Paper: Complete Lemma A.3.3.7, p. 472. The regular presentation Y ↦ 2 gives a
nonzero class at precision two that reduces to one, and multiplication by h
gives a nonzero class in the kernel of reduction. -/
theorem exactLayers_witness :
    ∃ W : Presentation (Polynomial S) S, W.ε Polynomial.X = 2 ∧
      List.ofFn W.equation = [Polynomial.X - 2] ∧ ∃ hr : W.RegularEquations,
      ∃ (x : W.layer 1) (y : W.completedModule),
        let Q := algebraMap S (Polynomial S) h ^ 2 • (⊤ : Submodule (Polynomial S) W.completedModule)
        x ≠ 0 ∧ W.layerMulH hr 1 x ≠ 0 ∧ W.layerReduceToOne 1 (W.layerMulH hr 1 x) = 0 ∧
          W.layerReduceToOne 1 (W.completedLayerQuotientMap hr 1 (Q.mkQ y)) = x := by
  obtain ⟨W, hε, _, hlist, hr, _, _, _, _, hz, _⟩ := factorial_torsion_witness
  let v := Finsupp.single (fun _ : Fin W.arity ↦ 0) (1 : Polynomial S)
  let x : W.layer 1 := ⟨fun n ↦ (W.weightedLevel 1 (n+1) (n+1)).mkQ v, fun _ ↦ rfl⟩
  let y := W.toCompleted (W.realize v)
  have hx : x ≠ 0 := fun he ↦ hz ((Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun w : W.layer 1 ↦ w.val 0) he))
  obtain ⟨hi, he, _⟩ := W.layerMulH_reduceToOne_shortExact hr 1
  refine ⟨W, hε, hlist, hr, x, y, hx, ?_, ?_, ?_⟩
  · exact fun hz' ↦ hx (hi (hz'.trans (map_zero _).symm))
  · exact (he _).2 ⟨x, rfl⟩
  · rw [completedLayerQuotientMap_mkQ]
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨k, hk⟩ := W.completedLayerProjection_residue hr 1 n y
    exact (W.layerReduceToOne_val 1 (W.completedLayerProjection hr 1 y) n).trans
      ((congrArg (Submodule.factor (W.weightedLevel_precision 1 n)) (hk v rfl)).trans
        (Submodule.factor_mk _ _))

section

/-- Pulling back a q-factorial level along realization adds the relation submodule. -/
private theorem ele350_level_comap (hr : U.RegularEquations) (m : ℕ+) (k : ℕ) :
    (U.level m k).comap U.realize =
      (hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔
        algebraMap S A (Masullo.ADII.d k) • U.symbolTail k) ⊔ U.relations := by
  let H := hA ^ (m : ℕ) • (⊤ : Submodule A U.mixedSpan)
  let P := hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.relations
  obtain ⟨e, he⟩ := U.relations_mod hr m
  have hP : H.comap U.realize = P := by
    ext v
    have hzero : H.mkQ (U.realize v) = 0 ↔ U.realize v ∈ H :=
      Submodule.Quotient.mk_eq_zero H
    rw [Submodule.mem_comap, ← hzero, ← he v, e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero P
  have htail : (U.symbolTail k).map U.realize = U.tail k := by
    rw [tail, symbolTail, realize, Finsupp.span_image_eq_map_linearCombination]
  have hmap : (P ⊔ algebraMap S A (Masullo.ADII.d k) • U.symbolTail k).map U.realize =
      U.level m k := by
    rw [Submodule.map_sup, ← hP, Submodule.map_comap_eq_of_surjective
      (ele337_realize_surjective U), Submodule.map_pointwise_smul, htail, level]
  have hker : LinearMap.ker U.realize ≤ P := by
    intro v hv
    rw [← hP, Submodule.mem_comap, LinearMap.mem_ker.1 hv]
    exact H.zero_mem
  rw [← hmap, Submodule.comap_map_eq_self (hker.trans le_sup_left)]
  exact sup_right_comm (hA ^ (m : ℕ) • (⊤ : Submodule A V)) U.relations _

end

section

variable {E F G : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
  [AddCommGroup G] [Module A G]

private theorem ele350_residue_of_le {K : ℕ → Submodule A F} {hK : Antitone K}
    (x : System.sections K hK) {i j : ℕ} (hij : i ≤ j) {v : F}
    (hv : x.val j = (K j).mkQ v) : x.val i = (K i).mkQ v := by
  induction j, hij using Nat.le_induction with
  | base => exact hv
  | succ j _ ih => exact ih (by rw [← x.property j, hv, Submodule.factor_mk])

/-- Compare two towers whose finite residues are represented by elements of a common module. -/
private theorem ele350_sections_map {K : ℕ → Submodule A F} {L : ℕ → Submodule A G}
    (hK : Antitone K) (hL : Antitone L) (f : E →ₗ[A] F) (g : E →ₗ[A] G)
    (hf : Function.Surjective f) (u : ℕ → ℕ) (hu : ∀ n, (K (u n)).comap f ≤ (L n).comap g) :
    ∃ p : System.sections K hK →ₗ[A] System.sections L hL,
      ∀ n (x : System.sections K hK) v,
        x.val (u n) = (K (u n)).mkQ (f v) → (p x).val n = (L n).mkQ (g v) := by
  let q (n : ℕ) := (K (u n)).mkQ.comp f
  let r (n : ℕ) := (L n).mkQ.comp g
  have hq (n : ℕ) : Function.Surjective (q n) := (K (u n)).mkQ_surjective.comp hf
  have hker (n : ℕ) : LinearMap.ker (q n) ≤ LinearMap.ker (r n) := by
    simpa only [q, r, LinearMap.ker_comp, Submodule.ker_mkQ] using hu n
  let p (n : ℕ) := (q n).liftOfSurjective (hq n) ⟨r n, hker n⟩
  have hp (n : ℕ) (v : E) : p n ((K (u n)).mkQ (f v)) = (L n).mkQ (g v) :=
    LinearMap.equivOfSurjective_apply (hq n) (hker n)
  refine ⟨LinearMap.codRestrict _
    ((LinearMap.pi fun n ↦ (p n).comp (LinearMap.proj (u n))).comp
      (System.sections K hK).subtype) ?_, ?_⟩
  · intro x n
    obtain ⟨v, hv⟩ := ((K (max (u n) (u (n+1)))).mkQ_surjective.comp hf)
      (x.val (max (u n) (u (n+1))))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
      LinearMap.proj_apply]
    rw [ele350_residue_of_le x (le_max_left _ _) hv.symm,
      ele350_residue_of_le x (le_max_right _ _) hv.symm, hp, hp, Submodule.factor_mk]
  · intro n x v hv
    exact (congrArg (p n) hv).trans (hp n v)

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. Clause c2 of (A.3.3.9) identifies
the weighted layer with the fixed-precision limit of the realized module. Each
target residue is computed from any lift at a sufficiently fine source level,
and this property uniquely determines the equivalence. -/
theorem layer_equiv_canonical (hr : U.RegularEquations) (m : ℕ+) :
    let T := System.sections (fun n ↦ U.level m (n+1))
      (fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle))
    ∃! e : U.layer m ≃ₗ[A] T, ∀ n : ℕ, ∃ N : ℕ, ∀ (x : U.layer m) (v : V),
      x.val N = (U.weightedLevel m (N+1) (N+1)).mkQ v →
        (e x).val n = (U.level m (n+1)).mkQ (U.realize v) := by
  intro T
  let K := fun n : ℕ ↦ U.weightedLevel m (n+1) (n+1)
  let L := fun n : ℕ ↦ U.level m (n+1)
  have hL : Antitone L := fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle)
  obtain ⟨hFG, hGF⟩ := U.weighted_cofinal m
  have hforward (n : ℕ) : ∃ N, K N ≤ (L n).comap U.realize := by
    obtain ⟨ℓ, k, hk⟩ := hGF n.succPNat
    let N : ℕ := max ℓ k
    have hℓ : (ℓ : ℕ) ≤ N+1 := (le_max_left _ _).trans (Nat.le_succ _)
    have hkN : (k : ℕ) ≤ N+1 := (le_max_right _ _).trans (Nat.le_succ _)
    have hw : U.weighted m (N+1) ≤ U.weighted m k := by
      rw [weighted, weighted]
      exact sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _
        (Finsupp.supported_mono fun _ hν ↦ (Nat.sub_le_sub_right hkN j.val).trans hν)) _
    obtain ⟨a, ha⟩ := Nat.cast_dvd_cast (α := A) (Nat.factorial_dvd_factorial hℓ)
    refine ⟨N, ?_⟩
    dsimp only [K, L, weightedLevel]
    rw [ele350_level_comap U hr m, ha, mul_smul]
    exact sup_le_sup_right ((sup_le_sup_left
      (smul_mono_right _ ((Submodule.smul_le_self_of_tower _ _).trans hw)) _).trans hk) _
  have hback (n : ℕ) : ∃ N, (L N).comap U.realize ≤ K n := by
    obtain ⟨k, hk⟩ := hFG n.succPNat n.succPNat
    refine ⟨(k : ℕ), ?_⟩
    dsimp only [K, L, weightedLevel]
    exact (Submodule.comap_mono (U.level_anti le_rfl (Nat.le_succ _))).trans
      (by rw [ele350_level_comap U hr m]; exact sup_le_sup_right hk _)
  choose u hu using hforward
  choose w hw using hback
  obtain ⟨p, hp⟩ := ele350_sections_map (U.weightedLevel_anti m) hL LinearMap.id U.realize
    Function.surjective_id u (by simpa only [Submodule.comap_id] using hu)
  obtain ⟨q, hq⟩ := ele350_sections_map hL (U.weightedLevel_anti m) U.realize LinearMap.id
    (ele337_realize_surjective U) w (by simpa only [Submodule.comap_id] using hw)
  have hleft : Function.LeftInverse q p := by
    intro x
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := (K (max n (u (w n)))).mkQ_surjective (x.val (max n (u (w n))))
    exact (hq n (p x) v (hp (w n) x v
      (ele350_residue_of_le x (le_max_right _ _) hv.symm))).trans
        (ele350_residue_of_le x (le_max_left _ _) hv.symm).symm
  have hright : Function.RightInverse q p := by
    intro y
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := ((L (max n (w (u n)))).mkQ_surjective.comp (ele337_realize_surjective U))
      (y.val (max n (w (u n))))
    exact (hp n (q y) v (hq (u n) y v
      (ele350_residue_of_le y (le_max_right _ _) hv.symm))).trans
        (ele350_residue_of_le y (le_max_left _ _) hv.symm).symm
  let e : U.layer m ≃ₗ[A] T := LinearEquiv.ofLinearMap p q
    (LinearMap.ext hright) (LinearMap.ext hleft)
  refine ⟨e, fun n ↦ ⟨u n, hp n⟩, ?_⟩
  intro e' he'
  refine LinearEquiv.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨N, hN⟩ := he' n
  obtain ⟨v, hv⟩ := (K (max N (u n))).mkQ_surjective (x.val (max N (u n)))
  exact (hN x v (ele350_residue_of_le x (le_max_left _ _) hv.symm)).trans
    (hp n x v (ele350_residue_of_le x (le_max_right _ _) hv.symm)).symm

end Masullo.ADI.Presentation
