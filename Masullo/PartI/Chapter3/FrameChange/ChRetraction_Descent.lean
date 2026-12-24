module

public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Linear
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Descent_Imports

/-!
# Descent of finite projectivity over a split complete cover

Complete I.3.5.6.2, pp. 110–111. A finite frame upstairs yields a split
presentation of the fibre downstairs. Only then do we lift the projector,
so the downstairs module can initially be merely derived complete.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open TensorProduct TauCeti Masullo.Foundations.PrismaticSite

variable {A E M : Type} [CommRing A] [CommRing E] [Algebra A E]
  [AddCommGroup M] [Module A M] {I : Ideal A}

local notation "Q(" I "," M ")" => M ⧸ (I • (⊤ : Submodule A M))
local notation "IE" => Ideal.map (algebraMap A E) I

section Projection

/-- Project the first factor using the coefficient at zero. -/
def contract (r : E →ₗ[A] A) (M : Type) [AddCommGroup M] [Module A M] :
    E ⊗[A] M →ₗ[A] M := (TensorProduct.lid A M).toLinearMap ∘ₗ r.rTensor M

theorem contract_tmul (r : E →ₗ[A] A) (a : E) (x : M) :
    contract r M (a ⊗ₜ[A] x) = r a • x := by
  rw [contract, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, lid_tmul]

private def reducedDual (I : Ideal A) (f : M →ₗ[A] A) : Q(I,M) →ₗ[A ⧸ I] A ⧸ I :=
  have : IsScalarTower A (A ⧸ I) Q(I,M) :=
    (Module.isTorsionBySet_quotient_ideal_smul M I).isScalarTower
  LinearMap.extendScalarsOfSurjective (R := A) Ideal.Quotient.mk_surjective
    (Submodule.mapQ _ I f (by
      have h := Submodule.smul_top_le_comap_smul_top I f
      rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h))

/-- The coefficient projection at the first precision is defined even for
a derived complete module which has not yet been shown separated. -/
def fibreProjection (I : Ideal A) (r : E →ₗ[A] A) (M : Type) [AddCommGroup M] [Module A M] :
    AdicCompletion (I.map (algebraMap A E)) (E ⊗[A] M) →ₗ[A] Q(I,M) :=
  let J := I.map (algebraMap A E)
  let P := E ⊗[A] M
  let g : P →ₗ[A] Q(I,M) := (I • (⊤ : Submodule A M)).mkQ ∘ₗ contract r M
  let L := J ^ 1 • (⊤ : Submodule E P)
  let π := (L.restrictScalars A).liftQ g (by
    dsimp only [L, J]
    rw [pow_one, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_top_le_comap_smul_top I (contract r M) hx))
  π ∘ₗ (AdicCompletion.eval J P 1).restrictScalars A

theorem fibreProjection_tmul (r : E →ₗ[A] A) (a : E) (x : M) :
    fibreProjection I r M (AdicCompletion.of IE _ (a ⊗ₜ[A] x)) =
      Submodule.Quotient.mk (r a • x) := by
  rw [← contract_tmul r a x]
  rfl

end Projection

section Descent

variable {N : Type} [AddCommGroup N] [Module E N] [Module A N] [IsScalarTower A E N]

private theorem frame_of_span [Module.Finite E N] [Module.Projective E N] (i : M →ₗ[A] N)
    (hs : Submodule.span E (Set.range i) = ⊤) :
    ∃ (s : Finset N) (v : s → M) (w : s → Module.Dual E N),
      ∀ y : N, ∑ j, w j y • i (v j) = y := by
  classical
  have fg : (Submodule.span E (Set.range i)).FG := by rw [hs]; exact Module.Finite.fg_top
  obtain ⟨s, hx, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose v hv using fun j : s => hx j.property
  let u : s → N := fun j => i (v j)
  have hr : LinearMap.range (Fintype.linearCombination E u) = ⊤ := by
    have hu : u = Subtype.val := funext hv
    rw [Fintype.range_linearCombination, hu, Subtype.range_coe, ← he, hs]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hr
  exact ⟨s, v, fun j => (LinearMap.proj j).comp g, fun y => DFunLike.congr_fun hg y⟩

private theorem finite_projective_fibre [Module.Finite E N] [Module.Projective E N]
    (r : E →ₗ[A] A) (hr : r 1 = 1) (i : M →ₗ[A] N) (hs : Submodule.span E (Set.range i) = ⊤)
    (π : N →ₗ[A] Q(I,M)) (hπ : ∀ a x, π (a • i x) = Submodule.Quotient.mk (r a • x)) :
    Module.Finite (A ⧸ I) Q(I,M) ∧ Module.Projective (A ⧸ I) Q(I,M) := by
  obtain ⟨s, v, w, hw⟩ := frame_of_span i hs
  let z (j : s) := reducedDual I (r ∘ₗ (w j).restrictScalars A ∘ₗ i)
  let u := LinearMap.pi z
  let g := Fintype.linearCombination (A ⧸ I) (fun j => (I • (⊤ : Submodule A M)).mkQ (v j))
  have he (x : Q(I,M)) : g (u x) = x := by
    obtain ⟨m, rfl⟩ := (I • (⊤ : Submodule A M)).mkQ_surjective x
    have hc := congrArg π (hw (i m))
    have hm := hπ 1 m
    rw [one_smul, hr, one_smul] at hm
    rw [map_sum, hm] at hc
    refine Eq.trans (b := ∑ j, π (w j (i m) • i (v j))) ?_ hc
    apply Finset.sum_congr rfl
    intro j _
    rw [hπ]
    rfl
  exact ⟨Module.Finite.of_surjective g (fun x => ⟨u x, he x⟩),
    Module.Projective.of_split u g (LinearMap.ext he)⟩

/-- Paper: Complete I.3.5.6.2, p. 111. Finite-projective descent from a
generating map with the coefficient formula on the first fibre. -/
theorem descend_of_frame [IsAdicComplete I A] (hI : I.FG)
    (hM : IsDerivedComplete I M) (hf : IsCompletelyFlatModule A I (ModuleCat.of A M))
    [Module.Finite E N] [Module.Projective E N] (r : E →ₗ[A] A) (hr : r 1 = 1)
    (i : M →ₗ[A] N) (hs : Submodule.span E (Set.range i) = ⊤)
    (π : N →ₗ[A] Q(I,M)) (hπ : ∀ a x, π (a • i x) = Submodule.Quotient.mk (r a • x)) :
    Module.Finite A M ∧ Module.Projective A M := by
  obtain ⟨_, _⟩ := finite_projective_fibre r hr i hs π hπ
  exact finite_projective_of_isCompletelyFlatModule hI hM hf.1

end Descent

/-- Paper: Complete I.3.5.6.2, p. 111. Finite projectivity descends from
the completed extension of a derived complete, completely flat module.
At the first precision only the ordinary tensor and the coefficient
projection are needed. -/
theorem finite_projective_descent [IsAdicComplete I A] [IsAdicComplete IE E]
    (hI : I.FG) (r : E →ₗ[A] A) (hr : r 1 = 1)
    (hM : IsDerivedComplete I M) (hf : IsCompletelyFlatModule A I (ModuleCat.of A M))
    [Module.Finite E (AdicCompletion IE (E ⊗[A] M))]
    [Module.Projective E (AdicCompletion IE (E ⊗[A] M))] :
    Module.Finite A M ∧ Module.Projective A M := by
  let j := AdicCompletion.of IE (E ⊗[A] M)
  let i := j.restrictScalars A ∘ₗ TensorProduct.mk A E M 1
  refine descend_of_frame hI hM hf r hr i ?_ (fibreProjection I r M) ?_
  · apply TaylorCrystal.span_top_of_mod IE (IsAdicComplete.le_jacobson IE)
    intro z
    obtain ⟨x, hx⟩ := approximate (Ideal.FG.map hI (algebraMap A E)) z 1
    rw [pow_one] at hx
    refine ⟨j x, ?_, hx⟩
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      have he : a • i m = j (a ⊗ₜ[A] m) := by
        change a • j (1 ⊗ₜ[A] m) = _
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← he]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨m, rfl⟩)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · intro a m
    change fibreProjection I r M (a • j (1 ⊗ₜ[A] m)) = _
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact fibreProjection_tmul r a m

section Effective

variable {N : Type} [AddCommGroup N] [Module E N] [Module A N] [IsScalarTower A E N]

local notation "H(" N ")" => AdicCompletion I (E ⊗[A] N)

/-- The unit into the completed scalar extension. -/
def insertOne (I : Ideal A) (E N : Type) [CommRing E] [Algebra A E] [AddCommGroup N]
    [Module A N] : N →ₗ[A] AdicCompletion I (E ⊗[A] N) :=
  AdicCompletion.of I _ ∘ₗ TensorProduct.mk A E N 1

theorem insertOne_apply (y : N) :
    insertOne I E N y = AdicCompletion.of I _ ((1 : E) ⊗ₜ[A] y) := by rfl

/-- Paper: Ch Theorem 1.3.3, pp. 6–8. Completed descent data in coaction
form. The coaction is linear on the first factor, has counit the action,
and satisfies the triple compatibility obtained by inserting one. -/
structure CompletedDatum (I : Ideal A) (E N : Type) [CommRing E] [Algebra A E]
    [AddCommGroup N] [Module E N] [Module A N] [IsScalarTower A E N] [IsAdicComplete I N] where
  coact : N →ₗ[A] AdicCompletion I (E ⊗[A] N)
  scalar : ∀ (a : E) (y : N), coact (a • y) =
    AdicCompletion.map I ((Algebra.lsmul A A E a).rTensor N) (coact y)
  counit : ∀ y, extend I ((LinearMap.id : N →ₗ[A] N).liftBaseChange E |>.restrictScalars A)
    (coact y) = y
  cocycle : ∀ y, AdicCompletion.map I (coact.lTensor E) (coact y) =
    AdicCompletion.map I ((insertOne I E N).lTensor E) (coact y)

namespace CompletedDatum

variable [IsAdicComplete I N] (δ : CompletedDatum I E N) (r : E →ₗ[A] A)

/-- The equalizer of the two restrictions to the completed double overlap. -/
@[expose] def fixed : Submodule A N := (δ.coact - insertOne I E N).ker

theorem mem_fixed (x : N) : x ∈ δ.fixed ↔ δ.coact x = insertOne I E N x := by
  rw [fixed, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

private def proj : N →ₗ[A] N := extend I (contract r N) ∘ₗ δ.coact

private theorem coact_smul (a : E) (x : δ.fixed) :
    δ.coact (a • (x : N)) = AdicCompletion.of I _ (a ⊗ₜ[A] (x : N)) := by
  rw [δ.scalar, (δ.mem_fixed _).mp x.property]
  change AdicCompletion.map I _ (AdicCompletion.of I _ (1 ⊗ₜ[A] (x : N))) = _
  simp only [AdicCompletion.map_of, LinearMap.rTensor_tmul, Algebra.lsmul_coe, smul_eq_mul, mul_one]

private theorem proj_smul (a : E) (x : δ.fixed) :
    δ.proj r (a • (x : N)) = r a • (x : N) := by
  rw [proj, LinearMap.comp_apply, δ.coact_smul, extend_of, contract_tmul]

private theorem contract_natural (hI : I.FG) (f : N →ₗ[A] H(N)) (z : H(N)) :
    letI := AdicCompletion.isAdicComplete (M := E ⊗[A] N) hI
    extend I (contract r H(N)) (AdicCompletion.map I (f.lTensor E) z) =
      f (extend I (contract r N) z) := by
  have := AdicCompletion.isAdicComplete (M := E ⊗[A] N) hI
  suffices extend I (contract r H(N)) ∘ₗ
      (AdicCompletion.map I (f.lTensor E)).restrictScalars A =
      f ∘ₗ extend I (contract r N) from DFunLike.congr_fun this z
  refine completion_ext hI fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of, extend_of]
  induction x using TensorProduct.inductionOn with
  | tmul a n => rw [LinearMap.lTensor_tmul, contract_tmul, contract_tmul, map_smul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem proj_fixed (hI : I.FG) (y : N) : δ.proj r y ∈ δ.fixed := by
  rw [δ.mem_fixed, proj, LinearMap.comp_apply, ← contract_natural r hI, δ.cocycle,
    contract_natural r hI]

private def action : E ⊗[A] N →ₗ[A] N :=
  ((LinearMap.id : N →ₗ[A] N).liftBaseChange E).restrictScalars A

private theorem action_tmul (a : E) (y : N) : action (a ⊗ₜ[A] y) = a • y := by rfl

-- Contracting the middle vertex of the triple gives a generating set.
private theorem middle (hI : I.FG) (f : N →ₗ[A] H(N)) (z : H(N)) :
    extend I (action ∘ₗ (extend I (contract r N)).lTensor E)
      (AdicCompletion.map I (f.lTensor E) z) =
    extend I (action ∘ₗ (extend I (contract r N) ∘ₗ f).lTensor E) z := by
  suffices extend I (action ∘ₗ (extend I (contract r N)).lTensor E) ∘ₗ
      (AdicCompletion.map I (f.lTensor E)).restrictScalars A =
      extend I (action ∘ₗ (extend I (contract r N) ∘ₗ f).lTensor E)
    from DFunLike.congr_fun this z
  refine completion_ext hI fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AdicCompletion.map_of,
    extend_of, LinearMap.lTensor_comp]

private theorem reconstruct (hI : I.FG) (hr : r 1 = 1) (y : N) :
    extend I (action ∘ₗ (δ.proj r).lTensor E) (δ.coact y) = y := by
  have hu : extend I (contract r N) ∘ₗ insertOne I E N = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change extend I (contract r N) (AdicCompletion.of I _ (1 ⊗ₜ[A] x)) = x
    rw [extend_of, contract_tmul, hr, one_smul]
  rw [proj, ← middle r hI, δ.cocycle, middle r hI, hu, LinearMap.lTensor_id, LinearMap.comp_id]
  exact δ.counit y

theorem fixed_span [Module.Finite E N] [IsAdicComplete IE E] (hI : I.FG) (hr : r 1 = 1) :
    Submodule.span E (Set.range δ.fixed.subtype) = ⊤ := by
  apply TaylorCrystal.span_top_of_mod IE (IsAdicComplete.le_jacobson IE)
  intro y
  obtain ⟨z, hz⟩ := approximate hI (δ.coact y) 1
  rw [pow_one] at hz
  let g := action ∘ₗ (δ.proj r).lTensor E
  have hm := Submodule.smul_top_le_comap_smul_top I (extend I g) hz
  rw [Submodule.mem_comap, map_sub, extend_of, show extend I g (δ.coact y) = y from
    δ.reconstruct r hI hr y] at hm
  refine ⟨g z, ?_, ?_⟩
  · clear hm hz
    induction z using TensorProduct.inductionOn with
    | tmul a n =>
      rw [show g _ = _ from LinearMap.comp_apply _ _ (a ⊗ₜ[A] n),
        LinearMap.lTensor_tmul, action_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨_, δ.proj_fixed r hI n⟩, rfl⟩)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [← Submodule.restrictScalars_mem A, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
    exact hm

private theorem fixed_finite [Module.Finite E N] [Module.Projective E N] [IsAdicComplete IE E]
    (hI : I.FG) (hr : r 1 = 1) :
    Module.Finite A δ.fixed ∧ Module.Projective A δ.fixed := by
  obtain ⟨s, v, w, hw⟩ := frame_of_span δ.fixed.subtype (δ.fixed_span r hI hr)
  let z := LinearMap.pi (fun j => r ∘ₗ (w j).restrictScalars A ∘ₗ δ.fixed.subtype)
  let g := Fintype.linearCombination A v
  have he (x : δ.fixed) : g (z x) = x := by
    apply Subtype.ext
    have ht := congrArg (δ.proj r) (hw x)
    have hx := δ.proj_smul r 1 x
    rw [one_smul, hr, one_smul] at hx
    rw [map_sum, hx] at ht
    change (∑ j, r (w j x) • v j : δ.fixed).val = _
    rw [Submodule.coe_sum]
    exact (Finset.sum_congr rfl fun j _ => (δ.proj_smul r (w j x) (v j)).symm).trans ht
  exact ⟨Module.Finite.of_surjective g (fun x => ⟨z x, he x⟩),
    Module.Projective.of_split z g (LinearMap.ext he)⟩

/-- Paper: Ch Theorem 1.3.3, pp. 6–8, applied to Complete I.3.5.6.2.
The actual equalizer is finite projective and scalar extension along
the inclusion of fixed vectors recovers the given module. -/
theorem effective [Module.Finite E N] [Module.Projective E N] [IsAdicComplete IE E]
    (hI : I.FG) (hr : r 1 = 1) :
    Module.Finite A δ.fixed ∧ Module.Projective A δ.fixed ∧ IsBaseChange E δ.fixed.subtype := by
  obtain ⟨hfin, hproj⟩ := δ.fixed_finite r hI hr
  refine ⟨hfin, hproj, ?_⟩
  have : IsAdicComplete I (E ⊗[A] δ.fixed) :=
    (IsAdicComplete.map_algebraMap_iff (S := E) _ _).mp
      (IsAdicComplete.of_finite_projective IE _)
  let π := (δ.proj r).codRestrict δ.fixed (δ.proj_fixed r hI)
  let u := extend I (π.lTensor E) ∘ₗ δ.coact
  let g := δ.fixed.subtype.liftBaseChange E
  change Function.Bijective g
  refine ⟨Function.LeftInverse.injective (g := u) ?_, LinearMap.range_eq_top.mp ?_⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      have hx : π x = x := by
        have he := δ.proj_smul r 1 x
        rw [one_smul, hr, one_smul] at he
        exact Subtype.ext he
      change extend I (π.lTensor E) (δ.coact (a • (x : N))) = _
      rw [δ.coact_smul, extend_of, LinearMap.lTensor_tmul, hx]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  · rw [LinearMap.range_liftBaseChange]
    exact δ.fixed_span r hI hr

end CompletedDatum
end Effective

end Masullo.ADII.Scholze.PComplete.ChRetraction
