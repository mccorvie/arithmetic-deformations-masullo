module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Tangent
public import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Bar_Imports

/-! # Intrinsic additive bar complex

Complete Theorem I.2.3.3.1, pp. 65–66. The degree-one generators are the
cotangent vectors at each vertex relative to the initial vertex. This
description works in finite characteristic and under extension of scalars.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.IntrinsicBar
open CategoryTheory AlgebraicTopology HomologicalComplex
open scoped Simplicial TensorProduct

section Bar
variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

local notation "C[" n "]" => (Fin n →₀ M)
local notation "O[" n "]" => SymmetricAlgebra R C[n]

/-- The vertex at zero is the origin for the linear coordinates on the additive bar nerve. -/
@[expose] def vertex {n : ℕ} (a : Fin (n+1)) : M →ₗ[R] C[n] :=
  Fin.cases 0 (fun j => Finsupp.lsingle j) a

theorem vertex_zero (n : ℕ) (x : M) : vertex (R := R) M (0 : Fin (n+1)) x = 0 := by rfl

theorem vertex_succ {n : ℕ} (j : Fin n) (x : M) :
    vertex (R := R) M j.succ x = Finsupp.single j x := by rfl

@[expose] def linearSubst {n l : ℕ} (a : Fin (n+1) → Fin (l+1)) : C[n] →ₗ[R] C[l] :=
  Finsupp.lsum R (fun j => vertex (R := R) M (a j.succ) - vertex (R := R) M (a 0))

theorem linearSubst_vertex {n l : ℕ} (a : Fin (n+1) → Fin (l+1)) (j : Fin (n+1)) (x : M) :
    linearSubst (R := R) M a (vertex (R := R) M j x) = vertex (R := R) M (a j) x - vertex (R := R) M (a 0) x := by
  cases j using Fin.cases with
  | zero => rw [vertex_zero, map_zero, sub_self]
  | succ j => rw [vertex_succ, linearSubst, Finsupp.lsum_single, LinearMap.sub_apply]

theorem linearSubst_comp {n l k : ℕ} (a : Fin (n+1) → Fin (l+1)) (b : Fin (l+1) → Fin (k+1)) :
    (linearSubst (R := R) M b).comp (linearSubst (R := R) M a) = linearSubst (R := R) M (b ∘ a) := by
  apply Finsupp.lhom_ext
  intro j x
  rw [← vertex_succ (R := R) M, LinearMap.comp_apply, linearSubst_vertex, map_sub,
    linearSubst_vertex, linearSubst_vertex, linearSubst_vertex]
  simp only [Function.comp_apply, sub_sub_sub_cancel_right]

theorem linearSubst_id (n : ℕ) :
    linearSubst (R := R) M (id : Fin (n+1) → _) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro j x
  rw [← vertex_succ (R := R) M, linearSubst_vertex, id_eq, id_eq, vertex_zero, sub_zero, LinearMap.id_apply]

@[expose] def symMap {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp f)

theorem symMap_ι {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x : M) :
    symMap M f (SymmetricAlgebra.ι R M x) = SymmetricAlgebra.ι R N (f x) :=
  SymmetricAlgebra.lift_ι_apply _ _

theorem symMap_id : symMap M (LinearMap.id : M →ₗ[R] M) = AlgHom.id R _ := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  exact symMap_ι M LinearMap.id x

theorem symMap_comp {N P : Type} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (symMap N g).comp (symMap M f) = symMap M (g.comp f) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change symMap N g (symMap M f (SymmetricAlgebra.ι R M x)) = _
  rw [symMap_ι, symMap_ι]
  exact (symMap_ι M (g.comp f) x).symm

@[expose] def symEquiv {N : Type} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R N :=
  AlgEquiv.ofAlgHom (symMap M e.toLinearMap) (symMap N e.symm.toLinearMap)
    (by rw [symMap_comp, LinearEquiv.comp_symm, symMap_id])
    (by rw [symMap_comp, LinearEquiv.symm_comp, symMap_id])

@[expose] def modules : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R O[n.len]
  map f := ModuleCat.ofHom (symMap _ (linearSubst (R := R) M f.toOrderHom)).toLinearMap
  map_id n := by
    apply ModuleCat.hom_ext
    change (symMap _ (linearSubst (R := R) M id)).toLinearMap = LinearMap.id
    rw [linearSubst_id, symMap_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    change (symMap _ (linearSubst (R := R) M (g.toOrderHom ∘ f.toOrderHom))).toLinearMap =
      ((symMap _ (linearSubst (R := R) M g.toOrderHom)).comp (symMap _ (linearSubst (R := R) M f.toOrderHom))).toLinearMap
    rw [symMap_comp, linearSubst_comp]

end Bar

section Base
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} (u : M →ₛₗ[φ] N)
local notation "Γ[" n "]" => (Fin n →₀ M)
local notation "Λ[" n "]" => (Fin n →₀ N)

theorem mapRange_vertex {n : ℕ} (a : Fin (n+1)) (x : M) :
    Finsupp.mapRange.linearMap u (vertex (R := R) M a x) = vertex (R := S) N a (u x) := by
  cases a using Fin.cases with
  | zero => rw [vertex_zero, map_zero, vertex_zero]
  | succ a => simp only [vertex_succ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

theorem mapRange_subst {n l : ℕ} (a : Fin (n+1) → Fin (l+1)) (x : Γ[n]) :
    Finsupp.mapRange.linearMap u (linearSubst (R := R) M a x) =
      linearSubst (R := S) N a (Finsupp.mapRange.linearMap u x) := by
  suffices (Finsupp.mapRange.linearMap u).comp (linearSubst (R := R) M a) =
    (linearSubst (R := S) N a).comp (Finsupp.mapRange.linearMap u) from LinearMap.congr_fun this x
  apply Finsupp.lhom_ext
  intro j y
  simp only [LinearMap.comp_apply]
  rw [← vertex_succ (R := R) M, linearSubst_vertex, map_sub, mapRange_vertex, mapRange_vertex,
    mapRange_vertex, linearSubst_vertex]

@[expose] def map (n : ℕ) : SymmetricAlgebra R Γ[n] →+* SymmetricAlgebra S Λ[n] :=
  SymmetricAlgebra.mapₛₗ φ (Finsupp.mapRange.linearMap u)

theorem map_subst {n l : ℕ} (a : Fin (n+1) → Fin (l+1)) (x : SymmetricAlgebra R Γ[n]) :
    map u l (symMap _ (linearSubst (R := R) M a) x) = symMap _ (linearSubst (R := S) N a) (map u n x) := by
  suffices (map u l).comp (symMap _ (linearSubst (R := R) M a)).toRingHom =
    (symMap _ (linearSubst (R := S) N a)).toRingHom.comp (map u n) from DFunLike.congr_fun this x
  apply SymmetricAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      map, SymmetricAlgebra.mapₛₗ_algebraMap]
  · intro z
    change map u l (symMap _ (linearSubst (R := R) M a) (SymmetricAlgebra.ι R _ z)) =
      symMap _ (linearSubst (R := S) N a) (map u n (SymmetricAlgebra.ι R _ z))
    rw [symMap_ι, map, SymmetricAlgebra.mapₛₗ_ι, map, SymmetricAlgebra.mapₛₗ_ι, symMap_ι,
      mapRange_subst]

section Tensor
variable [Algebra R S] (e : S ⊗[R] M ≃ₗ[S] N)

@[expose] def coordEquiv (n : ℕ) : S ⊗[R] Γ[n] ≃ₗ[S] Λ[n] :=
  (TensorProduct.finsuppRight R S S M (Fin n)).trans (Finsupp.mapRange.linearEquiv e)

theorem coordEquiv_tmul (n : ℕ) (s : S) (x : Γ[n]) (j : Fin n) :
    coordEquiv e n (s ⊗ₜ[R] x) j = e (s ⊗ₜ[R] x j) := by
  simp only [coordEquiv, LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_apply,
    Finsupp.mapRange_apply, TensorProduct.finsuppRight_apply_tmul_apply]

@[expose] def baseEquiv (n : ℕ) : S ⊗[R] SymmetricAlgebra R Γ[n] ≃ₐ[S] SymmetricAlgebra S Λ[n] :=
  (SymmetricAlgebra.symmetricAlgebraBaseChange R S Γ[n]).symm.trans (symEquiv _ (coordEquiv e n))

theorem baseEquiv_ι (n : ℕ) (x : Γ[n]) :
    baseEquiv e n (1 ⊗ₜ[R] SymmetricAlgebra.ι R _ x) =
      SymmetricAlgebra.ι S _ (coordEquiv e n (1 ⊗ₜ[R] x)) := by
  rw [baseEquiv, AlgEquiv.trans_apply, SymmetricAlgebra.symmetricAlgebraBaseChange_symm_tmul_ι]
  exact symMap_ι _ _ _

theorem baseEquiv_one_tmul (v : M →ₛₗ[algebraMap R S] N)
    (hv : ∀ m, e (1 ⊗ₜ[R] m) = v m) (n : ℕ) (x : SymmetricAlgebra R Γ[n]) :
    baseEquiv e n (1 ⊗ₜ[R] x) = map v n x := by
  suffices (baseEquiv e n).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom = map v n from
    DFunLike.congr_fun this x
  apply SymmetricAlgebra.ringHom_ext
  · intro r
    change baseEquiv e n (1 ⊗ₜ[R] algebraMap R _ r) = map v n (algebraMap R _ r)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    change baseEquiv e n (algebraMap S _ (algebraMap R S r)) = _
    rw [AlgEquiv.commutes, map, SymmetricAlgebra.mapₛₗ_algebraMap]
  · intro z
    change baseEquiv e n (1 ⊗ₜ[R] SymmetricAlgebra.ι R _ z) = map v n (SymmetricAlgebra.ι R _ z)
    rw [baseEquiv_ι, map, SymmetricAlgebra.mapₛₗ_ι]
    congr 1
    ext j
    rw [coordEquiv_tmul, hv, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

theorem baseEquiv_tmul (v : M →ₛₗ[algebraMap R S] N)
    (hv : ∀ m, e (1 ⊗ₜ[R] m) = v m) (n : ℕ) (s : S) (x : SymmetricAlgebra R Γ[n]) :
    baseEquiv e n (s ⊗ₜ[R] x) = s • map v n x := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, baseEquiv_one_tmul e v hv]
end Tensor
end Base

end Masullo.ADII.Hab.IntrinsicBar






namespace Masullo.ADII.Hab.IntrinsicBar
open CategoryTheory AlgebraicTopology HomologicalComplex
open TangentNerve (diagonal select select_mk reindex)
open scoped Simplicial

section Dual
variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
variable [Module.Finite R M] [Module.Projective R M]
local notation "T" => Module.Dual R M
local notation "d" => (LinearMap.id : T →ₗ[R] T)
local notation "Q[" n "]" => ((Fin ((n)+1) → T) ⧸ diagonal d n)

private def pointDifference (n : ℕ) : (Fin (n+1) → T) →ₗ[R] (Fin n → T) where
  toFun y j := y j.succ - y 0
  map_add' y z := by funext j; exact add_sub_add_comm _ _ _ _
  map_smul' a y := by funext j; exact (smul_sub a _ _).symm

private def pointMap (n : ℕ) : Q[n] →ₗ[R] (Fin n → T) :=
  (diagonal d n).liftQ (pointDifference M n) (by
    rintro _ ⟨a, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    exact sub_self a)

private theorem pointMap_mk (n : ℕ) (y : Fin (n+1) → T) (j : Fin n) :
    pointMap M n ((diagonal d n).mkQ y) j = y j.succ - y 0 := by rfl

private def pointEquiv (n : ℕ) : Q[n] ≃ₗ[R] (Fin n → T) :=
  LinearEquiv.ofBijective (pointMap M n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨y,rfl⟩ := (diagonal d n).mkQ_surjective z
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨y 0, ?_⟩
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have h := congrFun hz j
        rw [pointMap_mk] at h
        exact (sub_eq_zero.mp h).symm
    · intro y
      refine ⟨(diagonal d n).mkQ (Fin.cons 0 y), ?_⟩
      funext j
      rw [pointMap_mk, Fin.cons_succ, Fin.cons_zero, sub_zero])

def coordDual (n : ℕ) : (Fin n →₀ M) ≃ₗ[R] Module.Dual R Q[n] :=
  (Finsupp.linearEquivFunOnFinite R M (Fin n)).trans
    ((LinearEquiv.piCongrRight fun _ => Module.evalEquiv R M).trans
      ((Finsupp.lsum R).trans
        ((pointEquiv M n).trans (Finsupp.linearEquivFunOnFinite R T (Fin n)).symm).dualMap))

private theorem lsum_singleFamily {n : ℕ} (j : Fin n) (x : M) :
    Finsupp.lsum R (fun k : Fin n => Module.evalEquiv R M (Finsupp.single j x k)) =
      (Module.evalEquiv R M x).comp (Finsupp.lapply j) := by
  apply Finsupp.lhom_ext
  intro k z
  rw [Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lapply_apply]
  by_cases h : j = k
  · subst k
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne h,
      map_zero, LinearMap.zero_apply, map_zero]

theorem coordDual_single (n : ℕ) (j : Fin n) (x : M) (y : Fin (n+1) → T) :
    coordDual M n (Finsupp.single j x) ((diagonal d n).mkQ y) =
      (y j.succ - y 0) x := by
  change Finsupp.lsum R (fun k : Fin n => Module.evalEquiv R M (Finsupp.single j x k))
    ((Finsupp.linearEquivFunOnFinite R T (Fin n)).symm
      (pointEquiv M n ((diagonal d n).mkQ y))) = _
  rw [lsum_singleFamily, LinearMap.comp_apply, Finsupp.lapply_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]
  exact congrArg (fun z : T => z x) (pointMap_mk M n y j)

theorem coordDual_vertex (n : ℕ) (a : Fin (n+1)) (x : M) (y : Fin (n+1) → T) :
    coordDual M n (vertex (R := R) M a x) ((diagonal d n).mkQ y) =
      (y a - y 0) x := by
  cases a using Fin.cases with
  | zero =>
    rw [vertex_zero, map_zero, LinearMap.zero_apply, sub_self, LinearMap.zero_apply]
  | succ a => rw [vertex_succ, coordDual_single]

theorem coordDual_subst {n l : ℕ} (a : Fin (n+1) → Fin (l+1)) (w : Fin n →₀ M) :
    coordDual M l (linearSubst (R := R) M a w) =
      (select d a).dualMap (coordDual M n w) := by
  suffices (coordDual M l).toLinearMap.comp (linearSubst (R := R) M a) =
      (select d a).dualMap.comp (coordDual M n).toLinearMap from LinearMap.congr_fun this w
  apply Finsupp.lhom_ext
  intro j x
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (diagonal d l).mkQ_surjective z
  change coordDual M l (linearSubst (R := R) M a _) _ =
    coordDual M n (Finsupp.single j x) (select d a ((diagonal d l).mkQ y))
  rw [← vertex_succ (R := R) M, linearSubst_vertex, map_sub, LinearMap.sub_apply,
    coordDual_vertex, coordDual_vertex, select_mk, coordDual_vertex]
  simp only [Function.comp_apply, LinearMap.sub_apply, sub_sub_sub_cancel_right]

@[expose] def tangentIso : modules (R := R) M ≅ TangentNerve.integralModules d :=
  NatIso.ofComponents (fun n => (symEquiv _ (coordDual M n.len)).toLinearEquiv.toModuleIso) (by
    intro n l f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change symMap _ (coordDual M l.len).toLinearMap
      (symMap _ (linearSubst (R := R) M f.toOrderHom) x) =
        reindex d f.toOrderHom (symMap _ (coordDual M n.len).toLinearMap x)
    suffices (symMap _ (coordDual M l.len).toLinearMap).comp
        (symMap _ (linearSubst (R := R) M f.toOrderHom)) =
      (reindex d f.toOrderHom).comp (symMap _ (coordDual M n.len).toLinearMap) from
      DFunLike.congr_fun this x
    change _ = (symMap _ (select d f.toOrderHom).dualMap).comp _
    rw [symMap_comp, symMap_comp]
    congr 1
    exact LinearMap.ext (coordDual_subst M f.toOrderHom))

end Dual
end Masullo.ADII.Hab.IntrinsicBar
