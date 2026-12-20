module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Bar
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Scalars_Imports

/-! # Extension of scalars on intrinsic bar terms

Complete Theorem I.2.3.3.1, pp. 65–66. Étale base change of differentials
and base change of symmetric algebras give a termwise tensor comparison.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.IntrinsicBar
open CategoryTheory AlgebraicTopology HomologicalComplex
open scoped TensorProduct Simplicial
attribute [local instance high] Ring.toIntAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Differentials
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

@[expose] def omegaMap (f : R →ₐ[k] S) : Ω[R⁄k] →ₛₗ[f.toRingHom] Ω[S⁄k] := by
  letI : Algebra R S := (f).toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let g := KaehlerDifferential.map k k R S
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a x => (g.map_smul a x).trans (IsScalarTower.algebraMap_smul S a _).symm }

theorem omegaMap_D (f : R →ₐ[k] S) (x : R) :
    omegaMap f (KaehlerDifferential.D k R x) = KaehlerDifferential.D k S (f x) := by
  let : Algebra R S := (f).toRingHom.toAlgebra
  let : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact KaehlerDifferential.map_D k k R S x

variable {T : Type} [CommRing T] [Algebra k T]

/-- Functoriality of the semilinear map of differentials, checked on universal derivations. -/
theorem omegaMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (x : Ω[R⁄k]) :
    omegaMap g (omegaMap f x) = omegaMap (g.comp f) x := by
  have hx : x ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    rw [omegaMap_D, omegaMap_D, omegaMap_D, AlgHom.comp_apply]
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy ex ey => rw [map_add, map_add, map_add, ex, ey]
  | smul r x hx ex => rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, ex]; rfl

/-- Functoriality of the entire symmetric algebra, including in positive characteristic. -/
theorem map_omega_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (j : ℕ)
    (x : SymmetricAlgebra R (Fin j →₀ Ω[R⁄k])) :
    map (omegaMap g) j (map (omegaMap f) j x) = map (omegaMap (g.comp f)) j x := by
  suffices (map (omegaMap g) j).comp (map (omegaMap f) j) =
    map (omegaMap (g.comp f)) j from DFunLike.congr_fun this x
  apply SymmetricAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, map, SymmetricAlgebra.mapₛₗ_algebraMap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
  · intro z
    simp only [RingHom.comp_apply, map, SymmetricAlgebra.mapₛₗ_ι]
    congr 1
    ext i
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, omegaMap_comp]

end Differentials

section Rings
variable (k : Type) [CommRing k]
variable {A B : Type} [CommRing A] [CommRing B]
@[expose] def ringMap (f : A →+* B) : (k ⊗[ℤ] A) →ₐ[k] (k ⊗[ℤ] B) :=
  Algebra.TensorProduct.map (AlgHom.id k k) f.toIntAlgHom

theorem ringMap_tmul (f : A →+* B) (c : k) (a : A) :
    ringMap k f (c ⊗ₜ[ℤ] a) = c ⊗ₜ[ℤ] f a := by rfl

variable {C : Type} [CommRing C]

theorem ringMap_comp (f : A →+* B) (g : B →+* C) :
    (ringMap k g).comp (ringMap k f) = ringMap k (g.comp f) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c a => simp only [AlgHom.comp_apply, ringMap_tmul, RingHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Rings

section BaseChange
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra A B]
local notation "KA" => (k ⊗[ℤ] A)
local notation "KB" => (k ⊗[ℤ] B)
local notation "ΩA" => Ω[KA⁄k]
local notation "ΩB" => Ω[KB⁄k]
local notation "FA[" j "]" => SymmetricAlgebra KA (Fin j →₀ ΩA)
local notation "FB[" j "]" => SymmetricAlgebra KB (Fin j →₀ ΩB)
local notation "f" => (ringMap k (algebraMap A B))

private local instance tensorAlgebra : Algebra KA KB := (f).toRingHom.toAlgebra
private local instance algebraA : Algebra A KB := Algebra.restrictScalars A B KB

private local instance towerK : IsScalarTower k KA KB :=
  IsScalarTower.of_algebraMap_eq fun c => ((f).commutes c).symm
private local instance towerA : IsScalarTower A KA KB := IsScalarTower.of_algebraMap_eq fun a => by
  change (1 : k) ⊗ₜ[ℤ] algebraMap A B a = f (1 ⊗ₜ[ℤ] a)
  rw [ringMap_tmul]

private local instance towerAB : IsScalarTower A B KB := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance towerZ : IsScalarTower ℤ KA KB :=
  IsScalarTower.of_algebraMap_eq fun c =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℤ KB)
      ((algebraMap KA KB).comp (algebraMap ℤ KA))) c

private theorem tensor_pushout : Algebra.IsPushout A B KA KB := by
  have : Algebra.IsPushout ℤ A k KA := TensorProduct.isPushout' (R := ℤ) (S := k) (T := A)
  exact (Algebra.IsPushout.comp_iff (T := B) (T' := KB) ℤ A k KA).mp (TensorProduct.isPushout' (R := ℤ) (S := k) (T := B))

/-- Paper: Complete Theorem I.2.3.3.1 (proof), pp. 65–66. Every term of the
intrinsic tangent nerve over an étale algebra is the extension of the
corresponding term over the base, by the canonical differential map. -/
theorem relative_baseChange (h : (algebraMap A B).Etale) (j : ℕ) :
    ∃ E : B ⊗[A] FA[j] ≃ₗ[B] FB[j],
      ∀ b : B, ∀ x : FA[j], E (b ⊗ₜ[A] x) = b • map (omegaMap f) j x := by
  have : Algebra.IsPushout A B KA KB := tensor_pushout
  have h' : (algebraMap KA KB).Etale :=
    RingHom.Etale.isStableUnderBaseChange A B KA KB h
  have : Algebra.Etale KA KB := RingHom.etale_algebraMap.mp h'
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k KA KB
  let q := Algebra.IsPushout.cancelBaseChange A B KA KB FA[j]
  let E := q.symm.trans ((baseEquiv e j).toLinearEquiv.restrictScalars B)
  refine ⟨E, fun b x => ?_⟩
  have hv (v : ΩA) : e (1 ⊗ₜ[KA] v) = omegaMap f v := by
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul]
    rfl
  change baseEquiv e j (q.symm (b ⊗ₜ[A] x)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, baseEquiv_tmul e (omegaMap f) hv,
    IsScalarTower.algebraMap_smul]
end BaseChange

end Masullo.ADII.Hab.IntrinsicBar
