module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Operations
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Signs

/-! # Unary, symmetric and substitution identities in homogeneous coordinates -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory HomologicalComplex Equiv
open Masullo.ADII.Higher BarrattEccles InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}} {r m : ℕ} {k : Fin r → ℕ}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "H" n:max => Homogeneous (DGOperad.obj (EInfinity.BE R) n)
local notation "V" A:max => Functor.obj (realization R) A
local notation "El" X:max => Element (R := R) X

open Element
local notation "dn" => ComplexShape.embeddingDownNat
variable (A : ChainAlgebra R)
local notation "X" => V A

section
private theorem right_unit {U : Ch} (x : El U) :
    (x.pair (Element.one R)).map (ρ_ U).hom = x := by
  rw [pair_eq x (Element.one R) (add_zero x.deg)]
  exact congrArg (Element.mk x.deg) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f U x.deg))
      (x.val ⊗ₜ[R] (1 : R))).trans (one_smul R x.val))

private theorem parameter_unit :
    parameter (R := R) (r := 1) ⟨0,(EInfinity.BE R).unit.f 0 (1 : R)⟩ =
      (Element.one R).map (beUnit R) := by
  unfold beUnit Element.map Element.one
  rw [mkHomFromSingle_f]
  rfl

private theorem move_sign {U : Ch} (x y : El U) (n : ℕ)
    (h : x.sign (n : ℤ).negOnePow = y) :
    x = ⟨y.deg,(-1 : R)^n • y.val⟩ := by
  have he : y.sign (n : ℤ).negOnePow = x := by
    rw [← h, sign_sign, Int.units_mul_self, Element.sign_one]
  refine he.symm.trans ?_
  unfold Element.sign
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast]

private theorem parameter_act (g : Perm (Fin r)) (a : H r) :
    (parameter a).map (extendMap ((EInfinity.BE R).action g) dn) =
      parameter (a.map ((EInfinity.BE R).action g)) := by
  let B := (EInfinity.BE R).obj r
  have he := extendMap_f ((EInfinity.BE R).action g) dn (ComplexShape.embeddingDownNat_f a.deg)
  unfold parameter Element.map Homogeneous.map
  dsimp only
  erw [he, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  rfl
end

theorem unit_run (x : Σ i : ℤ, ↥((X).X i)) :
    (ops A).run (r := 1) ⟨0,(EInfinity.BE R).unit.f 0 (1 : R)⟩ (fun _ ↦ x) = x := by
  apply elem_injective (K := X)
  rw [run]
  let z := elem (K := X) x
  change evaluate A _ (fun _ ↦ z) = z
  erw [evaluate_eq]
  change ((parameter (R := R) (r := 1) ⟨0,(EInfinity.BE R).unit.f 0 (1 : R)⟩).pair
    (z.pair (Element.one R))).map (dgAction A 1) = z
  erw [parameter_unit, ← map_id (z.pair _), ← Element.tensor, tensorHom_id,
    ← Element.map_comp, dgAction_unit, Element.map_comp, map_left, right_unit]

theorem equivariant (g : Perm (Fin r)) (a : H r) (x : Fin r → (Σ i : ℤ, ↥((X).X i))) :
    let y := (ops A).run a (x ∘ g.symm)
    (ops A).run (a.map ((EInfinity.BE R).action g)) x =
      ⟨y.1,(-1 : R)^inversions g.symm (fun i ↦ (x i).1.natAbs) • y.2⟩ := by
  let z := fun i ↦ elem (K := X) (x (g.symm i))
  have he : (fun i ↦ z (g i)) = fun i ↦ elem (K := X) (x i) := by
    funext i
    simp only [z, symm_apply_apply]
  have h := congrArg (fun f ↦ ((parameter a).pair (Element.pack z)).map f) (dgAction_act A g)
  erw [Element.map_comp, Element.tensor, parameter_act, permuteTotal_pack, pair_sign,
    map_sign, he, permutation_sign g (fun i ↦ (x i).1)] at h
  apply elem_injective (K := X)
  refine move_sign _ (elem (K := X) ((ops A).run a (x ∘ g.symm)))
    (inversions g.symm (fun i ↦ (x i).1.natAbs)) ?_
  erw [run, run, evaluate_eq, evaluate_eq]
  exact h

theorem substitution (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : H r) (d : ∀ i, H (k i)) (x : Fin m → (Σ i : ℤ, ↥((X).X i))) :
    let y := (ops A).run a (fun i ↦ (ops A).run (d i) (fun j ↦ x (b ⟨i,j⟩)))
    let e := BarrattEccles.crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)
    (ops A).run (Homogeneous.map ((EInfinity.BE R).sub b) (a.pair (Homogeneous.pack d))) x =
      ⟨y.1,(-1 : R)^e • y.2⟩ := by
  let z := fun i ↦ elem (K := X) (x i)
  have h := dgAction_substitute A b a d z
  dsimp only at h
  erw [sign_sign, substitution_sign A b d z] at h
  apply elem_injective (K := X)
  refine move_sign _ (elem (K := X) ((ops A).run a
    (fun i ↦ (ops A).run (d i) (fun j ↦ x (b ⟨i,j⟩)))))
    (BarrattEccles.crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)) ?_
  erw [run, run]
  have ht (i : Fin r) := run A (d i) (fun j ↦ x (b ⟨i,j⟩))
  erw [funext ht]
  exact h

/-- Strict naturality evaluated on homogeneous tensors. -/
theorem natural {A B : ChainAlgebra R} (f : A ⟶ B) (a : H r)
    (x : Fin r → (Σ i : ℤ, ↥((V A).X i))) :
    (elem (K := V A) ((ops A).run a x)).map ((realization R).map f) =
      elem (K := V B) ((ops B).run a (fun i ↦ ⟨(x i).1, ((realization R).map f).f _ (x i).2⟩)) := by
  erw [run, run, evaluate_eq, evaluate_eq, ← Element.map_comp, dgAction_natural,
    Element.map_comp, Element.tensor, Element.map_id, Element.pack_map]
  rfl

end RealizationBE
end Masullo.Complete.EInfinity
