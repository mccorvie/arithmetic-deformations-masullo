module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDerived_Pairs

/-!
# Arity and tensor coordinates

Paper: Complete I.3.5.5.1, pp. 107–108. The resolution of the derived tensor product for the nullary, unary and binary operations is fixed by the fibre alone.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory MonoidalCategory HomologicalComplex
open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open AlgebraTotalization RelativeTower Masullo.ADIV.PrimeComparison Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open scoped Simplicial MonObj
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard
attribute [local instance high] resolutionFlatBraided

variable {R : Type} [CommRing R] {I : Type}
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "rep" B:max => Functor.obj (flatReplacement R) (A B)
local notation "aug" B:max => NatTrans.app (flatAugmentation R) (A B)

open CochainComplex.DerivedTensor
local notation "L" => (DerivedCategory.Q : Ch ⥤ DerivedCategory (ModuleCat R : Type 1))
local notation "Sources" B:max l:max => Functor.obj (L)
  (ObjectProperty.FullSubcategory.obj (listTensor (fun _ ↦ rep B) l))
local notation "dt" => DerivedTensorProduct.tensor (canonicalDerivedTensorProduct R)
local notation "two" B:max => Functor.obj (Functor.obj (dt) (Functor.obj (L) (A B))) (Functor.obj (L) (A B))


theorem length_fold (n : FinPointed.{1}) :
    ((FinPointed.fold n).fiber 0).length = n.len := by
  have h := (List.perm_ext_iff_of_nodup ((FinPointed.fold n).nodup_fiber 0)
    (List.nodup_finRange n.len)).mpr (by
      intro i
      rw [FinPointed.Hom.mem_fiber, FinPointed.fold_toFun, ite_eq_right i.succ_ne_zero]
      exact iff_of_true rfl (List.mem_finRange i))
  exact h.length_eq.trans List.length_finRange

/-- The empty tensor is already the unit. -/
@[expose] def zeroTensor (B : S) (l : List I) (h : l.length = 0) :
    (Sources B l) ≅ (L).obj (𝟙_ (Ch)) :=
  match l with
  | [] => Iso.refl _
  | _ :: _ => False.elim (by simp at h)

theorem zeroTensor_unit (B : S) (l : List I) (h : l.length = 0) :
    (zeroTensor B l h).inv ≫ (L).map (orderedAW B l) = unitD B := by
  obtain rfl := List.eq_nil_of_length_eq_zero h
  exact Category.id_comp (unitD B)

/-- A single input is the alternating complex of the original algebra. -/
@[expose] def oneTensor (B : S) (l : List I) (h : l.length = 1) :
    (Sources B l) ≅ (L).obj (A B) :=
  match l with
  | [i] => singleInput B i
  | [] => False.elim (by simp at h)
  | _ :: _ :: _ => False.elim (by simp at h)

theorem oneTensor_id (B : S) (l : List I) (h : l.length = 1) :
    (oneTensor B l h).inv ≫ (L).map (orderedAW B l) = 𝟙 _ := by
  have he : ∃ i, l = [i] := by
    cases l with
    | nil => contradiction
    | cons i l =>
      have hh : l = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj h)
      exact ⟨i, by rw [hh]⟩
  obtain ⟨i,rfl⟩ := he
  rw [← singleInput_hom]
  exact (singleInput B i).inv_hom_id

/-- A pair of inputs is the derived tensor square of the alternating complex. -/
@[expose] def twoTensor (B : S) (l : List I) (h : l.length = 2) :
    (Sources B l) ≅ (two B) :=
  match l with
  | [i,j] => pairInput B i j
  | [] => False.elim (by simp at h)
  | [_] => False.elim (by simp at h)
  | _ :: _ :: _ :: _ => False.elim (by simp at h)

theorem twoTensor_product (B : S) (l : List I) (h : l.length = 2) :
    (twoTensor B l h).inv ≫ (L).map (orderedAW B l) = cupD B := by
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp h
  exact pairInput_cupD B i j


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
