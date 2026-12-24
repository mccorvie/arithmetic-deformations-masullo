module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_Algebra

/-! # Multilinear coordinates for the realization action -/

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

local notation "Pow" X:max i:max => many (fun _ : Fin i ↦ X)
local notation "dn" => ComplexShape.embeddingDownNat

section
variable {U W Z : ModuleCat.{0} R} {M : Fin r → ModuleCat.{0} R}

private def prependTensor (h : (U ⊗ W) ⟶ Z) (g : (Π i, M i) →ₘₗ[R] W) :
    U →ₗ[R] ((Π i, M i) →ₘₗ[R] Z) where
  toFun x := (h.hom.comp (TensorProduct.mk R U W x)).compMultilinearMap g
  map_add' x y := by
    ext z
    exact (congrArg h.hom (TensorProduct.add_tmul x y (g z))).trans (map_add h.hom _ _)
  map_smul' c x := by
    ext z
    exact (congrArg h.hom (TensorProduct.smul_tmul' c x (g z)).symm).trans (map_smul h.hom _ _)

private lemma exists_pack (X : Ch) (p : Fin r → ℤ) :
    ∃ f : (Π i, X.X (p i)) →ₘₗ[R] (Pow X r).X (∑ i, p i),
      ∀ x, Element.pack (fun i ↦ (⟨p i,x i⟩ : El X)) = ⟨_, f x⟩ := by
  induction r with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ (Element.one R).val, fun _ ↦ rfl⟩
  | succ r ih =>
    obtain ⟨f,hf⟩ := ih (fun i ↦ p i.succ)
    let h := ιTensorObj X (Pow X r) (p 0) (∑ i : Fin r, p i.succ) _ (Fin.sum_univ_succ p).symm
    refine ⟨LinearMap.uncurryLeft (M := fun i ↦ ↥(X.X (p i)))
      (prependTensor (M := fun i : Fin r ↦ X.X (p i.succ)) h f), fun x ↦ ?_⟩
    erw [Element.pack, hf]
    exact Element.pair_eq _ _ (Fin.sum_univ_succ p).symm

end

/-- Place the operation chain in its negative cochain degree. -/
@[expose] def parameter (a : H r) : El (beCochains R r) :=
  ⟨-↑a.deg, (((EInfinity.BE R).obj r).extendXIso dn
    (ComplexShape.embeddingDownNat_f a.deg)).inv a.val⟩

variable (A : ChainAlgebra R)
local notation "X" => V A

section
private theorem exists_act (p : Fin r → ℤ) (n : ℕ) :
    ∃ f : ((EInfinity.BE R).obj r).X n →ₗ[R]
        ((Π i, (X).X (p i)) →ₘₗ[R] (X).X ((∑ i, p i) - n)),
      ∀ a x, evaluate A (n := r) ⟨n,a⟩ (fun i ↦ ⟨p i,x i⟩) = ⟨_, f a x⟩ := by
  obtain ⟨g,hg⟩ := exists_pack X p
  let e : -↑n + (∑ i, p i) = (∑ i, p i) - n := by omega
  let h := ιTensorObj (beCochains R r) (Pow X r) _ _ _ e ≫ (dgAction A r).f _
  refine ⟨(prependTensor (M := fun i ↦ (X).X (p i)) h g).comp
    (((EInfinity.BE R).obj r).extendXIso dn (ComplexShape.embeddingDownNat_f n)).inv.hom,
    fun a x ↦ ?_⟩
  rw [evaluate_eq, hg, Element.pair_eq _ _ e]
  rfl

def mlAction {n : ℕ} (p : Fin r → ℤ) :
    ((EInfinity.BE R).obj r).X n →ₗ[R] ((Π i, (X).X (p i)) →ₘₗ[R] (X).X ((∑ i, p i) - n)) :=
  (exists_act A p n).choose

private def binaryMap {M : Fin 2 → ModuleCat.{0} R} {N : ModuleCat.{0} R}
    (g : (Π i, M i) →ₘₗ[R] N) : M 0 →ₗ[R] M 1 →ₗ[R] N :=
  LinearMap.mk₂ R (fun x y ↦ (g.curryLeft x).curryLeft y (fun i ↦ Fin.elim0 i))
    (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)
    (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)

def binary (p q : ℤ) : (X).X p →ₗ[R] (X).X q →ₗ[R] (X).X (p+q) :=
  let e : (∑ i, ![p,q] i) - ((0 : ℕ) : ℤ) = p+q := by simp [Fin.sum_univ_two]
  binaryMap (M := fun i ↦ (X).X (![p,q] i)) (N := (X).X (p+q))
    (((X).XIsoOfEq e).hom.hom.compMultilinearMap
      (mlAction A ![p,q] (BEOperations.identityVertex R 2).val))

def nullary : (X).X 0 :=
  let e : (∑ _ : Fin 0, (0 : ℤ)) - ((0 : ℕ) : ℤ) = 0 := by simp
  ((X).XIsoOfEq e).hom (mlAction A (fun _ : Fin 0 ↦ 0) (BEOperations.identityVertex R 0).val
    (fun i ↦ Fin.elim0 i))

end

/-- Operation coordinates with unit and product read off at the identity vertices. -/
@[expose] def ops : BEOperations R where
  «X» := X
  act p := mlAction A p
  mul := binary A
  one := nullary A

/-- Homogeneous coordinates for an indexed cochain. -/
@[expose] def elem {K : Ch} (x : Σ i : ℤ, ↥(K.X i)) : El K := ⟨x.1,x.2⟩

theorem elem_injective {K : Ch} : Function.Injective (elem (K := K)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  exact Sigma.ext (Element.mk.inj h).1 (Element.mk.inj h).2

/-- The multilinear operation is the evaluation of the tensor action. -/
theorem run (a : H r) (x : Fin r → (Σ i : ℤ, ↥((X).X i))) :
    elem (K := X) ((ops A).run a x) = evaluate A a (fun i ↦ elem (K := X) (x i)) :=
  ((exists_act A (fun i ↦ (x i).1) a.deg).choose_spec a.val (fun i ↦ (x i).2)).symm

section
private theorem cast_mk {K : Ch} {i j : ℤ} (e : i = j) (x : K.X i) :
    (⟨i,x⟩ : Σ n : ℤ, ↥(K.X n)) = ⟨j,(K.XIsoOfEq e).hom x⟩ := by
  subst j
  rfl
end

theorem binary_run (p q : ℤ) (x : (X).X p) (y : (X).X q) :
    (ops A).run (BEOperations.identityVertex R 2) ![⟨p,x⟩,⟨q,y⟩] =
      ⟨p+q,(ops A).mul p q x y⟩ := by
  let z : ∀ i, (X).X (![p,q] i) := Fin.cons x (Fin.cons y (fun i ↦ Fin.elim0 i))
  have hz : (![⟨p,x⟩,⟨q,y⟩] : Fin 2 → (Σ i : ℤ, ↥((X).X i))) = fun i ↦ ⟨![p,q] i, z i⟩ := by
    funext i
    fin_cases i <;> rfl
  erw [hz]
  exact cast_mk (K := X) (show (∑ i, ![p,q] i) - ((0 : ℕ) : ℤ) = p+q by simp [Fin.sum_univ_two])
    (mlAction A ![p,q] (BEOperations.identityVertex R 2).val z)

theorem nullary_run :
    (ops A).run (BEOperations.identityVertex R 0) Fin.elim0 = ⟨0,(ops A).one⟩ := by
  have he : (Fin.elim0 : Fin 0 → (Σ i : ℤ, ↥((X).X i))) =
      fun i ↦ (⟨0,Fin.elim0 i⟩ : Σ j : ℤ, ↥((X).X j)) := funext fun i ↦ Fin.elim0 i
  erw [he]
  exact cast_mk (K := X) (show (∑ _ : Fin 0, (0 : ℤ)) - ((0 : ℕ) : ℤ) = 0 by simp)
    (mlAction A (fun _ : Fin 0 ↦ 0) (BEOperations.identityVertex R 0).val (fun i ↦ Fin.elim0 i))

end RealizationBE
end Masullo.Complete.EInfinity
