module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Action

/-!
# Strict functoriality and the map out of nonnegative décalage
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External
open Masullo.ADI.Scholze BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

variable {μ : R} {A B : BEAlgebra R}

section

private theorem first_map (f : A ⟶ B) (i : ℤ) (x : (etaObj μ A.X).X i) :
    first μ B.X i (((etaComplex μ).map f.map).f i x) = f.map.f i (first μ A.X i x) := rfl

/-- Restriction of a strict morphism to divided pairs in all arities. -/
@[expose] def etaHom (h : Regular μ A) (k : Regular μ B) (f : A ⟶ B) :
    etaBE μ A h ⟶ etaBE μ B k where
  map := (etaComplex μ).map f.map
  action p a x := by
    apply first_injective μ B.X k
    erw [first_map, first_act, map_smul, f.action, first_act]
    rfl

theorem etaHom_id (h : Regular μ A) : etaHom h h (𝟙 A) = 𝟙 _ := rfl

theorem etaHom_comp {C : BEAlgebra R} (h : Regular μ A) (k : Regular μ B)
    (l : Regular μ C) (f : A ⟶ B) (g : B ⟶ C) :
    etaHom h l (f ≫ g) = etaHom h k f ≫ etaHom k l g := rfl

/-- Full subcategory predicate for termwise regular algebras. -/
@[expose] def regularObjects (μ : R) : ObjectProperty (BEAlgebra R) := Regular μ

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The strict functor on regular models. -/
@[expose] def etaFunctor (μ : R) : (regularObjects μ).FullSubcategory ⥤ BEAlgebra R where
  obj X := etaBE μ X.obj X.property
  map {X Y} f := etaHom X.property Y.property f.hom
  map_id X := etaHom_id X.property
  map_comp {X Y Z} f g := etaHom_comp X.property Y.property Z.property f.hom g.hom

theorem etaFunctor_forget (μ : R) : etaFunctor μ ⋙ BEAlgebra.forget R =
    (regularObjects μ).ι ⋙ BEAlgebra.forget R ⋙ etaComplex μ := rfl

/-- Nonnegative at the level of cochains. -/
@[expose] def Nonnegative (A : BEAlgebra R) : Prop := ∀ i : ℤ, i < 0 → Subsingleton (A.X.X i)

private theorem scale_d (μ : R) (h : Regular μ A) (b : Nonnegative A) (i : ℤ) (x : (etaObj μ A.X).X i) :
    A.X.d i (i+1) (μ^i.toNat • first μ A.X i x) =
      μ^(i+1).toNat • first μ A.X _ ((etaObj μ A.X).d i (i+1) x) := by
  rw [map_smul, d_first]
  by_cases hi : 0 ≤ i
  · rw [← mul_smul, ← pow_succ, show i.toNat + 1 = (i+1).toNat by omega]
  · have := b i (by omega)
    have hx : x = 0 := first_injective μ A.X h i (Subsingleton.elim _ _)
    rw [hx, map_zero, map_zero, smul_zero, smul_zero, smul_zero]

private theorem scale_action (μ : R) (b : Nonnegative A) (p : Fin r → ℤ)
    (a : ((BE R).obj r).X n) (x : ∀ i, A.X.X (p i)) :
    μ^((∑ i, p i) - n).toNat • μ^n • A.act p a x =
      A.act p a (fun i ↦ μ^(p i).toNat • x i) := by
  rw [(A.act p a).map_smul_univ (fun i ↦ μ^(p i).toNat) x]
  simp only [RingHom.id_apply, Finset.prod_pow_eq_pow_sum, ← mul_smul, ← pow_add]
  by_cases ho : (∑ i, p i) - (n : ℤ) < 0
  · have := b _ ho
    exact Subsingleton.elim _ _
  by_cases hp : ∀ i, 0 ≤ p i
  · have hs : (∑ i, p i) = ((∑ i, (p i).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ (Int.toNat_of_nonneg (hp i)).symm)
    rw [show ((∑ i, p i) - n).toNat + n = ∑ i, (p i).toNat by omega]
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  have := b _ hi
  rw [(A.act p a).map_coord_zero i (Subsingleton.elim (x i) 0), smul_zero, smul_zero]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison to the original
nonnegative algebra, multiplication by μ^i on first components in degree i. -/
@[expose] def toOriginal (h : Regular μ A) (b : Nonnegative A) : etaBE μ A h ⟶ A where
  map :=
    { f := fun i ↦ ModuleCat.ofHom (μ^i.toNat • first μ A.X i)
      comm' := by
        rintro i _ rfl
        exact ModuleCat.hom_ext (LinearMap.ext (scale_d μ h b i)) }
  action := by
    intro r n p a x
    change μ^((∑ i, p i) - n).toNat • first μ A.X _ ((etaBE μ A h).act p a x) = _
    erw [first_act]
    exact scale_action μ b p a (fun i ↦ first μ A.X _ (x i))

theorem toOriginal_apply (h : Regular μ A) (b : Nonnegative A) (i : ℤ)
    (x : (etaObj μ A.X).X i) :
    (toOriginal h b).map.f i x = μ^i.toNat • first μ A.X i x := rfl

theorem toOriginal_natural (h : Regular μ A) (k : Regular μ B) (b : Nonnegative A)
    (c : Nonnegative B) (f : A ⟶ B) :
    etaHom h k f ≫ toOriginal k c = toOriginal h b ≫ f := by
  apply BEAlgebra.Hom.ext
  apply HomologicalComplex.Hom.ext
  funext i
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (map_smul (f.map.f i).hom (μ^i.toNat) (first μ A.X i x)).symm)

end
end Masullo.Complete.EInfinity.BEDecalage
