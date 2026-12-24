module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Finite
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Representable cohomology of a derived inverse limit

Paper: Complete Theorem I.3.5.3.2, p. 103. Compute derived sections by maps
out of the constant integers. Representable functors take the product in the
Milnor triangle to the product of the groups of maps. No exactness assumption
on countable products of sheaves is needed.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Abelian DerivedCategory

universe v u

section Triangle

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {X : ℕ → D} (r : ∀ k, X (k + 1) ⟶ X k)

/-- A choice of Milnor triangle, retaining the projection for the comparison map. -/
structure Milnor where
  [prod : HasProduct X]
  obj : D
  proj : obj ⟶ ∏ᶜ X
  δ : (∏ᶜ X) ⟶ obj⟦(1 : ℤ)⟧
  distinguished : Triangle.mk proj
    (Pi.lift fun k => Pi.π X k - Pi.π X (k + 1) ≫ r k) δ ∈ distTriang D

namespace Milnor

variable {r} (M : Milnor r)

/-- The projection of the homotopy limit onto a single term. -/
@[expose] def π (k : ℕ) : M.obj ⟶ X k :=
  let := M.prod
  M.proj ≫ Pi.π X k

theorem compatible (k : ℕ) : M.π (k + 1) ≫ r k = M.π k := by
  let := M.prod
  have e : M.proj ≫ (Pi.lift fun j => Pi.π X j - Pi.π X (j + 1) ≫ r j) = 0 :=
    comp_distTriang_mor_zero₁₂ _ M.distinguished
  have h := e =≫ Pi.π X k
  rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, zero_comp, sub_eq_zero] at h
  exact (Category.assoc _ _ _).trans h.symm

/-- This is a derived limit in the sense of Stacks Tag 08TC. -/
theorem isDerivedLimit :
    letI : HasProduct (fun k : ℕ => (Functor.ofOpSequence r).obj ⟨k⟩) := M.prod
    IsDerivedLimit (Functor.ofOpSequence r) M.obj := by
  refine ⟨M.proj, M.δ, ?_⟩
  simp only [Functor.ofOpSequence_map_homOfLE_succ]
  exact M.distinguished

/-- The surjective half of the Milnor sequence, in any degree. -/
theorem lift {A : D} (x : ∀ k, A ⟶ X k) (hx : ∀ k, x (k + 1) ≫ r k = x k) :
    ∃ y : A ⟶ M.obj, ∀ k, y ≫ M.π k = x k := by
  let := M.prod
  have h : Pi.lift x ≫ (Pi.lift fun j => Pi.π X j - Pi.π X (j + 1) ≫ r j) = 0 := by
    refine Pi.hom_ext _ _ fun k => ?_
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      hx, sub_self, zero_comp]
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ M.distinguished (Pi.lift x) h
  refine ⟨y, fun k => ?_⟩
  have e : Pi.lift x = y ≫ M.proj := hy
  exact (Category.assoc _ _ _).symm.trans ((e.symm =≫ Pi.π X k).trans (Pi.lift_comp_π _ _))

/-- Finiteness in the preceding degree kills the kernel of the projection. -/
theorem ext {A : D} (hfin : ∀ k, Finite (A⟦(1 : ℤ)⟧ ⟶ X k))
    {x y : A ⟶ M.obj} (h : ∀ k, x ≫ M.π k = y ≫ M.π k) : x = y := by
  let := M.prod
  let d := Pi.lift fun k => Pi.π X k - Pi.π X (k + 1) ≫ r k
  have hz : (x - y) ≫ M.proj = 0 := by
    refine Pi.hom_ext _ _ fun k => ?_
    rw [Category.assoc, Preadditive.sub_comp, zero_comp]
    exact sub_eq_zero.mpr (h k)
  have hs : (x - y)⟦(1 : ℤ)⟧' ≫ M.proj⟦(1 : ℤ)⟧' = 0 := by
    rw [← Functor.map_comp, hz, Functor.map_zero]
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₁ _ M.distinguished _ hs
  obtain ⟨z, hz'⟩ := difference_surjective (G := fun k => A⟦(1 : ℤ)⟧ ⟶ X k)
    (fun k t => t ≫ r k) (fun k => w ≫ Pi.π X k)
  have he : Pi.lift z ≫ d = w := by
    refine Pi.hom_ext _ _ fun k => ?_
    rw [Category.assoc, show d ≫ Pi.π X k = _ from Pi.lift_comp_π _ k, Preadditive.comp_sub,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    exact congrFun hz' k
  have hd : d ≫ M.δ = 0 := comp_distTriang_mor_zero₂₃ _ M.distinguished
  apply sub_eq_zero.mp
  apply (shiftFunctor D (1 : ℤ)).map_injective
  rw [Functor.map_zero]
  exact hw.trans (show w ≫ M.δ = 0 by rw [← he, Category.assoc, hd, comp_zero])

end Milnor

end Triangle

section Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
  [HasExt.{max u v} C] (A B : C)

/-- The single-degree convention identifies degree-n cohomology with Ext. -/
def singleExt (n : ℕ) :
    ((singleFunctor C n).obj A ⟶ (singleFunctor C 0).obj B) ≃+ Ext A B n :=
  let i := ((singleFunctors C).shiftIso (-(n : ℤ)) n 0 (by simp)).app A
  let a : shiftFunctor (DerivedCategory C) (-(n : ℤ)) ⊣ shiftFunctor _ (n : ℤ) :=
    (shiftEquiv' (DerivedCategory C) (-(n : ℤ)) n (by simp)).toAdjunction
  let e : ((singleFunctor C n).obj A ⟶ (singleFunctor C 0).obj B) ≃+
      (((singleFunctor C 0).obj A)⟦-(n : ℤ)⟧ ⟶ (singleFunctor C 0).obj B) :=
    { toFun := fun f => i.hom ≫ f
      invFun := fun f => i.inv ≫ f
      left_inv := fun f => Iso.inv_hom_id_assoc i f
      right_inv := fun f => Iso.hom_inv_id_assoc i f
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  e.trans ((a.homAddEquiv _ _).trans Ext.homAddEquiv.symm)

theorem singleExt_map (n : ℕ) {B' : C} (u : B ⟶ B')
    (x : (singleFunctor C n).obj A ⟶ (singleFunctor C 0).obj B) :
    singleExt A B' n (x ≫ (singleFunctor C 0).map u) =
      (singleExt A B n x).comp (Ext.mk₀ u) (add_zero n) := by
  let i := ((singleFunctors C).shiftIso (-(n : ℤ)) n 0 (by simp)).app A
  let a : shiftFunctor (DerivedCategory C) (-(n : ℤ)) ⊣ shiftFunctor _ (n : ℤ) :=
    (shiftEquiv' (DerivedCategory C) (-(n : ℤ)) n (by simp)).toAdjunction
  have he (V : C) (f : (singleFunctor C n).obj A ⟶ (singleFunctor C 0).obj V) :
      (singleExt A V n f).hom = a.homEquiv _ _ (i.hom ≫ f) :=
    Ext.homAddEquiv.apply_symm_apply (a.homEquiv _ _ (i.hom ≫ f))
  apply Ext.homAddEquiv.injective
  rw [Ext.homAddEquiv_apply, Ext.homAddEquiv_apply, ← Ext.hom_comp_singleFunctor_map_shift,
    he, he, ← Category.assoc, a.homEquiv_naturality_right]

theorem previous_finite (n : ℕ) (hf : ∀ m : ℕ, Finite (Ext A B m)) :
    Finite (((singleFunctor C n).obj A)⟦(1 : ℤ)⟧ ⟶ (singleFunctor C 0).obj B) := by
  cases n with
  | zero =>
    let i := ((singleFunctors C).shiftIso 1 (-1) 0 (by decide)).app A
    have : Subsingleton ((singleFunctor C (-1)).obj A ⟶ (singleFunctor C 0).obj B) := by
      have h (f : (singleFunctor C (-1)).obj A ⟶ (singleFunctor C 0).obj B) : f = 0 :=
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f (-1) 0 (by decide)
          inferInstance inferInstance
      exact ⟨fun f g => (h f).trans (h g).symm⟩
    exact Finite.of_equiv _ (i.symm.homCongr (Iso.refl ((singleFunctor C 0).obj B)))
  | succ n =>
    let i := ((singleFunctors C).shiftIso 1 n (n.succ : ℤ) (by omega)).app A
    exact Finite.of_equiv _ ((singleExt A B n).symm.toEquiv.trans
      (i.symm.homCongr (Iso.refl _)))

end Ext

end Masullo.Complete.BettiLattices.ProperBeta
