module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Models_Imports

/-!
# Base change for completed integral models

The ring in Complete (I.3.5.3.1), p. 102, has a pushout property against
p-complete rings. For a finite projective extension the ordinary tensor
product is already complete, even over a non-Noetherian valuation ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric

open CategoryTheory Limits
open scoped Valued NormedField TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "pIdeal" n:max R:max => Ideal.span {(n : R)}

section Auxiliary

private theorem tensor_lift {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* T) (b : S →+* T) :
    ∃ l : R ⊗[ℤ] S →+* T, (∀ r, l (r ⊗ₜ[ℤ] 1) = a r) ∧ (∀ s, l (1 ⊗ₜ[ℤ] s) = b s) := by
  let h := CommRingCat.isPushout_tensorProduct ℤ R S
  let i := CommRingCat.ofHom a
  let j := CommRingCat.ofHom b
  have w : CommRingCat.ofHom (algebraMap ℤ R) ≫ i =
      CommRingCat.ofHom (algebraMap ℤ S) ≫ j :=
    CommRingCat.hom_ext (Subsingleton.elim _ _)
  exact ⟨(h.desc i j w).hom,
    fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.inl_desc i j w)) r,
    fun s => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (h.inr_desc i j w)) s⟩

private theorem complete_ext (n : ℕ) {R T : Type} [CommRing R] [CommRing T]
    [IsAdicComplete (pIdeal n T) T] {a b : AdicCompletion (pIdeal n R) R →+* T}
    (h : a.comp (algebraMap R _) = b.comp (algebraMap R _)) : a = b := by
  refine AdicCompletion.ringHom_ext (J := pIdeal n T)
    (Submodule.fg_span_singleton (n : R)) ?_ ?_ h
  all_goals rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, map_natCast, Set.image_singleton, map_natCast]

private theorem complete_lift (n : ℕ) {R T : Type} [CommRing R] [CommRing T]
    [IsAdicComplete (pIdeal n T) T] (a : R →+* T) :
    ∃ l : AdicCompletion (pIdeal n R) R →+* T, ∀ x, l (algebraMap R _ x) = a x := by
  have h : (pIdeal n R).map a ≤ pIdeal n T := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ⟨AdicCompletion.liftOfComplete a h, AdicCompletion.liftOfComplete_algebraMap a h⟩

end Auxiliary

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Raw" A:max =>
  𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : SmoothZ))
local notation "CompleteAt" T:max => IsAdicComplete (pIdeal p.val T) T

section Models

variable {A B : SmoothZ} {T : Type} [CommRing T]

/-- Constants from the valuation ring in the completed model. -/
@[expose] def modelConstant (A : SmoothZ) : 𝒪[c.C] →+* Model A :=
  (modelTensor c A).comp Algebra.TensorProduct.includeLeftRingHom

theorem modelMap_constant (u : A ⟶ B) (v : 𝒪[c.C]) :
    modelMap c u (modelConstant c A v) = modelConstant c B v := by
  have h := modelMap_tmul c u v 1
  rw [map_one] at h
  exact h

/-- A map out of a model is determined by the constants and the original functions. -/
theorem model_hom_ext [CompleteAt T] {a b : Model A →+* T}
    (h₁ : ∀ x, a (modelConstant c A x) = b (modelConstant c A x))
    (h₂ : ∀ x, a (modelFunction c A x) = b (modelFunction c A x)) : a = b :=
  complete_ext p.val (R := Raw A) (a := a) (b := b)
    (Algebra.TensorProduct.ringHom_ext (RingHom.ext h₁) (RingHom.ext h₂))

/-- Extend compatible assignments of constants and functions to a complete ring. -/
theorem model_exists [CompleteAt T] (A : SmoothZ) (a : 𝒪[c.C] →+* T) (b : A.obj →+* T) :
    ∃ l : Model A →+* T, (∀ x, l (modelConstant c A x) = a x) ∧
      ∀ x, l (modelFunction c A x) = b x := by
  obtain ⟨v, hv, hv'⟩ := tensor_lift a b
  obtain ⟨l, hl⟩ := complete_lift p.val v
  exact ⟨l, fun x => (hl _).trans (hv x), fun x => (hl _).trans (hv' x)⟩

/-- Base change along A → B against a p-complete target. -/
theorem model_desc [CompleteAt T] (u : A ⟶ B) (a : Model A →+* T) (b : B.obj →+* T)
    (w : ∀ x, a (modelFunction c A x) = b (u.hom.hom x)) :
    ∃ l : Model B →+* T, (∀ x, l (modelMap c u x) = a x) ∧
      ∀ x, l (modelFunction c B x) = b x := by
  obtain ⟨l, hl, hl'⟩ := model_exists c B (a.comp (modelConstant c A)) b
  refine ⟨l, RingHom.congr_fun (show l.comp (modelMap c u) = a from ?_), hl'⟩
  apply model_hom_ext c
  · intro x
    rw [RingHom.comp_apply, modelMap_constant, hl, RingHom.comp_apply]
  · intro x
    rw [RingHom.comp_apply, modelMap_function, hl', w]

end Models

section Finite

variable {A B : SmoothZ}

/-- If the algebraic pushout is already complete, it is the completed model of B. -/
private theorem model_pushout_of_complete (u : A ⟶ B) {D : Type} [CommRing D] [CompleteAt D]
    (i : Model A →+* D) (j : B.obj →+* D)
    (h : IsPushout (CommRingCat.ofHom (modelFunction c A)) u.hom
      (CommRingCat.ofHom i) (CommRingCat.ofHom j)) :
    IsPushout (CommRingCat.ofHom (modelFunction c A)) u.hom
      (CommRingCat.ofHom (modelMap c u)) (CommRingCat.ofHom (modelFunction c B)) := by
  have := affineModel_complete c B
  let a := CommRingCat.ofHom (modelMap c u)
  let b := CommRingCat.ofHom (modelFunction c B)
  have w : CommRingCat.ofHom (modelFunction c A) ≫ a = u.hom ≫ b :=
    CommRingCat.hom_ext (RingHom.ext (modelMap_function c u))
  obtain ⟨l, hl, hl'⟩ := model_desc c u i j
    (fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) x)
  let k := h.desc a b w
  have hi : CommRingCat.ofHom i ≫ k = a := h.inl_desc _ _ _
  have hj : CommRingCat.ofHom j ≫ k = b := h.inr_desc _ _ _
  have li : a ≫ CommRingCat.ofHom l = CommRingCat.ofHom i := CommRingCat.hom_ext (RingHom.ext hl)
  have lj : b ≫ CommRingCat.ofHom l = CommRingCat.ofHom j := CommRingCat.hom_ext (RingHom.ext hl')
  let e : CommRingCat.of D ≅ CommRingCat.of (Model B) :=
    { hom := k
      inv := CommRingCat.ofHom l
      hom_inv_id := h.hom_ext (by rw [← Category.assoc, hi, li, Category.comp_id])
        (by rw [← Category.assoc, hj, lj, Category.comp_id])
      inv_hom_id := by
        have h₁ : a ≫ CommRingCat.ofHom l ≫ k = a := by rw [← Category.assoc, li, hi]
        have h₂ : b ≫ CommRingCat.ofHom l ≫ k = b := by rw [← Category.assoc, lj, hj]
        apply CommRingCat.hom_ext
        refine model_hom_ext c (A := B) ?_ ?_
        · intro x
          rw [← modelMap_constant c u]
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) _
        · exact fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₂) x }
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.id_comp]; exact hi)
    (by rw [Iso.refl_hom, Category.id_comp]; exact hj)

/-- For finite projective maps, completion after scalar extension agrees
with base change to the completed model. -/
theorem modelMap_isPushout (u : A ⟶ B) (hf : u.hom.hom.Finite)
    (hp : letI := u.hom.hom.toAlgebra; Module.Projective A.obj B.obj) :
    IsPushout (CommRingCat.ofHom (modelFunction c A)) u.hom
      (CommRingCat.ofHom (modelMap c u)) (CommRingCat.ofHom (modelFunction c B)) := by
  let := u.hom.hom.toAlgebra
  let := (modelFunction c A).toAlgebra
  have : Module.Finite A.obj B.obj := hf
  have : Module.Projective A.obj B.obj := hp
  have := affineModel_complete c A
  have hc := IsAdicComplete.tensorProduct_of_finite_projective (A := A.obj)
    (pIdeal p.val (Model A)) B.obj
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  exact model_pushout_of_complete c u _ _
    (CommRingCat.isPushout_tensorProduct A.obj (Model A) B.obj)

end Finite
end Masullo.Foundations.PrismaticSite.affineGeneric
