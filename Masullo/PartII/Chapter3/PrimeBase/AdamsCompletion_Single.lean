module

public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
import StacksFrontier.Homology.DerivedComplete.TriangulatedReflection
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# A criterion for a map to exhibit derived completion

Paper: Complete Theorem II.3.6.4.1, p. 197. For a map of modules one may check orthogonality on its kernel and cokernel separately.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]

open CategoryTheory.Pretriangulated DerivedCompletionReflection

private theorem precompose {T : Triangle (DerivedCategory (ModuleCat.{u} A))}
    (hd : T ∈ distTriang _) {Y : DerivedCategory (ModuleCat.{u} A)} {x : A}
    (hy : IsDerivedCompleteAt Y x) (hi : IsIso (x • 𝟙 T.obj₃)) :
    Function.Bijective (fun g : T.obj₂ ⟶ Y => T.mor₁ ≫ g) := by
  constructor
  · intro g g' e
    obtain ⟨a,ha⟩ := T.yoneda_exact₂ hd (g - g')
      (by rw [Preadditive.comp_sub, sub_eq_zero.mpr e])
    exact sub_eq_zero.mp (ha.trans (by rw [hy.eq_zero_of_isIso_smul a, comp_zero]))
  · intro f
    have := isIso_smul_shift (N := T.obj₃) (f := x) (-1 : ℤ)
    obtain ⟨a,ha⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hd) f
      (hy.eq_zero_of_isIso_smul (T.invRotate.mor₁ ≫ f : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y))
    exact ⟨a,ha.symm⟩

private theorem iso_single (x : A) (M : ModuleCat.{u} A)
    (h : Function.Bijective (fun m : M => x • m)) :
    IsIso (x • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)) := by
  have : IsIso (x • 𝟙 M) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  rw [← (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_id, ← Functor.map_smul]
  infer_instance

/-- Mapping into a derived complete complex is insensitive to a kernel and cokernel
on which the completing element is invertible. -/
theorem precompose_single {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) {x : A}
    (hk : Function.Bijective (fun z : f.ker => x • z))
    (hq : Function.Bijective (fun z : N ⧸ f.range => x • z))
    (Y : DerivedCategory (ModuleCat.{u} A)) (hy : IsDerivedCompleteAt Y x) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    Function.Bijective (fun g : S.obj (ModuleCat.of A N) ⟶ Y => S.map (ModuleCat.ofHom f) ≫ g) := by
  let u := f.rangeRestrict
  let v := f.range.subtype
  let s := ModuleCat.shortComplexOfCompEqZero u.ker.subtype u u.comp_ker_subtype
  have hs := ModuleCat.shortComplex_shortExact s u.exact_subtype_ker_map
    u.ker.subtype_injective f.surjective_rangeRestrict
  let t := ModuleCat.shortComplexOfCompEqZero v f.range.mkQ
    (LinearMap.exact_subtype_mkQ f.range).linearMap_comp_eq_zero
  have ht := ModuleCat.shortComplex_shortExact t (LinearMap.exact_subtype_mkQ _)
    f.range.subtype_injective f.range.mkQ_surjective
  have hku : Function.Bijective (fun z : u.ker => x • z) := by
    dsimp only [u]
    rw [LinearMap.ker_rangeRestrict]
    exact hk
  have := iso_single x s.X₁ hku
  have hshift := isIso_smul_shift (f := x)
    (N := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj s.X₁) (1 : ℤ)
  have ht3 := iso_single x t.X₃ hq
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  have e : S.map (ModuleCat.ofHom f) =
      S.map (ModuleCat.ofHom u) ≫ S.map (ModuleCat.ofHom v) :=
    S.map_comp (ModuleCat.ofHom u) (ModuleCat.ofHom v)
  have hcomp : Function.Bijective (fun g : S.obj (ModuleCat.of A N) ⟶ Y =>
      S.map (ModuleCat.ofHom u) ≫ S.map (ModuleCat.ofHom v) ≫ g) :=
    (precompose (rot_of_distTriang _ hs.singleTriangle_distinguished) hy hshift).comp
      (precompose ht.singleTriangle_distinguished hy ht3)
  change Function.Bijective (fun g : S.obj (ModuleCat.of A N) ⟶ Y => S.map (ModuleCat.ofHom f) ≫ g)
  rw [e]
  simpa only [Category.assoc] using hcomp

/-- The complex in degree zero of an adically complete module is derived complete. -/
theorem single_adic (I : Ideal A) (M : Type u) [AddCommGroup M] [Module A M]
    (h : IsAdicComplete I M) :
    _root_.IsDerivedComplete I ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A M)) :=
  (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I M).1 h

end Masullo.ADIV.AllOrders.AdamsCompletion
