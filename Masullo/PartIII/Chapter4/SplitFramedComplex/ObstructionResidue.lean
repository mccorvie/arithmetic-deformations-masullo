module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrincipalQuotient
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionResidue_Imports

/-! Lifting coordinates from the derived residue fibre in Complete (III.4.6.2.3). -/

public section
noncomputable section
namespace Masullo.ADIII.ObstructionTransport

open CategoryTheory Limits Pretriangulated DerivedCompleteRecurrence
open CochainComplex.DerivedExtensionScalars FormalGroupDerivativeAux
open scoped Pointwise

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] derivedHomologyFunctorLinear

section DerivedLifting

variable {O : Type} [CommRing O] {ι : Type} {t : O}

private theorem adic_complete (V : ModuleCat.{0} O)
    (hc : IsDerivedCompleteModule (Ideal.span {t}) V) (hr : IsSMulRegular V t) :
    IsAdicComplete (Ideal.span {t}) V := by
  refine (isAdicComplete_iff_isDerivedCompleteModule_and_iInf_pow_smul_top_eq_bot
    O _ (Submodule.fg_span_singleton _) V).mpr ⟨hc, ?_⟩
  have hi := ((isDerivedCompleteModule_iff_forall_bijective_recurrence _ V).mp hc
    t (Ideal.mem_span_singleton_self _)).injective
  apply bot_unique
  intro x hx
  have h (n : ℕ) : ∃ y : V, t^n • y = x := by
    have hy : x ∈ (Ideal.span {t} ^ n • ⊤ : Submodule O V) :=
      (iInf_le (fun k : ℕ ↦ (Ideal.span {t} ^ k • ⊤ : Submodule O V)) n) hx
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨y, _, hy⟩ := hy
    exact ⟨y, hy⟩
  choose y hy using h
  have hzero : y = 0 := by
    apply hi
    rw [map_zero]
    funext n
    change y n - t • y (n+1) = 0
    apply sub_eq_zero.mpr
    apply hr.pow n
    dsimp only
    rw [← mul_smul, ← pow_succ, hy, hy]
  have := hy 0
  rw [hzero, Pi.zero_apply, smul_zero] at this
  exact this.symm

private theorem cohomology_regular (ht : IsRegular t)
    (Z : DerivedCategory (ModuleCat.{0} O))
    (hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} (O ⧸ Ideal.span {t})) (-1)).obj
      ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).obj Z))) :
    IsSMulRegular ((DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj Z) t := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have hsur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q = Ideal.span {t} := Ideal.mk_ker
  let D := totalDerivedExtensionScalars.{0,0,0} q
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0}
    (DerivedCategory.Q.objPreimage Z)
  let e : DerivedCategory.Q.obj P ≅ Z :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  let E := (ModuleCat.extendScalars q).mapHomologicalComplex (ComplexShape.up ℤ)
  let U := ModuleCat.restrictScalars.{0} q
  let u : P ⟶ (U.mapHomologicalComplex _).obj (E.obj P) :=
    { f := fun i ↦ (fibreAdjUnit q).app (P.X i)
      comm' := fun i j _ ↦ ((fibreAdjUnit q).naturality (P.d i j)).symm }
  have w : (t • 𝟙 P) ≫ u = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((fibre_unit_exact q t hsur hker (P.X i)).1 _).mpr ⟨x, rfl⟩)
  have hs : (ShortComplex.mk _ _ w).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
    obtain ⟨hex, he⟩ := fibre_unit_exact q t hsur hker (P.X i)
    have := hf i
    have hi : IsSMulRegular (P.X i) t := Module.Flat.isSMulRegular_of_isRegular ht
    exact ModuleCat.shortComplex_shortExact _ hex hi he
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let N := DerivedCategory.homologyFunctor (ModuleCat.{0} O) (-1)
  let T := DerivedCategory.triangleOfSES hs
  have hi := D.comparison_isIso_of_kFlat P hP
  let i := (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)).symm
  have hz' : IsZero (N.obj T.obj₃) :=
    (U.map_isZero hz).of_iso (N.mapIso (U.mapDerivedCategoryFactors.app (E.obj P)).symm ≪≫
      N.mapIso (U.mapDerivedCategory.mapIso i) ≪≫ (U.mapDerivedCategoryHomologyIso (-1)).app _)
  have hm : Mono (H.map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T
      (DerivedCategory.triangleOfSES_distinguished hs) (-1) 0 (by decide)).mpr (hz'.eq_of_src _ _)
  change Mono (H.map (DerivedCategory.Q.map (t • 𝟙 P))) at hm
  rw [Functor.map_smul, DerivedCategory.Q.map_id, Functor.map_smul, H.map_id,
    ModuleCat.mono_iff_injective] at hm
  exact ((H.mapIso e).toLinearEquiv.isSMulRegular_congr t).mp hm

/-- The residue calculation on a complex before completion. Its derived
special fibre has zero cohomology in degree −1. The chosen classes generate
degree zero and their only linear relations have all coefficients in (t). -/
@[expose] def ResidueBasis (t : O) (Z : DerivedCategory (ModuleCat.{0} O))
    (b : ι → (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj Z) : Prop :=
  let m := Ideal.span {t}
  let q := Ideal.Quotient.mk m
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let j := H.map ((fibreDerivedUnit q).app Z)
  let f := Finsupp.linearCombination O b
  IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} (O ⧸ m)) (-1)).obj
      ((derivedBaseChangeFunctor q).obj Z)) ∧
    Function.Surjective (fun x ↦ j (f x)) ∧
    ∀ x, j (f x) = 0 → x ∈ (m • ⊤ : Submodule O (ι →₀ O))

private theorem reduced_bijective (V Y : ModuleCat.{0} O)
    (j : V ⟶ Y) (hj : Function.Exact (fun x : V ↦ t • x) j)
    (f : (ι →₀ O) →ₗ[O] V) (hs : Function.Surjective (fun x ↦ j (f x)))
    (hi : ∀ x, j (f x) = 0 → x ∈ (Ideal.span {t} • ⊤ : Submodule O (ι →₀ O))) :
    Function.Bijective (f.reduceModIdeal (Ideal.span {t})) := by
  have h (y : V) : j y = 0 ↔ y ∈ (Ideal.span {t} • ⊤ : Submodule O V) := by
    rw [hj y, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Set.mem_range, Submodule.mem_top, true_and]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hi x ((h _).mpr hx))
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := hs (j y)
    dsimp only at hx
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq, ← h, map_sub, hx, sub_self]

private theorem push_basis {Z W : DerivedCategory (ModuleCat.{0} O)} (u : Z ⟶ W)
    (hu : IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map u))
    (b : ι → (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj Z)
    (hb : ResidueBasis t Z b) :
    ResidueBasis t W (fun i ↦ (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).map u (b i)) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  let D := derivedBaseChangeFunctor q
  let R := (ModuleCat.restrictScalars.{0} q).mapDerivedCategory
  let j := fun X ↦ H.map ((fibreDerivedUnit q).app X)
  let g := H.map (R.map (D.map u))
  have hn : H.map u ≫ j W = j Z ≫ g := by
    dsimp only [j, g]
    erw [← H.map_comp, ← H.map_comp]
    exact H.congr_map ((fibreDerivedUnit q).naturality u)
  let f := Finsupp.linearCombination O b
  let k := Finsupp.linearCombination O (fun i ↦ H.map u (b i))
  have h (x : ι →₀ O) : j W (k x) = g (j Z (f x)) := by
    have e : k = (H.map u).hom.comp f := by
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext
      intro c
      change k (Finsupp.single i c) = H.map u (f (Finsupp.single i c))
      simp only [k, f, Finsupp.linearCombination_single, map_smul]
    rw [e]
    exact ConcreteCategory.congr_hom hn (f x)
  obtain ⟨hz, hs, hi⟩ := hb
  have : IsIso (D.map u) := hu
  have hg := ConcreteCategory.bijective_of_isIso g
  refine ⟨hz.of_iso ((DerivedCategory.homologyFunctor _ (-1)).mapIso (asIso (D.map u))).symm, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := hg.surjective y
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨x, h x⟩
  · intro x hx
    exact hi x (hg.injective ((h x).symm.trans (hx.trans (map_zero g.hom).symm)))

/-- Paper: Complete (III.4.6.2.3), p. 359. It suffices to compute the
residue basis on the uncompleted complex, if the completion map becomes
invertible after reduction. Regularity follows from vanishing in degree −1.
Injectivity of the completion recurrence then gives separatedness. -/
theorem complete_basis {Z W : DerivedCategory (ModuleCat.{0} O)}
    (ht : IsSMulRegular O t) (hc : IsDerivedCompleteAt W t) (u : Z ⟶ W)
    (hu : IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map u))
    (b : ι → (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj Z)
    (hb : ResidueBasis t Z b) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    IsAdicComplete (Ideal.span {t}) (H.obj W) ∧ IsSMulRegular (H.obj W) t ∧
      Function.Bijective ((Finsupp.linearCombination O
        (fun i ↦ H.map u (b i))).reduceModIdeal (Ideal.span {t})) := by
  intro H
  have hreg : IsRegular t := isLeftRegular_iff_isRegular.mp ht
  obtain ⟨hz, hs, hi⟩ := push_basis u hu b hb
  have hr := cohomology_regular hreg W hz
  have hd : IsDerivedComplete (Ideal.span {t}) W := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact isDerivedCompleteAt_smul c hc
  have hV := (isDerivedComplete_iff_forall_isDerivedCompleteModule_homology _ _).mp hd 0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact ⟨adic_complete _ hV hr, hr, reduced_bijective _ _ _
    (derived_unit_exact q t Ideal.Quotient.mk_surjective Ideal.mk_ker hreg W).1 _ hs hi⟩

/-- Derived reduction of a completed scalar extension only uses the
uncompleted model, because the composite coefficient map kills the parameter. -/
theorem completion_mod {S : Type} [CommRing S] (f : S →+* O) (s : S)
    (C : CochainComplex (ModuleCat.{0} S) ℤ) :
    let q := Ideal.Quotient.mk (Ideal.span {f s})
    IsIso ((derivedBaseChangeFunctor q).map ((derivedBaseChangeFunctor f).map
      (DerivedCategory.Q.map (derivedElemCompletionMap s C)))) := by
  intro q
  let i : derivedBaseChangeFunctor f ⋙ derivedBaseChangeFunctor q ≅
      derivedBaseChangeFunctor (q.comp f) := totalDerivedExtensionScalarsComp f q
  have hi : IsIso ((derivedBaseChangeFunctor (q.comp f)).map
      (DerivedCategory.Q.map (derivedElemCompletionMap s C))) :=
    DeformedDeRhamReduction.specialization_completion_general (q.comp f) s
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) C
  have he := i.hom.naturality (DerivedCategory.Q.map (derivedElemCompletionMap s C))
  exact IsIso.of_isIso_fac_right he

end DerivedLifting

section Completion

variable {O : Type} [CommRing O]

/-- Completeness is invariant under identifying the fibre with the
derived principal completion of a cochain model. -/
theorem complete_of_model (t : O) (K : CochainComplex (ModuleCat.{0} O) ℤ)
    {Z : DerivedCategory (ModuleCat.{0} O)}
    (e : Z ≅ DerivedCategory.Q.obj (derivedElemCompletion t K)) :
    IsDerivedCompleteAt Z t :=
  (isDerivedCompleteAt_iff_of_iso e t).mpr (PrimeCompletionAlgebra.elem_complete t K)

/-- Base change to the residue ring inverts the explicit principal completion unit. -/
theorem completion_unit_mod (t : O) (K : CochainComplex (ModuleCat.{0} O) ℤ) :
    IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map
      (DerivedCategory.Q.map (derivedElemCompletionMap t K))) :=
  DeformedDeRhamReduction.specialization_completion_general (Ideal.Quotient.mk (Ideal.span {t})) t
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) K

end Completion
end Masullo.ADIII.ObstructionTransport
