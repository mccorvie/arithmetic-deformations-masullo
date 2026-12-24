module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_DegreeZeroBridge
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HabiroEval_Imports

/-!
# Gaussian c5: explicit degree-0 Taylor classes

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2. Task 2505
(calibration fork 1, the Taylor end of `gaussianSingletonChain`).

* `taylorZeroCocycles E`: the degree-0 cocycles of the normalized affine cochains
  `Affine.cochains E` of a smooth `ℤ`-algebra `E`; `taylorZeroOne_mem`: the unit is one.
* `taylorZeroCocyclesMap`: pushforward of cocycles along `E ⟶ E'` (`taylorZeroCocyclesMap_one`).
* `taylorCocycleChain`, `taylorCocycleClass`: the cochain map `Ŝ[0] ⟶ Affine.cochains E` and the
  derived class `Ŝ[0] ⟶ taylorCochains E` of a cocycle, natural in `E`.
* `taylorUnitExtension`: `W[0] ⟶ Ŝ[0] ⊗ᴸ W`, `1 ↦ 1 ⊗ 1` through the inverse of the comparison of
  derived and termwise extension of scalars (invertible at `Ŝ[0]`, `isIso_comparison_unitSingle`).
* `taylorDegZeroMorph c E x : unitSingle W ⟶ taylorHat c E`: the degree-0 morphism of a cocycle
  `x` (unit comparison, derived extension of scalars along `periodBase`, completion unit), with
  naturality `taylorDegZeroMorph_natural` / `lift_taylorDegZeroMorph_natural` against
  `taylorOverPeriod c`; `taylorOneMorph` for the unit cocycle.
* `taylorDegZeroClass d x`, `taylorOneClass d`: the localized degree-0 classes in
  `H⁰((taylorOverPeriod (cyclo d)).obj Gaussian.algebra)[1/μ]`, evaluated on `qSiteUnitGen`.

The evaluation of `gaussianSingletonChain d` on the crystalline classes of `1 ⊗ 1` and `1 ⊗ z`
is not proved here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.PeriodLabels

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Affine ToricNerve
open Hab.TaylorNatural Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars CoherentChange
open scoped ChangeOfRings TensorProduct

section TaylorDegreeZero

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "emb" => ComplexShape.embeddingUpNat

/-- The degree-0 cocycles of the normalized affine cochains `Affine.cochains E`: the kernel of the
first normalized differential on the common cosimplicial algebra in degree `0`. -/
@[expose] def taylorZeroCocycles (E : SmoothZ) : Submodule Sh (normalizedTerm (common E) 0) :=
  LinearMap.ker (differential (common E) 0)

theorem mem_taylorZeroCocycles_iff (E : SmoothZ) (x : normalizedTerm (common E) 0) :
    x ∈ taylorZeroCocycles E ↔ differential (common E) 0 x = 0 :=
  LinearMap.mem_ker

/-- The unit of the common cosimplicial algebra in degree `0`, as a normalized cochain. -/
@[expose] def taylorZeroOne (E : SmoothZ) : normalizedTerm (common E) 0 :=
  ⟨1, show (1 : (common E).obj (SimplexCategory.mk 0)) ∈ (⊤ : Submodule Sh _) from Submodule.mem_top⟩

/-- The unit is a degree-0 cocycle: both cofaces are algebra maps. -/
theorem taylorZeroOne_mem (E : SmoothZ) : taylorZeroOne E ∈ taylorZeroCocycles E := by
  rw [mem_taylorZeroCocycles_iff]
  apply Subtype.ext
  simp only [differential, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    taylorZeroOne, Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, neg_smul, add_zero,
    zero_add, ZeroMemClass.coe_zero]
  rw [LinearMap.add_apply, LinearMap.neg_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_one, map_one, add_neg_cancel]

/-- The first differential of a normalized complex is the normalized differential. -/
theorem affineNormalize_d_zero (D : SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    (normalize D).d 0 1 = ModuleCat.ofHom (differential D 0) :=
  CochainComplex.of_d (V := ModuleCat.{0} Sh) (fun n => ModuleCat.of Sh (normalizedTerm D n))
    (fun n => ModuleCat.ofHom (differential D n)) 0

/-- The first differential of `Affine.cochains E` is the normalized differential. -/
theorem affineCochains_d_zero (E : SmoothZ) :
    (cochains.obj E).d 0 1 = ModuleCat.ofHom (differential (common E) 0) :=
  affineNormalize_d_zero (common E)

/-- A degree-0 cocycle is killed by the first differential of `Affine.cochains E`. -/
theorem toSpanSingleton_comp_d (E : SmoothZ) (x : taylorZeroCocycles E) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton Sh _ x.val) ≫ (cochains.obj E).d 0 1 = 0 := by
  rw [affineCochains_d_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change differential (common E) 0 ((1 : Sh) • x.val) = 0
  rw [one_smul]
  exact x.property

/-- The degree-0 component of the pullback of normalized cochains along `E ⟶ E'`. -/
@[expose] def taylorZeroPush {E E' : SmoothZ} (f : E ⟶ E') :
    normalizedTerm (common E) 0 →ₗ[Sh] normalizedTerm (common E') 0 :=
  ((normalizeMap (commonMap f)).f 0).hom

/-- On underlying elements `taylorZeroPush f` is the degree-0 component of `commonMap f`. -/
theorem taylorZeroPush_val {E E' : SmoothZ} (f : E ⟶ E') (x : normalizedTerm (common E) 0) :
    (taylorZeroPush f x).val = (commonMap f).app (SimplexCategory.mk 0) x.val :=
  normalizeMap_apply_val (commonMap f) 0 x

/-- Pushforward of degree-0 cocycles along a map of smooth `ℤ`-algebras. -/
@[expose] def taylorZeroCocyclesMap {E E' : SmoothZ} (f : E ⟶ E') (x : taylorZeroCocycles E) :
    taylorZeroCocycles E' :=
  ⟨taylorZeroPush f x.val, by
    rw [mem_taylorZeroCocycles_iff]
    have h1 : differential (common E') 0 (taylorZeroPush f x.val) =
        ((normalizeMap (commonMap f)).f 0 ≫ (normalize (common E')).d 0 1).hom x.val := by
      rw [affineNormalize_d_zero]
      rfl
    rw [h1, (normalizeMap (commonMap f)).comm 0 1, affineNormalize_d_zero]
    change ((normalizeMap (commonMap f)).f 1).hom (differential (common E) 0 x.val) = 0
    rw [(mem_taylorZeroCocycles_iff E x.val).mp x.property]
    exact ((normalizeMap (commonMap f)).f 1).hom.map_zero⟩

/-- On underlying elements the pushforward is the degree-0 component of `commonMap f`. -/
theorem taylorZeroCocyclesMap_val {E E' : SmoothZ} (f : E ⟶ E') (x : taylorZeroCocycles E) :
    (taylorZeroCocyclesMap f x).val.val = (commonMap f).app (SimplexCategory.mk 0) x.val.val :=
  taylorZeroPush_val f x.val

/-- The pushforward of the unit cocycle is the unit cocycle. -/
theorem taylorZeroCocyclesMap_one {E E' : SmoothZ} (f : E ⟶ E') :
    taylorZeroCocyclesMap f ⟨taylorZeroOne E, taylorZeroOne_mem E⟩ =
      ⟨taylorZeroOne E', taylorZeroOne_mem E'⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  rw [taylorZeroCocyclesMap_val]
  exact map_one ((commonMap f).app (SimplexCategory.mk 0)).hom

/-- The cochain map `Ŝ[0] ⟶ Affine.cochains E` sending `1` to a degree-0 cocycle `x`. -/
@[expose] def taylorCocycleChain (E : SmoothZ) (x : taylorZeroCocycles E) :
    (CochainComplex.single₀ (ModuleCat.{0} Sh)).obj (ModuleCat.of Sh Sh) ⟶ cochains.obj E :=
  (CochainComplex.fromSingle₀Equiv (cochains.obj E) (ModuleCat.of Sh Sh)).symm
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton Sh _ x.val), toSpanSingleton_comp_d E x⟩

/-- In degree `0` the cochain map `taylorCocycleChain E x` sends `1` to `x`. -/
theorem taylorCocycleChain_f_zero (E : SmoothZ) (x : taylorZeroCocycles E) :
    (taylorCocycleChain E x).f 0 = ModuleCat.ofHom (LinearMap.toSpanSingleton Sh _ x.val) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The cochain map of a pushed-forward cocycle is the composite with the pushforward. -/
theorem taylorCocycleChain_comp {E E' : SmoothZ} (f : E ⟶ E') (x : taylorZeroCocycles E) :
    taylorCocycleChain E x ≫ cochains.map f = taylorCocycleChain E' (taylorZeroCocyclesMap f x) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, taylorCocycleChain_f_zero, taylorCocycleChain_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ((cochains.map f).f 0).hom
      (LinearMap.toSpanSingleton Sh (normalizedTerm (common E) 0) x.val 1) =
    LinearMap.toSpanSingleton Sh (normalizedTerm (common E') 0) (taylorZeroCocyclesMap f x).val 1
  rw [LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one]
  rfl

attribute [local instance] HasDerivedCategory.standard

/-- The derived class `Ŝ[0] ⟶ taylorCochains E` of a degree-0 cocycle `x`. -/
@[expose] def taylorCocycleClass (E : SmoothZ) (x : taylorZeroCocycles E) :
    unitSingle Sh ⟶ taylorCochains.obj E :=
  (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).hom.app (ModuleCat.of Sh Sh) ≫
    DerivedCategory.Q.map ((HomologicalComplex.extendSingleIso emb (ModuleCat.of Sh Sh) 0 0
      rfl).inv ≫ HomologicalComplex.extendMap (taylorCocycleChain E x) emb)


/-- Naturality of the derived class of a cocycle in the smooth `ℤ`-algebra. -/
theorem taylorCocycleClass_comp {E E' : SmoothZ} (f : E ⟶ E') (x : taylorZeroCocycles E) :
    taylorCocycleClass E x ≫ taylorCochains.map f =
      taylorCocycleClass E' (taylorZeroCocyclesMap f x) := by
  simp only [taylorCocycleClass, ← taylorCocycleChain_comp, HomologicalComplex.extendMap_comp,
    Functor.map_comp]
  erw [Category.assoc, Category.assoc]
  rfl

section SingleProjective

/-- The terms of a projective object placed in degree `0` are projective. -/
private theorem habiroEval_single_projective {C : Type*} [Category C] [Abelian C] (P : C)
    [Projective P] (n : ℤ) :
    Projective (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P).X n) := by
  by_cases hn : n = 0
  · subst hn
    exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).symm
      inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P n hn).projective

end SingleProjective

section Paste

/-- Abstract pasting for the naturality of `taylorDegZeroMorph`. -/
private theorem habiroEval_natural_paste {𝒞 : Type*} [Category 𝒞] {A B X Y Z Z' : 𝒞}
    (u : A ⟶ B) (k : B ⟶ X) (g : X ⟶ Y) (k' : B ⟶ Y) (ηX : X ⟶ Z) (ηY : Y ⟶ Z')
    (Cg : Z ⟶ Z') (hk : k ≫ g = k') (hη : g ≫ ηY = ηX ≫ Cg) :
    (u ≫ k ≫ ηX) ≫ Cg = u ≫ k' ≫ ηY := by
  rw [← hk, Category.assoc, Category.assoc, Category.assoc, hη]

end Paste

section TaylorExtension

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

local instance habiroEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance habiroEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- The comparison of derived and termwise extension of scalars is invertible at `Ŝ[0]`. -/
theorem isIso_comparison_unitSingle :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} PB).comparison.app
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj (ModuleCat.of Sh Sh))) :=
  haveI := habiroEval_single_projective (ModuleCat.of Sh Sh)
  (totalDerivedExtensionScalars.{0,0,0} PB).comparison_isIso_of_projective
    ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj (ModuleCat.of Sh Sh)) 0

/-- The unit comparison `W[0] ⟶ Ŝ[0] ⊗ᴸ_Ŝ W`: `1 ↦ 1 ⊗ 1` on underlying modules, followed by
the inverse of the comparison of derived and termwise extension of scalars at `Ŝ[0]`. -/
@[expose] def taylorUnitExtension :
    unitSingle W ⟶ (totalDerivedExtensionScalars.{0,0,0} PB).functor.obj (unitSingle Sh) :=
  (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} W) 0).hom.app (ModuleCat.of W W) ≫
    DerivedCategory.Q.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton W ((ModuleCat.extendScalars.{0,0,0} PB).obj
          (ModuleCat.of Sh Sh))
        (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} PB).unit.app
          (ModuleCat.of Sh Sh)).hom (1 : Sh))))) ≫
    DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.extendScalars.{0,0,0} PB) (ComplexShape.up ℤ) 0).inv.app (ModuleCat.of Sh Sh)) ≫
    @inv _ _ _ _ ((totalDerivedExtensionScalars.{0,0,0} PB).comparison.app
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj (ModuleCat.of Sh Sh)))
      (isIso_comparison_unitSingle c) ≫
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.map
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).inv.app (ModuleCat.of Sh Sh))

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–104. The degree-0 morphism
`W[0] ⟶ R̂Γ(E)` of a degree-0 cocycle `x` of `Affine.cochains E`: the unit comparison
`taylorUnitExtension`, derived extension of scalars along `periodBase` of the derived class of
`x`, and the derived `(p, ξ)`-completion unit. -/
@[expose] def taylorDegZeroMorph (E : SmoothZ) (x : taylorZeroCocycles E) :
    unitSingle W ⟶ taylorHat c E :=
  taylorUnitExtension c ≫
    (totalDerivedExtensionScalars.{0,0,0} PB).functor.map (taylorCocycleClass E x) ≫
    (DerivedCompletion.derivedCompletionUnit W PJ).app _

/-- Paper: Complete I.3.5.3.1, p. 102. Naturality of `taylorDegZeroMorph` in the smooth
`ℤ`-algebra: pushing the cocycle forward along `f : E ⟶ E'` is composing with the completed
Taylor map of `f`. -/
theorem taylorDegZeroMorph_natural {E E' : SmoothZ} (f : E ⟶ E') (x : taylorZeroCocycles E) :
    taylorDegZeroMorph c E x ≫ (DerivedCompletion.derivedCompletionFunctor W PJ).map
        ((totalDerivedExtensionScalars.{0,0,0} PB).functor.map (taylorCochains.map f)) =
      taylorDegZeroMorph c E' (taylorZeroCocyclesMap f x) := by
  exact habiroEval_natural_paste _ _ _ _ _ _ _
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ (taylorCocycleClass_comp f x)))
    ((DerivedCompletion.derivedCompletionUnit W PJ).naturality _)

/-- The same naturality after lifting to the large module universe, against
`taylorOverPeriod c`. -/
theorem lift_taylorDegZeroMorph_natural {E E' : SmoothZ} (f : E ⟶ E')
    (x : taylorZeroCocycles E) :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (taylorDegZeroMorph c E x) ≫
        (taylorOverPeriod c).map f =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        (taylorDegZeroMorph c E' (taylorZeroCocyclesMap f x)) := by
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (taylorDegZeroMorph_natural c f x))

/-- The degree-0 morphism of the unit cocycle `1`. -/
@[expose] def taylorOneMorph (E : SmoothZ) : unitSingle W ⟶ taylorHat c E :=
  taylorDegZeroMorph c E ⟨taylorZeroOne E, taylorZeroOne_mem E⟩

/-- The unit morphisms are compatible with all maps of smooth `ℤ`-algebras. -/
theorem lift_taylorOneMorph_natural {E E' : SmoothZ} (f : E ⟶ E') :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (taylorOneMorph c E) ≫
        (taylorOverPeriod c).map f =
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (taylorOneMorph c E') := by
  rw [taylorOneMorph, lift_taylorDegZeroMorph_natural, taylorZeroCocyclesMap_one]
  rfl

end TaylorExtension

end TaylorDegreeZero


end Masullo.Foundations.PrismaticSite.PeriodLabels

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance habiroEvalPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

section TaylorClass

open CoherentChange Masullo.Foundations.ChartSite

variable (d : PeriodData 2 three)

local instance habiroEvalW : CommRing d.W := PeriodData.instCommRingW d

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The localized degree-0 class in
`H⁰((taylorOverPeriod (cyclo d)).obj Gaussian.algebra)[1/μ]` of a degree-0 Taylor cocycle `x`:
the lift of `taylorDegZeroMorph x` after `qSiteSourceIso`, evaluated on `qSiteUnitGen`. -/
@[expose] def taylorDegZeroClass (x : PeriodLabels.taylorZeroCocycles Gaussian.algebra) :
    (ProperBetaMaster.localized d 0).obj ((taylorOverPeriod (cyclo d)).obj Gaussian.algebra) :=
  ((ProperBetaMaster.localized d 0).map ((qSiteSourceIso d).hom ≫
    (liftW d).map (PeriodLabels.taylorDegZeroMorph (cyclo d) Gaussian.algebra x))).hom
    (qSiteUnitGen d)

/-- The localized degree-0 class of the unit cocycle of `Gaussian.algebra`. -/
@[expose] def taylorOneClass :
    (ProperBetaMaster.localized d 0).obj ((taylorOverPeriod (cyclo d)).obj Gaussian.algebra) :=
  taylorDegZeroClass d ⟨PeriodLabels.taylorZeroOne Gaussian.algebra,
    PeriodLabels.taylorZeroOne_mem Gaussian.algebra⟩

end TaylorClass

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
