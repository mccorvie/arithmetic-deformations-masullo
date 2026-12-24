module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Calibration
public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HabiroEval
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HabiroChainEval_Imports

/-!
# Gaussian c5: cast-free evaluation of `completedDWPeriod` on degree-0 classes

Paper: Complete, Theorems I.3.5.3.1 and I.3.5.3.2 c5, pp. 102–104; BS Remark 16.16 and Theorem
17.2. Task 2509 (left half of `gaussianSingletonChain d`).

* `CoherentChange.unitExtensionIso g`: `A[0] ≅ R[0] ⊗ᴸ_R A` for any ring map `g : R → A` (the
  monoidal unit of extension of scalars and the comparison of derived and termwise extension).
* `periodUnitP d`, `periodUnitD d`: the unit classes `W[0] ⟶ periodChange(ℋ[0])` and
  `W[0] ⟶ periodChangeD(ℋ[0])` (unit identifications and completion units), both invertible
  (`periodUnitPIso`, `periodUnitDIso`). Here `periodChangeD` is the target functor of
  `periodChangeViaD`.
* `exists_smul_periodChangeViaD_inv` / `_hom`: one scalar `w : W` such that for every Habiro
  complex `X` and every `φ : ℋ[0] ⟶ X`, `periodChangeViaD` sends the class of `φ` on one side to
  `w` times the class of `φ` on the other. The proof uses only naturality and that `W[0]` has
  scalar endomorphisms. It does not use the `Eq.mpr` transport inside `periodChangeViaD`.
* `GaussianSplit.degZeroUnitClass`: the localized degree-0 class on `qSiteUnitGen` of a map out
  of the lift of `W[0]`. This is the normalization of `taylorDegZeroClass`
  (`taylorDegZeroClass_eq_degZeroUnitClass`). `degZeroUnitClass_smul` and
  `exists_smul_degZeroUnitClass_periodChangeViaD_inv` give the same statement on these classes,
  with one `w` for every `X`, `φ` and continuation `r`.
* `gaussianPeriodGlobalIso_inv`, `periodChange_map_comp_gaussianPeriodGlobalIso_inv`: the
  pullback link keeps classes of the form `periodUnitP ≫ periodChange.map φ`.

`completedDWPeriod` is not exposed. Its defining formula `(completedDWPeriod d g s).hom =
(periodChangeViaD d).inv.app _` (proved by `rfl`) is a proposed upstream addition, so this file
states its results for `periodChangeViaD` itself. This file does not evaluate the singleton
Habiro leg `singletonHabiroLeg`, nor `qIso` on classes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section SingleProjective

/-- The terms of a projective object placed in degree `0` are projective. -/
private theorem chainEval_single_projective {C : Type*} [Category C] [Abelian C] (P : C)
    [Projective P] (n : ℤ) :
    Projective (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P).X n) := by
  by_cases hn : n = 0
  · subst hn
    exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).symm
      inferInstance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P n hn).projective

end SingleProjective

section UnitExtension

variable {R A : Type} [CommRing R] [CommRing A] (g : R →+* A)

/-- The comparison of derived and termwise extension of scalars is invertible at `R[0]`. -/
theorem isIso_comparison_single_unit :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} g).comparison.app
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R))) :=
  haveI := chainEval_single_projective (ModuleCat.of R R)
  (totalDerivedExtensionScalars.{0,0,0} g).comparison_isIso_of_projective
    ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)) 0

/-- The unit identification `A[0] ≅ R[0] ⊗ᴸ_R A`: the monoidal unit of extension of scalars
`A ≅ A ⊗_R R`, placed in degree `0`, followed by the inverse comparison of derived and termwise
extension of scalars. -/
@[expose] def unitExtensionIso :
    unitSingle A ≅ (totalDerivedExtensionScalars.{0,0,0} g).functor.obj (unitSingle R) :=
  haveI := isIso_comparison_single_unit g
  (DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).mapIso
      (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0,0,0} g)) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} A) 0).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.extendScalars.{0,0,0} g) (ComplexShape.up ℤ) 0).app (ModuleCat.of R R)).symm ≪≫
    (asIso ((totalDerivedExtensionScalars.{0,0,0} g).comparison.app
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R)))).symm ≪≫
    (totalDerivedExtensionScalars.{0,0,0} g).functor.mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} R) 0).app (ModuleCat.of R R)).symm

/-- The forward map of `unitExtensionIso`. -/
@[expose] def unitExtension :
    unitSingle A ⟶ (totalDerivedExtensionScalars.{0,0,0} g).functor.obj (unitSingle R) :=
  (unitExtensionIso g).hom

instance isIso_unitExtension : IsIso (unitExtension g) :=
  Iso.isIso_hom (unitExtensionIso g)

end UnitExtension

section CompletionUnit

variable {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The reflection unit `derivedCompletionUnit` is invertible on every derived-complete object. -/
theorem isIso_derivedCompletionUnit_of_complete (E : DerivedCategory (ModuleCat.{0} A))
    (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((DerivedCompletion.derivedCompletionUnit A f).app E) := by
  obtain ⟨hc, hu⟩ := DerivedCompletion.derivedCompletion_isReflection A f
  obtain ⟨r, hr⟩ := (hu E E hE).surjective (𝟙 E)
  dsimp only at hr
  refine ⟨⟨r, hr, (hu E _ (hc E)).injective ?_⟩⟩
  change (DerivedCompletion.derivedCompletionUnit A f).app E ≫
      (r ≫ (DerivedCompletion.derivedCompletionUnit A f).app E) =
    (DerivedCompletion.derivedCompletionUnit A f).app E ≫ 𝟙 _
  rw [← Category.assoc, hr]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The completion unit is invertible on any object isomorphic to a derived-complete one. -/
theorem isIso_derivedCompletionUnit_of_iso {E E' : DerivedCategory (ModuleCat.{0} A)}
    (e : E ≅ E') (hE : IsDerivedComplete (Ideal.span (Set.range f)) E) :
    IsIso ((DerivedCompletion.derivedCompletionUnit A f).app E') := by
  have := isIso_derivedCompletionUnit_of_complete f E hE
  have h := (DerivedCompletion.derivedCompletionUnit A f).naturality e.hom
  have h' : (DerivedCompletion.derivedCompletionUnit A f).app E' =
      e.inv ≫ (DerivedCompletion.derivedCompletionUnit A f).app E ≫
        (DerivedCompletion.derivedCompletionFunctor A f).map e.hom := by
    rw [← h]
    simp only [Functor.id_map, Iso.inv_hom_id_assoc]
  rw [h']
  infer_instance

end CompletionUnit

end Masullo.Foundations.PrismaticSite.CoherentChange

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits
open Masullo.ADI.Scholze Masullo.ADII Masullo.ADII.Scholze Hab
open Masullo.Complete.BettiLattices AOmega.InvertMu CoherentChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section ChainPaste

/-- Abstract pasting: naturality followed by a factorization through an isomorphism. -/
private theorem chainEval_paste {𝒞 : Type*} [Category 𝒞] {A B X B' X' : 𝒞}
    (u : A ⟶ B) (g : B ⟶ X) (ηX : X ⟶ X') (ηB : B ⟶ B') (f : B' ⟶ X') (v : A ≅ B')
    (w : A ⟶ A) (hn : g ≫ ηX = ηB ≫ f) (hw : u ≫ ηB ≫ v.inv = w) :
    u ≫ g ≫ ηX = w ≫ v.hom ≫ f := by
  rw [hn, ← hw]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end ChainPaste

section PeriodChangeUnit

open scoped NormedField Valued

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries B(N)

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

/-- The completed change of coefficients through `D`, the target of `periodChangeViaD`. -/
@[expose] def periodChangeD : DerivedCategory (ModuleCat.{0} Habiro) ⥤
    DerivedCategory (ModuleCat.{1} d.W) :=
  extendCompleteD N ⋙ extendDWFunctor d ⋙ completeW d ⋙ liftW d

/-- The unit class of `periodChange`: `W[0] ≅ ℋ[0] ⊗ᴸ W` followed by the completion unit. -/
@[expose] def periodUnitP :
    (liftW d).obj (unitSingle d.W) ⟶ (periodChange (cyclo d)).obj (unitSingle Habiro) :=
  letI := d.nonunit
  letI := d.adic
  (liftW d).map (unitExtension ((periodBase p.val ℂ_[p.val] d.ε d.hε).comp taylor) ≫
    (derivedCompletionUnit _ ![(p.val : d.W), d.ξ]).app _)

/-- The unit class of `periodChangeD`: the unit identifications along `habiroToD` and along
`d.dw`, with the two completion units. -/
@[expose] def periodUnitD :
    (liftW d).obj (unitSingle d.W) ⟶ (periodChangeD d).obj (unitSingle Habiro) :=
  (liftW d).map (unitExtension d.dw ≫
    (extendDWFunctor d).map (unitExtension (habiroToD N) ≫
      (derivedCompletionUnit D(N) ![PowerSeries.X]).app _) ≫
    completionUnit d _)

/-- `B⟦X⟧` in degree `0` is derived `X`-complete. -/
theorem unitSingle_powerSeries_isDerivedComplete :
    IsDerivedComplete (Ideal.span (Set.range ![(PowerSeries.X : D(N))])) (unitSingle D(N)) := by
  have hr : Set.range ![(PowerSeries.X : D(N))] = {PowerSeries.X} := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rw [hr]
  exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective D(N)
    (Ideal.span {(PowerSeries.X : D(N))}) D(N)).1 inferInstance

/-- `W = A_inf` in degree `0` is derived `(p, ξ)`-complete. -/
theorem unitSingle_periodW_isDerivedComplete :
    IsDerivedComplete (Ideal.span (Set.range ![(p.val : d.W), d.ξ])) (unitSingle d.W) :=
  PeriodLabels.unitSingle_isDerivedComplete (cyclo d)

/-- The unit identification over `D`, completed at `X`. -/
@[expose] def completedUnitIsoD :
    unitSingle D(N) ≅ (extendCompleteD N).obj (unitSingle Habiro) :=
  unitExtensionIso (habiroToD N) ≪≫
    @asIso _ _ _ _ ((derivedCompletionUnit D(N) ![PowerSeries.X]).app _)
    (isIso_derivedCompletionUnit_of_iso ![PowerSeries.X] (unitExtensionIso (habiroToD N))
      (unitSingle_powerSeries_isDerivedComplete (N := N)))

/-- `periodUnitD` as an isomorphism. -/
@[expose] def periodUnitDIso :
    (liftW d).obj (unitSingle d.W) ≅ (periodChangeD d).obj (unitSingle Habiro) :=
  (liftW d).mapIso (unitExtensionIso d.dw ≪≫
    (extendDWFunctor d).mapIso (completedUnitIsoD (N := N)) ≪≫
    @asIso _ _ _ _ ((derivedCompletionUnit d.W ![(p.val : d.W), d.ξ]).app _)
      (isIso_derivedCompletionUnit_of_iso ![(p.val : d.W), d.ξ]
        (unitExtensionIso d.dw ≪≫ (extendDWFunctor d).mapIso (completedUnitIsoD (N := N)))
        (unitSingle_periodW_isDerivedComplete d)))

theorem periodUnitDIso_hom : (periodUnitDIso d).hom = periodUnitD d := rfl

/-- `periodUnitP` as an isomorphism. -/
@[expose] def periodUnitPIso :
    (liftW d).obj (unitSingle d.W) ≅ (periodChange (cyclo d)).obj (unitSingle Habiro) :=
  letI := d.nonunit
  letI := d.adic
  (liftW d).mapIso (unitExtensionIso ((periodBase p.val ℂ_[p.val] d.ε d.hε).comp taylor) ≪≫
    @asIso _ _ _ _ ((derivedCompletionUnit d.W ![(p.val : d.W), d.ξ]).app _)
      (isIso_derivedCompletionUnit_of_iso ![(p.val : d.W), d.ξ]
        (unitExtensionIso ((periodBase p.val ℂ_[p.val] d.ε d.hε).comp taylor))
        (unitSingle_periodW_isDerivedComplete d)))

theorem periodUnitPIso_hom : (periodUnitPIso d).hom = periodUnitP d := rfl

/-- Every map `W[0] ⟶ W[0]` after the universe lift is the lift of a scalar. -/
theorem liftW_endo_eq_smul (a : (liftW d).obj (unitSingle d.W) ⟶ (liftW d).obj (unitSingle d.W)) :
    ∃ w : d.W, a = (liftW d).map (w • 𝟙 (unitSingle d.W)) := by
  obtain ⟨y, hy⟩ := uliftDerived_preimage_unitSingle d.W a
  obtain ⟨w, hw⟩ := unitSingle_endo_eq_smul d.W y
  exact ⟨w, hy.symm.trans (congrArg _ hw)⟩

/-- Paper: Complete I.3.5.3.2, p. 103. Cast-free evaluation of `periodChangeViaD` on degree-0
classes: there is one scalar `w : W` such that for every complex `X` of Habiro modules and every
`φ : ℋ[0] ⟶ X`, the comparison sends the class `periodUnitD ≫ periodChangeD.map φ` to `w` times
`periodUnitP ≫ periodChange.map φ`. The scalar is the value at `X = ℋ[0]`; by naturality no
formula for the transport inside `periodChangeViaD` is needed. -/
theorem exists_smul_periodChangeViaD_inv :
    ∃ w : d.W, ∀ (X : DerivedCategory (ModuleCat.{0} Habiro)) (φ : unitSingle Habiro ⟶ X),
      periodUnitD d ≫ (periodChangeD d).map φ ≫ (periodChangeViaD d).inv.app X =
        (liftW d).map (w • 𝟙 (unitSingle d.W)) ≫ periodUnitP d ≫
          (periodChange (cyclo d)).map φ := by
  obtain ⟨w, hw⟩ := liftW_endo_eq_smul d
    (periodUnitD d ≫ (periodChangeViaD d).inv.app _ ≫ (periodUnitPIso d).inv)
  exact ⟨w, fun X φ => chainEval_paste (periodUnitD d) ((periodChangeD d).map φ)
    ((periodChangeViaD d).inv.app X) ((periodChangeViaD d).inv.app _)
    ((periodChange (cyclo d)).map φ) (periodUnitPIso d) _
    ((periodChangeViaD d).inv.naturality φ) hw⟩

/-- The same evaluation for the forward direction of `periodChangeViaD`. -/
theorem exists_smul_periodChangeViaD_hom :
    ∃ w : d.W, ∀ (X : DerivedCategory (ModuleCat.{0} Habiro)) (φ : unitSingle Habiro ⟶ X),
      periodUnitP d ≫ (periodChange (cyclo d)).map φ ≫ (periodChangeViaD d).hom.app X =
        (liftW d).map (w • 𝟙 (unitSingle d.W)) ≫ periodUnitD d ≫ (periodChangeD d).map φ := by
  obtain ⟨w, hw⟩ := liftW_endo_eq_smul d
    (periodUnitP d ≫ (periodChangeViaD d).hom.app _ ≫ (periodUnitDIso d).inv)
  exact ⟨w, fun X φ => chainEval_paste (periodUnitP d) ((periodChange (cyclo d)).map φ)
    ((periodChangeViaD d).hom.app X) ((periodChangeViaD d).hom.app _)
    ((periodChangeD d).map φ) (periodUnitDIso d) _
    ((periodChangeViaD d).hom.naturality φ) hw⟩

end PeriodChangeUnit

end Masullo.Foundations.PrismaticSite

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open Masullo.ADII Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance habiroChainEvalPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance habiroChainEvalPeriodPair (d : PeriodData 2 three) : PeriodPair (cyclo d) :=
  instPeriodPairCyclo (cyclo d)

section ClassPaste

/-- Abstract reassociation: an equation of triple composites persists after a further map. -/
private theorem chainEval_assoc_paste {𝒞 : Type*} [Category 𝒞] {A B C D E B' : 𝒞}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (r : D ⟶ E) (m : A ⟶ A) (a' : A ⟶ B') (b' : B' ⟶ D)
    (h : a ≫ b ≫ c = m ≫ a' ≫ b') : a ≫ b ≫ c ≫ r = m ≫ a' ≫ b' ≫ r := by
  have h' := congrArg (· ≫ r) h
  simp only [Category.assoc] at h'
  exact h'

end ClassPaste

section ClassScalar

open CoherentChange Masullo.Foundations.ChartSite

variable (d : PeriodData 2 three)

local instance habiroChainEvalW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ

/-- The localized degree-0 class, evaluated on `qSiteUnitGen`, of a map out of the lift of
`W[0]`. This is the normalization of `taylorDegZeroClass`. -/
@[expose] def degZeroUnitClass {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : (liftW d).obj (CoherentChange.unitSingle d.W) ⟶ K) :
    (ProperBetaMaster.localized d 0).obj K :=
  ((ProperBetaMaster.localized d 0).map ((qSiteSourceIso d).hom ≫ r)).hom (qSiteUnitGen d)

/-- `taylorDegZeroClass` is the `degZeroUnitClass` of the lifted Taylor morphism. -/
theorem taylorDegZeroClass_eq_degZeroUnitClass
    (x : PeriodLabels.taylorZeroCocycles Gaussian.algebra) :
    taylorDegZeroClass d x = degZeroUnitClass d
      ((liftW d).map (PeriodLabels.taylorDegZeroMorph (cyclo d) Gaussian.algebra x)) :=
  rfl

/-- Composition after the class: `degZeroUnitClass (r ≫ s)` is the localized `H⁰` of `s` applied to
`degZeroUnitClass r`. -/
theorem degZeroUnitClass_comp {K K' : DerivedCategory (ModuleCat.{1} d.W)}
    (r : (liftW d).obj (CoherentChange.unitSingle d.W) ⟶ K) (s : K ⟶ K') :
    degZeroUnitClass d (r ≫ s) =
      ((ProperBetaMaster.localized d 0).map s).hom (degZeroUnitClass d r) := by
  unfold degZeroUnitClass
  rw [← Category.assoc, Functor.map_comp]
  rfl

/-- A scalar `w : W` acting on `W[0]` before a map acts on its class by `w` in `T₃`. -/
theorem degZeroUnitClass_smul (w : d.W) {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : (liftW d).obj (CoherentChange.unitSingle d.W) ⟶ K) :
    degZeroUnitClass d ((liftW d).map (w • 𝟙 (CoherentChange.unitSingle d.W)) ≫ r) =
      algebraMap d.W T₃ w • degZeroUnitClass d r := by
  unfold degZeroUnitClass
  have hs := qSiteSourceIso_smul d w
  have h1 : (qSiteSourceIso d).hom ≫ (liftW d).map (w • 𝟙 (CoherentChange.unitSingle d.W)) ≫ r =
      (NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        (qSiteSourceIso d).hom ≫ r :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hs).symm.trans (Category.assoc _ _ _))
  rw [h1]
  have h := qSiteUnitGen_smul d w
  dsimp only at h
  have hc := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
    ((NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))))
    ((qSiteSourceIso d).hom ≫ r)) (qSiteUnitGen d)
  exact hc.trans ((congrArg (((ProperBetaMaster.localized d 0).map
    ((qSiteSourceIso d).hom ≫ r)).hom) h).trans (map_smul _ _ _))

/-- Paper: Complete I.3.5.3.2, p. 103; Thm. I.3.5.3.2 c5, p. 104. Cast-free evaluation of the
inverse of `periodChangeViaD` (the map underlying `completedDWPeriod`) on localized degree-0
classes: one scalar `w : W` such that for every complex `X` of Habiro modules, every
`φ : ℋ[0] ⟶ X` and every continuation `r` out of `periodChange X`, the class of
`periodUnitD ≫ periodChangeD.map φ ≫ (periodChangeViaD d).inv.app X ≫ r` is `w` times the class
of `periodUnitP ≫ periodChange.map φ ≫ r`. The same `w` serves all `X`, `φ`, `r`; in particular
it is common to the classes of `1` and `z`. -/
theorem exists_smul_degZeroUnitClass_periodChangeViaD_inv :
    ∃ w : d.W, ∀ (X : DerivedCategory (ModuleCat.{0} Habiro))
      (φ : CoherentChange.unitSingle Habiro ⟶ X)
      {K : DerivedCategory (ModuleCat.{1} d.W)} (r : (periodChange (cyclo d)).obj X ⟶ K),
      degZeroUnitClass d (periodUnitD d ≫ (periodChangeD d).map φ ≫
          (periodChangeViaD d).inv.app X ≫ r) =
        algebraMap d.W T₃ w •
          degZeroUnitClass d (periodUnitP d ≫ (periodChange (cyclo d)).map φ ≫ r) := by
  obtain ⟨w, hw⟩ := exists_smul_periodChangeViaD_inv d
  exact ⟨w, fun X φ K r => (congrArg (degZeroUnitClass d)
    (chainEval_assoc_paste _ _ _ r _ _ _ (hw X φ))).trans (degZeroUnitClass_smul d w _)⟩

/-- The inverse of `gaussianPeriodGlobalIso` is the pullback along the inverse scheme
isomorphism. -/
theorem gaussianPeriodGlobalIso_inv :
    (gaussianPeriodGlobalIso d).inv = periodGlobalMap (cyclo d) (gaussianSchemeIso).inv := by
  have h : periodGlobalMap (cyclo d) (gaussianSchemeIso).hom ≫
      periodGlobalMap (cyclo d) (gaussianSchemeIso).inv = 𝟙 _ := by
    have hc := ((periodGlobalFunctor (cyclo d)).map_comp (gaussianSchemeIso).hom.op
      (gaussianSchemeIso).inv.op).symm
    rw [← op_comp, Iso.inv_hom_id, op_id] at hc
    exact hc.trans ((periodGlobalFunctor (cyclo d)).map_id _)
  exact Iso.inv_ext h

/-- On `periodChange` of a map into the Gaussian site complex, the inverse of
`gaussianPeriodGlobalIso` is `periodChange` of the composite with the pullback along the inverse
scheme isomorphism. Classes of the form `periodUnitP ≫ periodChange.map φ` keep this form. -/
theorem periodChange_map_comp_gaussianPeriodGlobalIso_inv
    {A : DerivedCategory (ModuleCat.{0} Habiro)}
    (φ : A ⟶ DerivedCategory.Plus.ι.obj
      (Masullo.Complete.CrystallineSite.completedSiteCohomology (smoothScheme gaussian.hom gs))) :
    (periodChange (cyclo d)).map φ ≫ (gaussianPeriodGlobalIso d).inv =
      (periodChange (cyclo d)).map (φ ≫ DerivedCategory.Plus.ι.map
        (Masullo.Complete.CrystallineSite.PairedSite.completedPullback
          (gaussianSchemeIso).inv)) := by
  rw [gaussianPeriodGlobalIso_inv]
  exact ((periodChange (cyclo d)).map_comp _ _).symm

end ClassScalar

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
