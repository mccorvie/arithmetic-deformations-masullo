module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_DegreeZeroBridge
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Calibration_Imports

/-!
# Gaussian c5: reduction of the degree-0 calibrations to one class equation each

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; BMS
Theorem 5.7. Task 2503.

* `uliftDerived_preimage_unitSingle`: every map between the universe lifts of `A[0]` and of a
  derived object `K` is the lift of a map `A[0] ⟶ K`. `A[0]` is K-projective, and no
  representability `Hom(A[0], K) ≃ H⁰(K)` is used.
* `gaussianSingletonChain`: the chain `completedDWPeriod`, inverse pullback along
  `gaussianSchemeIso`, `singletonHabiroLeg` of calibration equation (ii).
* `qSiteComparisonClass d x`: the localized degree-0 class of
  `qSiteMorph x ≫ taylorQ⁻¹ ≫ gaussianSingletonChain⁻¹`.
* `degreeZeroCalibration_iff`, `degreeZeroCalibration_iff_forward`: `DegreeZeroCalibration d w q x`
  holds iff `w • qSiteComparisonClass d x` is the localized crystalline class of `1 ⊗ q`
  (equivalently, the chain followed by `taylorQ` sends that class to `w` times the class of
  `qSiteMorph x`).
* `degreeZeroCalibration_gaussian_iff`, `no_gaussian_descent_objectwise_of_cover_and_classes`: the
  Gaussian pair `(1, z)` and the c5 obstruction from the two class equations.

The two class equations themselves are not proved here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

section Preimage

universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category D]

/-- Surjectivity of a functor on a Hom-set is invariant under isomorphisms of source and
target. -/
private theorem calib_preimage_transport (F : C ⥤ D) {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    (h : ∀ f : F.obj X' ⟶ F.obj Y', ∃ y : X' ⟶ Y', F.map y = f) (f : F.obj X ⟶ F.obj Y) :
    ∃ y : X ⟶ Y, F.map y = f := by
  obtain ⟨y, hy⟩ := h (F.map eX.inv ≫ f ≫ F.map eY.hom)
  refine ⟨eX.hom ≫ y ≫ eY.inv, ?_⟩
  rw [F.map_comp, F.map_comp, hy]
  simp only [Category.assoc, ← F.map_comp, ← F.map_comp_assoc, eX.hom_inv_id, eY.hom_inv_id,
    F.map_id, Category.id_comp, Category.comp_id]

end Preimage

variable (A : Type) [CommRing A]


/-- The lifted free module `ULift A` is projective in `ModuleCat.{1} A`. -/
private theorem calib_ulift_projective :
    Projective ((ModuleCat.uliftFunctor.{1, 0} A).obj (ModuleCat.of A A)) := by
  have : Module.Projective A (ULift.{1} A) :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := A) (M := A)).symm
  exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A (ULift.{1} A))

/-- A projective object placed in degree `0` is a K-projective cochain complex. -/
private theorem calib_single_isKProjective {C : Type*} [Category C] [Abelian C] (P : C)
    [Projective P] :
    CochainComplex.IsKProjective ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P) := by
  have : ∀ n : ℤ, Projective (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj P).X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 P).symm
        inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P n hn).projective
  exact CochainComplex.isKProjective_of_projective _ 0

/-- Paper: Complete I.3.5.3.2 c5, p. 104 (auxiliary). Every map from the lift of `A[0]` to the
lift of a derived object `K` along the universe lift `ULift : ModuleCat.{0} A ⥤ ModuleCat.{1} A` is
the lift of a map `A[0] ⟶ K`. Proof: `A[0]` and its lift are K-projective, so maps out of them in
the derived category are homotopy classes of chain maps (`Qh_map_bijective`), and the universe lift
is full on chain maps. -/
theorem uliftDerived_preimage_unitSingle {K : DerivedCategory (ModuleCat.{0} A)}
    (f : (ModuleCat.uliftFunctor.{1, 0} A).mapDerivedCategory.obj (unitSingle A) ⟶
      (ModuleCat.uliftFunctor.{1, 0} A).mapDerivedCategory.obj K) :
    ∃ y : unitSingle A ⟶ K, (ModuleCat.uliftFunctor.{1, 0} A).mapDerivedCategory.map y = f := by
  let S := (HomologicalComplex.single (ModuleCat.{0} A) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of A A)
  refine calib_preimage_transport _
    (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} A) 0).app (ModuleCat.of A A)))
    (DerivedCategory.Q.objObjPreimageIso K).symm ?_ f
  intro f
  let U := ModuleCat.uliftFunctor.{1, 0} A
  let UH := U.mapHomologicalComplex (ComplexShape.up ℤ)
  let K₀ := DerivedCategory.Q.objPreimage K
  let fac := U.mapDerivedCategoryFactors
  let g : DerivedCategory.Q.obj (UH.obj S) ⟶ DerivedCategory.Q.obj (UH.obj K₀) :=
    (fac.app S).inv ≫ f ≫ (fac.app K₀).hom
  have hP : CochainComplex.IsKProjective (UH.obj S) := by
    have : CochainComplex.IsKProjective ((U ⋙
        HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A)) :=
      haveI := calib_ulift_projective A
      calib_single_isKProjective (U.obj (ModuleCat.of A A))
    exact CochainComplex.isKProjective_of_iso
      ((HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.up ℤ) 0).app
        (ModuleCat.of A A)).symm
  let qQh := DerivedCategory.quotientCompQhIso (ModuleCat.{1} A)
  obtain ⟨h, hh⟩ := (CochainComplex.IsKProjective.Qh_map_bijective _
    ((HomotopyCategory.quotient _ _).obj (UH.obj K₀))).surjective
    (qQh.hom.app _ ≫ g ≫ qQh.inv.app _)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective h
  obtain ⟨ψ, rfl⟩ := UH.map_surjective φ
  refine ⟨DerivedCategory.Q.map ψ, ?_⟩
  have e1 := U.mapDerivedCategoryFactors_hom_naturality ψ
  have e2 : DerivedCategory.Q.map (UH.map ψ) = g := by
    have := qQh.hom.naturality (UH.map ψ)
    simp only [Functor.comp_map] at this
    rw [← cancel_epi (qQh.hom.app _), ← this, hh]
    simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← cancel_mono (fac.hom.app K₀)]
  rw [e1, e2]
  simp only [Functor.comp_obj, Iso.app_inv, Iso.app_hom, Iso.hom_inv_id_app_assoc, g, fac]

end Masullo.Foundations.PrismaticSite.CoherentChange

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec IsProper)
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure Masullo.ADII.Hab.TaylorNatural
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "SmSch" => Masullo.ADII.Descent.smoothSchemes.FullSubcategory

local instance calibrationPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

/-- The canonical period pair `instPeriodPairCyclo`, pinned for the cyclotomic data at `p = 3`. -/
local instance calibrationPeriodPair (d : PeriodData 2 three) : PeriodPair (cyclo d) :=
  instPeriodPairCyclo (cyclo d)

section Calibration

open CoherentChange Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open ProperBeta EtaleComparison

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "G(" R ")" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)
local notation "GaussA" => G(B₂)
local notation "gaussZ" => AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial B₂)
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable (d : PeriodData 2 three)

local instance calibrationW : CommRing d.W := PeriodData.instCommRingW d
local notation "T₃" => Localization.Away d.μ
local notation "P₀" => framePolynomial (QBase.period (cyclo d)) Gaussian.frame
local notation "Kg" => completedDW d (siteD gaussian.hom gs)
local instance calibrationLaurent : Algebra L₂ T₃ := d.toTp.toAlgebra

/-- The scalar action of `W` on the degree-0 class of a map out of `qSiteSource d`. -/
private theorem calib_class_smul_source (w : d.W) {K : DerivedCategory (ModuleCat.{1} d.W)}
    (r : qSiteSource d ⟶ K) :
    ((ProperBetaMaster.localized d 0).map ((NormalizedLimit.liftComplex d.W).map
        ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) ≫
        r)).hom (qSiteUnitGen d) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d) := by
  have h := qSiteUnitGen_smul d w
  dsimp only at h
  have hc := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
    ((NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W)))) r)
    (qSiteUnitGen d)
  exact hc.trans ((congrArg (((ProperBetaMaster.localized d 0).map r).hom) h).trans
    (map_smul _ _ _))

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The comparison chain of the
calibration equation (ii): `completedDWPeriod` from the lifted completed crystalline complex of
the Gaussian scheme to its global period sections, the inverse pullback along `gaussianSchemeIso`,
and the singleton Habiro-side leg to the completed Taylor sections of `Gaussian.algebra`. -/
@[expose] def gaussianSingletonChain :
    (liftW d).obj Kg ≅ (taylorOverPeriod (cyclo d)).obj Gaussian.algebra :=
  completedDWPeriod d gaussian.hom gs ≪≫ (gaussianPeriodGlobalIso d).symm ≪≫
    singletonHabiroLeg (cyclo d) Gaussian.algebra

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Theorem 16.16. The degree-0 class of
`x : ℤ[1/2][i]` transported to the crystalline side: the q-site morphism `qSiteMorph x`, the
inverse of `taylorQ` at `Gaussian.algebra` and the inverse of `gaussianSingletonChain` (localized
and in `H⁰`, evaluated on `qSiteUnitGen`). -/
@[expose] def qSiteComparisonClass [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (x : GaussA) :
    (ProperBetaMaster.localized d 0).obj ((liftW d).obj Kg) :=
  ((ProperBetaMaster.localized d 0).map (qSiteMorph (cyclo d) rfl x ≫
      (taylorQ (cyclo d)).inv.app Gaussian.algebra ≫
      (singletonHabiroLeg (cyclo d) Gaussian.algebra).inv ≫ (gaussianPeriodGlobalIso d).hom ≫
      (completedDWPeriod d gaussian.hom gs).inv)).hom (qSiteUnitGen d)

/-- The inverse of `gaussianSingletonChain` as a composite. -/
theorem gaussianSingletonChain_inv :
    (gaussianSingletonChain d).inv = (singletonHabiroLeg (cyclo d) Gaussian.algebra).inv ≫
      (gaussianPeriodGlobalIso d).hom ≫ (completedDWPeriod d gaussian.hom gs).inv :=
  Category.assoc _ _ _

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The three calibration equations of
`DegreeZeroCalibration d w q x` are equivalent to one class equation: `w` times the transported
q-site class `qSiteComparisonClass d x` is the localized crystalline class of `1 ⊗ q`. The maps
`σ` and `y` are forced by equations (ii) and (iii). For the converse, `y` exists by
`uliftDerived_preimage_unitSingle`. -/
theorem degreeZeroCalibration_iff [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (w : d.W) (q : Q₀) (x : GaussA) :
    DegreeZeroCalibration d w q x ↔
      algebraMap d.W T₃ w • qSiteComparisonClass d x =
        ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
          (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ q))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (NormalizedLimit.liftComplex d.W).map
      ((CochainComplex.single₀ (ModuleCat.{0} d.W)).map (w • 𝟙 (ModuleCat.of d.W d.W))) :=
    ⟨_, rfl⟩
  let C := gaussianSingletonChain d
  let tq := (taylorQ (cyclo d)).app Gaussian.algebra
  let M := qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ C.inv
  have hC : (completedDWPeriod d gaussian.hom gs).hom ≫ (gaussianPeriodGlobalIso d).inv ≫
      (singletonHabiroLeg (cyclo d) Gaussian.algebra).hom = C.hom := rfl
  have hΨ : qSiteComparisonClass d x =
      ((ProperBetaMaster.localized d 0).map M).hom (qSiteUnitGen d) :=
    congrArg (fun r => ((ProperBetaMaster.localized d 0).map
      (qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ r)).hom (qSiteUnitGen d))
      (gaussianSingletonChain_inv d).symm
  have key : ((ProperBetaMaster.localized d 0).map (s ≫ M)).hom (qSiteUnitGen d) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map M).hom (qSiteUnitGen d) := by
    rw [hs]
    exact calib_class_smul_source d w M
  have hsM : ∀ r : qSiteSource d ⟶ (taylorOverPeriod (cyclo d)).obj Gaussian.algebra,
      r = (s ≫ qSiteMorph (cyclo d) rfl x) ≫ tq.inv → r ≫ C.inv = s ≫ M := by
    intro r hr
    rw [hr]
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  constructor
  · rintro ⟨σ, y, hσ, hleg, hq⟩
    have h1 : σ = ((qSiteSourceIso d).hom ≫ (liftW d).map y) ≫ C.inv :=
      (Iso.eq_comp_inv C).mpr (hC ▸ hleg)
    have h2 : (qSiteSourceIso d).hom ≫ (liftW d).map y =
        (s ≫ qSiteMorph (cyclo d) rfl x) ≫ tq.inv :=
      (Iso.eq_comp_inv tq).mpr ((Category.assoc _ _ _).trans (hs ▸ hq))
    exact (congrArg (algebraMap d.W T₃ w • ·) hΨ).trans (key.symm.trans
      ((congrArg (fun r => ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d))
        ((hsM _ h2).symm.trans h1.symm)).trans hσ))
  · intro h
    obtain ⟨y, hy⟩ := uliftDerived_preimage_unitSingle d.W
      ((qSiteSourceIso d).inv ≫ (s ≫ qSiteMorph (cyclo d) rfl x) ≫ tq.inv)
    have hy' : (qSiteSourceIso d).hom ≫ (liftW d).map y =
        (s ≫ qSiteMorph (cyclo d) rfl x) ≫ tq.inv :=
      (congrArg ((qSiteSourceIso d).hom ≫ ·) hy).trans (Iso.hom_inv_id_assoc _ _)
    refine ⟨((qSiteSourceIso d).hom ≫ (liftW d).map y) ≫ C.inv, y, ?_, ?_, ?_⟩
    · exact ((congrArg (fun r => ((ProperBetaMaster.localized d 0).map r).hom (qSiteUnitGen d))
        (hsM _ hy')).trans key).trans ((congrArg (algebraMap d.W T₃ w • ·) hΨ.symm).trans h)
    · exact (Iso.eq_comp_inv C).mp rfl
    · rw [hs] at hy'
      exact (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv tq).mp hy')

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16. The same equivalence in the forward
direction: `DegreeZeroCalibration d w q x` holds iff the comparison chain followed by `taylorQ`
sends the localized crystalline class of `1 ⊗ q` to `w` times the degree-0 class of
`qSiteMorph x`. -/
theorem degreeZeroCalibration_iff_forward [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (w : d.W) (q : Q₀) (x : GaussA) :
    DegreeZeroCalibration d w q x ↔
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
          (qSiteMorph (cyclo d) rfl x)).hom (qSiteUnitGen d) =
        ((ProperBetaMaster.localized d 0).map ((gaussianSingletonChain d).hom ≫
          (taylorQ (cyclo d)).hom.app Gaussian.algebra)).hom
          (((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ q)))) := by
  let C := gaussianSingletonChain d
  let tq := (taylorQ (cyclo d)).app Gaussian.algebra
  let F := (ProperBetaMaster.localized d 0).mapIso (C ≪≫ tq)
  have hcomp : (qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ C.inv) ≫ (C ≪≫ tq).hom =
      qSiteMorph (cyclo d) rfl x :=
    ((Category.assoc _ _ _).trans (congrArg (qSiteMorph (cyclo d) rfl x ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (tq.inv ≫ ·) (C.inv_hom_id_assoc tq.hom)).trans
        tq.inv_hom_id)))).trans (Category.comp_id _)
  have hΨ : qSiteComparisonClass d x = ((ProperBetaMaster.localized d 0).map
      (qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ C.inv)).hom (qSiteUnitGen d) :=
    congrArg (fun r => ((ProperBetaMaster.localized d 0).map
      (qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ r)).hom (qSiteUnitGen d))
      (gaussianSingletonChain_inv d).symm
  have hFΨ : F.hom.hom (algebraMap d.W T₃ w • qSiteComparisonClass d x) =
      algebraMap d.W T₃ w • ((ProperBetaMaster.localized d 0).map
        (qSiteMorph (cyclo d) rfl x)).hom (qSiteUnitGen d) := by
    rw [map_smul, hΨ]
    congr 1
    have h := ConcreteCategory.congr_hom ((ProperBetaMaster.localized d 0).map_comp
      (qSiteMorph (cyclo d) rfl x ≫ tq.inv ≫ C.inv) (C ≪≫ tq).hom) (qSiteUnitGen d)
    exact h.symm.trans (congrArg (fun r => ((ProperBetaMaster.localized d 0).map r).hom
      (qSiteUnitGen d)) hcomp)
  rw [degreeZeroCalibration_iff]
  constructor
  · intro h
    rw [← hFΨ, h]
    rfl
  · intro h
    apply F.toLinearEquiv.injective
    exact hFΨ.trans h

/-- Paper: Complete I.3.5.3.2 c5, p. 104. The two Gaussian calibrations for `1` and `z` with a
common scalar `w` are equivalent to the two class equations for `qSiteComparisonClass` with the
same `w`. -/
theorem degreeZeroCalibration_gaussian_iff [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] :
    (∃ w : d.W, DegreeZeroCalibration d w gaussianQOne 1 ∧
        DegreeZeroCalibration d w gaussianZ gaussZ) ↔
      ∃ w : d.W, algebraMap d.W T₃ w • qSiteComparisonClass d 1 =
          ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne))) ∧
        algebraMap d.W T₃ w • qSiteComparisonClass d gaussZ =
          ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
            (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ))) :=
  exists_congr fun w => and_congr (degreeZeroCalibration_iff d w _ _)
    (degreeZeroCalibration_iff d w _ _)

/-- Paper: Complete I.3.5.3.2 c5, p. 104; BS Remark 16.16 and Theorem 17.2; SGA 4 XVI Thm. 4.1;
BMS Theorem 5.7. The c5 non-descent statement for the actual objectwise comparison, as in
`no_gaussian_descent_objectwise_of_cover_and_splitPull`, with the two calibrations replaced by
the two class equations of `degreeZeroCalibration_gaussian_iff`. -/
theorem no_gaussian_descent_objectwise_of_cover_and_classes (e : Embeddings three)
    [SmallEnvelopes (.period (cyclo d)) Gaussian.algebra P₀]
    [IsIso (smallRes (.period (cyclo d)) Gaussian.algebra P₀)] (t : CoverTaylorQData (cyclo d))
    (ht : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      t.iso Y U = coverTaylorQObjectwiseIso (cyclo d) Y U)
    (w : d.W)
    (h₁ : algebraMap d.W T₃ w • qSiteComparisonClass d 1 =
      ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
        (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianQOne))))
    (h_z : algebraMap d.W T₃ w • qSiteComparisonClass d gaussZ =
      ((ProperBetaMaster.localizationH d 0).hom.app Kg).hom
        (ULift.up ((qIso d gaussian.hom gs gp 0).hom.hom (1 ⊗ₜ gaussianZ))))
    (hplus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (integralRoot e) (integralRoot_sq e) (pulledAffineClass d gaussZ) =
        I • splitPull d (integralRoot e) (integralRoot_sq e) (pulledAffineClass d 1))
    (hminus : ∃ I : T₃, I * I = -1 ∧
      splitPull d (-integralRoot e) (neg_integralRoot_sq e) (pulledAffineClass d gaussZ) =
        I • splitPull d (-integralRoot e) (neg_integralRoot_sq e) (pulledAffineClass d 1)) :
    ¬ ∃ a : Q₀ ≃ₗ[L₂] V₀, ∀ x : Q₀,
      gaussianImage d (unconditionalRealization d) e (a x) =
        properQToFormalObjectwise d gaussian.hom gs gp 0 (1 ⊗ₜ x) :=
  no_gaussian_descent_objectwise_of_cover_and_splitPull d e t ht w
    ((degreeZeroCalibration_iff d w _ _).mpr h₁) ((degreeZeroCalibration_iff d w _ _).mpr h_z)
    hplus hminus

end Calibration

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
