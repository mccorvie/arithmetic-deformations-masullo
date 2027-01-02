module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Period

/-!
# The comparison over the affine generic fibre

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `A` be a smooth integral
algebra. The generic fibre of its scalar extension is an affine scheme over the field `C`, and the
ring of the affinoid `affineGeneric c A` is an algebra over its ring. We specialize the comparison
square to this map. This is the affine case. We also give the square for a scheme over `C` with a
morphism from the affine generic fibre, for example a chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta IntegralEtale
open AlgebraicGeometry (Scheme Spec)
open scoped TensorProduct NormedField Valued
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (A : smoothZ.FullSubcategory)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale schemes over a scheme over `C` have étale
analytifications. -/
theorem cycloGeometry {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of c.C)} (D : SchemeCover s) :
    Geometry D :=
  geometry_of_standard (standardCharts (p := p.val) (Period.pseudo c)) D

attribute [local instance] cycloGeometry

/-- The map from the ring of the algebraic generic fibre to the ring of the affinoid. -/
def fibrePoint : (Period.coordinates c A).D →+* (fibreTest c A).R :=
  (Test.pull (B := fibreTest c A) (Period.coordinates c A).iso.inv).toRingHom.comp
    ((Period.coordinates c A).P.point 0)

/-- On the scalar extension of `A` the map is the canonical map to the affinoid ring. -/
theorem fibrePoint_apply
    (x : 𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj A)) :
    fibrePoint c A (algebraMap _ (Period.coordinates c A).D x) =
      affineGeneric.coefficient c A (affineGeneric.modelTensor c A x) := by
  let X := Period.coordinates c A
  have h := congrArg (Test.pull (B := fibreTest c A) X.iso.inv).toRingHom (X.iso_apply x)
  refine h.symm.trans ?_
  have e : X.iso.inv ≫ X.iso.hom = 𝟙 (fibreTest c A).space := X.iso.inv_hom_id
  have h₁ := Test.pull_comp (B := fibreTest c A) X.iso.inv X.iso.hom
  have h₂ : (Test.pull (B := fibreTest c A) X.iso.inv).comp (Test.pull X.iso.hom) =
      Test.pull (𝟙 (fibreTest c A).space) :=
    h₁.symm.trans (congrArg (fun k ↦ Test.pull (B := fibreTest c A) (C := fibreTest c A) k) e)
  refine (DFunLike.congr_fun (Pair.Hom.toRingHom_comp _ _) _).symm.trans ?_
  refine (congrArg (fun k : Pair.Hom (fibreTest c A).pair (fibreTest c A).pair ↦
    k.toRingHom _) h₂).trans ?_
  rw [Test.pull_id]
  rfl

/-- The structure morphism of the algebraic generic fibre. -/
@[expose] def genericStructure :
    Spec (CommRingCat.of (Period.coordinates c A).D) ⟶ Spec (CommRingCat.of c.C) :=
  sp (algebraMap c.C (Period.coordinates c A).D)

/-- The map to the affinoid ring is a map over the field `C`, bounded on its integers. -/
theorem fibrePoint_over : ∃ f : Pair.Hom (base c.C) (fibreTest c A).pair,
    sp (fibrePoint c A) ≫ genericStructure c A = sp f.toRingHom := by
  let X := Period.coordinates c A
  obtain ⟨f, hf⟩ := X.P.point_over 0
  refine ⟨(Test.pull (B := fibreTest c A) X.iso.inv).comp f, ?_⟩
  rw [genericStructure, ← sp_comp]
  refine congrArg sp (RingHom.ext fun k ↦ ?_)
  rw [Pair.Hom.toRingHom_comp]
  exact congrArg _ (hf k)

section Square
variable (D : SchemeCover (genericStructure c A))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism from the affinoid to the
analytification of the algebraic generic fibre. -/
def fibreChart : affineGeneric c A ⟶ D.space :=
  analyticChart D (sp (fibrePoint c A)) (fibrePoint_over c A)

theorem fibreChart_def :
    fibreChart c A D = analyticChart D (sp (fibrePoint c A)) (fibrePoint_over c A) := by
  rfl

/-- The morphism from the affinoid is the one given by the functions of the algebraic generic
fibre. -/
theorem fibreChart_agrees :
    Agrees D (fibreChart c A D)
      (Spec.map (testFunctions (fibreTest c A)).inv ≫ sp (fibrePoint c A)) :=
  analyticChart_agrees D _ _

theorem fibre_noetherian : (affineGeneric c A).IsLocallyNoetherianAnalytic :=
  test_noetherian (fibreTest c A)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The comparison square for the
affine generic fibre. The comparison for the affinoid after restriction along the map of rings is
the comparison for the algebraic generic fibre followed by restriction to the affinoid. -/
theorem fibreComparison_square (n : ℕ) :
    finiteEtaleMap (sp (fibrePoint c A)) n ≫ fibreComparison c A n =
      globalComparison D n ≫
        analyticRestriction (locallyNoetherian D) (fibre_noetherian c A) (fibreChart c A D) n := by
  rw [fibreComparison_def, fibreChart_def]
  exact globalComparison_square D (fibreTest_uniformizer c A) _ (fibrePoint_over c A) n

variable {Y : Scheme.{0}} {t : Y ⟶ Spec (CommRingCat.of c.C)} (E : SchemeCover t)
  (f : Spec (CommRingCat.of (Period.coordinates c A).D) ⟶ Y)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The comparison square for a scheme `Y` over `C`
with a chart given by the affine generic fibre of a smooth integral algebra. -/
theorem fibreComparison_chart_square (hf : f ≫ t = genericStructure c A)
    (n : ℕ) :
    finiteEtaleMap f n ≫ finiteEtaleMap (sp (fibrePoint c A)) n ≫ fibreComparison c A n =
      globalComparison E n ≫
        analyticRestriction (locallyNoetherian E) (fibre_noetherian c A)
          (fibreChart c A D ≫ D.map E f hf) n := by
  rw [fibreComparison_def, fibreChart_def]
  exact globalComparison_chart_square D E (fibreTest_uniformizer c A) _ (fibrePoint_over c A)
    f hf n

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The chart square for `ProperBeta.algToAn`, given
the equality with its defining formula. -/
theorem algToAn_chart_square (hf : f ≫ t = genericStructure c A)
    (n : ℕ) (e : algToAn E n = globalComparison E n) :
    finiteEtaleMap f n ≫ finiteEtaleMap (sp (fibrePoint c A)) n ≫ fibreComparison c A n =
      algToAn E n ≫
        analyticRestriction (locallyNoetherian E) (fibre_noetherian c A)
          (fibreChart c A D ≫ D.map E f hf) n :=
  (fibreComparison_chart_square c A D E f hf n).trans
    (congrArg (fun k ↦ k ≫ analyticRestriction _ _ _ _) e.symm)

end Square

end Masullo.Complete.BettiLattices.FormalGluing
