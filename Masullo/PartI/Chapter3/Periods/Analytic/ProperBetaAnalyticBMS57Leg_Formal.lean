module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Scalars
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Model

import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Formal_Imports

/-!
# The canonical arrow on cohomology after localization
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local instance padicT : Algebra ℤ_[p.val] Tₚ := (ProperBeta.padicScalars d).toAlgebra

section Models

variable {Y Z : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  {b : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a) (E : ModelCover b) [IsProper a] [Smooth a]

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorems 5.7 and 14.3(iv).
From the cohomology of the actual derived limit of analytic étale
constants to localized formal sections. -/
@[expose] def analyticToFormalOf (hD : WittAnnihilation (cyclo d) D) (i : ℤ) :
    ModuleCat.of Tₚ (Tₚ ⊗[ℤ_[p.val]] analyticH d D i) ≅
      (H₁(Tₚ,i)).obj ((invertMuLarge d).obj (formalSections (cyclo d) D)) :=
  sourceIso d D i ≪≫ (H₁(Tₚ,i)).mapIso
    (localizedIsoLarge d D hD)

theorem analyticToFormalOf_natural [IsProper b] [Smooth b]
    (hD : WittAnnihilation (cyclo d) D) (hE : WittAnnihilation (cyclo d) E)
    (f : Y ⟶ Z) (hf : f ≫ b = a)
    (i : ℤ) :
    ModuleCat.ofHom ((analyticMap d D E f hf i).hom.baseChange Tₚ) ≫
        (analyticToFormalOf d D hD i).hom =
      (analyticToFormalOf d E hE i).hom ≫ (H₁(Tₚ,i)).map (formalPullback d D E f hf) := by
  rw [analyticToFormalOf, analyticToFormalOf, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, sourceIso_natural, Category.assoc, Category.assoc,
    Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
    localizedIsoLarge_naturality, Functor.map_comp]

/-- Paper: Complete I.3.5.3.2, p. 103, BMS Theorems 5.7 and 14.3(iv).
From the cohomology of the actual derived limit of analytic étale
constants to localized formal sections. -/
def analyticToFormal (i : ℤ) :
    ModuleCat.of Tₚ (Tₚ ⊗[ℤ_[p.val]] analyticH d D i) ≅
      (H₁(Tₚ,i)).obj ((invertMuLarge d).obj (formalSections (cyclo d) D)) :=
  sourceIso d D i ≪≫ (H₁(Tₚ,i)).mapIso
    (localizedIsoLarge d D (bms_5_7_proper_smooth_constants_comparison (cyclo d) D))

theorem analyticToFormal_natural [IsProper b] [Smooth b] (f : Y ⟶ Z) (hf : f ≫ b = a)
    (i : ℤ) :
    ModuleCat.ofHom ((analyticMap d D E f hf i).hom.baseChange Tₚ) ≫
        (analyticToFormal d D i).hom =
      (analyticToFormal d E i).hom ≫ (H₁(Tₚ,i)).map (formalPullback d D E f hf) := by
  rw [analyticToFormal, analyticToFormal, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, sourceIso_natural, Category.assoc, Category.assoc,
    Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
    localizedIsoLarge_naturality, Functor.map_comp]

/-- The map is independent of the proof of Witt annihilation. -/
theorem analyticToFormal_eq_of (hD : WittAnnihilation (cyclo d) D) (i : ℤ) :
    analyticToFormal d D i = analyticToFormalOf d D hD i := by
  unfold analyticToFormal analyticToFormalOf
  rfl

open CategoryTheory.Limits in
/-- In negative degrees both endpoints are zero. -/
theorem formal_negative (i : ℤ) (hi : i < 0) :
    IsZero ((H₁(Tₚ,i)).obj ((invertMuLarge d).obj (formalSections (cyclo d) D))) := by
  apply IsZero.of_iso _ (analyticToFormal d D i).symm
  have := ModuleCat.subsingleton_of_isZero (analyticH_negative d D i hi)
  exact ModuleCat.isZero_of_subsingleton _

/-- The formal target in the large module universe. -/
@[expose] def modelTarget (i : ℤ) : ModuleCat.{1} Tₚ :=
  (H₁(Tₚ,i)).obj ((invertMuLarge d).obj (formalSections (cyclo d) D))

/-- Pullback on the formal target. -/
@[expose] def targetMap [IsProper b] (f : Y ⟶ Z) (hf : f ≫ b = a) (i : ℤ) :
    modelTarget d E i ⟶ modelTarget d D i :=
  (H₁(Tₚ,i)).map (formalPullback d D E f hf)

end Models

section Specialize

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)

theorem smoothStructure (s : Smooth g) :
    @Smooth _ _ (show _ ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C]) from structureMap d g) :=
  modelSmooth d g

theorem properStructure (h : IsProper g) :
    @IsProper _ _ (show _ ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C]) from structureMap d g) :=
  modelProper d g

/-- The cohomology of the actual localized formal endpoint of a smooth model. -/
@[expose] def formalH {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (i : ℤ) :
    ModuleCat.{1} Tₚ :=
  have := properStructure d g h
  modelTarget d (model d g s) i

/-- The cohomology of the integral analytic source of a smooth model. -/
@[expose] def integralH {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (i : ℤ) :
    ModuleCat.{1} ℤ_[p.val] :=
  analyticH d (model d g s) i

variable {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)

/-- The map on the analytic limit induced by the base-changed model morphism. -/
@[expose] def integralPull (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ) :
    integralH d Y.hom v i →ₗ[ℤ_[p.val]] integralH d X.hom u i :=
  have := properStructure d Y.hom hY
  (analyticMap d (model d X.hom u) (model d Y.hom v) (modelMap d f) (modelMap_over d f) i).hom

/-- The cohomology map of the specified localized formal pullback. -/
@[expose] def formalPull (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ) :
    formalH d Y.hom v hY i →ₗ[Tₚ] formalH d X.hom u hX i :=
  have := properStructure d X.hom hX
  have := properStructure d Y.hom hY
  have := smoothStructure d X.hom u
  (targetMap d (model d X.hom u) (model d Y.hom v)
    (modelMap d f) (modelMap_over d f) i).hom

end Specialize

end Masullo.Complete.BettiLattices.ProperBetaBMS57
