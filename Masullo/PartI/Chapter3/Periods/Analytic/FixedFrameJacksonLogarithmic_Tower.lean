module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Scale
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower

/-!
# The comparison with the continuous cochain model

Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 7.3 and Theorem 9.4(iii).
The raw map uses the actual equivariant map of coefficients. There are
two degree factors in the map to the raw complex, one from the change
of basis and one from undoing division by μ.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory TauCeti TauCeti.Perfectoid Masullo.ADII Masullo.ADI.Primewise
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

variable {A : Type} [CommRing A] (F : VerySmallFrame A)
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "θ" => WittVector.fontaineTheta T q
local notation "S" => Polynomial ℤ
local notation "R" => S ⊗[ℤ] A
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Ap" => AdicCompletion (phIdeal p S) S
local notation "V" => coefficients p (periodScalars c) (periodIdeal c) A
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
local instance comparisonScalars : Algebra W₀ W := (towerScalars c b U).toAlgebra
local notation "hD" => divided_commute p (periodScalars c) (periodIdeal c) (frame F)

/-- Koszul complex on the *undivided* coordinate differences. -/
@[expose] def raw : CochainComplex (ModuleCat.{0} W₀) ℕ :=
  koszul _ (scaled_commute (μ) hD)

/-- The coefficientwise comparison with the tower. -/
def rawMap : raw c F ⟶ towerKoszul c b U :=
  koszulMap (scaled_commute (μ) hD) (towerDiff_commute c b U)
    (toWitt c F) (toWitt_difference c F)

theorem rawMap_apply (n : ℕ) (x : (Fin n ↪o Fin F.d) → V) (K : Fin n ↪o Fin F.d) :
    (rawMap c F).f n x K = toWitt c F (x K) := by rfl

/-- The map to the raw tower, in the original Jackson basis. -/
def jacksonToTower : periodJackson c F ⟶ towerKoszul c b U :=
  (jacksonIso c F).hom ≫ scaleMap (μ) hD ≫ rawMap c F

theorem jacksonToTower_fac :
    jacksonToTower c F = (jacksonIso c F).hom ≫ scaleMap (μ) hD ≫ rawMap c F := by rfl

theorem jacksonToTower_apply (n : ℕ) (x : (Fin n ↪o Fin F.d) → H) (K : Fin n ↪o Fin F.d) :
    (jacksonToTower c F).f n (includeCoeff p (periodScalars c) (periodIdeal c) x) K =
      (μ) ^ n • hPoint c F ((∏ j, (frame F).t (K j)) * x K) := by
  let z := (jacksonIso c F).hom.f n (includeCoeff p (periodScalars c) (periodIdeal c) x)
  refine (rawMap_apply c F n ((scaleMap (μ) hD).f n z) K).trans ?_
  refine (congrArg (toWitt c F) (scaleMap_apply (μ) hD n z K)).trans ?_
  refine (map_smul (toWitt c F) ((μ) ^ n) (z K)).trans ?_
  exact congrArg ((μ) ^ n • ·)
    ((congrArg (toWitt c F) (jacksonIso_apply c F n x K)).trans (toWitt_apply c F _))

/-- The continuous comparison is a roof. This is its commuting square on
cohomology, using the actual continuous cochain map on the right. -/
theorem continuous_square (n : ℕ) :
    ∃! f : (periodJackson c F).homology n ⟶ (continuousCochains c b U).homology n,
      f ≫ HomologicalComplex.homologyMap (towerCochainMap c b U) n =
        HomologicalComplex.homologyMap (jacksonToTower c F) n := by
  have := towerCochainMap_quasiIso c b U
  let e := asIso (HomologicalComplex.homologyMap (towerCochainMap c b U) n)
  let g := HomologicalComplex.homologyMap (jacksonToTower c F) n
  refine ⟨g ≫ e.inv, ?_, fun f hf => ?_⟩
  · change (g ≫ e.inv) ≫ e.hom = g
    exact (Iso.eq_comp_inv e).mp rfl
  · exact (Iso.eq_comp_inv e).mpr hf

attribute [local instance] HasDerivedCategory.standard
/-- The roof in the derived category, before applying décalage. -/
theorem derived_square :
    ∃! f : DerivedCategory.Q.obj ((periodJackson c F).extend ComplexShape.embeddingUpNat) ⟶
        DerivedCategory.Q.obj ((continuousCochains c b U).extend ComplexShape.embeddingUpNat),
      f ≫ DerivedCategory.Q.map
          (HomologicalComplex.extendMap (towerCochainMap c b U) ComplexShape.embeddingUpNat) =
        DerivedCategory.Q.map
          (HomologicalComplex.extendMap (jacksonToTower c F) ComplexShape.embeddingUpNat) := by
  let a := HomologicalComplex.extendMap (towerCochainMap c b U) ComplexShape.embeddingUpNat
  have : QuasiIso a := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
    (towerCochainMap_quasiIso c b U)
  let e := asIso (DerivedCategory.Q.map a)
  let g := DerivedCategory.Q.map
    (HomologicalComplex.extendMap (jacksonToTower c F) ComplexShape.embeddingUpNat)
  exact ⟨g ≫ e.inv, (Iso.eq_comp_inv e).mp rfl, fun _ hf => (Iso.eq_comp_inv e).mpr hf⟩

local notation "L" => decalage (QBase.period c)

/-- The corresponding square after derived décalage on the raw models. -/
theorem decalage_square :
    ∃! f : DerivedCategory.Q.obj ((L).obj (raw c F)) ⟶
        DerivedCategory.Q.obj (continuousDecalage c b U),
      f ≫ (towerDecalageIso c b U).hom = DerivedCategory.Q.map ((L).map (rawMap c F)) := by
  let e := towerDecalageIso c b U
  let g := DerivedCategory.Q.map ((L).map (rawMap c F))
  refine ⟨g ≫ e.inv, ?_, fun f hf => ?_⟩
  · change (g ≫ e.inv) ≫ e.hom = g
    exact (Iso.eq_comp_inv e).mp rfl
  · exact (Iso.eq_comp_inv e).mpr hf

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
