module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Coordinates

/-!
# The comparison on normalized Kummer towers

Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 7.3 and §9.
The Koszul object and the derived décalage here are the objects of the
period chart construction, also for enlarged lists of generating units.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  scalarTopology scalarDiscrete

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "W" => WittVector q (PreTilt (Completed c b U) q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1
local notation "V" => kummerRepresentation c b U

section

private theorem equalKoszul {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    {r : ℕ} (D E : Fin r → Module.End k M) (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i j, Function.Commute (E i) (E j)) (e : D = E) : koszul D hD = koszul E hE := by
  subst E
  rfl

end

private theorem model_eq :
    koszul (generatorDiff (direction c d) V) (generatorDiff_commute (direction c d) V) =
      towerKoszul c b U := by
  let := (towerScalars c b U).toAlgebra
  have e : generatorDiff (direction c d) V = towerDiff c b U := by
    funext i
    refine LinearMap.ext fun x => ?_
    exact (towerDiff_apply c b U i x).symm
  exact equalKoszul (generatorDiff (direction c d) V) (towerDiff c b U)
    (generatorDiff_commute _ _) (towerDiff_commute c b U) e

/-- Paper: BMS Lemma 7.3(ii). Comparison in all degrees with the actual
operators on Witt vectors, for the chosen compatible roots. -/
public def towerCochainMap : continuousCochains c b U ⟶ towerKoszul c b U :=
  continuousKoszulMap (direction c d) V (jointAction c b U) ≫ eqToHom (model_eq c b U)

/-- Paper: BMS Lemma 7.3(ii). Finite Witt truncations in each tilt
coordinate supply the torsion quotients needed for discrete summation. -/
public theorem towerCochainMap_quasiIso : QuasiIso (towerCochainMap c b U) := by
  let := compactGroup c d
  have := continuousKoszulMap_quasiIso V (jointAction c b U) (kummerBasis c d)
    (weakWittLimit c b U)
  unfold towerCochainMap
  exact (quasiIso_iff_comp_right _ (eqToHom (model_eq c b U))).mpr this

attribute [local instance] locallyCompact

/-- The resulting isomorphism with continuous group cohomology in each degree. -/
public def towerCohomologyIso (n : ℕ) :
    (forget₂ (TopModuleCat W₀) (ModuleCat W₀)).obj (continuousCohomology n V) ≅
      (towerKoszul c b U).homology n := by
  have := towerCochainMap_quasiIso c b U
  exact (groupCohomologyIso c b U n).symm ≪≫
    asIso (HomologicalComplex.homologyMap (towerCochainMap c b U) n)

/-- Both models have termwise regular μ. In particular the raw Koszul
model can be used before deriving décalage. -/
public theorem towerTerms_regular (n : ℕ) :
    IsSMulRegular ((towerKoszul c b U).X n) (μ) ∧
    IsSMulRegular ((continuousCochains c b U).X n) (μ) := by
  have hr := (isRegular_iff_mem_nonZeroDivisors.mpr (towerMu_regular c b U)).left
  constructor
  · intro x y h
    funext I
    exact hr (congrFun h I)
  · intro x y h
    exact ContinuousMap.ext fun g => hr (ContinuousMap.congr_fun h g)

section Decalage

variable [PeriodPair c]

/-- The continuous model of local AΩ. -/
@[expose] public def continuousDecalage : CochainComplex (ModuleCat (Ainf c)) ℤ :=
  (decalage (.period c)).obj (continuousCochains c b U)

/-- Apply derived décalage to the actual comparison map. -/
public def towerDecalageMap : continuousDecalage c b U ⟶ towerDecalage c b U :=
  (decalage (.period c)).map (towerCochainMap c b U)

public theorem towerDecalageMap_quasiIso : QuasiIso (towerDecalageMap c b U) :=
  Masullo.ADI.Scholze.gbcC_leta_quasiIso (μ)
    (HomologicalComplex.extendMap (towerCochainMap c b U) ComplexShape.embeddingUpNat)
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (towerCochainMap_quasiIso c b U))

/-- The target really represents derived μ-décalage of the Koszul complex. -/
public theorem towerDecalage_isLEta :
    Masullo.ADII.Hab.IsLEta (μ)
      (DerivedCategory.Q.obj ((towerKoszul c b U).extend ComplexShape.embeddingUpNat))
      (DerivedCategory.Q.obj (towerDecalage c b U)) := by
  have hr := regularMu c (RingHom.id O) (mem_nonZeroDivisors_of_ne_zero (prime_ne c))
  rw [periodMap_id, RingHom.id_apply] at hr
  exact Masullo.ADI.Scholze.leta_isLEta
    (isRegular_iff_mem_nonZeroDivisors.mpr hr).left.isSMulRegular _

/-- The continuous comparison as an isomorphism in the derived category. -/
public def towerDecalageIso : DerivedCategory.Q.obj (continuousDecalage c b U) ≅
    DerivedCategory.Q.obj (towerDecalage c b U) := by
  have := towerDecalageMap_quasiIso c b U
  exact asIso (DerivedCategory.Q.map (towerDecalageMap c b U))

/-- The comparison is induced by décalage of the specified cochain map. -/
public theorem towerDecalageIso_hom :
    (towerDecalageIso c b U).hom =
      DerivedCategory.Q.map ((decalage (.period c)).map (towerCochainMap c b U)) := by
  rfl

end Decalage

section

private def matched {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    {r : ℕ} (D E : Fin r → Module.End k M) (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i j, Function.Commute (E i) (E j)) (e : D = E)
    (p' : koszul D hD = koszul E hE) :
    {i : koszul D hD ≅ koszul E hE // i.hom = eqToHom p' ∧
      ∀ (n : ℕ) (x : (Fin n ↪o Fin r) → M), i.hom.f n x = x} := by
  subst E
  exact ⟨Iso.refl _, rfl, fun _ _ => rfl⟩

private def matchedModel :
    {i : koszul (generatorDiff (direction c d) V) (generatorDiff_commute (direction c d) V) ≅
      towerKoszul c b U // i.hom = eqToHom (model_eq c b U) ∧
        ∀ (n : ℕ) (x : (Fin n ↪o Fin d) → W), i.hom.f n x = x} := by
  let := (towerScalars c b U).toAlgebra
  have e : generatorDiff (direction c d) V = towerDiff c b U := by
    funext i
    refine LinearMap.ext fun x => ?_
    exact (towerDiff_apply c b U i x).symm
  exact matched (generatorDiff (direction c d) V) (towerDiff c b U)
    (generatorDiff_commute _ _) (towerDiff_commute c b U) e (model_eq c b U)

/-- The actual Kummer operators and the operators in the representation
give the same Koszul complex. -/
public def towerKoszulIso :
    koszul (generatorDiff (direction c d) V) (generatorDiff_commute (direction c d) V) ≅
      towerKoszul c b U := (matchedModel c b U).val

public theorem towerKoszulIso_hom_f (n : ℕ) (x : (Fin n ↪o Fin d) → W) :
    (towerKoszulIso c b U).hom.f n x = x :=
  (matchedModel c b U).property.2 n x

public theorem towerKoszulIso_comparison :
    continuousKoszulMap (direction c d) V (jointAction c b U) ≫
      (towerKoszulIso c b U).hom = towerCochainMap c b U := by
  exact congrArg (continuousKoszulMap (direction c d) V (jointAction c b U) ≫ ·)
    (matchedModel c b U).property.1

end

end Masullo.Foundations.PrismaticSite.AOmega
