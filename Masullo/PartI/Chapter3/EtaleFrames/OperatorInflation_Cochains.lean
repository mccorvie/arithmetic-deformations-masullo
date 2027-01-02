module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInflation_Augmentation
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRefinement_Marked

/-!
# Almost comparison on the actual inflation of continuous cochains

Paper: Complete I.3.5.3.1, pp. 102–103. Witt evaluation intertwines the two maps before applying décalage. Transport the almost comparison along the two evaluation isomorphisms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued Simplicial
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsInflationCochains : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

open AlgebraicTopology Masullo.ADI.Scholze ConstantsArrow ConstantsAssembly FixedCech
open Masullo.Foundations.ChartSite.NormalizedLimit
open DerivedCategory HomologicalComplex ComplexShape

attribute [local instance 2000] frameSheafify frameGrothendieck

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "a" => affineGenericScalars c E
local notation "M" => analyticPeriodModule c a hn
local notation "L" => largeMod (Ainf c)
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "I" => integralPresheaf S Γ


local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => onNerves c F s
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "WSh" => wittSheaf q (tiltedSheaf S Γ q)
local notation "t" => NatTrans.app (refineCech J R u) M

open ModMuBypass ModMuBypass.Coefficient
local notation "T" => PreTilt 𝒪[Cyclo.C c] q
local notation "α" => fun n => largeUp (Ainf c)
  (fractionalCharacter c n - (1 : WittVector q T))
local notation "ha₀" => AdmissibleTiltedAcyclicity c hn (FixedCech.affineGenericBase c E)



local notation "u₀" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex (largeMod (Ainf c)) (ComplexShape.up ℕ))
  (frameInflate c F s)
local notation "κ" => CategoryTheory.Functor.map Q (extendMap u₀ embeddingUpNat)

private theorem transfer {A B C D : DerivedCategory (ModuleCat.{1} R)}
    (f : A ⟶ B) (g : C ⟶ D) (e : A ⟶ C) (i : B ⟶ D)
    (he : IsIso e) (hi : IsIso i) (w : f ≫ i = e ≫ g) (h : Almost q α g) :
    Almost q α f := by
  refine almost_iso q α g f (asIso e).symm (asIso i).symm ?_ h
  apply (cancel_epi e).mp
  change e ≫ g ≫ inv i = e ≫ inv e ≫ f
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem almost_inflation (ha : ha₀) : Almost q α κ := by
  have hf := FixedCech.preservesConstants c E F
  have hs := PeriodCech.preservesConstants_of_integral c F s (periodNormalization c F s)
  let H := embeddingUpNat.extendFunctor (ModuleCat.{1} R) ⋙ Q
  have he := toFrameWittCech_isIso_of_acyclicity c E F hf ha
  have hi := PeriodCech.enlarged_iso c F s ha hs
  refine transfer c κ (Q.map (extendMap t embeddingUpNat))
    (H.map (toFrameWittCech c E F hf)) (H.map (PeriodCech.toWittCech c F s hs))
    (@CategoryTheory.Functor.map_isIso _ _ _ _ _ _ H _ he)
    (@CategoryTheory.Functor.map_isIso _ _ _ _ _ _ H _ hi) ?_ (almost_refinement c F s ha)
  exact (H.map_comp _ _).symm.trans
    ((congrArg H.map (via_refinement c F s hf hs)).trans (H.map_comp _ _))


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
