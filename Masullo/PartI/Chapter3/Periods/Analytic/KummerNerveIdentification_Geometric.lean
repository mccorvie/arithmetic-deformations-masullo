module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Selection
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Integral
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Geometric_Imports

/-!
# Finite geometric levels of the actual period cover

Paper: Complete I.3.5.3.1, p. 102. The geometric fibre powers are
affinoid finite étale over the base, and their coefficient ring is
identified with the formal model with p inverted.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem powerFinite {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    {Y : AnalyticEtale X} {f : Y ⟶ AnalyticEtale.base hX}
    (hf : AffinoidFiniteEtale Y.π) {k : ℕ}
    {Z : AnalyticEtale X} {g : Z ⟶ AnalyticEtale.base hX} (h : IsFibrePower f k g) :
    AffinoidFiniteEtale Z.π := by
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  let F := AnalyticEtale.toAdic X
  have he {W : AnalyticEtale X} (a : W ⟶ AnalyticEtale.base hX) : F.map a = W.π :=
    (Category.comp_id _).symm.trans (AnalyticEtale.w a)
  have h' : AffinoidFiniteEtale (F.map f) := (he f).symm ▸ hf
  induction k generalizing Z with
  | zero =>
    obtain ⟨i,_,_⟩ := h
    rw [← AnalyticEtale.w i]
    apply AffinoidFiniteEtale.comp _ hf
    intro A _ a
    exact ⟨A, 𝟙 _, a ≫ inv (F.map i),
      IsPullback.of_horiz_isIso ⟨by simp [F]⟩, by
        erw [FiniteChart, ofPairHomEquiv_id]
        exact Pair.Hom.isFiniteEtale_id _⟩
  | succ k ih =>
    obtain ⟨W,r,u,v,hr,hs,_⟩ := h
    rw [← AnalyticEtale.w v]
    exact (h'.baseChange (hs.map F).flip).comp (ih hr)

private def genericEquiv (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    GenericRing p A ≃+* GenericRing p B := by
  refine RingEquiv.ofRingHom (localMap p _ _ e.toRingHom) (localMap p _ _ e.symm.toRingHom)
    (generic_ext p fun x => ?_) (generic_ext p fun x => ?_)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap B _) (e.apply_symm_apply x)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap A _) (e.symm_apply_apply x)

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "V" => periodTower c F s
local notation "M" n:max => (periodModel c F s n)
local notation "D" n:max => FiniteModel.chart (M n)
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Y" => op (periodObject c F s)

local instance finitePowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

/-- Change of scalar coordinates on the affine generic fibre. -/
def periodScalars : (affineChart c E).R ≃+* GenericRing q A :=
  genericEquiv q (formalEquiv c F).symm

theorem periodScalars_over (n : ℕ) (x : (affineChart c E).R) :
    localMap q (GenericRing q A) (K n) (base c b U n) (periodScalars c F x) =
      periodMap c F s n x := by
  suffices h : (localMap q (GenericRing q A) (K n) (base c b U n)).comp
      (periodScalars c F).toRingHom = periodMap c F s n from DFunLike.congr_fun h x
  apply generic_ext q («B» := Model)
  intro y
  apply ProEtale.intoK_injective c b U n
  change intoK c b U n (localMap q (GenericRing q A) (K n) (base c b U n)
    (localMap q (GenericRing q Model) (GenericRing q A) (formalEquiv c F).symm.toRingHom
      (algebraMap Model _ y))) = _
  rw [localMap_apply, localMap_apply, ← modelToK_apply, modelToK_base]
  exact (periodMap_model c F s n y).symm

theorem periodPower_finite (k n : ℕ) :
    AffinoidFiniteEtale ((periodFibrePowers c F s k).W.F.obj (op n)).π :=
  powerFinite hn («Y» := (M n).obj) (affinoidFiniteEtale_of_chart (M n).finiteπ)
    ((periodFibrePowers c F s k).stage (op n))

end Masullo.Foundations.PrismaticSite.AOmega
