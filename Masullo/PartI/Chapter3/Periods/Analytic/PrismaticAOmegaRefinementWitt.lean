module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementIntegral
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Cochains

/-!
# Reindexing on the Witt nerve

Paper: Complete I.3.5.3.1, p. 102. Witt transport through the two integral charts
computes the given continuous inflation map.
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

local notation "q" => p.val
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Γ" => analyticPlus X
local notation "S" => ProEtale.analyticData X hn
local notation "φ" => EnlargedKummer.reindex c b U V _ (periodUnits_frame c F s)

local instance limitsWittRefinement : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn


open FixedCech
local notation "I" => integralPresheaf S Γ
local notation "Z" k:max => frameFibrePowers c F k
local notation "Z'" k:max => periodFibrePowers c F s k
local notation "H" k:max => (Fin k → gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c])
local notation "H'" k:max => (Fin k → gamma q s.val.card 𝒪[Cyclo.C c])
local notation "π" => frameSlots c F s
local notation "j" k:max => functions c b U V π φ k
local notation "r" k:max => onPowers (restrictTower c F s) (Z k) (Z' k)
local notation "t" k:max => restrictStages (restrictTower c F s) (Z k) (Z' k)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

attribute [local instance] scalarTopology scalarDiscrete
attribute [local instance] frameNerve_nonunit periodNerve_nonunit nerve_nonunit

local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "D'ₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Z' k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "C'ₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z' k)))
local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "T'ₖ" k:max => WittVector q (PreTilt (C'ₖ k : CommRingCat) q)
local notation "L" k:max => LocallyConstant (H k) (plus c b U)
local notation "L'" k:max => LocallyConstant (H' k) (plus c b V)
local notation "Rep" J:max => kummerRepresentation c b J
local notation "gₖ" k:max =>
  @pullWitt q hp (Dₖ k) (D'ₖ k) (frameNerve_nonunit c E F k)
    (periodNerve_nonunit c F s k) (CategoryTheory.Functor.map I (Quiver.Hom.op (r k)))

private structure Square (A B C D : CommRingCat.{0}) where
  e : A ≅ B
  d : C ≅ D
  g : A ⟶ C
  u : B ⟶ D
  w : e.hom ≫ u = g ≫ d.hom

private theorem Square.witt (p : ℕ) [Fact p.Prime]
    (A B C D : CommRingCat.{0})
    [Fact ¬IsUnit (p : (completeRing p).obj A)] [Fact ¬IsUnit (p : (completeRing p).obj B)]
    [Fact ¬IsUnit (p : (completeRing p).obj C)] [Fact ¬IsUnit (p : (completeRing p).obj D)]
    (a : Square A B C D)
    (x : WittVector p (PreTilt ((completeRing p).obj A : CommRingCat) p)) :
    transportWitt p a.d (pullWitt p a.g x) = pullWitt p a.u (transportWitt p a.e x) :=
  transportWitt_naturality p _ _ _ _ a.w x

private def theSquare (k : ℕ) : Square (Dₖ k) (CommRingCat.of (L k))
    (D'ₖ k) (CommRingCat.of (L' k)) where
  e := (frameNerveIntegral c E F k).toCommRingCatIso
  d := (periodNerveIntegral c F s k).toCommRingCatIso
  g := (I).map (r k).op
  u := CommRingCat.ofHom (j k)
  w := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact (integral_reindex c F s k y).symm

theorem transport_reindex (k : ℕ) (x : Tₖ k) :
    @transportWitt q hp (D'ₖ k) (CommRingCat.of (L' k))
        (periodNerve_nonunit c F s k) (nerve_nonunit c b V k)
        (periodNerveIntegral c F s k).toCommRingCatIso ((gₖ k) x) =
      @pullWitt q hp (CommRingCat.of (L k)) (CommRingCat.of (L' k))
        (nerve_nonunit c b U k) (nerve_nonunit c b V k) (CommRingCat.ofHom (j k))
        (@transportWitt q hp (Dₖ k) (CommRingCat.of (L k))
          (frameNerve_nonunit c E F k) (nerve_nonunit c b U k)
          (frameNerveIntegral c E F k).toCommRingCatIso x) := by
  have h := @Square.witt q hp (Dₖ k) (CommRingCat.of (L k))
    (D'ₖ k) (CommRingCat.of (L' k)) (frameNerve_nonunit c E F k) (nerve_nonunit c b U k)
    (periodNerve_nonunit c F s k) (nerve_nonunit c b V k)
    (theSquare c F s k) x
  exact h

/-- The map induced by the geometric refinement is exactly the group-cochain inflation. -/
theorem witt_reindex (k : ℕ) (x : Tₖ k) :
    (show C(H' k, (Rep V).V) from ((frameInflate c F s).f k).hom
      (frameNerveWitt c E F k x)) = periodNerveWitt c F s k ((gₖ k) x) := by
  apply ContinuousMap.ext
  intro g
  refine (frameInflate_apply c F s k (frameNerveWitt c E F k x) g).trans ?_
  have e := transport_reindex c F s k x
  have h := functions_witt c b U V π φ k
    (@transportWitt q hp (Dₖ k) (CommRingCat.of (L k))
      (frameNerve_nonunit c E F k) (nerve_nonunit c b U k)
      (frameNerveIntegral c E F k).toCommRingCatIso x) g
  have a := frameNerveWitt_apply c E F k x
  have a' := periodNerveWitt_apply c F s k ((gₖ k) x)
  refine (congrArg (fun y => JacksonLog.reindexWitt c F s (y (project c π ∘ g))) a).trans ?_
  refine h.symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun y => y g) a').symm
  exact congrArg (fun z => nerveWittEquiv c b V k z g) e.symm


end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
