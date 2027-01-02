module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameLarger
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Inflation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Frame

/-!
# Testing the localized integral source on the labelled frame

Paper: Complete, I.3.5.3.1, p. 102, via BS Theorem 17.2.
For the prescribed integral source it suffices to compare the maps to
one Koszul complex, that of the frame with all its integral labels.
The resulting formula holds for every completed enlargement.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open Masullo.Foundations.ChartSite AlgebraicTopology NormalizedLimit
open IntegralQPeriod GlobalComparison InvertMu
open IntegralSource IntegralSource.FrameNerve
open scoped NormedField Valued Simplicial

private theorem compare_after_map {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A B K T X : C} {Q : D}
    (i : A ⟶ B) (j : B ⟶ X) (h : A ⟶ X) (a : A ⟶ K) (b : B ⟶ T) (w : K ⟶ T)
    (hi : i ≫ j = h) (hs : i ≫ b = a ≫ w) (hb : IsIso (L.map b))
    (u v : Q ⟶ L.obj A) (e : u ≫ L.map (a ≫ w) = v ≫ L.map (i ≫ b)) :
    u ≫ L.map h = v ≫ L.map h := by
  rw [← hs, L.map_comp, ← Category.assoc, ← Category.assoc] at e
  rw [← hi, L.map_comp, ← Category.assoc, ← Category.assoc, (cancel_mono (L.map b)).mp e]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => units c F
local notation "W₀" => Ainf c
local notation "μ" => periodMu c
local notation "L" => liftComplex W₀ ⋙ invertMu μ
local notation "K" => towerCochainMap c b U
local notation "K'" => towerCochainMap c b V

private theorem cochain_isIso : IsIso ((L).map (K')) := by
  let j := ComplexShape.embeddingUpNat
  have h : QuasiIso (HomologicalComplex.extendMap (K') j) :=
    (HomologicalComplex.quasiIso_extendMap_iff (K') j).mpr (towerCochainMap_quasiIso c b V)
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _
    (HomologicalComplex.extendMap (K') j)).mpr h
  have ht : IsIso ((liftComplex W₀).map (K')) := @Functor.map_isIso _ _ _ _ _ _
    (ModuleCat.uliftFunctor.{1,0} W₀).mapDerivedCategory _ hi
  exact @Functor.map_isIso _ _ _ _ _ _ (invertMu μ) _ ht

/-- A single equality for the labelled integral chart implies all the
source normalization equations for the specified isomorphism. -/
theorem source_localized_of_koszul
    (h : ((invertMu μ).map ((source c E F).hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F)) ≫ (L).map ((K) ≫ liftKoszul c F) =
      (invertMu μ).map (directFrame c F) ≫ (L).map (inflate c F ≫ (K')))
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))] :
    (invertMu μ).map ((source c E F).hom ≫ (GlobalComparison.frameDecalageIso c E F).hom) ≫
        (removeEta μ).hom.app (frameCochains c E F) ≫
          (invertMu μ).map ((liftComplex W₀).map (frameInflate c F s)) =
      (invertMu μ).map (directContinuous c F s) := by
  rw [← Category.assoc]
  refine (compare_after_map (L) (inflate c F) (Frame.toEnlargement c F s) (frameInflate c F s)
    (K) (K') (liftKoszul c F) (inflate_comp c F s) (continuous_square c F)
    (cochain_isIso c F) _ _ h).trans ?_
  exact ((invertMu μ).map_comp (directFrame c F)
    ((liftComplex W₀).map (frameInflate c F s))).symm.trans
      (congrArg (invertMu μ).map (directFrame_inflate c F s))

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
