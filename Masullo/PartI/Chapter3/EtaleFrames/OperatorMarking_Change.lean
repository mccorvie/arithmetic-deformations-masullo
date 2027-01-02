module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Source

/-!
# Naturality of the source comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The map of envelopes uses the specified integral generator assignment. The ordinary source square follows by applying the natural mark on all cosimplicial algebras and the actual substitution formula for restrictions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c

namespace Marked

open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open SSet SSet.HomotopyCategory AlgebraRoof.Family
open scoped Simplicial

attribute [local instance] good modelNonunit SplitEnvelope.frameEnvelopes
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "μ" => BEPeriods.parameter c
local notation "ok" => allowed («R» := RW) μ

open AlgebraRoof OperatorSingleton
open Masullo.ADI.Scholze BEDecalage.Residue
open CategoryTheory.MonoidalClosed
open NormalizedLimit

local notation "Rf" => OperatorSingleton.realize (CommRingCat.of (Ainf c))
local notation "Ug" => AlgebraRoof.forget (CommRingCat.of (Ainf c))
local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Base" => (forgetLists c ⋙ Unmarked.baseFunctor c)
local notation "Q₀" => DerivedCategory.Q

theorem source_square {X Y : Marked c} (f : X ⟶ Y) :
    liftNormalizedMap (slotMap c f.ring X.frame Y.frame f.integral) ≫
        (L).map (Levels.sourceMark c Y.frame).hom =
      (L).map (Levels.sourceMark c X.frame).hom ≫ (sourceModules c).map f := by
  have sq := (OperatorOrdinal.cochainMark (Ainf c)).hom.naturality
    (slotMap c f.ring X.frame Y.frame f.integral)
  exact ((L).map_commSq (CommSq.mk sq)).w

private theorem combine {D : Type*} [Category* D] {X Y X' Y' X'' Y'' : D}
    (a : X ⟶ Y) (b : X' ⟶ Y') (d : X'' ⟶ Y'')
    (u : X ⟶ X') (v : Y ⟶ Y') (i : X' ⟶ X'') (j : Y' ⟶ Y'')
    (h : a ≫ v = u ≫ b) (g : b ≫ j = i ≫ d) :
    a ≫ v ≫ j = (u ≫ i) ≫ d := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, g]

theorem source_natural {X Y : Marked c} (f : X ⟶ Y) :
    (qSections Qb).map f.ring ≫ (sourceIso c Y).hom =
      (sourceIso c X).hom ≫ (sourceModules c).map f := by
  erw [sourceIso_hom, sourceIso_hom]
  exact combine _ _ _ _ _ _ _ (slot_normalized c f) (source_square c f)

/-- The comparison of the entire source diagram with q-crystalline sections. -/
@[expose] def sourceComparison : (Base) ⋙ qSections Qb ≅ sourceModules c :=
  NatIso.ofComponents (sourceIso c) (fun f => source_natural c f)

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
