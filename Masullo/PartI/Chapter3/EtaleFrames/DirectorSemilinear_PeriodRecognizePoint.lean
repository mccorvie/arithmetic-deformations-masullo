module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodOrdinaryMark

/-!
# Identifying the algebra edge after the changes of marking
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open RelativeTotal CochainComplex.DerivedExtensionScalars
open Masullo.Complete.EInfinity AbsoluteTaylor
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open ToricNerve
open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open DerivedCategory (Q)
open scoped Simplicial TensorProduct NormedField Valued ChangeOfRings

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "φ" => RingHom.comp (B) taylor
local notation "K" => tensorNerve (B)
local notation "HN" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "SN" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "res" t:max => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras t)
local notation "AH" => affineCochains Habiro
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q
local notation "QH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1) ⋙ Q
local notation "F" => ModuleCat.restrictScalars taylor
local notation "D" => DerivedCategory (ModuleCat Habiro : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "T₀" => (AH) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
open RelativeAlgebra OperatorSingleton
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "E" => ChainAlgebra.evaluation (RW)
local notation "W" => DerivedCategory (ModuleCat (Ainf c) : Type 1)
local notation "mid" X:max => Q.map (NatTrans.app (toAlternating (Ainf c)) (Functor.obj (K) X))

/-- The algebra map with the prescribed semilinear transpose reads
the specified iterated extension after changing the two markings. -/
theorem recognize_point {X : HN} {Y : SN} {M : D}
    (d : Q.obj ((T₀).obj X) ≅ M)
    (v : (totalDerivedExtensionScalars.{0,0,0} taylor).functor.obj M ⟶ (Qh).obj (Affine.normalize Y))
    (u : X ⟶ (res taylor).obj Y) (s : X ⟶ (res (φ)).obj ((K).obj Y))
    (hu : ∀ (n : ℕ) (x : X.obj ⦋n⦌), (s.app ⦋n⦌).hom x =
      (1 ⊗ₜ[Sh,B] (show Y.obj ⦋n⦌ from (u.app ⦋n⦌).hom x)))
    (hv : d.hom ≫ (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _ v ≫
      (F).mapDerivedCategory.map ((Qh).map (Descent.normalizationInclusion.app Y)) ≫
      (restrictedDerivedIso Y).hom = (QH).map ((AH).map u))
    {P₁ P₂ : W} (m : (derived (φ)).functor.obj (Q.obj ((T₀).obj X)) ⟶ P₁)
    (e : P₁ ⟶ P₂) (r : P₂ ≅ Q.obj ((E).obj ((Rel).obj ((K).obj Y))))
    (he : (derived (φ)).adjunction.homEquiv _ _ (m ≫ e ≫ r.hom ≫ (mid Y)) =
      Q.map (alternating (φ) (moduleMap (φ) s)) ≫
        (ModuleCat.restrictScalars (φ)).mapDerivedCategoryFactors.inv.app _) :
    ((derived (φ)).functor.map d.inv ≫ m) ≫ e =
      ((totalDerivedExtensionScalarsComp.{0,0} taylor (B)).inv.app M ≫
        (derived (B)).functor.map v) ≫ (ordinaryMark c).hom.app Y ≫ r.inv := by
  refine @marking_square _ _ _ _ _ _ _ _ _ ((derived (φ)).functor.mapIso d)
    m e r (mid Y) (ordinary_mark_iso c Y) _
    ((ordinaryMark c).app Y) _ (ordinary_mark c Y) ?_
  apply ((derived (φ)).adjunction.homEquiv _ _).injective
  erw [he, Category.assoc]
  exact (period_mate c d.hom v u s hu hv).symm

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
