module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly

/-!
# Localized naturality on proper integral models

Paper: Complete I.3.5.3.2, pp. 103–104. Transport the localized
formal pullback to the target used by the two comparison maps. This
keeps the choice of the named formal-to-generic isomorphism explicit.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Analytification InvertMu Masullo.Complete.BettiLattices ProperBetaMaster
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {X Y : Over Base(N)} (f : X ⟶ Y)

/-- Base change of the printed integral morphism. -/
@[expose] def overMap :
    pullback X.hom (ProperBetaMaster.integralBase d) ⟶ pullback Y.hom (ProperBetaMaster.integralBase d) :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w f).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem overMap_over :
    overMap d f ≫ pullback.snd _ (ProperBetaMaster.integralBase d) =
      pullback.snd _ (ProperBetaMaster.integralBase d) := by
  rw [overMap, pullback.map, pullback.lift_snd, Category.comp_id]

variable [PeriodPair (cyclo d)]

local notation "T" => Localization.Away (PeriodData.μ d)
local notation "U" => Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor (PeriodData.W d) : (ModuleCat (PeriodData.W d) : Type 1) ⥤ (ModuleCat (PeriodData.W d) : Type 2))
local notation "H(" n ")" => DerivedCategory.homologyFunctor (ModuleCat T : Type 2) (n : ℤ)

/-- Transport the specified localized formal pullback through the two
isomorphisms used by `Maps.qMap`. -/
def periodPull (hX : IsProper X.hom) (hY : IsProper Y.hom) (n : ℕ) : periodH d Y.hom hY n →ₗ[T] periodH d X.hom hX n :=
  ((H(n)).map ((formalIso d (model d Y.hom hY)).inv ≫
      ConstantsAssembly.formalPullback d (model d X.hom hX) (model d Y.hom hY)
        (overMap d f) (overMap_over d f) ≫ (formalIso d (model d X.hom hX)).hom)).hom

section

private theorem transport {C : Type*} [Category* C] {A B D₁ E₁ L R : C}
    (u : A ⟶ B) (a : A ⟶ D₁) (b : B ⟶ E₁) (v : D₁ ⟶ E₁)
    (i : D₁ ≅ L) (j : E₁ ≅ R) (h : u ≫ b = a ≫ v) :
    u ≫ b ≫ j.hom = (a ≫ i.hom) ≫ i.inv ≫ v ≫ j.hom := by
  rw [Category.assoc a, Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc]

end

/-- The exact q-naturality field of `NaturalMaps` follows from a square
of localized complexes, with no cohomology-level hypothesis. -/
theorem q_natural {a : AnalyticData N p} (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (m : Maps d X.hom a s hX) (u : Maps d Y.hom a t hY)
    (h : (invertMuLarge d).map ((U).map (completedDWPullback d s t f)) ≫
      (invertMuLarge d).map m.q = (invertMuLarge d).map u.q ≫
      ConstantsAssembly.formalPullback d (model d X.hom hX) (model d Y.hom hY)
        (overMap d f) (overMap_over d f))
    (n : ℕ) (x : _) :
    m.qMap n ((localized d n).map ((U).map (completedDWPullback d s t f)) x) =
      periodPull d f hX hY n (u.qMap n x) := by
  have he := congrArg (H(n)).map (transport _ _ _ _ (formalIso d (model d Y.hom hY)) (formalIso d (model d X.hom hX)) h)
  erw [Functor.map_comp, Functor.map_comp (H(n)) (_ ≫ (formalIso d (model d Y.hom hY)).hom)] at he
  erw [Maps.qMap_apply m, Maps.qMap_apply u]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
