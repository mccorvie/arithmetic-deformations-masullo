module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Precision

/-!
# Evaluation on the finite crystalline site

Paper: Complete II.3.8.2.1, pp. 208–209. Recover the Čech–Alexander map
from the realization of the finite algebra itself, independently of any
marking or projection from the completion.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening CrystallineTower.Marked
open CrystallineTower.Coherent CrystallineTower.Finite
attribute [local instance] crystallineBaseFactPrime HasDerivedCategory.standard
open Masullo.ADIV.CompletedSupplements
open CrystallineTower.SiteTower CrystallineTower.CechClosureAbelian
open CrystallineTower.Marked.MarkedFamily
open Masullo.ADIV.SmallModel CrystallineCoefficientAlgebras
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open SSet SSet.HomotopyCategory
open scoped Simplicial
attribute [local instance] uliftCategory
open DerivedCategory
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

open CrystallineTower.Evaluation

section

private theorem cancel_evaluation {C : Type*} [Category* C] {A B D E G : C}
    (f : A ⟶ B) (a : B ≅ D) (b c : D ≅ E) (u : B ⟶ G) {v : E ⟶ G}
    (h : b.hom = c.hom) (w : c.inv ≫ a.inv ≫ u = v) :
    (f ≫ a.hom ≫ b.hom) ≫ v = f ≫ u := by
  rw [h, ← w, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

end

variable {A : Type} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "PD" => completedPDAlgebras p N f
local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "V" => values p N f

local notation "Sc" => CommRingCat.of S
local notation "U" => algebraToDerived Sc
local notation "rep" => smallReplacement Index S
local notation "W" => moduleDiagram Index S
local notation "L" => sections p N f
local notation "F" => largeLimit Index S
local notation "J" => standardChartResolution p N f
local notation "R" => standardFibreResolution p N f
local notation "O" => crystallineSections p γ special (Ideal.mem_span_singleton_self _)

local notation "A₁" => underlying ℕᵒᵖ (ModuleCat S : Type 2)
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation "Charts" => chartEvaluation p N f

/-- Paper: Complete II.3.8.2.1, p. 208. The identification of the
underlying finite algebra is inverse to evaluation on all the affine
thickenings. This holds for every extension of that evaluation. -/
theorem finiteUnderlying_cech (n : ℕ)
    (H : InjectiveResolution (finitePDQuotientDiagram p N f (n+1)))
    {K : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))} (y : FibreExtension Charts n K) :
    letI := crystallineBaseAlgebra p N
    (finiteUnderlying p N f n).hom ≫ (finiteComplexIso p γ special n).hom ≫
        Q.map (cechAlexander y) ≫ (restrictedLevelIso (red (n+1)) K H).hom =
      (finiteRow p N f n).hom ≫ (pdLevelIso (J) n H).hom := by
  let := crystallineBaseAlgebra p N
  exact cancel_evaluation (finiteRow p N f n).hom
    (((A₁).mapIso (Plus.ι.mapIso (crystallineTowerIso (J) (R)))).app (op n))
    ((siteSystemIso (R)).app (op n)) (siteLevelIso (R) n) (pdLevelIso (J) n H).hom
    (siteSystemIso_app (R) n) (siteMapLevel_eq (J) (R) (Charts) n H K y)

variable {p N f} (M : MarkedFamily p N f) (K : InjectiveResolution M.fibreModules)
  (H : InjectiveResolution (completedModules p N f))

/-- The single algebra map induced by evaluation at precision n+1
realizes the projection of the named comparison to that finite site. -/
theorem evaluateRow_underlying (n : ℕ) :
    letI := crystallineBaseAlgebra p N
    (raise S).map ((U).map (homMk (onStrings (evaluateRow p N f (op n))))) ≫
        (finiteUnderlying p N f n).hom =
      (crystallineUnderlying M K H).hom ≫ leg p γ special n := by
  let := crystallineBaseAlgebra p N
  have h := homMk_comp_homMk (siteEdge_project p N f n).some
  refine Eq.trans ?_ (siteEdge_precision M K H n)
  let F₀ := (U) ⋙ raise S
  have k := (congrArg F₀.map h.symm).trans
    (F₀.map_comp (homMk (siteEdge p N f)) (homMk (project p N f n)))
  exact (congrArg (· ≫ (finiteUnderlying p N f n).hom) k).trans (Category.assoc _ _ _)

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
