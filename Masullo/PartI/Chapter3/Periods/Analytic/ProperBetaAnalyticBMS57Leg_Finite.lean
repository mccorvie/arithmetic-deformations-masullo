module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Model

import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Finite_Imports

/-!
# Finite coefficients on the generic cover

Paper: Complete I.3.5.3.2, pp. 103–104. Use Sch1, Theorem 9.3 on
the algebraic generic fibre of the integral model. Its cover is obtained
by localizing the affine opens of the model.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open IntegralEtale ProperBeta AnalyticSite
attribute [local instance] HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
local notation "F(" g "," n ")" => etaleFunctor (padicFiber p g) n
local notation "A(" g "," s "," n ")" => siteH
  (AnalyticEtale.topology (SchemeCover.space (ModelCover.genericCover (model d g s)))) n
local notation "J(" g "," s "," k "," n ")" =>
  (Functor.obj (A(g,s,n)) (coefficients p k) : (AddCommGrpCat : Type 3))

/-- Transfer along the iterated pullback, then analytify. -/
@[expose] def finiteMap (k n : ℕ) :
    (F(g,n)).obj (coefficients p k) ⟶ J(g,s,k,n) :=
  (finiteEtaleMap (fibreIso d g).hom n).app (coefficients p k) ≫
    algToAnEtale (model d g s).genericCover k n

theorem finiteMap_reduce (k n : ℕ) :
    (F(g,n)).map (reduce p k) ≫ finiteMap d g s k n =
      finiteMap d g s (k + 1) n ≫ (A(g,s,n)).map (reduce p k) := by
  erw [finiteMap, finiteMap, ← Category.assoc, NatTrans.naturality, Category.assoc,
    Category.assoc]
  exact congrArg (fun u => (finiteEtaleMap (fibreIso d g).hom n).app
    (coefficients p (k + 1)) ≫ u) (algToAnEtale_reduce (model d g s).genericCover k n)

private def etaleIso {U V : Scheme.{0}} (e : U ≅ V) (n : ℕ) :
    etaleFunctor V n ≅ etaleFunctor U n where
  hom := finiteEtaleMap e.hom n
  inv := finiteEtaleMap e.inv n
  hom_inv_id := by rw [← finiteEtaleMap_comp, Iso.inv_hom_id, finiteEtaleMap_id]
  inv_hom_id := by rw [← finiteEtaleMap_comp, Iso.hom_inv_id, finiteEtaleMap_id]

/-- Paper: Sch1, Theorem 9.3, p. 75. The finite comparison, on the
same cover that occurs in the comparison with the formal generic fibre. -/
def finiteIso (h : IsProper g) (k n : ℕ) :
    (F(g,n)).obj (coefficients p k) ≅ J(g,s,k,n) := by
  have : IsProper (structureMap d g) := modelProper d g
  let D := (model d g s).genericCover
  have hi := scholze1_9_3_proper_etale_comparison _ D k n
  exact (etaleIso (fibreIso d g) n).app (coefficients p k) ≪≫ @asIso _ _ _ _ (algToAnEtale D k n) hi

theorem finiteIso_hom (h : IsProper g) (k n : ℕ) :
    (finiteIso d g s h k n).hom = finiteMap d g s k n := by rfl

/-- Paper: Complete I.3.5.3.2, p. 103. Finiteness at every analytic
stage, including the preceding groups used to kill the Milnor kernel. -/
theorem finite_stage (h : IsProper g) (k n : ℕ) : Finite J(g,s,k,n) := by
  have := finiteEtale p (EtaleComparison.artinFiniteComparison p) s h k n
  exact Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (finiteIso d g s h k n).hom).surjective

section Pullback

variable {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom) (f : X ⟶ Y)
    [IsProper X.hom]

/-- The finite analytic pullback supplied by the generic cover. -/
@[expose] def finitePullback (k n : ℕ) :
    J(Y.hom,v,k,n) ⟶ J(X.hom,u,k,n) :=
  have : IsProper (structureMap d X.hom) := modelProper d X.hom
  (analyticPullback (model d X.hom u).genericCover (model d Y.hom v).genericCover
    (ModelCover.fibreMap (modelMap d f) (modelMap_over d f))
    (ModelCover.fibreMap_snd (modelMap d f) (modelMap_over d f)) n).app (coefficients p k)

theorem finiteMap_natural (k n : ℕ) :
    (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k) ≫
      finiteMap d X.hom u k n =
    finiteMap d Y.hom v k n ≫ finitePullback d u v f k n := by
  have : IsProper (structureMap d X.hom) := modelProper d X.hom
  have he := congrArg (fun m => finiteEtaleMap m n) (fibreIso_natural d f)
  rw [finiteEtaleMap_comp, finiteEtaleMap_comp] at he
  have hk := congrArg (fun e => e.app (coefficients p k)) he
  rw [NatTrans.comp_app, NatTrans.comp_app] at hk
  erw [finiteMap, finiteMap, ← Category.assoc, ← hk, Category.assoc, Category.assoc]
  exact congrArg (fun a => (finiteEtaleMap (fibreIso d Y.hom).hom n).app
    (coefficients p k) ≫ a) (algToAnEtale_natural (model d X.hom u).genericCover
      (model d Y.hom v).genericCover _ (ModelCover.fibreMap_snd (modelMap d f)
        (modelMap_over d f)) k n)

end Pullback

/-- The analytic coordinates of the integral algebraic group. -/
def analyticPi (k n : ℕ) : etaleCohomology p g n →+ J(g,s,k,n) :=
  (finiteMap d g s k n).hom.comp (actualPi p g n k)

theorem analyticPi_apply (k n : ℕ) (x : etaleCohomology p g n) :
    analyticPi d g s k n x = finiteMap d g s k n (actualPi p g n k x) := by rfl

theorem analyticPi_reduce (k n : ℕ) (x : etaleCohomology p g n) :
    (A(g,s,n)).map (reduce p k) (analyticPi d g s (k+1) n x) =
      analyticPi d g s k n x := by
  exact (ConcreteCategory.congr_hom (finiteMap_reduce d g s k n)
    (actualPi p g n (k+1) x)).symm.trans
    (congrArg (finiteMap d g s k n) (actualPi_reduce p g n k x))

theorem analyticPi_natural {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (f : X ⟶ Y) [IsProper X.hom] (k n : ℕ) (x : etaleCohomology p Y.hom n) :
    analyticPi d X.hom u k n (IntegralEtale.etalePullback p n f x) =
      finitePullback d u v f k n (analyticPi d Y.hom v k n x) := by
  exact (congrArg (finiteMap d X.hom u k n) (actualPi_etalePullback p n f k x)).trans
    (ConcreteCategory.congr_hom (finiteMap_natural d u v f k n) (actualPi p Y.hom n k x))

/-- In the coordinates specified by choice, first undo the change of basis. -/
theorem analyticPi_chosen (k n : ℕ) (x : etaleCohomology p g n) :
    analyticPi d g s k n ((alpha p g n).symm x) =
      finiteMap d g s k n (chosenPi p g n k x) := by
  erw [analyticPi_apply, ← chosenPi_alpha, LinearEquiv.apply_symm_apply]

/-- Paper: Complete I.3.5.3.2, p. 103. The finite analytic coordinates
identify the integral algebraic group with the limit of the analytic groups. -/
theorem analyticPi_lift (h : IsProper g) (n : ℕ) (y : ∀ k, J(g,s,k,n))
    (hy : ∀ k, (A(g,s,n)).map (reduce p k) (y (k+1)) = y k) :
    ∃! x, ∀ k, analyticPi d g s k n x = y k := by
  let e (k : ℕ) := finiteIso d g s h k n
  let z (k : ℕ) := (e k).inv (y k)
  have bij (k : ℕ) : Function.Bijective (finiteMap d g s k n) :=
    ConcreteCategory.bijective_of_isIso (e k).hom
  have hz (k : ℕ) : finiteMap d g s k n (z k) = y k := by
    change (e k).hom ((e k).inv (y k)) = _
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hr (k : ℕ) : (F(g,n)).map (reduce p k) (z (k+1)) = z k := by
    apply (bij k).injective
    rw [← ConcreteCategory.comp_apply, finiteMap_reduce, ConcreteCategory.comp_apply, hz, hz, hy]
  obtain ⟨x,hx,hu⟩ := actualPi_lift p g n z hr
  refine ⟨x, fun k => ?_, fun a ha => hu a fun k => (bij k).injective ?_⟩
  · rw [analyticPi_apply, hx, hz]
  · exact (ha k).trans (hz k).symm

end Masullo.Complete.BettiLattices.ProperBetaBMS57
