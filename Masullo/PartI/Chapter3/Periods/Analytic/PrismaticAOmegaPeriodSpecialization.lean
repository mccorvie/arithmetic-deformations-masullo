module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockPoint
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Common

/-!
# Taylor specialization to the period block in every degree

Paper: Complete, I.3.5.3.1, p. 102. This computes the map before
passing to the derived category. In particular the polynomial labels
are sent to the specified generators, with no scalar factor.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.ToricNerve

open CategoryTheory Limits ModuleCat
open _root_.Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion AffineCompletion
open scoped Simplicial

namespace BlockEvaluation

open Masullo.Foundations.PrismaticSite

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed Cyclo.extension
  Cyclo.nonunit Cyclo.adic

local instance blockEvalNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance blockEvalComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable {k : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T] {U : ToricPresentation k T}

local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "b" => toPadicTaylor p.val
local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "T(" D ")" => Affine.coefficient (Chart.pres D)
local notation "Φ(" q "," n ")" => Functor.obj (cech q) (SimplexCategory.mk n)
open TauCeti
open scoped TensorProduct

/-- `taylorModule` is inverted by `taylorEquiv.symm`. -/
private theorem taylorModule_inv_apply (D : Chart)
    (y : (primeCompletionFunctor p ⋙ Affine.Comparison.underlying).obj
      (Affine.coefficient (Chart.pres D))) :
    (taylorModule p D).inv y = (taylorEquiv p D).symm y := by
  apply (taylorEquiv p D).injective
  refine Eq.trans ?_ (RingEquiv.apply_symm_apply _ _).symm
  refine Eq.trans (taylorModule_hom_apply p D _).symm ?_
  exact ConcreteCategory.congr_hom (taylorModule p D).inv_hom_id y

/-- The termwise value of `toPrime` on `1 ⊗ x`. -/
theorem toPrime_val (q : Equations U) (n : ℕ) (x : normalizedTerm (finiteCech U) n) :
    (((toPrime p q).f n) (((extendRestrictScalarsAdj b).unit.app _).hom x)).val =
      (taylorEquiv p Φ(q,n)).symm (((completionUnit p).app ((finiteCech U).obj ⦋n⦌)).hom x.val) := by
  have h1 : ((toPrime p q).f n) (((extendRestrictScalarsAdj b).unit.app _).hom x) =
      ((jointUnit p (finiteCech U) ≫ (taylorCochainIso p q).inv).f n) x := by
    unfold toPrime chainTranspose
    erw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, Equiv.apply_symm_apply]
  have h2 := ConcreteCategory.congr_hom (taylorCochainIso_inv_inclusion p q n)
    (((jointUnit p (finiteCech U)).f n) x)
  have h3 := normalizeMap_apply_val
    ((Functor.rightUnitor (finiteCech U)).inv ≫ Functor.whiskerLeft (finiteCech U) (completionUnit p))
    n x
  refine (congrArg Subtype.val h1).trans ?_
  refine h2.trans ?_
  refine (taylorModule_inv_apply Φ(q,n) _).trans ?_
  exact congrArg (taylorEquiv p Φ(q,n)).symm h3

/-- On polynomials, the Taylor evaluation is the completed polynomial coefficient. -/
theorem taylorEval_polynomial (D : Chart) (z : P[D]) :
    taylorEval p D (algebraMap P[D] Env(D) z) = (Chart.pres D).polynomial z := by
  let g := (D.pres.includeFraction D.pres.J p).comp
    (Classical.choose (ExistsUnique.exists (Setup.exists_factorComparison (Chart.setup D) p)))
  have he := ((toCompletion _).comp g).commutes z
  exact congrArg (OrderRing.localD _ _).HSystem.of he


/-- Image of a Taylor coefficient in the period envelope. -/
@[expose] def specialize (D : Chart) : T(D) →+* periodObj p c.C c.ε c.roots D :=
  (periodRight c D).comp ((taylorEquiv p D).symm.toRingHom.comp
    ((completionUnit p).app T(D)).hom.toRingHom)

theorem specialize_polynomial (D : Chart) (z : P[D]) :
    specialize c D ((Chart.pres D).polynomial z) = periodPolynomial c D z := by
  have h1 := taylorEquiv_of p D (algebraMap P[D] Env(D) z)
  rw [taylorEval_polynomial] at h1
  have h2 : (taylorEquiv p D).symm (((completionUnit p).app T(D)).hom ((Chart.pres D).polynomial z)) =
      inclusion p D.setup (algebraMap P[D] Env(D) z) :=
    (RingEquiv.symm_apply_eq _).mpr h1.symm
  exact congrArg (periodRight c D) h2

end BlockEvaluation
end Masullo.ADII.Scholze.ToricNerve
