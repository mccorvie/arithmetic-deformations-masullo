module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaPeriodWitness
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra

/-!
# Specializing the Taylor algebra on regular blocks

Paper: Complete I.3.5.3.1, p. 102. Use the right inclusion into the completed
tensor product after completion at the prime. Both simplex operators and
changes of presentation are maps of algebras over the Taylor ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "Π₀" => ToricNerve.period p c.C c.ε c.roots
local notation "R₀" => restrictAlgebras B
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

open BlockEvaluation PeriodEnvelope
attribute [local instance] blockEvalNonunit blockEvalComplete
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "X(" D ")" => Affine.coefficient (Chart.pres D)
local notation "Y(" D ")" => periodObj p c.C c.ε c.roots D

section

private theorem right_scalar (D : Chart) (x : Dp) :
    periodRight c D (factorBase p D.setup x) = algebraMap W Y(D) ((β) x) := by
  let := (β).toAlgebra
  let := (factorBase p D.setup).toAlgebra
  exact RingHom.congr_fun (PeriodEnvelope.balance Dp p.val (xi p.val c.C c.ε c.roots)
    (primeCompletion p (CommAlgCat.of (MvPolynomial (Fin D.vars) S) (Setup.E D.setup p)))).symm x

theorem specialize_scalar (D : Chart) (x : Sh) :
    specialize c D (algebraMap Sh X(D) x) = algebraMap W Y(D) ((B) x) := by
  have he := RingHom.congr_fun (taylorEquiv_scalar p D) x
  have hu := ((completionUnit p).app X(D)).hom.commutes x
  have hh := (taylorEquiv p D).symm_apply_eq.mpr (hu.trans he.symm)
  exact (congrArg (periodRight c D) hh).trans ((right_scalar c D _).trans
    (congrArg (algebraMap W Y(D)) (RingHom.congr_fun
      (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots) x)))

private theorem right_map {D E : Chart} (f : D ⟶ E) (x) :
    ((Π₀).map f).hom (periodRight c D x) = periodRight c E (primeMap p f x) :=
  RingHom.congr_fun (substitution_baseChange p c.C c.ε D.setup E.setup c.roots
    D.equations.finite E.equations.finite f).2 x

end

/-- The algebra unit on a single block, with restriction along the printed map. -/
@[expose] def block (D : Chart) : X(D) ⟶ (R₀).obj Y(D) :=
  ConcreteCategory.ofHom (C := CommAlgCat Sh) (show X(D) →ₐ[Sh] (R₀).obj Y(D) from
    { specialize c D with commutes' := specialize_scalar c D })

theorem block_natural {D E : Chart} (f : D ⟶ E) (a : X(D) ⟶ X(E))
    (ha : a.hom.toRingHom = D.pres.localCompletedMap E.pres.toPresentation
      ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ f) :
    a ≫ block c E = block c D ≫ (R₀).map ((Π₀).map f) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  let y := ((completionUnit p).app X(D)).hom x
  change specialize c E (a.hom x) =
    ((Π₀).map f).hom (periodRight c D ((taylorEquiv p D).symm y))
  rw [right_map]
  apply congrArg (periodRight c E)
  apply (taylorEquiv p E).symm_apply_eq.mpr
  have hn := RingHom.congr_fun (taylorEquiv_natural p f a ha) ((taylorEquiv p D).symm y)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hn
  erw [RingEquiv.apply_symm_apply] at hn
  exact (ConcreteCategory.congr_hom ((completionUnit p).naturality a) x).trans hn.symm

variable {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
  {k l : ℕ} {U : ToricPresentation k R} {V : ToricPresentation l T}
  (q : Equations U) (s : Equations V)

/-- Paper: Complete I.3.5.3.1, p. 102. The map on the whole Čech–Alexander nerve. -/
@[expose] def finiteUnit : Affine.finiteCech U ⟶ (cech q ⋙ Π₀) ⋙ R₀ where
  app a := block c ((cech q).obj a)
  naturality _ _ g := block_natural c ((cech q).map g) _ (simplex_taylor q g)

theorem finiteUnit_substitution (f : red(R) →+* red(T)) (v : Fin k → Fin l)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (v i)))) :
    Affine.substitution U V f v hv ≫ finiteUnit c s =
      finiteUnit c q ≫ Functor.whiskerRight
        (Functor.whiskerRight (ToricNerve.substitution q s f v hv) Π₀) R₀ := by
  refine NatTrans.ext (funext fun a => ?_)
  exact block_natural c ((ToricNerve.substitution q s f v hv).app a) _
    (onBlock_taylor q s f v hv a)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
