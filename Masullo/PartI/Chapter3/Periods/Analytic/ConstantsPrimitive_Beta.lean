module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedProperFinal_Beta
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_Proper
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing

/-!
# Proper comparison from prime coefficients

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47. Pass through the maps on the given smooth proper models. Finiteness
comes from ordered descent and the prime case of Artin comparison.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open AOmega.IntegralQPeriod (Marked)
open ProperBetaBMS57 IntegralEtale AnalyticSite
open EtaleComparison (Embeddings padicSpec)
open ProperBeta (algToAnEtale)
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}


private def orderedFibreEquiv {U W : Scheme.{0}} (e : U ≅ W) (n : ℕ) :
    etaleFunctor W n ≅ etaleFunctor U n where
  hom := finiteEtaleMap e.hom n
  inv := finiteEtaleMap e.inv n
  hom_inv_id := by rw [← finiteEtaleMap_comp, Iso.inv_hom_id, finiteEtaleMap_id]
  inv_hom_id := by rw [← finiteEtaleMap_comp, Iso.hom_inv_id, finiteEtaleMap_id]

/-- Paper: Complete I.3.5.3.2, p. 103. The marked covering criterion
supplies the actual algebraic-to-analytic comparison on the generic
fibre of the model, at every finite level. -/
theorem genericCover_iso (s : Smooth g) (h : IsProper g)
    (covers : ∀ X, Marked.CoverCriterion (cyclo d) X) (k n : ℕ) :
    IsIso (algToAnEtale (model d g s).genericCover k n) := by
  let E := ProperBeta.schemeCover (pullback.snd g (padicSpec p N))
  have hm : IsIso (finiteMap d g s k n) :=
    (AnalyticModel.finiteMap_iff g d s E k n).mpr
      (OrderedProperModel.finiteComparison_of_covers g d s E n covers k)
  let e := (orderedFibreEquiv (fibreIso d g) n).app (coefficients p k)
  have : IsIso (e.hom ≫ algToAnEtale (model d g s).genericCover k n) := hm
  exact IsIso.of_isIso_comp_left e.hom _

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The proper comparison
using the marked covering criterion, prime Artin input, localized
q-comparison and characteristic-p cone condition. -/
def comparisonOfPrime (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (a : EtaleComparison.PrimePowerArtin.OnFibres p) (q : LocalizedQ d)
    (hpr : ∀ {V : Scheme.{0}} (b : V ⟶ Base(N)) (s : Smooth b), IsProper b →
      PrimitiveConeModP (cyclo d) (model d b s)) :
    ProperBeta.Comparison d :=
  comparison d covers (EtaleComparison.PrimePowerArtin.ofPrime p a) q
    fun {_} b s h => wittAnnihilation_on_model_of_prime d b s h
      (genericCover_iso d b s h covers) a (hpr b s h)

local notation "T" => Localization.Away d.μ
local notation "L" => LaurentSeries (Localization.Away (N : ℤ))
local instance primeOrderedPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra
local instance primeOrderedLaurent : Algebra L T := d.toTp.toAlgebra

/-- Paper: Complete I.3.5.3.2, p. 103. Characterization of the comparison
by the two named arrows to formal cohomology. -/
theorem comparisonOfPrime_apply (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (a : EtaleComparison.PrimePowerArtin.OnFibres p) (q : LocalizedQ d)
    (hpr : ∀ {V : Scheme.{0}} (b : V ⟶ Base(N)) (s : Smooth b), IsProper b →
      PrimitiveConeModP (cyclo d) (model d b s))
    (s : Smooth g) (h : IsProper g) (n : ℕ) (x : T ⊗[L] QY g s n) :
    etaleToFormal d g s h covers (EtaleComparison.PrimePowerArtin.ofPrime p a)
      (wittAnnihilation_on_model_of_prime d g s h (genericCover_iso d g s h covers)
        a (hpr g s h)) n ((comparisonOfPrime d covers a q hpr).beta g s h n x) =
      qToFormal d g s q h n x :=
  comparison_apply d g covers (EtaleComparison.PrimePowerArtin.ofPrime p a) q
    (fun {_} b t hb => wittAnnihilation_on_model_of_prime d b t hb
      (genericCover_iso d b t hb covers) a (hpr b t hb)) s h n x

/-- Paper: Complete I.3.5.3.2, p. 104, (I.3.5.3.6). Pullback
compatibility of the Betti comparison with these four inputs. -/
theorem beta_natural_of_prime (covers : ∀ X, Marked.CoverCriterion (cyclo d) X)
    (a : EtaleComparison.PrimePowerArtin.OnFibres p) (q : LocalizedQ d)
    (hpr : ∀ {V : Scheme.{0}} (b : V ⟶ Base(N)) (s : Smooth b), IsProper b →
      PrimitiveConeModP (cyclo d) (model d b s))
    (e : Embeddings p) (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (i : ℤ) (f : X ⟶ Y) :
    (ProperBetaMaster.beta d X.hom (comparisonOfPrime d covers a q hpr) e
        (EtaleComparison.PrimePowerArtin.ofPrime p a) u hX i).toLinearMap ∘ₗ
        (fQStar u v i f).baseChange T =
      (fBStar i f).baseChange T ∘ₗ
        (ProperBetaMaster.beta d Y.hom (comparisonOfPrime d covers a q hpr) e
          (EtaleComparison.PrimePowerArtin.ofPrime p a) v hY i).toLinearMap :=
  ProperBetaMaster.beta_natural d (comparisonOfPrime d covers a q hpr) e
    (EtaleComparison.PrimePowerArtin.ofPrime p a) u v hX hY i f

end Masullo.Complete.BettiLattices.FormalGluing.OrderedProperBeta
