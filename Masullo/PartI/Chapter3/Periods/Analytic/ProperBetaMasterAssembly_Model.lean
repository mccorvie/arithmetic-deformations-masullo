module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Formal
public import Masullo.AppendixA.PeriodComparison.ProperBettiTheorem

/-!
# The model used for the period maps

Paper: Complete Theorem I.3.5.3.2, p. 103. Base change the given scheme
to the integers of the p-adic complex numbers, using the same prime
and valuation ring as in the period coefficients.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega.InvertMu
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {Y : Scheme.{0}} (s : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])) [LocallyOfFiniteType s]

private def modelOpen (R : CommRingCat.{0}) (j : Spec R ⟶ Y) [IsOpenImmersion j] :
    ModelOpen s := by
  letI : Algebra 𝒪[c.C] R := (Spec.preimage (j ≫ s)).hom.toAlgebra
  have he : j ≫ s = sp (algebraMap 𝒪[c.C] R) := (Spec.map_preimage (j ≫ s)).symm
  have hft : LocallyOfFiniteType (sp (algebraMap 𝒪[c.C] R)) :=
    he ▸ inferInstanceAs (LocallyOfFiniteType (j ≫ s))
  haveI : Algebra.FiniteType 𝒪[c.C] R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{0})).mp hft)
  exact ModelOpen.ofFiniteType s (p.val : 𝒪[c.C])
    (by rw [Subring.coe_natCast]; exact Period.pseudo c) R j he

private theorem modelOpen_j (R : CommRingCat.{0}) (j : Spec R ⟶ Y) [IsOpenImmersion j] :
    (modelOpen c s R j).j = j := rfl

/-- A cover with the prime for pseudo-uniformizer on each affine chart. -/
def modelCover : ModelCover s where
  I := Y.affineOpenCover.I₀
  U i := modelOpen c s _ (Y.affineOpenCover.f i)
  cover y := by
    refine ⟨Y.affineOpenCover.idx y, ?_⟩
    rw [modelOpen_j]
    exact Y.affineOpenCover.covers y

end

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Y : Scheme.{0}} (g : Y ⟶ Base(N))

/-- The structural morphism on the valuation ring of the chosen field. -/
@[expose] def integralBase : Spec (CommRingCat.of 𝒪[(cyclo d).C]) ⟶ Base(N) :=
  Spec.map (CommRingCat.ofHom (Masullo.ADI.Scholze.bettiToValRing p ℂ_[p.val] N d.hpN))

/-- The formal comparison is applied to this cover of the integral base change. -/
def model (h : IsProper g) : ModelCover (pullback.snd g (integralBase d)) :=
  modelCover (cyclo d) _

end Masullo.Complete.BettiLattices.ProperBetaMaster
