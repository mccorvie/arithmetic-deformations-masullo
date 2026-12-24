module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly

/-!
# The two Gaussian tests require normalization of the constants map

Paper: Complete I.3.5.3.2, p. 104. This specializes the sign argument
of ProperBetaMasterAssembly_Normalization directly to each equality in
`gaussian_obstruction`. The entire family of q maps stays fixed. The
argument concerns the Lean input interface and makes no assertion against
the canonical period comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory AlgebraicGeometry Masullo.Complete.BettiLattices
open ProperBetaMaster EtaleComparison IntegralEtale
open scoped TensorProduct

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

variable {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData 2 p} {a : AnalyticData 2 p}

local notation "T" => Localization.Away (PeriodData.μ d)
local instance generatorLaurent : Algebra L₂ T := d.toTp.toAlgebra
local instance generatorPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra
local notation "R" => T ⊗[L₂] (L₂ × L₂)

section

variable {Z : Scheme.{0}} {g : Z ⟶ Spec (CommRingCat.of B₂)}

private def reverseScalar {s : Smooth g} {h : IsProper g} (u : Maps d g a s h) :
    Maps d g a s h where
  q := u.q
  scalar n := -u.scalar n

private theorem reverseQ {s : Smooth g} {h : IsProper g} (u : Maps d g a s h)
    (n : ℕ) (x : _) : (reverseScalar u).qMap n x = u.qMap n x := by
  rw [Maps.qMap_apply, Maps.qMap_apply]
  rfl

private theorem reverseBMS {s : Smooth g} {h : IsProper g} (u : Maps d g a s h)
    (n : ℕ) (x : _) : (reverseScalar u).bmsMap n x = -u.bmsMap n x := by
  rw [Maps.bmsMap_apply, Maps.bmsMap_apply]
  exact map_neg _ (u.scalar n x)

end

section

variable (m : NaturalMaps d a)

private def reverseMaps : NaturalMaps d a where
  app g s h := reverseScalar (m.app g s h)
  pull := m.pull
  q_natural s t hX hY n f x := by
    rw [reverseQ, reverseQ]
    exact m.q_natural s t hX hY n f x
  bms_natural s t hX hY n f x := by
    rw [reverseBMS, reverseBMS, map_neg, m.bms_natural s t hX hY n f x]

private theorem reverseQIso (hq : m.QIso) : (reverseMaps m).QIso :=
  fun g s h => hq g s h

private theorem reverseBMSIso (hb : m.BMSIso) : (reverseMaps m).BMSIso := by
  intro Z g s h n
  change Function.Bijective ((reverseScalar (m.app g s h)).bmsMap n)
  have he := funext (reverseBMS (m.app g s h) n)
  exact he.symm ▸ (Equiv.neg _).bijective.comp (hb g s h n)


end

section

variable (d)

private theorem unit_ne_neg : (1 : R) ≠ -1 := by
  have : FaithfulSMul L₂ T := (faithfulSMul_iff_algebraMap_injective L₂ T).mpr (toTp_injective d)
  have hi := Module.Flat.tensorProduct_mk_injective L₂ (L₂ × L₂) T
  intro h
  rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_neg] at h
  have he : (1 : L₂ × L₂) = -1 := hi h
  have hl : (1 : L₂) = -1 := congrArg Prod.fst he
  have hu : (1 : B₂) = -1 := by
    apply HahnSeries.C_injective (Γ := ℤ)
    rw [map_one, map_neg, map_one]
    exact hl
  have hc := congrArg (Masullo.ADI.Scholze.bettiToComplex 2) hu
  rw [map_one, map_neg, map_one] at hc
  norm_num at hc

private theorem root_ne_neg {S : Type} [CommRing S] (x : S) (hx : x ^ 2 = -1)
    (hu : (1 : S) ≠ -1) : x ≠ -x := by
  intro h
  have hh : x * x = -x * x := congrArg (· * x) h
  rw [neg_mul, ← sq, hx, neg_neg] at hh
  exact hu hh.symm

variable {d} (m : NaturalMaps d a) (e : Embeddings p) (A : ArtinFiniteComparison p)

/-- Even requiring every q arrow and pullback to stay fixed allows an
independent sign on the constants leg. A specified non-self-negative
value cannot satisfy the agreement test for both signs. -/
theorem agreement_sign (hq : m.QIso) (hb : m.BMSIso) (x : Q₀) (y : R) (hy : y ≠ -y) :
    ∃ u : NaturalMaps d a, u.QIso ∧ u.BMSIso ∧
      (∀ {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of B₂)) (s : Smooth g) (h : IsProper g),
        (u.app g s h).q = (m.app g s h).q) ∧ @u.pull = @m.pull ∧
      ¬ agree (u.app gaussian.hom gs gp) e A 0 x ((values d).symm y) := by
  by_cases h : agree (m.app gaussian.hom gs gp) e A 0 x ((values d).symm y)
  · refine ⟨reverseMaps m, reverseQIso m hq, reverseBMSIso m hb, fun _ _ _ => rfl, rfl, ?_⟩
    intro h'
    unfold agree at h h'
    simp only [reverseMaps, reverseBMS] at h'
    erw [reverseQ (m.app gaussian.hom gs gp) 0, h, ← map_neg] at h'
    have he := (hb gaussian.hom gs gp 0).1 h'
    rw [← map_neg] at he
    have he' := ((analyticEquiv p gaussian.hom (a.cover gaussian.hom gp)
      0 (a.finite gaussian.hom gp 0)).baseChange ℤ_[p.val] T _ _).injective he
    rw [← map_neg] at he'
    have he'' := (bettiLeg d gaussian.hom e A gs gp 0).symm.injective he'
    rw [← map_neg] at he''
    exact hy ((values d).symm.injective he'')
  · exact ⟨m,hq,hb,fun _ _ _ => rfl,rfl,h⟩

end

section

variable {d : PeriodData 2 p₃} (m : NaturalMaps d (properPresentation 2 p₃)) (e : Embeddings p₃)

/-- The unit equality in `gaussian_obstruction` is not forced by the
family of q maps, the pullbacks and the two invertibility conditions. -/
theorem gaussian_one_sign (hq : m.QIso) (hb : m.BMSIso) :
    ∃ u : NaturalMaps d (properPresentation 2 p₃), u.QIso ∧ u.BMSIso ∧
      (∀ {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of B₂)) (s : Smooth g) (h : IsProper g),
        (u.app g s h).q = (m.app g s h).q) ∧ @u.pull = @m.pull ∧
      ¬ agree (u.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
        gaussianQOne ((values d).symm 1) :=
  agreement_sign m e (artinFiniteComparison p₃) hq hb gaussianQOne 1 (unit_ne_neg d)

/-- The same statement for the precisely ordered pair of roots. -/
theorem gaussian_root_sign (hq : m.QIso) (hb : m.BMSIso) :
    ∃ u : NaturalMaps d (properPresentation 2 p₃), u.QIso ∧ u.BMSIso ∧
      (∀ {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of B₂)) (s : Smooth g) (h : IsProper g),
        (u.app g s h).q = (m.app g s h).q) ∧ @u.pull = @m.pull ∧
      ¬ agree (u.app gaussian.hom gs gp) e (artinFiniteComparison p₃) 0
        gaussianZ ((values d).symm (rootValue d e)) :=
  agreement_sign m e (artinFiniteComparison p₃) hq hb gaussianZ (rootValue d e) (root_ne_neg _ (rootValue_sq d e) (unit_ne_neg d))

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
