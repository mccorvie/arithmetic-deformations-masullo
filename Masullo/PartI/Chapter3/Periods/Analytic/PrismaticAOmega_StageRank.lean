module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Chart
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Flat

/-!
# Constant rank near an analytic point

Paper: Complete I.3.5.3.1, pp. 102–103. For the finite étale step of the
chart refinement in Sch1, Lemma 4.5, choose a principal open in the rank
fiber on the prime spectrum. Its inverse image on the adic space controls
the rank after every further change of chart.
-/

public section

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open scoped TensorProduct

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

universe u

variable {A B C : TateChart.{0}}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Around the support of an analytic
point, a single denominator fixes the rank after every scalar extension
inverting it. The rank can be zero. -/
theorem exists_stageRank {g : C.space ⟶ A.space} (hg : FiniteChart g) (x : A.space.obj) :
    letI : Algebra A.R C.R := (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom.toAlgebra
    ∃ (t : A.R) (n : ℕ), t ∉ (pointAt A x).val.supp ∧
      ∀ (S : Type u) [CommRing S] [Algebra A.R S], IsUnit (algebraMap A.R S t) →
        Module.rankAtStalk (R := S) (S ⊗[A.R] C.R) = n := by
  let : Algebra A.R C.R := (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom.toAlgebra
  have : Module.Finite A.R C.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R C.R := Pair.Hom.IsFiniteEtale.etale hg
  have : Module.FinitePresentation A.R C.R := .of_finite_of_finitePresentation A.R C.R
  let p : PrimeSpectrum A.R := ⟨(pointAt A x).val.supp, inferInstance⟩
  let n := Module.rankAtStalk (R := A.R) C.R p
  have ho : IsOpen {q | Module.rankAtStalk (R := A.R) C.R q = n} :=
    Module.isLocallyConstant_rankAtStalk.isOpen_fiber n
  obtain ⟨_, ⟨t, rfl⟩, ht, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho p rfl
  refine ⟨t, n, (PrimeSpectrum.mem_basicOpen t p).mp ht, ?_⟩
  intro S _ _ hu
  funext q
  rw [Module.rankAtStalk_baseChange, Pi.natCast_apply]
  exact hsub ((PrimeSpectrum.mem_basicOpen t (q.comap (algebraMap A.R S))).mpr
    (q.asIdeal.notMem_of_isUnit hu))

/-- Transport constant rank to the algebra structure defined by a specified ring map. -/
theorem stageRank_of_algEquiv {R E D : Type*} [CommRing R] [CommRing E] [CommRing D]
    [Algebra R E] {n : ℕ} (h : Module.rankAtStalk (R := R) E = n) (φ : R →+* D) :
    letI : Algebra R D := φ.toAlgebra
    (E ≃ₐ[R] D) → Module.rankAtStalk (R := R) D = n := by
  let : Algebra R D := φ.toAlgebra
  intro e
  exact (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv).symm.trans h

/-- The nonvanishing locus of a chart function is open. -/
theorem isOpen_stageRank_locus (A : TateChart.{0}) (t : A.R) :
    IsOpen {x : A.space.obj | t ∉ (pointAt A x).val.supp} :=
  (isOpen_setOf_notMem_supp A.pair.plus t).preimage
    (ofPairHomeomorph A.pair A.sheaf).continuous

/-- A chart mapping into the nonvanishing locus inverts the denominator. -/
theorem isUnit_stageRank_of_range (f : B.space ⟶ A.space) {t : A.R}
    (hf : Set.range f.hom.base ⊆ {x | t ∉ (pointAt A x).val.supp}) :
    IsUnit ((ofPairHomEquiv A.sheaf B.sheaf f).toRingHom t) := by
  refine isUnit_of_forall_supp (B := B) fun y hy => hf ⟨y, rfl⟩ ?_
  rw [← pointAt_supp]
  exact hy

/-- Paper: Complete I.3.5.3.1, pp. 102–103. On one open neighborhood of the point,
every chart pullback presented by a tensor product has the same rank over the
new base, computed using its specified structure map. -/
theorem exists_stageRank_open {g : C.space ⟶ A.space} (hg : FiniteChart g) (x : A.space.obj) :
    letI : Algebra A.R C.R := (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom.toAlgebra
    ∃ (U : Set A.space.obj) (n : ℕ), IsOpen U ∧ x ∈ U ∧
      ∀ (B : TateChart.{0}) (f : B.space ⟶ A.space), Set.range f.hom.base ⊆ U →
        ∀ (D : Type) [CommRing D] (φ : B.R →+* D),
          letI : Algebra A.R B.R := (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom.toAlgebra
          letI : Algebra B.R D := φ.toAlgebra
          (B.R ⊗[A.R] C.R ≃ₐ[B.R] D) → Module.rankAtStalk (R := B.R) D = n := by
  let : Algebra A.R C.R := (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom.toAlgebra
  obtain ⟨t, n, ht, hr⟩ := exists_stageRank.{0} hg x
  refine ⟨_, n, isOpen_stageRank_locus A t, ht, ?_⟩
  intro B f hf D _ φ
  let : Algebra A.R B.R := (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom.toAlgebra
  exact stageRank_of_algEquiv (hr B.R (isUnit_stageRank_of_range f hf)) φ

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
