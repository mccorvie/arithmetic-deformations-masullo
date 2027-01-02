module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts
import TauCeti.RingTheory.Etale.Torsor.Splitting

/-!
# Splitting a constant-rank finite étale chart at a finite stage

Paper: Complete I.3.5.3.1, pp. 102–103. For the finite étale base changes in
Sch1, §§3–4, Lemma 4.5, we realize a splitting torsor as a surjective chart.
The splitting concerns the ordinary chart rings before passage to the limit
in BMS, Lemma 5.6.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory TensorProduct ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber

section Coordinates

/-- Pull the splitting back along the inverse coordinate map of the finite model. -/
private theorem split_model {A : TateChart.{0}} {K S : Type} [CommRing K] [CommRing S]
    [Algebra A.R K] [Algebra A.R S] (M : FiniteModel A (algebraMap A.R K))
    [Algebra.IsFiniteSplit K (K ⊗[A.R] S)] :
    letI := (ringMap M.π).toAlgebra
    ∃ n : ℕ, Nonempty (M.chart.R ⊗[A.R] S ≃ₐ[M.chart.R] (Fin n → M.chart.R)) := by
  let := (ringMap M.π).toAlgebra
  let := M.coord.symm.toRingHom.toAlgebra
  have : IsScalarTower A.R K M.chart.R := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change ringMap M.π x = M.coord.symm (algebraMap A.R K x)
    rw [ringMap, FiniteModel.π, ofPairHomEquiv_comapOfPair]
    exact M.coord.eq_symm_apply.mpr (M.over x)
  have : Algebra.IsFiniteSplit M.chart.R (M.chart.R ⊗[A.R] S) :=
    Algebra.IsFiniteSplit.of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange A.R K M.chart.R M.chart.R S)
  exact Algebra.IsFiniteSplit.nonempty_algEquiv_fun _ _

end Coordinates

variable {A C P D : TateChart.{0}}

/-- A finite étale chart of constant stalk rank splits after a surjective finite
étale base change with strongly noetherian source. -/
theorem exists_stage_split [IsStronglyNoetherian A.R] {g : C.space ⟶ A.space}
    (hg : FiniteChart g) {r : ℕ}
    (hr : letI := (ringMap g).toAlgebra
          Module.rankAtStalk (R := A.R) C.R = r) :
    ∃ (P : TateChart.{0}) (h : P.space ⟶ A.space), IsStronglyNoetherian P.R ∧
      FiniteChart h ∧ Function.Surjective h.hom.base ∧
      letI := (ringMap h).toAlgebra
      letI := (ringMap g).toAlgebra
      ∃ n : ℕ, Nonempty (P.R ⊗[A.R] C.R ≃ₐ[P.R] (Fin n → P.R)) := by
  let := (ringMap g).toAlgebra
  have : Module.Finite A.R C.R := Pair.Hom.IsFiniteEtale.finite hg
  have : Algebra.Etale A.R C.R := Pair.Hom.IsFiniteEtale.etale hg
  obtain ⟨G, _, _, K, _, _, _, _, hK, hsplit⟩ :=
    TauCeti.Algebra.exists_isFiniteEtaleTorsor_isFiniteSplit A.R C.R hr
  let M := FiniteModel.realize (A := A) (algebraMap A.R K)
    ⟨RingHom.finite_algebraMap.mpr hK.finite, RingHom.etale_algebraMap.mpr hK.etale⟩
  have ht :=
    M.finite.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  exact ⟨M.chart, M.π, ht.isStronglyNoetherian, M.finiteπ,
    M.π_surj (RingHom.faithfullyFlat_algebraMap_iff.mpr hK.faithfullyFlat),
    split_model (S := C.R) M⟩

/-- On a chart realizing the base change, the splitting carries pullbacks from
the covering chart to constant functions. -/
theorem stage_split_of_tensor (h : P.space ⟶ A.space) (g : C.space ⟶ A.space)
    (p : D.space ⟶ P.space) {n : ℕ}
    (e : letI := (ringMap h).toAlgebra
         letI := (ringMap g).toAlgebra
         P.R ⊗[A.R] C.R ≃ₐ[P.R] (Fin n → P.R))
    (t : letI := (ringMap h).toAlgebra
         letI := (ringMap g).toAlgebra
         letI := (ringMap p).toAlgebra
         P.R ⊗[A.R] C.R ≃ₐ[P.R] D.R) :
    ∃ f : D.R ≃+* (Fin n → P.R), ∀ x : P.R, f (ringMap p x) = fun _ => x := by
  let := (ringMap h).toAlgebra
  let := (ringMap g).toAlgebra
  let := (ringMap p).toAlgebra
  let f := t.symm.trans e
  exact ⟨f.toRingEquiv, f.commutes⟩

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
