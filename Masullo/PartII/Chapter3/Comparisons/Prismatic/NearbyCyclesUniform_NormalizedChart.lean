module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_CompletedSquare

/-!
# The completed chart lies in the finite étale part of the analytic basis
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open AdicConstants TensorProduct CategoryTheory

universe u
variable (p : ℕ) [Fact p.Prime] (A R B : Type u) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [IsLocalization.Away (p : A) R] [Module.Finite R B]
local notation "C₀" => (integralClosure A B)
local notation "V₀" => AdicCompletion (Ideal.span {(p : A)}) A
local notation "U₀" => Localization.Away (p : V₀)
local notation "E₀" => U₀ ⊗[R] B
local notation "D₀" => (integralClosure V₀ E₀)
local notation "W₀" => AdicCompletion (Ideal.span {(p : C₀)}) C₀

/-- Completion takes a native finite étale chart to an actual
finite étale chart on integral test rings. Only the commutation
condition on original elements is needed for the chosen lift. -/
theorem normalized_chart [Algebra.Etale R B] [Algebra R U₀] [IsScalarTower A R U₀]
    {P : BP.{u} p} [Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) V₀]
    [Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) W₀]
    (ha : IsRegular (p : A)) (hi : IsIntegrallyClosedIn A R)
    (b : CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) V₀ ⟶
      CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) W₀)
    (hb : b.hom.toRingHom.comp (algebraMap A V₀) =
      (algebraMap C₀ W₀).comp (algebraMap A C₀)) : FiniteEtaleChart (P := P) b := by
  let f : V₀ →+* W₀ := b.hom.toRingHom
  obtain ⟨hf, e, he, -⟩ := completed_square p A R B ha hi f hb
  refine ⟨native_normal_complete p A R B, hf, invertMap p f, RingHom.ext (invertMap_apply p f), ?_⟩
  have h : invertMap p f = e.symm.toRingHom.comp (algebraMap U₀ E₀) := by
    rw [← he]
    exact RingHom.ext fun z => (e.symm_apply_apply _).symm
  rw [h]
  exact ⟨RingHom.finite_respectsIso.1 _ e.symm (RingHom.finite_algebraMap.mpr inferInstance),
    RingHom.Etale.respectsIso.1 _ e.symm (RingHom.etale_algebraMap.mpr inferInstance)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
