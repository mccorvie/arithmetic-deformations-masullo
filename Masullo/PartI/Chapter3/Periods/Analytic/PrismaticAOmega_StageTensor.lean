module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite_Geometry
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale

/-!
# Finite étale base change at an affinoid stage

Paper: Complete I.3.5.3.1, pp. 102–103. For the finite étale step in Sch1,
Lemma 4.5, the completed tensor pair gives the geometric pullback. Its ring
is already the ordinary tensor product by finite projectivity. We keep both
coprojections so that the same chart can be used for points and for scalars.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory CategoryTheory.Limits TensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber

section

attribute [local instance] CompletedTensor.leftAlgebra in
private theorem finiteTensor {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B]
    [CompleteSpace B] [T2Space B] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    [IsModuleTopology A C] [Module.Finite A C] [Algebra.Etale A C] :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A C))
      (CommRingCat.ofHom (CompletedTensor.inl A B C))
      (CommRingCat.ofHom (CompletedTensor.inr A B C)) ∧
    ∃ e : CompletedTensor A B C ≃+* B ⊗[A] C,
      (∀ b : B, e (CompletedTensor.inl A B C b) = b ⊗ₜ[A] 1) ∧
      (∀ c : C, e (CompletedTensor.inr A B C c) = 1 ⊗ₜ[A] c) := by
  have : Module.FinitePresentation A C := .of_finite_of_finitePresentation A C
  have : Module.Projective A C := Module.Flat.projective_of_finitePresentation
  let : TopologicalSpace (B ⊗[A] C) := moduleTopology B (B ⊗[A] C)
  have : IsModuleTopology B (B ⊗[A] C) := ⟨rfl⟩
  let : IsTopologicalRing (B ⊗[A] C) := IsModuleTopology.isTopologicalRing B _
  let : IsHuberRing (B ⊗[A] C) := IsHuberRing.of_isModuleTopology (A := B)
  have hn := IsNaturallyComplete.of_projective (A := B) (M := B ⊗[A] C)
  let e := (CompletedTensor.baseChangeEquiv A B C hn).toRingEquiv
  have hl := CompletedTensor.baseChangeEquiv_symm_inl A B C hn
  have hr := CompletedTensor.baseChangeEquiv_symm_inr A B C hn
  refine ⟨?_, e.symm, hl, hr⟩
  refine (CommRingCat.isPushout_tensorProduct A B C).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · ext b
    exact (e.symm_apply_eq.mp (hl b)).symm
  · ext c
    exact (e.symm_apply_eq.mp (hr c)).symm

end

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Pull a finite étale chart back to a
strongly noetherian stage. Every compatible pair of points lifts, and the ring
pushout identifies the two pullbacks of functions with the pure tensors.
Only the new base chart needs to be strongly noetherian. -/
theorem stageTensor {A B C : TateChart.{0}} [IsStronglyNoetherian B.R]
    (f : B.space ⟶ A.space) (g : C.space ⟶ A.space) (hg : FiniteChart g) :
    letI := (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom.toAlgebra
    letI := (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom.toAlgebra
    ∃ (D : TateChart.{0}) (p : D.space ⟶ B.space) (q : D.space ⟶ C.space),
      IsStronglyNoetherian D.R ∧ FiniteChart p ∧ IsPullback p q f g ∧
      (∀ (x : B.space.obj) (y : C.space.obj), f.hom.base x = g.hom.base y →
        ∃ z : D.space.obj, p.hom.base z = x ∧ q.hom.base z = y) ∧
      IsPushout (CommRingCat.ofHom (ofPairHomEquiv A.sheaf B.sheaf f).toRingHom)
        (CommRingCat.ofHom (ofPairHomEquiv A.sheaf C.sheaf g).toRingHom)
        (CommRingCat.ofHom (ofPairHomEquiv B.sheaf D.sheaf p).toRingHom)
        (CommRingCat.ofHom (ofPairHomEquiv C.sheaf D.sheaf q).toRingHom) ∧
      ∃ e : D.R ≃+* B.R ⊗[A.R] C.R,
        (∀ b : B.R, e ((ofPairHomEquiv B.sheaf D.sheaf p).toRingHom b) = b ⊗ₜ[A.R] 1) ∧
        (∀ c : C.R, e ((ofPairHomEquiv C.sheaf D.sheaf q).toRingHom c) = 1 ⊗ₜ[A.R] c) := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  let ψ := ofPairHomEquiv A.sheaf C.sheaf g
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have hφ : φ.toRingHom = algebraMap A.R B.R := rfl
  have hψ : ψ.toRingHom = algebraMap A.R C.R := rfl
  have : IsAdicHom (algebraMap A.R B.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R C.R) :=
    (Pair.Hom.IsFiniteEtale.isFinite hg).isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
  have := ht.isAdicHom
  have hT := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    B.pair C.pair isStablySheafyRing_of_isStronglyNoetherian ht
  have : IsTateRing (CompletedTensor A.R B.R C.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R B.pair C.pair).toRingHom)
      (Pair.completedTensor.inl A.R B.pair C.pair).continuous_toRingHom
  let D : TateChart.{0} :=
    { R := CompletedTensor A.R B.R C.R, pair := B.pair.completedTensor A.R C.pair, sheaf := hT }
  let p := comapOfPair B.sheaf hT (Pair.completedTensor.inl A.R B.pair C.pair)
  let q := comapOfPair C.sheaf hT (Pair.completedTensor.inr A.R B.pair C.pair)
  have h : IsPullback p q f g := by
    simpa only [φ, ψ, comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f,
      comapOfPair_ofPairHomEquiv A.sheaf C.sheaf g] using!
      affinoid_isPullback A.sheaf B.sheaf C.sheaf hT φ ψ hφ hψ
  have hp : FiniteChart (A := B) (B := D) p := by
    change (ofPairHomEquiv B.sheaf hT p).IsFiniteEtale
    rw [ofPairHomEquiv_comapOfPair]
    exact Pair.completedTensor.isFiniteEtale_inl φ hφ ψ hψ hg
  refine ⟨D, p, q, ?_, hp, h, ?_, ?_⟩
  · exact (Pair.Hom.IsFiniteEtale.isFinite hp).isTopologicallyFiniteType
      |>.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  · obtain ⟨P, hP, _⟩ := B.sheaf.exists_compatible_isSheaf
    have hB : B.space.IsLocallyNoetherianAnalytic :=
      IsLocallyNoetherianAnalytic.of_iso (ofPairIsoOfPresentation B.pair B.sheaf P hP)
        (.spa _ _ B.pair.isRingOfIntegralElements.isPowerBounded_of_mem _)
    exact AnalyticSite.exists_pullback_point h hB (.of_isFiniteEtale hg.geom)
  · have : Module.Finite A.R C.R := Pair.Hom.IsFiniteEtale.finite hg
    have : Algebra.Etale A.R C.R := Pair.Hom.IsFiniteEtale.etale hg
    have : IsModuleTopology A.R C.R := Pair.Hom.IsFiniteEtale.isModuleTopology hg
    erw [ofPairHomEquiv_comapOfPair B.sheaf hT,
      ofPairHomEquiv_comapOfPair C.sheaf hT, Pair.completedTensor.toRingHom_inl,
      Pair.completedTensor.toRingHom_inr]
    exact finiteTensor

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
