module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Derived

public import StacksFrontier.Homology.DerivedComplete.PseudoCoherentComplete

/-!
# Derived completeness of décalage

Paper: Complete I.3.5.3.1, pp. 102–103. The cohomology of derived décalage is the quotient by the kernel of multiplication by the parameter. Use closure under kernels and cokernels.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits DerivedCategory Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {A : Type} [CommRing A] {I : Ideal A}

/-- Quotient of a derived complete module by its f-torsion. -/
theorem complete_mod_torsion {M N : ModuleCat.{0} A} (f : A)
    (π : M ⟶ N) (hs : Function.Surjective π) (hk : ∀ x, π x = 0 ↔ f • x = 0)
    (hm : IsDerivedCompleteModule I M) : IsDerivedCompleteModule I N := by
  let d : M ⟶ M := ModuleCat.ofHom (f • (LinearMap.id : M →ₗ[A] M))
  have hK : IsDerivedCompleteModule I (ModuleCat.of A (LinearMap.ker d.hom)) :=
    (IsDerivedCompleteModule.kernel d hm hm).of_iso (ModuleCat.kernelIsoKer d)
  let a : ModuleCat.of A (LinearMap.ker d.hom) ⟶ M :=
    ModuleCat.ofHom (LinearMap.ker d.hom).subtype
  have hQ := (IsDerivedCompleteModule.cokernel a hK hm).of_iso
    (ModuleCat.cokernelIsoRangeQuotient a)
  have he : LinearMap.range a.hom = LinearMap.ker π.hom := by
    refine (Submodule.range_subtype (LinearMap.ker d.hom)).trans ?_
    exact Submodule.ext fun x => (hk x).symm
  exact hQ.of_linearEquiv ((Submodule.quotEquivOfEq _ _ he).trans
    (π.hom.quotKerEquivOfSurjective hs))

theorem complete_moduleLEta (f : A) {K : DerivedCategory (ModuleCat.{0} A)}
    (h : IsDerivedComplete I K) :
    IsDerivedComplete I ((moduleLEta f).obj K) := by
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at h ⊢
  intro i
  obtain ⟨hs,hk⟩ := moduleLEtaπ_spec f i K
  exact complete_mod_torsion f ((moduleLEtaπ f i).app K) hs hk (h i)

theorem complete_etaObj (f : A) {K : CochainComplex (ModuleCat.{0} A) ℤ}
    (h : IsDerivedComplete I (Q.obj K)) :
    IsDerivedComplete I (Q.obj (etaObj f K)) := by
  have hx := complete_moduleLEta f h
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at hx ⊢
  exact fun i => (hx i).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso ((moduleLEtaFactors f).app K))

end Masullo.Foundations.PrismaticSite.AOmega
