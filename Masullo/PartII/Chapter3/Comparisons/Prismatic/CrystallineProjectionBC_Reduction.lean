module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC_Quotient
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC_Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. Base change of prismatic
cohomology along a surjection onto a crystalline prism, computed on a nerve of a weakly initial
test of the source. The terms of the nerve modulo the kernel form a nerve of the target. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.ProjectionBC

open CategoryTheory TauCeti Simplicial
open Masullo.Foundations.PrismaticSite ChaoticNerve SiteSquare SectionModels DerivedCriterion
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem mem_smul_top {A T M : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [AddCommGroup M] [Module A M] (ψ : T →ₗ[A] M) (I : Ideal A) {t : T}
    (ht : t ∈ I.map (algebraMap A T)) : ψ t ∈ I • (⊤ : Submodule A M) := by
  have h : t ∈ I • (⊤ : Submodule A T) := by
    rw [Ideal.smul_top_eq_map]
    exact ht
  have h' := Submodule.mem_map_of_mem (f := ψ) h
  rw [Submodule.map_smul''] at h'
  exact (smul_mono_right I le_top : _ ≤ I • (⊤ : Submodule A M)) h'

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (f : P ⟶ Q)

section Terms

variable (T : Under P)

/-- The coefficients at a test, as a module over the base in the universe of the site. -/
private def testLinear : letI := T.hom.hom.toRingHom.toAlgebra
    T.right.obj.carrier →ₗ[P.obj.carrier] (low P.obj.carrier).obj ((testModules P).obj T) :=
  letI := T.hom.hom.toRingHom.toAlgebra
  { toFun := fun t => ULift.up t
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem term_regular
    (h : ∀ d : P.obj.carrier, IsRegular d → RingHom.ker f.hom.toRingHom = Ideal.span {d} →
      IsLeftRegular (T.hom.hom.toRingHom d)) :
    KernelRegular f.hom.toRingHom ((low P.obj.carrier).obj ((testModules P).obj T)) :=
  fun d hd hk _ _ e => ULift.ext (h d hd hk (congrArg ULift.down e))

private theorem term_kernel (x : (low P.obj.carrier).obj ((testModules P).obj T))
    (hx : ULift.down x ∈ fibreIdeal f T) : x ∈ RingHom.ker f.hom.toRingHom •
      (⊤ : Submodule P.obj.carrier ((low P.obj.carrier).obj ((testModules P).obj T))) :=
  letI := T.hom.hom.toRingHom.toAlgebra
  mem_smul_top (testLinear T) (RingHom.ker f.hom.toRingHom) hx

end Terms

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. Let f be a surjection of
bounded prisms with zero or principal regular kernel and crystalline target; the source need not
be crystalline. If a nerve of a weakly initial test has terms on which the generator of the
kernel is regular, and whose quotients are p-torsion free and p-adically complete, then the
canonical base-change map is an isomorphism, with no completion applied. -/
theorem rawBC_isIso_of_nerve (X : PadicFormalTarget P) (hf : Function.Surjective f.hom.toRingHom)
    (hQ : Q.obj.prism.ideal = Ideal.span {(l : Q.obj.carrier)})
    (hk : PrincipalKernel f.hom.toRingHom) {F : SimplexCategory ⥤ (Site P X)ᵒᵖ} (hF : IsNerve F)
    (hd : ∀ (a : SimplexCategory) (d : P.obj.carrier), IsRegular d →
      RingHom.ker f.hom.toRingHom = Ideal.span {d} →
      IsLeftRegular (((toUnder P X).obj (F.obj a)).hom.hom.toRingHom d))
    (hr : ∀ a, IsLeftRegular (l : ((toUnder P X).obj (F.obj a)).right.obj.carrier ⧸
      fibreIdeal f ((toUnder P X).obj (F.obj a))))
    (hc : ∀ a, IsAdicComplete (Ideal.span {(l : ((toUnder P X).obj (F.obj a)).right.obj.carrier ⧸
      fibreIdeal f ((toUnder P X).obj (F.obj a)))})
      (((toUnder P X).obj (F.obj a)).right.obj.carrier ⧸
        fibreIdeal f ((toUnder P X).obj (F.obj a)))) :
    letI := instCocontinuous_of_bs_3_12 f
    IsIso (rawBC f X) := by
  let := instCocontinuous_of_bs_3_12 f
  choose V q hq hz using fun a =>
    exists_quotientTest f ((toUnder P X).obj (F.obj a)) hf hQ (hr a) (hc a)
  let x (a : SimplexCategory) : testPoint P X ((toUnder P X).obj (F.obj a)) :=
    (ULift.down (F.obj a).unop.unop).2
  let y (a : SimplexCategory) : (Site Q (bc f X))ᵒᵖ :=
    siteObj (bc f X) (V a) (pushPoint f (q a) (x a))
  let r (a : SimplexCategory) : F.obj a ⟶ (changeTestsSite f X).obj (y a) :=
    pushArrow f (q a) (x a)
  have hu (a : SimplexCategory) : IsReflection (changeTestsSite f X) (r a) :=
    pushArrow_isReflection f (q a) hf (hq a) (hz a) (x a)
  let F' := reflectDiagram r hu
  have hF' : IsNerve F' := reflect_isNerve r hu hF
  let τ : F ⟶ F' ⋙ changeTestsSite f X := reflectUnit r hu
  have h₁ : IsIso (derivedTranspose f.hom.toRingHom
      (extendAfter (res f.hom.toRingHom) (cochainsLow f X τ))) := by
    refine quotient_transpose_isIso f.hom.toRingHom hf hk (cochainsLow f X τ) ?_ ?_ ?_
    · exact fun n => term_regular f _ (hd ⦋n⦌)
    · intro n z
      obtain ⟨t, ht⟩ := hq ⦋n⦌ (ULift.down z)
      exact ⟨ULift.up t, ULift.ext ht⟩
    · exact fun n z hz' => term_kernel f _ z (hz ⦋n⦌ _ (congrArg ULift.down hz'))
  have h₂ : rawBC f X ≫ (nerveIso (bc f X) hF').hom = (ext f).map (nerveIso X hF).hom ≫
      derivedTranspose f.hom.toRingHom
        (extendAfter (res f.hom.toRingHom) (cochainsLow f X τ)) := by
    refine ((extAdj f).homEquiv_naturality_right_symm _ _).symm.trans ?_
    refine (congrArg ((extAdj f).homEquiv _ _).symm (restrictDelta_nerve f X τ hF hF')).trans ?_
    exact (extAdj f).homEquiv_naturality_left_symm _ _
  have h₃ : IsIso ((ext f).map (nerveIso X hF).hom) := Functor.map_isIso _ _
  have h₄ : IsIso (rawBC f X ≫ (nerveIso (bc f X) hF').hom) := by
    rw [h₂]
    exact IsIso.comp_isIso' h₃ h₁
  exact IsIso.of_isIso_comp_right _ (nerveIso (bc f X) hF').hom

end Masullo.ADIV.PrimeComparison.ProjectionBC
