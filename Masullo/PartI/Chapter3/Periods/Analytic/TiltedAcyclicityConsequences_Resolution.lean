module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# Augmentation into derived sections over an object

The maps below use one resolution of the sheaf for all objects. The
degree-zero argument is the kernel calculation from Masullo.GeneralBases.Sec6.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

variable {C : Type 2} [Category.{1} C] [Abelian C] (G : C ⥤ AddCommGrpCat.{1})
  [G.Additive] {F : C} (I : InjectiveResolution F) {B : Type} [AddCommGroup B]
  (e : B ≃+ G.obj F)

/-- Compare ordinary sections, presented by a small additive group, to
sections of an injective resolution. -/
def resolutionComparison :
    (CochainComplex.single₀ _).obj (AddCommGrpCat.of (ULift.{1} B)) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  (CochainComplex.single₀ _).map (AddEquiv.ulift.trans e).toAddCommGrpIso.hom ≫
    ((singleMapHomologicalComplex G (ComplexShape.up ℕ) 0).app F).inv ≫
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι

variable [PreservesFiniteLimits G]

/-- The comparison is an actual isomorphism on degree-zero cohomology. -/
theorem resolutionComparison_zero : QuasiIsoAt (resolutionComparison G I e) 0 := by
  have : QuasiIsoAt ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) 0 := by
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · exact (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
        ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork G⟩
    · exact G.map_zero _ _
    · exact G.map_zero _ _
    · change G.map (I.cocomplex.d 0 0) = 0
      rw [HomologicalComplex.shape _ _ _ (by simp), G.map_zero]
  unfold resolutionComparison
  infer_instance

/-- The induced comparison is injective in all degrees. -/
theorem resolutionComparison_mono (i : ℕ) : Mono (homologyMap (resolutionComparison G I e) i) := by
  cases i with
  | zero =>
    have := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (resolutionComparison_zero G I e)
    infer_instance
  | succ j =>
    have h := HomologicalComplex.exactAt_single_obj (ComplexShape.up ℕ)
      0 (AddCommGrpCat.of (ULift.{1} B)) (j+1) (Nat.succ_ne_zero _)
    exact (ExactAt.isZero_homology h).mono _

/-- If a scalar kills positive derived sections, then on every cohomology
group its lift to the resolution has zero composite with the cokernel
projection of the comparison. -/
theorem resolutionComparison_cokernel [EnoughInjectives C] (u : F ⟶ F)
    (h : ∀ i : ℕ, 0 < i → (G.rightDerived i).map u = 0) (i : ℕ) :
    homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc u I I)) i ≫
      cokernel.π (homologyMap (resolutionComparison G I e) i) = 0 := by
  cases i with
  | zero =>
    have := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (resolutionComparison_zero G I e)
    rw [cokernel.π_of_epi, comp_zero]
  | succ j =>
    have he := InjectiveResolution.isoRightDerivedObj_hom_naturality u I I
      (InjectiveResolution.desc u I I) (InjectiveResolution.desc_commutes_zero u I I) G (j+1)
    rw [h _ (Nat.succ_pos j), zero_comp] at he
    rw [← cancel_epi (I.isoRightDerivedObj G (j+1)).hom, ← Category.assoc]
    rw [show (I.isoRightDerivedObj G (j+1)).hom ≫
      homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc u I I)) (j+1) = 0 from he.symm, zero_comp, comp_zero]

end Masullo.Foundations.PrismaticSite.AOmega
