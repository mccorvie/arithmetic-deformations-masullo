module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Evaluation
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleDirectImageInclusion
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleRestrictionAcyclicity
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.RightDerivedSectionsEssentiallySmall
import StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Evaluating a big crystalline resolution on small affine thickenings

Complete, Theorem II.3.8.2.1, pp. 208–209. At abelian coefficients restriction is exact
and preserves injectives. Thus derived sections on a small thickening can be computed on
its image in the big site. At module coefficients we use only exactness of restriction
and vanishing of higher sections of its values on injectives.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Crystalline Crystalline.GlobalCrystallineSituation
open Crystalline.GlobalCrystallineSituation.SmallSite
open Stacks.Cohomology.FreeYonedaUnivLE
open Stacks.SheafOfModules (uliftUnit)

universe u

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Restriction

variable {S : GlobalCrystallineSituation.{u}}

private theorem bigExt_subsingleton (V : Thickening S) (I : BigModuleSheaf S)
    [Injective I] (q : ℕ) :
    Subsingleton (Ext.{u+1} ((freeYoneda.{u+1} (topology S)).obj V)
      ((bigToAbelianSheaf S).obj I) (q+1)) := by
  have h (e : Ext.{u+1} ((freeYoneda.{u+1} (topology S)).obj V)
      ((bigToAbelianSheaf S).obj I) (q+1)) : e = 0 :=
    Stacks.SheafOfModules.ext_eq_zero_of_isTorsionFree.{u+1, u+1, u, u, u+1}
      (topology S) (crystallineStructureSheaf S) I _
      (ModuleSheafCohomology.isTorsionFree_sheafify (topology S)
        (uliftYoneda.{u+1}.obj V ⋙ AddCommGrpCat.free) (fun A => by
          change Module.IsTorsionFree ℤ (FreeAddCommGroup (ULift.{u+1} (A.unop ⟶ V)))
          exact Module.Flat.isTorsionFree)) q e
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The restriction of an injective module
on the big crystalline site has no higher sections on any small thickening. -/
theorem sectionAcyclic_moduleRestrictι (A : CrystallineThickening S) (I : BigModuleSheaf S)
    [Injective I] : SectionAcyclic A ((moduleRestrictι S).obj I) := by
  intro q
  rw [toAbelianSheaf_obj_moduleRestrictι_obj]
  let F := (bigToAbelianSheaf S).obj I
  let e := overCohomologyIsoRightDerivedSections S A ((smallRestriction S).obj F) (q+1) ≪≫
    ((Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso
      (smallRestriction S) (sectionsFunctorOver S A) (q+1)).app F).symm
  apply e.isZero_iff.mpr
  let d := cohomologyPresheafObjIsoRightDerivedSectionsOfEnoughInjectives.{u+1}
    (topology S) F (q+1) ((CrystallineThickening.ι S).obj A)
  exact d.isZero_iff.mp (AddCommGrpCat.isZero_iff_subsingleton.mpr
    (bigExt_subsingleton _ I q))

/-- Bounded below injective resolutions of the lifted unit of the big crystalline site. -/
@[expose] def BigSiteResolution (S : GlobalCrystallineSituation.{u}) : Type (u+2) :=
  CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor (BigModuleSheaf S) 0).obj
    (uliftUnit.{u+1} (crystallineStructureSheaf S)))

/-- Restrict the big augmentation, identifying its source with the small lifted unit in
degree zero. Restriction along the inclusion leaves the modules of sections unchanged. -/
@[expose] def restrictedAugmentation (R : BigSiteResolution S) :
    (CochainComplex.singleFunctor (ModuleSheaf S) 0).obj
      (uliftUnit.{u+1} (structureSheaf S)) ⟶ (mc (moduleRestrictι S)).obj R.cocomplex :=
  ((moduleRestrictι S).mapCochainComplexSingleFunctor 0).inv.app
    (uliftUnit.{u+1} (crystallineStructureSheaf S)) ≫ (mc (moduleRestrictι S)).map R.ι

/-- Exactness of restriction carries the big augmentation to a quasi-isomorphism. -/
theorem restrictedAugmentation_quasiIso (R : BigSiteResolution S) :
    QuasiIso (restrictedAugmentation R) := by
  have : QuasiIso R.ι := R.quasiIso
  have := HomologicalComplex.quasiIso_map_of_preservesHomology R.ι (moduleRestrictι S)
  let e := ((moduleRestrictι S).mapCochainComplexSingleFunctor 0).app
    (uliftUnit.{u+1} (crystallineStructureSheaf S))
  exact quasiIso_comp e.inv ((mc (moduleRestrictι S)).map R.ι)

private theorem unitSingle_acyclic (A : CrystallineThickening S)
    (hA : IsAffine A.obj.thickening.target.scheme) (n : ℤ) :
    SectionAcyclic A (((CochainComplex.singleFunctor (ModuleSheaf S) 0).obj
      (uliftUnit.{u+1} (structureSheaf S))).X n) := by
  by_cases h : n = 0
  · subst n
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (uliftUnit.{u+1} (structureSheaf S))
    exact fun q => (sectionAcyclic_unit A hA q).of_iso
      (Functor.mapIso _ (Functor.mapIso _ (Functor.mapIso _ e)))
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (uliftUnit.{u+1} (structureSheaf S)) n h
    exact @sectionAcyclic_injective _ A _ (Injective.of_iso ((isZero_zero _).iso hz) inferInstance)

end Restriction

section Comparison

open HomologicalComplex

variable {E : Type*} [Category* E] [Abelian E] {Z : E} {K : CochainComplex E ℤ}

-- On a single complex both the inclusion of cycles and the projection to homology
-- are isomorphisms. No vanishing in negative degrees of the target is needed.
private theorem mono_single_component (a : (CochainComplex.singleFunctor E 0).obj Z ⟶ K)
    [QuasiIso a] (n : ℤ) : Mono (a.f n) := by
  let X := (CochainComplex.singleFunctor E 0).obj Z
  have : IsIso (X.iCycles n) := X.isIso_iCycles n _ rfl rfl
  have : IsIso (X.homologyπ n) := X.isIso_homologyπ _ n rfl rfl
  have : Mono (cyclesMap a n ≫ K.homologyπ n) := by
    rw [← homologyπ_naturality]
    infer_instance
  have := mono_of_mono (cyclesMap a n) (K.homologyπ n)
  apply (mono_comp_iff_of_isIso (X.iCycles n) (a.f n)).mp
  rw [← cyclesMap_i]
  infer_instance

private theorem comparison_exists (a : (CochainComplex.singleFunctor E 0).obj Z ⟶ K)
    [QuasiIso a] (J : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor E 0).obj Z)) :
    ∃ f : K ⟶ J.cocomplex, a ≫ f = J.ι := by
  obtain ⟨n, hn⟩ := J.boundedBelow
  have := CochainComplex.isKInjective_of_injective J.cocomplex n
  have (i : ℤ) : Mono (a.f i) := mono_single_component a i
  exact (CochainComplex.IsKInjective.exists_factorization_of_quasiIso a J.ι).2

end Comparison

open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower

variable {D : Type u} [CommRing D] {p : Nat.Primes}

local instance geometricFactPrime : Fact p.val.Prime := ⟨p.property⟩

variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

local notation "B" => site p γ g

section Exactness

private theorem values_exact_of_acyclic (V : (CrystallineThickening (site p γ g))ᵒᵖ)
    {X : ShortComplex (ModuleSheaf B)} (hX : X.ShortExact)
    (h₁ : SectionAcyclic V.unop X.X₁) :
    (X.map (values p γ g ⋙ (evaluation _ (ModuleCat.{u+1} D)).obj V)).ShortExact := by
  let F := toAbelianSheaf B ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V
  have := hX.mono_f
  have e : (X.map F).Exact := hX.exact.map_of_mono_of_preservesKernel F hX.mono_f inferInstance
  have m : Mono (F.map X.f) := inferInstance
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.exact_iff_exact_map_forget₂ _).mpr e
  · exact (ModuleCat.mono_iff_injective _).mpr ((AddCommGrpCat.mono_iff_injective _).mp m)
  · exact (ModuleCat.epi_iff_surjective _).mpr (sectionAcyclic_surjective V.unop hX h₁)

end Exactness

/-- Every small injective resolution admits a comparison from the restricted big
resolution commuting strictly with the augmentations. -/
theorem restrictedComparison_exists (R : BigSiteResolution B) (J : SiteResolution p γ g) :
    ∃ f : (mc (moduleRestrictι B)).obj R.cocomplex ⟶ J.cocomplex,
      restrictedAugmentation R ≫ f = J.ι :=
  have := restrictedAugmentation_quasiIso R
  comparison_exists (restrictedAugmentation R) J

variable {C : Type u} [SmallCategory C]
  (T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ)

section Resolution

private theorem evaluate_exact_of_acyclic {X : ShortComplex (ModuleSheaf B)}
    (hX : X.ShortExact) (h₁ : ∀ x, SectionAcyclic (T.obj x).unop X.X₁) :
    (X.map (evaluate T)).ShortExact :=
  ShortComplex.shortExact_of_app _ fun n => ShortComplex.shortExact_of_app _ fun c =>
    values_exact_of_acyclic (T.obj (n, c)) hX (h₁ (n, c))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On a diagram of affine thickenings the
restriction of a big injective resolution resolves the evaluated small structure sheaf. -/
theorem evaluate_restrictedAugmentation_quasiIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (R : BigSiteResolution B) :
    QuasiIso ((mc (evaluate T)).map (restrictedAugmentation R)) := by
  let P : ObjectProperty (ModuleSheaf B) := fun N => ∀ x, SectionAcyclic (T.obj x).unop N
  have := restrictedAugmentation_quasiIso R
  refine Functor.RightAcyclicCriterion.map_quasiIso (evaluate T) P
    (fun N => ⟨Injective.under N, fun x => sectionAcyclic_injective _ _,
      Injective.ι N, inferInstance⟩)
    (fun X hX h₁ h₂ => ⟨fun x => sectionAcyclic_quotient _ hX (h₁ x) (h₂ x),
      evaluate_exact_of_acyclic T hX h₁⟩) (restrictedAugmentation R)
    ⟨0, inferInstance⟩ ?_ (fun n x => unitSingle_acyclic _ (hT x) n)
    (fun n x => @sectionAcyclic_moduleRestrictι _ _ _ (R.injective n))
  obtain ⟨n, hn⟩ := R.boundedBelow
  exact ⟨n, inferInstance⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A comparison commuting with the
augmentations up to homotopy induces a quasi-isomorphism on towers of affine values. -/
theorem evaluate_comparison_quasiIso_of_homotopy
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme)
    (R : BigSiteResolution B) (J : SiteResolution p γ g)
    (f : (mc (moduleRestrictι B)).obj R.cocomplex ⟶ J.cocomplex)
    (hf : Nonempty (Homotopy (restrictedAugmentation R ≫ f) J.ι)) :
    QuasiIso ((mc (evaluate T)).map f) := by
  have := evaluate_restrictedAugmentation_quasiIso T hT R
  rw [← quasiIso_iff_comp_left ((mc (evaluate T)).map (restrictedAugmentation R)),
    ← Functor.map_comp, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ((evaluate T).mapHomotopy hf.some).homologyMap_eq]
  have := evaluate_quasiIso T hT J
  infer_instance

/-- In particular, any strict extension of the augmentation gives a quasi-isomorphism
after evaluation on a diagram of affine thickenings. -/
theorem evaluate_comparison_quasiIso
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme)
    (R : BigSiteResolution B) (J : SiteResolution p γ g)
    (f : (mc (moduleRestrictι B)).obj R.cocomplex ⟶ J.cocomplex)
    (hf : restrictedAugmentation R ≫ f = J.ι) :
    QuasiIso ((mc (evaluate T)).map f) :=
  evaluate_comparison_quasiIso_of_homotopy T hT R J f ⟨Homotopy.ofEq hf⟩

end Resolution

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
