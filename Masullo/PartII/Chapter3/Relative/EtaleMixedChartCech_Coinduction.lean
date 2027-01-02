module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_RestrictLimit
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections

/-!
# Acyclic resolutions compatible with exact functors

Use coinduction from the set of objects as in
`CoefficientComparison.DerivedLimits.Sections`. For a finite category this
coinduction only involves finite limits, so the same embedding works
simultaneously for every exact change of coefficients.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

section

variable {A : Type u} [CommRing A]

private theorem discreteProjective {S : Type u} (D : Discrete S ⥤ ModuleCat.{u} A)
    (h : ∀ i, Projective (D.obj i)) : Projective D where
  factors {X Y} f p hp := by
    let g : D ⟶ X :=
      { app := fun i => Projective.factorThru (f.app i) (p.app i)
        naturality := by
          intro i j m
          obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom m)
          rw [Subsingleton.elim m (𝟙 _), D.map_id, X.map_id, Category.comp_id, Category.id_comp] }
    exact ⟨g, NatTrans.ext (funext fun i => Projective.factorThru_comp _ _)⟩

/-- Right Kan extension along a functor from a discrete category is exact.
After evaluation its left adjoint takes a projective to a family of
coproducts of that projective. -/
private theorem exactCoinduced {S : Type u} {C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (A : Type u) [CommRing A]
    {R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ (C ⥤ ModuleCat.{u} A)}
    (a : (Functor.whiskeringLeft _ _ _).obj d ⊣ R) : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := a.right_adjoint_additive
  have : R.PreservesEpimorphisms := by
    constructor
    intro X Y p hp
    rw [NatTrans.epi_iff_epi_app']
    intro W
    let L := evaluationLeftAdjoint (ModuleCat.{u} A) W ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj d
    have : L.PreservesProjectiveObjects := by
      constructor
      intro P hP
      apply discreteProjective
      intro i
      exact inferInstanceAs (Projective (∐ fun _ : W ⟶ d.obj i => P))
    let h := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      ((evaluationAdjunctionRight (ModuleCat.{u} A) W).comp a)
    exact h.preserves p
  have := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

/-- Coinduction from a discrete category gives acyclic diagrams. -/
theorem coinduced_acyclic {S C : Type u} [SmallCategory C]
    (d : Discrete S ⥤ C) (M : Discrete S ⥤ ModuleCat.{u} A) :
    (lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).rightAcyclic (d.ran.obj M) := by
  let T := lim (J := C) (C := ModuleCat.{u} A)
  let a := d.ranAdjunction (ModuleCat.{u} A)
  let R : (Discrete S ⥤ ModuleCat.{u} A) ⥤ _ := d.ran
  have : R.Additive := a.right_adjoint_additive
  have : PreservesFiniteColimits R := exactCoinduced d A a
  have : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms a
  let L := Functor.const C (C := ModuleCat.{u} A) ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj d
  have : L.PreservesProjectiveObjects := by
    constructor
    intro P hP
    exact discreteProjective _ (fun _ => hP)
  have : (R ⋙ T).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      (constLimAdj.comp a)
  have := (R ⋙ T).preservesHomology_of_preservesEpis_and_kernels
  have : PreservesFiniteColimits (R ⋙ T) := (R ⋙ T).preservesFiniteColimits_of_preservesHomology
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived T (R.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app R T M n
    (fun q hq _ => R.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((R ⋙ T).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge R T n).app M))

end

section

variable {J : Type u} [SmallCategory J] [FinCategory J]
  {R S : Type u} [CommRing R] [CommRing S]

private theorem finiteArrows (d : Discrete J ⥤ J) (x : J) :
    Finite (StructuredArrow x d) := by
  let f : (Σ y : Discrete J, x ⟶ d.obj y) → StructuredArrow x d :=
    fun y ↦ StructuredArrow.mk y.2
  exact Finite.of_surjective f (fun y ↦ ⟨⟨y.right, y.hom⟩, by cases y; rfl⟩)

/-- Finite limits suffice to commute with coinduction from the objects. -/
theorem coinduced_map_acyclic (d : Discrete J ⥤ J) (M : Discrete J ⥤ ModuleCat.{u} R)
    (U : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [PreservesFiniteLimits U] :
    (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic (d.ran.obj M ⋙ U) := by
  have : U.PreservesRightKanExtensions d := by
    intro F
    have (x : J) : Fintype (StructuredArrow x d) := @Fintype.ofFinite _ (finiteArrows d x)
    have (x : J) : FinCategory (StructuredArrow x d) :=
      ⟨inferInstance, fun y z ↦ by
        have : Subsingleton (y ⟶ z) :=
          ⟨fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
        exact Fintype.ofFinite _⟩
    infer_instance
  exact (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic.prop_of_iso
    ((Functor.ranCompIsoOfPreserves U d).app M).symm (coinduced_acyclic d (M ⋙ U))

/-- The same embedding works for all functors preserving finite limits. -/
theorem exists_embedding (E : J ⥤ ModuleCat.{u} R) :
    ∃ (I : J ⥤ ModuleCat.{u} R) (i : E ⟶ I), Mono i ∧
      ∀ (S : Type u) [CommRing S] (U : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
        [PreservesFiniteLimits U],
        (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic (I ⋙ U) := by
  let d : Discrete J ⥤ J := Discrete.functor id
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj d
  have : F.Faithful := ⟨fun eq => NatTrans.ext (funext fun i =>
    NatTrans.congr_app eq (Discrete.mk i))⟩
  let a := d.ranAdjunction (ModuleCat.{u} R)
  exact ⟨_, a.unit.app E, a.unit_mono_of_L_faithful E,
    fun _ _ U _ ↦ coinduced_map_acyclic d (d ⋙ E) U⟩

end

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
