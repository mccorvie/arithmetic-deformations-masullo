module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Projection
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# The reduction to injective étale sheaves in Scholze's comparison

Paper: Scholze1 Lemma 3.16 and Corollary 3.17(i), p. 27. The cohomological
input is only required for injective étale sheaves. The conclusion concerns
the actual unbounded derived direct image used in the analytic site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [IsGrothendieckAbelian.{1} D] (G : D ⥤ C) [G.Additive]

local notation "cc" => ComplexShape.up ℤ

private def injectiveComputation (I : CochainComplex D ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj ((G.mapHomologicalComplex cc).obj I) ≅
      (totalRightDerived G).obj (DerivedCategory.Q.obj I) :=
  ((DerivedCategory.quotientCompQhIso C).app _).symm ≪≫
    (DerivedCategory.Qh.mapIso ((G.mapHomotopyCategoryFactors cc).app I)).symm ≪≫
    (@asIso _ _ _ _ _ (isIso_totalRightDerivedUnit_app_of_isKInjective G I)) ≪≫
    (totalRightDerived G).mapIso ((DerivedCategory.quotientCompQhIso D).app I)

private theorem acyclicComputation (K : CochainComplex D ℤ) [K.IsStrictlyGE 0]
    (h : ∀ n, G.rightAcyclic (K.X n)) :
    Nonempty (DerivedCategory.Q.obj ((G.mapHomologicalComplex cc).obj K) ≅
      (totalRightDerived G).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨I, i, hi, hi', hI⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  have := CochainComplex.isKInjective_of_injective I 0
  have := G.quasiIso_mapHomologicalComplex_of_rightAcyclic i ⟨0, inferInstance⟩ ⟨0, hI⟩
    h (fun n => G.rightAcyclic_of_injective (I.X n))
  exact ⟨asIso (DerivedCategory.Q.map ((G.mapHomologicalComplex cc).map i)) ≪≫
    injectiveComputation G I ≪≫ (totalRightDerived G).mapIso (asIso (DerivedCategory.Q.map i)).symm⟩

variable [EnoughInjectives C] (L : C ⥤ D) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem comparisonOfInjectives (η : 𝟭 C ⟶ L ⋙ G)
    (hu : ∀ I, Injective I → IsIso (η.app I))
    (ha : ∀ I, Injective I → G.rightAcyclic (L.obj I)) (X : C) :
    Nonempty ((DerivedCategory.singleFunctor C 0).obj X ≅
      (totalRightDerived G).obj ((DerivedCategory.singleFunctor D 0).obj (L.obj X))) := by
  let K := (CochainComplex.singleFunctor C 0).obj X
  obtain ⟨I, i, hi, hi', hI⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  let LI := (L.mapHomologicalComplex cc).obj I
  have : CochainComplex.IsStrictlyGE LI 0 := isStrictlyGE_mapHomologicalComplex L I 0
  obtain ⟨e⟩ := acyclicComputation G LI (fun n => ha _ (hi' n))
  let t : I ≅ (G.mapHomologicalComplex cc).obj LI :=
    HomologicalComplex.Hom.isoOfComponents (fun n => @asIso _ _ _ _ _ (hu _ (hi' n)))
      (fun i j _ => (η.naturality (I.d i j)).symm)
  let q : DerivedCategory.Q.obj LI ≅ (DerivedCategory.singleFunctor D 0).obj (L.obj X) :=
    (asIso (DerivedCategory.Q.map ((L.mapHomologicalComplex cc).map i))).symm ≪≫
      DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex L cc 0).app X) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ D 0).app (L.obj X)).symm
  exact ⟨(DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫
    asIso (DerivedCategory.Q.map i) ≪≫ DerivedCategory.Q.mapIso t ≪≫ e ≪≫
    (totalRightDerived G).mapIso q⟩

end

section
universe w

private theorem sheafInjectives {B : Type*} [Category* B] [EssentiallySmall.{w} B]
    (J : GrothendieckTopology B) [HasSheafify J AddCommGrpCat.{w}] :
    EnoughInjectives (Sheaf J AddCommGrpCat.{w}) := by
  have : IsGrothendieckAbelian.{w} (Sheaf J AddCommGrpCat.{w}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{w} J AddCommGrpCat.{w}
  exact IsGrothendieckAbelian.enoughInjectives.{w}

end

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "E" => Sheaf (EtaleSite S) Ab

/-- The stage formula followed by sheafification and restriction to constants. -/
@[expose] def stageUnit : 𝟭 E ⟶ inverseImage S ⋙ pushforward S :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ν S) Ab
    (EtaleSite S) (ProEtaleSite S)).unit ≫
    Functor.whiskerRight (Adjunction.leftAdjointUniq
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ν S) Ab _ _)
      (adjunction S)).hom (pushforward S)

/-- Inverse image preserves the constant sheaf, naturally in the group.
In particular this applies simultaneously to all finite p-power groups. -/
def inverseImageConstants :
    constantSheaf (EtaleSite S) Ab ⋙ inverseImage S ≅ constantSheaf (ProEtaleSite S) Ab :=
  Adjunction.leftAdjointUniq
    ((constantSheafAdj (EtaleSite S) Ab (terminalIsTerminal (C := C))).comp (adjunction S))
    (constantSheafAdj (ProEtaleSite S) Ab
      (IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))))

/-- To test descent it suffices to test the map to sheafification on the
constant pro-objects, even when the presheaf needs sheafification elsewhere. -/
theorem stageUnit_isIso (F : E)
    (h : ∀ X : Cᵒᵖ, IsIso ((toSheafify (ProEtaleSite S) (stagePresheaf S F)).app
      ((ν S).op.obj X))) : IsIso ((stageUnit S).app F) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (ν S) Ab
    (EtaleSite S) (ProEtaleSite S)
  have he : IsIso (adj.unit.app F) := by
    suffices hh : IsIso ((sheafToPresheaf (EtaleSite S) Ab).map (adj.unit.app F)) from
      isIso_of_reflects_iso _ (sheafToPresheaf (EtaleSite S) Ab)
    unfold adj Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    erw [Adjunction.map_restrictFullyFaithful_unit_app]
    have hu : IsIso ((((ν S).op.lanAdjunction Ab).comp
        (sheafificationAdjunction (ProEtaleSite S) Ab)).unit.app F.obj) := by
      rw [Adjunction.comp_unit_app, Functor.lanAdjunction_unit, NatTrans.isIso_iff_isIso_app]
      intro X
      let α := (ν S).op.lanUnit.app F.obj
      have ha : IsIso (α.app X) :=
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (ν S).op F.obj
          ((ν S).op.obj X)).isIso_hom_app
      change IsIso (α.app X ≫
        (toSheafify (ProEtaleSite S) (stagePresheaf S F)).app ((ν S).op.obj X))
      exact ((@asIso _ _ _ _ _ ha) ≪≫ (@asIso _ _ _ _ _ (h X))).isIso_hom
    simp only [Iso.refl_hom, NatTrans.id_app]
    exact hu
  change IsIso (adj.unit.app F ≫ (pushforward S).map
    ((adj.leftAdjointUniq (adjunction S)).hom.app F))
  exact ((@asIso _ _ _ _ _ he) ≪≫
    (pushforward S).mapIso ((adj.leftAdjointUniq (adjunction S)).app F)).isIso_hom

/-- Paper: Scholze1 Corollary 3.17(i), p. 27. It suffices to check that on
injectives the restriction map is invertible and higher direct images vanish. -/
theorem comparison_of_injective_descent
    (hu : ∀ I : E, Injective I → IsIso ((stageUnit S).app I))
    (ha : ∀ I : E, Injective I → (pushforward S).rightAcyclic ((inverseImage S).obj I))
    (F : E) :
    Nonempty ((DerivedCategory.singleFunctor E 0).obj F ≅
      (Rν S).obj ((DerivedCategory.singleFunctor _ 0).obj ((inverseImage S).obj F))) := by
  have : EnoughInjectives E := sheafInjectives.{1} (EtaleSite S)
  exact comparisonOfInjectives (pushforward S) (inverseImage S) (stageUnit S) hu ha F

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
