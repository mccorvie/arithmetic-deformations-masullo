module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Eval
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams
public import StacksFrontier.Homology.DerivedComplete.CechReflection
public import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution

/-!
# Valuewise derived completion on diagrams

Derived completion along a finite family is derived Hom out of the extended
alternating Čech complex. On a K-injective complex it is the Hom complex.
The functorial K-injective resolution of complexes of modules therefore
computes derived completion of every value of a diagram, functorially in
the diagram, and this passes to the derived category of diagrams.

After evaluation the result is the derived completion of the values,
compatibly with all arrows of the diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory StacksDraft.DerivedHom

attribute [local instance] HasDerivedCategory.standard

section Module

variable (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The extended alternating Čech complex of the family, as a cochain complex. -/
@[expose] def cechCx : CochainComplex (ModuleCat.{0} A) ℤ :=
  (Cech.cechComplex f A).extend ComplexShape.embeddingUpNat

/-- The Hom complex out of the extended Čech complex. -/
@[expose] def cechHom : CochainComplex (ModuleCat.{0} A) ℤ ⥤ CochainComplex (ModuleCat.{0} A) ℤ :=
  (Functor.curry.obj (Model.homComplexFunctor A)).obj (Opposite.op (cechCx A f))

/-- The functorial resolution, as a functor to K-injective complexes. -/
private def resolveKInj :
    CochainComplex (ModuleCat.{0} A) ℤ ⥤ (Model.KInjectiveComplexes A).FullSubcategory :=
  (Model.KInjectiveComplexes A).lift
    (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)) (fun _ => inferInstance)

/-- The Hom complex on K-injective complexes computes derived completion. -/
private def cechHomComparison :
    (Model.KInjectiveComplexes A).ι ⋙ DerivedCategory.Q ⋙
        DerivedCompletion.derivedCompletionFunctor A f ≅
      (Model.KInjectiveComplexes A).ι ⋙ cechHom A f ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun X => have := X.property; (derivedHomAdjunction (R := A)).homIso (cechCx A f) X.obj)
    (fun {X Y} g => by
      have := X.property
      have := Y.property
      have h := (derivedHomAdjunction (R := A)).homIso_naturality (𝟙 (cechCx A f)) g.hom
      rw [CategoryTheory.Functor.map_id, CategoryTheory.op_id] at h
      exact h)

private theorem resolveQ_isIso :
    IsIso (Functor.whiskerRight
      (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)) DerivedCategory.Q) := by
  have (M : CochainComplex (ModuleCat.{0} A) ℤ) : IsIso ((Functor.whiskerRight
      (Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A))
        DerivedCategory.Q).app M) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  exact NatIso.isIso_of_isIso_app _

/-- Localization inverts the functorial K-injective resolution. -/
private def resolveQ :
    DerivedCategory.Q (C := ModuleCat.{0} A) ≅
      Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙ DerivedCategory.Q :=
  @asIso _ _ _ _ _ (resolveQ_isIso A)

/-- Paper: Complete I.3.5.3.1, p. 102 (completion in the coefficient change). The Hom complex
out of the extended Čech complex on the functorial K-injective resolution computes derived
completion, naturally in the complex. -/
def cechHomResolved :
    Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙ cechHom A f ⋙
        DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ DerivedCompletion.derivedCompletionFunctor A f :=
  (Functor.isoWhiskerLeft (resolveKInj A) (cechHomComparison A f)).symm ≪≫
    Functor.isoWhiskerRight (resolveQ A).symm (DerivedCompletion.derivedCompletionFunctor A f)

/-- The resolved Hom complex preserves quasi-isomorphisms. -/
theorem cechHomResolved_quasiIso {M N : CochainComplex (ModuleCat.{0} A) ℤ} (s : M ⟶ N)
    [QuasiIso s] :
    QuasiIso ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙
      cechHom A f).map s) := by
  rw [← isIso_Q_map_iff_quasiIso]
  have : IsIso ((DerivedCategory.Q ⋙ DerivedCompletion.derivedCompletionFunctor A f).map s) := by
    have : IsIso (DerivedCategory.Q.map s) := (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    dsimp only [Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff (cechHomResolved A f) s).mpr this

/-- Component formula for `cechHomResolved`. -/
theorem cechHomResolved_hom_app (M : CochainComplex (ModuleCat.{0} A) ℤ) :
    have : IsIso (DerivedCategory.Q.map
        ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M)) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
    (cechHomResolved A f).hom.app M =
      ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M)).inv ≫
      (DerivedCompletion.derivedCompletionFunctor A f).map
        (inv (DerivedCategory.Q.map
          ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M))) := by
  have : IsIso (DerivedCategory.Q.map
      ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hinv : (resolveQ A).inv.app M =
      inv (DerivedCategory.Q.map
        ((Stacks.Injectives.kInjectiveResolutionInclusion (ModuleCat.{0} A)).app M)) := by
    refine (IsIso.inv_eq_of_hom_inv_id ?_).symm
    exact congrArg (fun τ => τ.app M) (resolveQ A).hom_inv_id
  change ((derivedHomAdjunction (R := A)).homIso (cechCx A f)
        ((Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A)).obj M)).inv ≫
      (DerivedCompletion.derivedCompletionFunctor A f).map ((resolveQ A).inv.app M) = _
  rw [hinv]

end Module

section Diagram

variable (I : Type) [SmallCategory I] (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

/-- Valuewise resolved Hom complexes out of the extended Čech complex. -/
@[expose] def completeValues :
    CochainComplex (I ⥤ ModuleCat.{0} A) ℤ ⥤ CochainComplex (I ⥤ ModuleCat.{0} A) ℤ :=
  cofc ⋙ (Functor.whiskeringRight I _ _).obj
    (Stacks.Injectives.kInjectiveResolutionFunctor (ModuleCat.{0} A) ⋙ cechHom A f) ⋙ collectQ

private theorem completeValues_inverts :
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ)).IsInvertedBy
      (completeValues I A f ⋙ DerivedCategory.Q) := by
  intro K L s hs
  have h := (HomologicalComplex.quasiIso_iff_evaluation s).mp hs
  refine (collectQ_isIso_iff _).mpr fun i => ?_
  have : QuasiIso ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map s).app i) := h i
  exact cechHomResolved_quasiIso A f
    ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map s).app i)

/-- Valuewise derived completion on coherent diagrams. -/
def completeDiagram :
    DerivedCategory (I ⥤ ModuleCat.{0} A) ⥤ DerivedCategory (I ⥤ ModuleCat.{0} A) :=
  Localization.lift _ (completeValues_inverts I A f) DerivedCategory.Q

/-- On a complex of diagrams the valuewise derived completion is computed by the resolved
Hom complexes. -/
def completeDiagramQ :
    DerivedCategory.Q ⋙ completeDiagram I A f ≅ completeValues I A f ⋙ DerivedCategory.Q :=
  Localization.fac _ (completeValues_inverts I A f) DerivedCategory.Q

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
Valuewise derived completion evaluates to the derived completion of the values,
simultaneously for all indices and compatibly with all arrows of the diagram. -/
def completeDiagramEval :
    completeDiagram I A f ⋙ derivedEval I (ModuleCat.{0} A) ≅
      derivedEval I (ModuleCat.{0} A) ⋙
        (Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ completeDiagram I A f ⋙ derivedEval I (ModuleCat.{0} A))
    (DerivedCategory.Q ⋙ derivedEval I (ModuleCat.{0} A) ⋙
      (Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)) _ _
    (Functor.isoWhiskerRight (completeDiagramQ I A f) (derivedEval I (ModuleCat.{0} A)) ≪≫
      Functor.isoWhiskerLeft (completeValues I A f) (derivedEvalQ I _) ≪≫
      (Functor.isoWhiskerLeft cofc ((Functor.whiskeringRight I _ _).mapIso
        (cechHomResolved A f)) : _) ≪≫
      Functor.isoWhiskerRight (derivedEvalQ I _).symm
        ((Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)))

/-- Component formula for `completeDiagramEval` on `DerivedCategory.Q.obj X`. -/
theorem completeDiagramEval_hom_app_Q (X : CochainComplex (I ⥤ ModuleCat.{0} A) ℤ) :
    (completeDiagramEval I A f).hom.app (DerivedCategory.Q.obj X) =
      (derivedEval I (ModuleCat.{0} A)).map ((completeDiagramQ I A f).hom.app X) ≫
        (derivedEvalQ I (ModuleCat.{0} A)).hom.app ((completeValues I A f).obj X) ≫
        ((Functor.whiskeringRight I _ _).map (cechHomResolved A f).hom).app ((cofc).obj X) ≫
        ((Functor.whiskeringRight I _ _).obj (DerivedCompletion.derivedCompletionFunctor A f)).map
          ((derivedEvalQ I (ModuleCat.{0} A)).inv.app X) := by
  simp only [completeDiagramEval, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  rfl

end Diagram

end Masullo.Foundations.PrismaticSite.CoherentChange
