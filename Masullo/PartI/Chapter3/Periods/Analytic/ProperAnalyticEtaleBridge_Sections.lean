module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Milnor
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
public import StacksFrontier.Algebra.Homology.DerivedCategory.SheafSectionsRightDerived
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Derived sections before taking the derived limit

Paper: Complete Theorem I.3.5.3.2, p. 103. Apply the total right derived
functor on bounded below complexes to each term. The resulting tower lives
in the unbounded derived category of abelian groups. Derived adjunction
identifies the cohomology of each term with Ext on the original site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Abelian DerivedCategory

universe u v

attribute [local instance] HasDerivedCategory.standard

section Sections

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
  [EnoughInjectives C] [HasExt.{max u v} C]
  {L : AddCommGrpCat.{1} ⥤ C} {R : C ⥤ AddCommGrpCat.{1}}
  [R.Additive] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The derived sections of a sheaf placed in degree zero. -/
@[expose] def derivedSections (R : C ⥤ AddCommGrpCat.{1}) [R.Additive] :
    C ⥤ DerivedCategory AddCommGrpCat.{1} :=
  Plus.singleFunctor C 0 ⋙ R.rightDerivedFunctorPlus ⋙ Plus.ι

variable (adj : L ⊣ R) (A : AddCommGrpCat.{1}) (B : C)

include adj in
private def adjointHom (n : ℕ) :
    ((singleFunctor _ n).obj A ⟶ (derivedSections R).obj B) ≃+
      ((singleFunctor _ n).obj (L.obj A) ⟶ (singleFunctor _ 0).obj B) :=
  let i := (L.mapDerivedCategorySingleFunctor n).app A
  let e := (adj.unboundedHomEquiv ((singleFunctor _ n).obj A)
    ((Plus.singleFunctor C 0).obj B)).symm
  let a := AddEquiv.mk' e (by
    intro x y
    simp only [e, Adjunction.unboundedHomEquiv_symm_apply, Functor.map_add, Preadditive.add_comp])
  a.trans {
    toFun := fun f => i.inv ≫ f
    invFun := fun f => i.hom ≫ f
    left_inv := fun f => Iso.hom_inv_id_assoc i f
    right_inv := fun f => Iso.inv_hom_id_assoc i f
    map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }

include adj in
/-- Derived adjunction with the constant object and identification with Ext. -/
def sectionsExt (n : ℕ) :
    ((singleFunctor _ n).obj A ⟶ (derivedSections R).obj B) ≃+ Ext (L.obj A) B n :=
  (adjointHom adj A B n).trans (singleExt (L.obj A) B n)

theorem sectionsExt_map (n : ℕ) {B' : C} (u : B ⟶ B')
    (x : (singleFunctor _ n).obj A ⟶ (derivedSections R).obj B) :
    sectionsExt adj A B' n (x ≫ (derivedSections R).map u) =
      (sectionsExt adj A B n x).comp (Ext.mk₀ u) (add_zero n) := by
  refine Eq.trans ?_ (singleExt_map _ B n u (adjointHom adj A B n x))
  apply congrArg (singleExt (L.obj A) B' n)
  let i := (L.mapDerivedCategorySingleFunctor n).app A
  let v := (Plus.singleFunctor C 0).map u
  change i.inv ≫ L.mapDerivedCategory.map (x ≫ (R.rightDerivedFunctorPlus.map v).hom) ≫
    adj.plusCounit _ = (i.inv ≫ L.mapDerivedCategory.map x ≫ adj.plusCounit _) ≫ v.hom
  erw [L.mapDerivedCategory.map_comp x, Category.assoc (L.mapDerivedCategory.map x),
    adj.plusCounit_naturality v, Category.assoc i.inv, Category.assoc (L.mapDerivedCategory.map x)]
  rfl

include adj in
theorem previous_sections_finite (n : ℕ) (hf : ∀ m : ℕ, Finite (Ext (L.obj A) B m)) :
    Finite (((singleFunctor _ n).obj A)⟦(1 : ℤ)⟧ ⟶ (derivedSections R).obj B) := by
  have : Finite (((L ⋙ singleFunctor C n).obj A)⟦(1 : ℤ)⟧ ⟶ (singleFunctor C 0).obj B) :=
    previous_finite (L.obj A) B n hf
  let i := (L.mapDerivedCategory.commShiftIso (1 : ℤ)).app ((singleFunctor _ n).obj A) ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((L.mapDerivedCategorySingleFunctor n).app A)
  exact Finite.of_equiv _ ((i.symm.homCongr (Iso.refl ((singleFunctor C 0).obj B))).trans
    (adj.unboundedHomEquiv _ ((Plus.singleFunctor C 0).obj B)))

/-- The Milnor triangle for the tower of derived sections. -/
def sectionsMilnor (R : C ⥤ AddCommGrpCat.{1}) [R.Additive]
    {B : ℕ → C} (f : ∀ k, B (k + 1) ⟶ B k) :
    Milnor (X := fun k => (derivedSections R).obj (B k))
      (fun k => (derivedSections R).map (f k)) := by
  let X (k : ℕ) := (derivedSections R).obj (B k)
  let r (k : ℕ) := (derivedSections R).map (f k)
  let T := Functor.ofOpSequence (X := X) r
  have h := DerivedCategory.exists_isDerivedLimit_of_forall_isGE T
    (fun n => (R.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj (B n))).property)
  letI : HasProduct X := h.choose
  let a := distinguished_cocone_triangle₁
    (Pi.lift fun k => Pi.π X k - Pi.π X (k + 1) ≫ r k)
  exact ⟨a.choose, a.choose_spec.choose, a.choose_spec.choose_spec.choose,
    a.choose_spec.choose_spec.choose_spec⟩

end Sections

section Cohomology

local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

private theorem projectiveIntegers : Projective Z₁ where
  factors {E X} f g _ := by
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective g).mp inferInstance
      (AddCommGrpCat.uliftZMultiplesAddEquiv X f)
    refine ⟨(AddCommGrpCat.uliftZMultiplesAddEquiv E).symm x,
      (AddCommGrpCat.uliftZMultiplesAddEquiv X).injective ?_⟩
    exact (congrArg g ((AddCommGrpCat.uliftZMultiplesAddEquiv E).apply_symm_apply x)).trans hx

/-- The represented group is canonically the ordinary cohomology of the complex. -/
def integerCohomology
    (Y : DerivedCategory AddCommGrpCat.{1}) (n : ℕ) :
    ((singleFunctor _ n).obj Z₁ ⟶ Y) ≃+ (DerivedCategory.homologyFunctor AddCommGrpCat.{1} n).obj Y :=
  have := projectiveIntegers
  (homologyFromSingleAddEquiv Z₁ Y n).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

end Cohomology

end Masullo.Complete.BettiLattices.ProperBeta
