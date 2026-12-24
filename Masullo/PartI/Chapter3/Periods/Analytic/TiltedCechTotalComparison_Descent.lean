module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Double
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Exact
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Rows
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_RowTotal
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_ModP
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Descent_Imports

/-!
# Identification of the two ends of the Čech comparison

The resolution computes the derived sections at the terminal object.
Restriction to the cover gives a rowwise quasi-isomorphism and hence a
total quasi-isomorphism. The source of the comparison is the Čech row.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology HomologicalComplex
open DerivedCategory ComplexShape

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{1}] {U : SimplexCategory ⥤ Dᵒᵖ}
  {V T : D} {f : V ⟶ T} (P : Cover J U f)
  {F : Sheaf J AddCommGrpCat.{1}} (I : InjectiveResolution F)

/-- The source is the ordinary Čech complex, extended by zero. -/
def cechSource (J : GrothendieckTopology D) (U : SimplexCategory ⥤ Dᵒᵖ)
    (A : Sheaf J AddCommGrpCat.{1}) :
    Q.obj (((alternatingCofaceMapComplex _).obj (U ⋙ A.obj)).extend embeddingUpNat) ≅
      Q.obj (totalize.obj ((double J U).obj ((CochainComplex.single₀ _).obj A))) :=
  Q.mapIso ((embeddingUpNat.extendFunctor _).mapIso
    (evaluatedRow J U ((CochainComplex.single₀ _).obj A) 0).symm) ≪≫
    rowZeroTotalIso _ (singleRows_zero J U A)

private theorem restriction_qi (n : ℕ) :
    QuasiIso (((eval _ _ n).mapHomologicalComplex (.up ℕ)).map
      (restrictColumn J U I.cocomplex P.top)) := by
  apply (quasiIso_iff_comp_right _ (evaluatedRow J U I.cocomplex n).hom).mp
  apply P.row_quasiIso (I.cocomplex.X n) _ _ (Iso.refl _)
  · erw [Iso.refl_hom, Category.id_comp]
    exact restrictColumn_zero J U I.cocomplex P.top n
  · intro i hi
    exact (eval _ _ n).map_isZero (isZero_single_obj_X (.up ℕ) 0 _ i hi)

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{1})]

/-- Paper: BMS §9. Restriction of global sections of the resolution identifies
the target of the total comparison with derived sections. -/
def Cover.descent :
    derivedSections J T F ≅ Q.obj (totalize.obj ((double J U).obj I.cocomplex)) := by
  let G := sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (op T)
  let K := (G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  exact G.rightDerivedFunctorPlusInjectiveResolutionIso F (I.toCochainComplex F) ≪≫
    Q.mapIso (mapHomologicalComplexExtendIso G I.cocomplex embeddingUpNat).symm ≪≫
    Q.mapIso (columnTotalIso K).symm ≪≫
    rowTotalIso (restrictColumn J U I.cocomplex P.top) (restriction_qi P I)

/-- Čech-to-derived comparison with both endpoints identified. -/
def Cover.comparisonMap :
    Q.obj (((alternatingCofaceMapComplex _).obj (U ⋙ F.obj)).extend embeddingUpNat) ⟶
      derivedSections J T F :=
  (cechSource J U F).hom ≫ Q.map (totalize.map (augmentation J U I)) ≫ (P.descent I).inv

open Pretriangulated

/-- The cone of the Čech-to-derived map is the localized total quotient. -/
theorem Cover.comparison_triangle :
    ∃ (v : derivedSections J T F ⟶ Q.obj (totalize.obj (cokernel (augmentation J U I))))
      (w : Q.obj (totalize.obj (cokernel (augmentation J U I))) ⟶
        (Q.obj (((alternatingCofaceMapComplex _).obj (U ⋙ F.obj)).extend embeddingUpNat))⟦(1 : ℤ)⟧),
      Triangle.mk (P.comparisonMap I) v w ∈ distTriang _ := by
  obtain ⟨z,h⟩ := total_augmentation_exact J U I
  let a := cechSource J U F
  let b := P.descent I
  refine ⟨b.hom ≫ Q.map (totalize.map (cokernel.π (augmentation J U I))),
    triangleOfSESδ h ≫ a.inv⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ (triangleOfSES_distinguished h) _
    (Triangle.isoMk _ _ a b (Iso.refl _) ?_ ?_ ?_)
  · change (a.hom ≫ _ ≫ b.inv) ≫ b.hom = a.hom ≫ _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · exact Category.comp_id _
  · change (triangleOfSESδ h ≫ a.inv⟦(1 : ℤ)⟧') ≫ a.hom⟦(1 : ℤ)⟧' = 𝟙 _ ≫ _
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
    rfl

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
