module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Evaluation
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels_Generic

/-!
# A row test after décalage

Paper: Complete I.3.5.3.1, pp. 102–103. The augmented comparison can become invertible only after décalage. Test the composite with its map to formal sections, without assuming invertibility of the individual legs.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

variable {K P Z : DerivedCategory (I ⥤ ModuleCat.{1} A)}

/-- The normalized row of a comparison with a final arrow on the formal model. -/
@[expose] def row (f : K ⟶ P) (g : (derived x I).obj P ⟶ Z) (i : I) :
    (moduleLEta x).obj ((D (ev i)).obj K) ⟶ (D (ev i)).obj Z :=
  (moduleLEta x).map ((D (ev i)).map f) ≫ (atRow x i).inv.app P ≫ (D (ev i)).map g

theorem row_eq (f : K ⟶ P) (g : (derived x I).obj P ⟶ Z) (i : I) :
    (D (ev i)).map ((derived x I).map f ≫ g) =
      (atRow x i).hom.app K ≫ row x f g i := by
  rw [Functor.map_comp, row, ← Category.assoc]
  have h := (atRow x i).hom.naturality f
  dsimp only [Functor.comp_map] at h
  rw [← h, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- Detect a coherent equivalence by the actual maps on every tuple. -/
theorem detect (f : K ⟶ P) (g : (derived x I).obj P ⟶ Z)
    (h : ∀ i, IsIso (row x f g i)) : IsIso ((derived x I).map f ≫ g) := by
  apply CoherentChange.isIso_of_evaluation
  intro i
  rw [row_eq x f g i]
  have := h i
  infer_instance

/-- The coherent isomorphism determined by this composition. -/
@[expose] def detected (f : K ⟶ P) (g : (derived x I).obj P ⟶ Z)
    (h : ∀ i, IsIso (row x f g i)) : (derived x I).obj K ≅ Z :=
  have := detect x f g h
  asIso ((derived x I).map f ≫ g)

/-- Evaluation formula for the assembled comparison, with its strict source. -/
theorem detected_row (T : I ⥤ CochainComplex V ℤ)
    (f : Q.obj (collectQ.obj T) ⟶ P) (g : (derived x I).obj P ⟶ Z)
    (h : ∀ i, IsIso (row x f g i)) (i : I) :
    (D (ev i)).map ((onStrict x T).inv ≫ (detected x f g h).hom) =
      (collectQEval (T ⋙ etaComplex x) i).hom ≫
        (moduleLEtaFactors x).inv.app (T.obj i) ≫
        (moduleLEta x).map (collectQEval T i).inv ≫ row x f g i := by
  rw [← cancel_epi ((D (ev i)).map (onStrict x T).hom), ← Functor.map_comp,
    Iso.hom_inv_id_assoc, ← Category.assoc, onStrict_evaluation]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, (moduleLEta x).map_id, Category.id_comp]
  exact row_eq x f g i

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
