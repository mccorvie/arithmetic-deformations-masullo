module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeCorners
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentDouble

/-!
# The ordinary Čech total as an evaluated nerve

Paper: Complete I.3.5.3.1, pp. 102–103. Compute the row of the ordinary Čech total complex
and the unit of its augmentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ch" F:max => Functor.mapHomologicalComplex F (up ℤ)
local notation "emb" => embeddingUpNat
local notation "sing" B:max => HomologicalComplex.single B (up ℤ) 0
attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {J A}

variable (K : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ)

/-- The summand of bidegree (p,n) has the given evaluation formula. -/
theorem totalIso_term (p : ℤ) (n : ℕ) (k : ℤ) (h : p + (n : ℤ) = k) :
    HomologicalComplex₂.ιTotal ((ch (rows J N A)).obj K) (up ℤ) p (n : ℤ) k h ≫
      (totalIso N K).hom.f k =
    (extendXIso ((cech J N.rightOp A).obj (K.X p)) emb (i := n) (i' := (n : ℤ)) rfl).hom ≫
      CoverRows.entry ((values J N A).obj K) p n k h := by
  erw [HomologicalComplex₂.ιTotal_map _ _ (doubleIso N K).hom (up ℤ)]
  have w : ((doubleIso N K).hom.f p).f (n : ℤ) = (rowIso ((values J N A).obj K) p).hom.f
      (n : ℤ) := rfl
  erw [w, rowIso_f, Category.assoc]

variable {K} {M : Sheaf J (ModuleCat.{1} A)} (g : (single (Sheaf J (ModuleCat.{1} A)) (up ℤ) 0).obj M ⟶ K)

theorem entry_nerve :
    DirectComparison.Refinement.entry (rows J N A) M K g ≫ (totalIso N K).hom =
      edge ((evaluateSingle N M.obj).hom ≫ (evaluate N A).map (presheafLift g)) := by
  apply extend_hom_ext
  intro n
  erw [comp_f, FixedCech.entry_f, Category.assoc, totalIso_term, edge_f, onZero_lift]
  let f := (singleObjXSelf (up ℤ) 0 M).inv ≫ g.f 0
  erw [← Category.assoc, extendMap_f_comp_extendXIso ((cech J N.rightOp A).map f) emb
    (i := n) rfl, Category.assoc]

section
variable (J A) [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A)]
local notation "Γ" => sheafToPresheaf J V ⋙ lim

/-- The augmentation used by the original Čech comparison. -/
@[expose] def rowUnit : (Γ) ⋙ sing V ⟶ rows J N A :=
  (Functor.isoWhiskerLeft (Γ) (cechSingleExtend _)).inv ≫
    Functor.whiskerRight (augmentation J N.rightOp A) ((emb).extendFunctor _)

theorem rowUnit_zero (X : Sheaf J V) :
    (singleObjXSelf (up ℤ) 0 ((Γ).obj X)).inv ≫ ((rowUnit J N A).app X).f 0 ≫
        (extendXIso ((cech J N.rightOp A).obj X) emb (i := 0) (i' := (0 : ℤ)) rfl).hom =
      limit.π X.obj (N.rightOp.obj ⦋0⦌) := by
  let a := (augmentation J N.rightOp A).app X
  let W := (Γ).obj X
  change _ ≫ ((extendSingleIso emb W 0 0 rfl).inv ≫ extendMap a emb).f 0 ≫ _ = _
  erw [comp_f, Category.assoc, extendMap_f_comp_extendXIso a emb (i := 0) rfl,
    extendSingleIso_inv_f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc]
  dsimp only [a, augmentation]
  erw [mkHomFromSingle_f, Iso.inv_hom_id_assoc]

variable [(lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive]
theorem totalIso_row (K : Ch S) (p : ℤ) :
    (rowArrow (rows J N A) (Γ) (rowUnit J N A) K ≫ (totalIso N K).hom).f p =
      limit.π (K.X p).obj (N.rightOp.obj ⦋0⦌) ≫
        CoverRows.entry ((values J N A).obj K) p 0 p (add_zero _) := by
  erw [comp_f, FixedCech.rowArrow_f, Category.assoc, Category.assoc,
    totalIso_term N K p 0 p (add_zero _), ← Category.assoc _ _ (CoverRows.entry _ _ _ _ _),
    ← Category.assoc _ _ (CoverRows.entry _ _ _ _ _), rowUnit_zero]
  rfl
end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
