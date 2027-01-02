module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeEntry

/-!
# The entries of the two arrows into the total complex

Paper: Complete I.3.5.3.1, pp. 102–103. The resolution coordinate
comes first. The inclusions in bidegrees (0,n) and (p,0) have positive sign.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open StacksDraft.TotalComplexQuasiIso Stacks.DerivedFunctor DirectComparison.Refinement
attribute [local instance] HasDerivedCategory.standard

local notation "cc" => ComplexShape.up ℤ
variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]
  (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
  (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)
  (X : A) (K : CochainComplex A ℤ) (g : (single A cc 0).obj X ⟶ K)

local notation "ch" G:max => Functor.mapHomologicalComplex G cc

theorem entry_f (n : ℕ) :
    (entry F X K g).f (n : ℤ) =
      (F.map ((singleObjXSelf cc 0 X).inv ≫ g.f 0)).f (n : ℤ) ≫
        HomologicalComplex₂.ιTotal ((ch F).obj K) cc 0 (n : ℤ) (n : ℤ) (zero_add _) := by
  let W := F.obj X
  let d := (singleMapHomologicalComplex F cc 0).inv.app X
  have z : ((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app W).f (n : ℤ) = 𝟙 _ := by
    rw [CochainComplex.shiftFunctorZero_inv_app_f]
    simp [XIsoOfEq]
  have v : (totalSingleColumnUnit W 0).f (n : ℤ) = (singleObjXSelf cc 0 W).inv.f (n : ℤ) ≫
      HomologicalComplex₂.ιTotal _ cc 0 (n : ℤ) (n : ℤ) (zero_add _) := by rfl
  have w : (singleObjXSelf cc 0 W).inv ≫ d.f 0 = F.map (singleObjXSelf cc 0 X).inv := by
    dsimp only [d]
    erw [singleMapHomologicalComplex_inv_app_self, Iso.inv_hom_id_assoc]
  unfold entry
  erw [comp_f, comp_f, comp_f, z, Category.id_comp, v, Category.assoc ((singleObjXSelf cc 0 W).inv.f (n : ℤ)),
    HomologicalComplex₂.ιTotal_map _ _ d cc, ← Category.assoc, ← comp_f, w, Category.assoc,
    HomologicalComplex₂.ιTotal_map _ _ ((ch F).map g) cc, F.map_comp, comp_f, Category.assoc]
  rfl

theorem rowArrow_f (p : ℤ) :
    (rowArrow F Γ ε K).f p =
      (singleObjXSelf cc 0 (Γ.obj (K.X p))).inv ≫ (ε.app (K.X p)).f 0 ≫
        HomologicalComplex₂.ιTotal ((ch F).obj K) cc p 0 p (add_zero _) := by
  unfold rowArrow
  let t := (NatTrans.mapHomologicalComplex ε cc).app K
  change ((singleObjXSelf cc 0 _).inv ≫ HomologicalComplex₂.ιTotal _ cc p 0 p (add_zero _)) ≫
      (HomologicalComplex₂.total.map t cc).f p = _
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map _ _ t cc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
