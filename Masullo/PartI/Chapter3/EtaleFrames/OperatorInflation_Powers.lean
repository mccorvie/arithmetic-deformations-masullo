module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Augmentation
import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison_FinalCover
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleSheafSideConditions

/-!
# An almost comparison on any Čech power diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Use the actual augmentation to derived sections and test it on the objects in each cosimplicial degree. The injective computation is the same as for the fixed frame.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.RefinementTest

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ComplexShape
open ProEtale GlobalComparison AnalyticSite StacksDraft.TotalComplexQuasiIso
open AlgebraicTopology ModMuBypass.Coefficient
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {A : Type 2} [Category.{1} A] [Abelian A]
  {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "cc" => ComplexShape.up ℤ
local notation "M" => (ModuleCat R : Type 2)

section Derived

variable {B : Type 2} [Category.{1} B] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]
open Stacks.DerivedFunctor
private theorem presentation_comp
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (X : A) {W V : DerivedCategory B} {g : DerivedCategory.Q.obj (F.obj X) ⟶ W}
    (h : HasTotalPresentation F X g) (v : W ⟶ V) [IsIso v] :
    HasTotalPresentation F X (g ≫ v) := by
  obtain ⟨I,l,t,ι,q,e,j,rfl⟩ := h
  exact ⟨I,l,t,ι,q,e,j ≪≫ asIso v,Category.assoc _ _ _⟩

private theorem derivedComparison_presentation
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A) :
    HasTotalPresentation F X (derivedComparison F hF Γ ε hε X) := by
  let K := (CochainComplex.singleFunctor A 0).obj X
  let h := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  let I := h.choose
  let i := h.choose_spec.choose
  have hi := h.choose_spec.choose_spec.1
  have hi' := h.choose_spec.choose_spec.2.1
  have hI := h.choose_spec.choose_spec.2.2
  have := CochainComplex.isKInjective_of_injective I 0
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  let a := (NatTrans.mapHomologicalComplex ε (.up ℤ)).app I
  have ha : QuasiIso (tot.map a) :=
    quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B (.up ℤ) 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ => hε _ inferInstance)
  let r := @asIso _ _ _ _ (totalSingleRowZeroUnit ((Γ.mapHomologicalComplex cc).obj I))
    (isIso_totalSingleRowZeroUnit _)
  let c := (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj X) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj X) 0) (isIso_totalSingleColumnUnit _ _)
  let e := (singleMapHomologicalComplex F (.up ℤ) 0).app X
  let t := ((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫
    asIso (DerivedCategory.Q.map i)).symm
  exact ⟨I,inferInstance,fun _ => inferInstance,i,inferInstance,c ≪≫ tot.mapIso e.symm,
    (asIso (DerivedCategory.Q.map (tot.map a))).symm ≪≫ DerivedCategory.Q.mapIso r.symm ≪≫
      injectiveComputation Γ I ≪≫ (totalRightDerived Γ).mapIso t, rfl⟩

end Derived

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (D : CosimplicialObject Cᵒᵖ) (X : Sheaf J (ModuleCat.{1} R))
private theorem pointwise
    (h : ∀ n : ℕ, AlmostAt p a J X (D.obj ⦋n⦌)) (j : ℤ) (hj : 0 ≤ j) :
    AlmostOnResolution p a
      ((cech J D R ⋙ embeddingUpNat.extendFunctor _) ⋙ eval M cc j) X := by
  let k := j.toNat
  have hk : embeddingUpNat.f k = j := Int.toNat_of_nonneg hj
  let e := Functor.isoWhiskerLeft (cech J D R) (embeddingUpNat.extendFunctorCompEvalIso M hk)
  refine almostOnResolution_iso p a _ _ ((Functor.associator _ _ _).trans e).symm X ?_
  exact h k

end

variable {C : Type 1} [Category.{0} C] (D : CosimplicialObject Cᵒᵖ) {U : C}
    (π : ∀ n : ℕ, Fin (n+1) → ((D.obj ⦋n⦌).unop ⟶ U))

theorem almost_powers (J : GrothendieckTopology C) (h : ∀ n, IsPower (π n)) (hd : faces D π)
    (hu : J.CoversTop (fun _ : Unit => U))
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (W : Sheaf J (ModuleCat.{1} R))
    (hp : ∀ n : ℕ, AlmostAt p a J W (D.obj ⦋n⦌)) :
    Almost p a (fromCech D π J R h hd hu W) := by
  refine almost_of_presentation p a hrec _ W _ ?_ ?_ (pointwise p a J D W hp)
  · have ha : (sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim).Additive :=
      Functor.additive_of_preserves_binary_products _
    unfold fromCech
    exact presentation_comp _ _ (derivedComparison_presentation _ _ _ _ _ _) _
  · intro Y i hi
    exact ((cech J D R).obj Y).isZero_extend_X embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega)

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech.RefinementTest
