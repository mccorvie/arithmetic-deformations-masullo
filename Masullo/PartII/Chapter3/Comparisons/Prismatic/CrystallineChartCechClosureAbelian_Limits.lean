module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Cosimplicial
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Exactness
import StacksFrontier.Homology.DerivedIndexing.Extend
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Homology.Functor

/-!
# Higher limits of diagrams on charts and simplices

Paper: Complete Theorem II.3.8.2.1, p. 208. Compute the simplex limit first, retaining
the chart diagram. We adapt the transposition in HodgeTateSpectral.Limits to abelian
groups in the universe of sections of the small site.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicTopology OpenDescent
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Models

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] (F : A ⥤ B) [F.Additive]

/-- Computing a derived functor by any bounded below complex of acyclic objects. -/
theorem model (Y : Plus A) (K : CochainComplex A ℤ) [K.IsStrictlyGE 0]
    (hK : ∀ i, F.rightAcyclic (K.X i)) (e : Plus.ι.obj Y ≅ Q.obj K) :
    Nonempty (Plus.ι.obj (F.rightDerivedFunctorPlus.obj Y) ≅
      Q.obj ((F.mapHomologicalComplex _).obj K)) := by
  let L : HomotopyCategory.Plus A := ⟨(HomotopyCategory.quotient A _).obj K,
    (HomotopyCategory.plus_quotient_obj_iff K).2 ⟨0, inferInstance⟩⟩
  have := F.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic L hK
  let t : Y ≅ Plus.Qh.obj L := Plus.ι.preimageIso (e ≪≫ ((quotientCompQhIso A).app K).symm)
  exact ⟨Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso t ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app L)).symm) ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors _).app K) ≪≫ (quotientCompQhIso B).app _⟩

/-- Transfer the vanishing of higher derived functors across an identification of models. -/
theorem acyclic_of_model [PreservesFiniteLimits F] (X : A)
    {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (G : C ⥤ B) [G.Additive] [PreservesFiniteLimits G] (Y : C) (h : G.rightAcyclic Y)
    (e : Plus.ι.obj (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj X)) ≅
      Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj Y))) :
    F.rightAcyclic X := by
  refine ((F.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus X).2 inferInstance).mpr
    fun i hi => ?_
  exact (((G.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus Y).2 inferInstance).mp h i hi).of_iso
    ((homologyFunctor B i).mapIso e)

end Models

section Product

variable {I : Type u} [SmallCategory I]
local notation "Δ" => SimplexCategory
local notation "P" => (I × Δ)
local notation "eN" => ComplexShape.embeddingUpNat

attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

private def transpose : (P ⥤ AddCommGrpCat.{u+1}) ≌ (Δ ⥤ (I ⥤ AddCommGrpCat.{u+1})) :=
  Functor.currying.symm.trans Functor.flipping

local notation "T" => Equivalence.functor (transpose (I := I))
local notation "S" => T ⋙ lim (J := Δ)

private def limIso : (S) ⋙ lim (J := I) (C := AddCommGrpCat.{u+1}) ≅ lim (J := P) (C := AddCommGrpCat.{u+1}) := by
  let F : (AddCommGrpCat.{u+1}) ⥤ (P ⥤ AddCommGrpCat.{u+1}) := Functor.const I ⋙ Functor.const Δ ⋙
    (transpose (I := I)).inverse
  let a : F ⊣ (S) ⋙ lim := constLimAdj.comp
    (constLimAdj.comp (transpose (I := I)).symm.toAdjunction)
  let w : F ≅ Functor.const P :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro i j f
      change (𝟙 X ≫ 𝟙 X) ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
      simp only [Category.id_comp])) (by
        intro X Y f
        apply NatTrans.ext
        funext i
        exact (Category.comp_id f).trans (Category.id_comp f).symm)
  exact (a.ofNatIsoLeft w).rightAdjointUniq constLimAdj

private theorem cofaces_resolution (D : P ⥤ AddCommGrpCat.{u+1}) (J : InjectiveResolution D) :
    Nonempty (Q.obj (((alternatingCofaceMapComplex (I ⥤ AddCommGrpCat.{u+1})).obj ((T).obj D)).extend eN) ≅
      Q.obj (((S).mapHomologicalComplex _).obj J.cochainComplex)) := by
  let F := T
  let a := (HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app D ≫
    (F.mapHomologicalComplex _).map J.ι
  let L := (F.mapHomologicalComplex _).obj J.cocomplex
  have : QuasiIso a := by
    dsimp only [a]
    infer_instance
  have hL (n : ℕ) : Injective (L.X n) := F.injective_obj (J.cocomplex.X n)
  obtain ⟨s⟩ := Masullo.ADIV.Interpolation.HodgeTateSpectral.cosimplicialResolution a
  exact ⟨s ≪≫ Q.mapIso (Stacks.DerivedIndexing.mapExtendIso
    (lim (J := Δ) (C := (I ⥤ AddCommGrpCat.{u+1}))) eN L ≪≫
    (lim.mapHomologicalComplex _).mapIso (Stacks.DerivedIndexing.mapExtendIso F eN J.cocomplex))⟩

/-- Vanishing for a product diagram whose alternating complex resolves a limit-acyclic
diagram on the first factor. -/
theorem product_acyclic (D : P ⥤ AddCommGrpCat.{u+1}) (H : I ⥤ AddCommGrpCat.{u+1})
    (a : (CochainComplex.single₀ _).obj H ⟶
      (alternatingCofaceMapComplex (I ⥤ AddCommGrpCat.{u+1})).obj (Functor.curry.obj D).flip)
    [QuasiIso a] (h : lim.rightAcyclic H) : lim.rightAcyclic D := by
  let J := InjectiveResolution.of D
  let L : CochainComplex (I ⥤ AddCommGrpCat.{u+1}) ℤ := ((S).mapHomologicalComplex _).obj J.cochainComplex
  have hL : L.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => (S).map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 n hn)
  have hi (n : ℤ) : Injective (L.X n) := constLimAdj.map_injective _
    ((T).injective_obj (J.cochainComplex.X n))
  let e : Plus.ι.obj ((Plus.singleFunctor _ 0).obj H) ≅ Q.obj L :=
    (Plus.singleFunctorιIso _ 0).app H ≪≫ (singleFunctorIsoCompQ _ 0).app H ≪≫
    Q.mapIso (HomologicalComplex.extendSingleIso eN H 0 0 rfl).symm ≪≫
    asIso (Q.map (HomologicalComplex.extendMap a eN)) ≪≫ (cofaces_resolution D J).some
  refine acyclic_of_model lim D lim H h ?_
  exact (model lim ((Plus.singleFunctor _ 0).obj D) J.cochainComplex
    (fun _ => lim.rightAcyclic_of_injective _) ((Plus.singleFunctorιIso _ 0).app D ≪≫
      (singleFunctorIsoCompQ _ 0).app D ≪≫ asIso (Q.map J.ι'))).some ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex limIso (.up ℤ)).app J.cochainComplex).symm ≪≫
    (model lim ((Plus.singleFunctor _ 0).obj H) L
      (fun _ => lim.rightAcyclic_of_injective _) e).some.symm

end Product
end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
