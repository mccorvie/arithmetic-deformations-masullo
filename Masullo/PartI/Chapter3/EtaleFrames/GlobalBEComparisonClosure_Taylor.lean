module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Limits
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra

/-! # Taylor comparison of realized affine algebras

The maps are defined on the entire smooth affine category. The comparison
with the completion unit is an equality in the derived category over ℋ.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher Higher.IAlgebra
  Masullo.Complete.CrystallineSite CrystallineSite.QOmegaAlgebra TaylorGlobal
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "RH" => CommRingCat.of Habiro
local notation "RS" => CommRingCat.of Sh
local notation "CA" => ChainAlgebra RH
local notation "Ev" => ChainAlgebra.evaluation RH
local notation "EH" => Ev ⋙ Q
local notation "BEF" => realizationBEFunctor RH
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "ResA" => IAlgebra.presentation.functor ⋙ restrictTaylor
local notation "red" => derivedReduction (algebraMap S Habiro h)
local notation "Poly" => RelativeTotal.tensorTower RelativeTotal.polynomialTower
local notation "hs" => algebraMap S Sh h
local notation "V" => underlying ⋙ Q ⋙ Res

section

/-- The singleton comparison of the completed Ŝ-algebra after restriction to ℋ. -/
def restrictedComparison (Y : IAlgebra) :
    Q.obj (restrictedBEFunctor.obj Y).X ≅ (V).obj Y :=
  (singletonDerived ((ResA).obj Y)).symm ≪≫
    ((ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.app (underlying.obj Y)).symm

private theorem realization_reduction {X Y : CA} (f : X ⟶ Y)
    (hf : IsIso ((red).map ((EH).map f))) :
    IsIso ((Poly).map (Q.map ((BEF).map f).map)) := by
  apply RelativeTotal.polynomial_map_iso
  apply (isIso_comp_left_iff ((red).map (singletonDerived X).hom) _).mp
  erw [← (red).map_comp, singletonDerived_natural, (red).map_comp]
  exact IsIso.comp_isIso' hf ((red).map_isIso (singletonDerived Y).hom)

private theorem realization_unit {X : CA} {Y : IAlgebra} {B : Sm}
    (f : X ⟶ (ResA).obj Y) (w : X ⟶ habiroAlgebraFunctor.obj B)
    (a : (V).obj Y ≅ qOmega.obj B)
    (he : (EH).map f ≫ (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
      (underlying.obj Y) ≫ a.hom = (EH).map w ≫ habiroAlgebraToCohomology.app B ≫
        taylorCompletionUnit.app (habiroCohomology.obj B)) :
    Q.map ((BEF).map f).map ≫ (restrictedComparison Y).hom ≫ a.hom =
      Q.map ((BEF).map w).map ≫ (singletonDerived (habiroAlgebraFunctor.obj B)).inv ≫
        habiroAlgebraToCohomology.app B ≫ taylorCompletionUnit.app (habiroCohomology.obj B) := by
  apply (cancel_epi (singletonDerived X).hom).mp
  unfold restrictedComparison
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← Category.assoc (singletonDerived X).hom,
    singletonDerived_natural, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (singletonDerived X).hom, singletonDerived_natural, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact he

end

/-- Paper: Complete I.3.5.1.1, p. 98. Realize the strict span and the maps
from the regular model over both rings. The same model computes the
homotopy limit in ℐ-algebras of the strict quotients. The displayed Taylor
arrow becomes invertible on the entire derived polynomial tower. -/
theorem affineBETaylor {P : DiscreteModel} (T : Totalization P) :
    let K := algebraFunctor T
    ∃ (C : Sm ⥤ CA) (w : C ⟶ habiroAlgebraFunctor) (Y : Sm ⥤ IAlgebra) (r : Y ⟶ K)
      (η : C ⟶ Y ⋙ ResA) (b : K ⋙ underlying ⋙ Q ≅ qOmegaSh) (a : K ⋙ V ≅ qOmega)
      (D : ℕᵒᵖ ⥤ Sm ⥤ IAlgebra) (π : (Functor.const ℕᵒᵖ).obj Y ⟶ D),
      a = Functor.isoWhiskerRight b (Res) ≪≫ qOmegaSh_restrict_iso ∧
      IsHomotopyLimitCone (diagramEquivalences weakEquivalences Sm) π ∧
      (∀ (n : ℕ) B I i,
        let p := ((presentation.functor.map ((π.app (op n)).app B)).app I).f i
        Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (hs)^n • y) ∧
      ∀ B : Sm,
        BEQuasiIso RH ((BEF).map (w.app B)) ∧
        BEQuasiIso RS (completedBEFunctor.map (r.app B)) ∧
        BEQuasiIso RH (restrictedBEFunctor.map (r.app B)) ∧
        IsIso ((Poly).map (Q.map ((BEF).map (η.app B)).map)) ∧
        Q.map ((BEF).map ((η ≫ Functor.whiskerRight r (ResA)).app B)).map ≫
          (restrictedComparison (K.obj B)).hom ≫ a.hom.app B =
        Q.map ((BEF).map (w.app B)).map ≫ (singletonDerived (habiroAlgebraFunctor.obj B)).inv ≫
          habiroAlgebraToCohomology.app B ≫ taylorCompletionUnit.app (habiroCohomology.obj B) := by
  intro K
  obtain ⟨C, w, Y, r, η, b, a, hw, hr, hη, hreg, hc, e, he⟩ := affineTaylorSpan T
  obtain ⟨D, π, hπ, hq⟩ := regularTaylorTower Y hreg hc
  exact ⟨C, w, Y, r, η, b, a, D, π, e, hπ, hq, fun B =>
    ⟨(realizationBEFunctor_weak_iff _).mpr (hw B), completedBE_weak _ (hr B),
      restrictedBE_weak _ (hr B), realization_reduction _ (hη B),
      realization_unit _ _ (a.app B) (he B)⟩⟩

end Masullo.Complete.EInfinity
