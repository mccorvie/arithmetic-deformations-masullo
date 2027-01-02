module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Limits
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# The augmentation on a product of indices

Paper: Complete Theorem II.3.8.2.1, p. 208. A family of augmentations from a diagram H
gives both a morphism of alternating complexes and the actual map into the limit.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits AlgebraicTopology OpenDescent
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard abelianDiagrams_injectives
  abelianLimit_additive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

section Rows

local notation "Δ" => SimplexCategory
variable {I : Type u} [SmallCategory I]
  {H : I ⥤ AddCommGrpCat.{u+1}} {D : I × Δ ⥤ AddCommGrpCat.{u+1}}
  (b : CategoryTheory.Prod.fst I Δ ⋙ H ⟶ D)

local notation "row" i:arg => Functor.obj (Functor.curry.obj D) i
local notation "Alt" => alternatingCofaceMapComplex
local notation "K" => Functor.obj (Alt (I ⥤ AddCommGrpCat)) (Functor.flip (Functor.curry.obj D))

private def rowCone (i : I) : Cone (row i) where
  pt := H.obj i
  π :=
    { app := fun k => b.app (i,k)
      naturality := fun _ _ t => by
        rw [Functor.const_obj_map, ← H.map_id i]
        exact b.naturality (X := (i,_)) (Y := (i,_)) (𝟙 i, t) }

private theorem killed {C : Type*} [Category* C] [Abelian C] {L : Δ ⥤ C} (c : Cone L) :
    c.π.app ⦋0⦌ ≫ ((Alt C).obj L).d 0 1 = 0 := by
  have h : ((Alt C).obj L).d 0 1 = L.map (SimplexCategory.δ (0 : Fin 2)) -
      L.map (SimplexCategory.δ (1 : Fin 2)) := by
    erw [show ((Alt C).obj L).d 0 1 = AlternatingCofaceMapComplex.objD L 0 from
      CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ 0, AlternatingCofaceMapComplex.objD,
      Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      sub_eq_add_neg]
    rfl
  erw [h, Preadditive.comp_sub, c.w, c.w, sub_self]

private def totalCone : Cone (Functor.curry.obj D).flip where
  pt := H
  π :=
    { app := fun k => { app := fun i => b.app (i,k)
                        naturality := fun i j t => b.naturality (X := (i,k)) (Y := (j,k)) (t,𝟙 k) }
      naturality := fun _ _ t => NatTrans.ext (funext fun i => (rowCone b i).π.naturality t) }

private theorem cofaces_d {C : Type*} [Category* C] [Abelian C] (L : Δ ⥤ C) (n : ℕ) :
    ((Alt C).obj L).d n (n+1) = AlternatingCofaceMapComplex.objD L n :=
  CochainComplex.of_d (fun k => L.obj ⦋k⦌) _ n

private def rowIso (i : I) :
    (((evaluation I _).obj i).mapHomologicalComplex (.up ℕ)).obj K ≅
      (Alt AddCommGrpCat).obj (row i) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  rintro n _ rfl
  erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  symm
  change ((K).d n (n+1)).app i = _
  erw [cofaces_d, cofaces_d]
  simp only [AlternatingCofaceMapComplex.objD, NatTrans.app_sum, NatTrans.app_zsmul]
  rfl

/-- The vanishing test using the given maps to degree zero on the rows. -/
theorem rows_acyclic (h : lim.rightAcyclic H)
    (ha : ∀ i, ∃ a : (CochainComplex.single₀ _).obj (H.obj i) ⟶ (Alt _).obj (row i),
      a.f 0 = b.app (i,⦋0⦌) ∧ QuasiIso a) : lim.rightAcyclic D := by
  let a := (CochainComplex.fromSingle₀Equiv K H).symm ⟨_, killed (totalCone b)⟩
  suffices QuasiIso a from product_acyclic D H a h
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i => ?_
  let E := (evaluation I AddCommGrpCat.{u+1}).obj i
  obtain ⟨g, hg, hq⟩ := ha i
  let r := (HomologicalComplex.singleMapHomologicalComplex E (.up ℕ) 0).inv.app H
  have e : r ≫ (E.mapHomologicalComplex _).map a ≫ (rowIso (D := D) i).hom = g := by
    apply HomologicalComplex.from_single_hom_ext
    have e₀ : a.f 0 = (totalCone b).π.app ⦋0⦌ :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
    dsimp only [r]
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hg,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapHomologicalComplex_map_f, e₀]
    rfl
  exact (quasiIso_iff_comp_right _ (rowIso (D := D) i).hom).mp
    ((quasiIso_iff_comp_left r _).mp (e.symm ▸ hq))

private def rowsMap : H ⟶ Functor.curry.obj D ⋙ lim where
  app i := limit.lift _ (rowCone b i)
  naturality i j t := limit.hom_ext fun k => by
    erw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
    exact b.naturality (X := (i,k)) (Y := (j,k)) (t,𝟙 k)

private theorem row_iso (i : I) (hi : Function.Injective (b.app (i,⦋0⦌)))
    (he : ∀ x, (((Alt AddCommGrpCat).obj (row i)).d 0 1) x = 0 →
      ∃ y, b.app (i,⦋0⦌) y = x) : IsIso ((rowsMap b).app i) := by
  have e : (rowsMap b).app i ≫ limit.π (row i) ⦋0⦌ = b.app (i,⦋0⦌) :=
    limit.lift_π (rowCone b i) _
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y h => hi ?_, fun z => ?_⟩
  · exact (ConcreteCategory.congr_hom e x).symm.trans
      ((congrArg (limit.π (row i) ⦋0⦌) h).trans (ConcreteCategory.congr_hom e y))
  · obtain ⟨y, hy⟩ := he (limit.π (row i) ⦋0⦌ z)
      (ConcreteCategory.congr_hom (killed (limit.cone (row i))) z)
    refine ⟨y, Concrete.limit_ext (row i) _ _ fun k => ?_⟩
    have w := limit.w (row i) (SimplexCategory.const ⦋0⦌ k 0)
    rw [← w]
    exact congrArg ((row i).map _) ((ConcreteCategory.congr_hom e y).trans hy)

/-- The strict comparison is an isomorphism with the stated projections. -/
theorem rows_isIso {A : AddCommGrpCat.{u+1}} (a : A ⟶ limit H) [IsIso a]
    (g : A ⟶ limit D)
    (hg : ∀ i k, a ≫ limit.π H i ≫ b.app (i,k) = g ≫ limit.π D (i,k))
    (hi : ∀ i, Function.Injective (b.app (i,⦋0⦌)))
    (he : ∀ i x, (((Alt AddCommGrpCat).obj (row i)).d 0 1) x = 0 →
      ∃ y, b.app (i,⦋0⦌) y = x) : IsIso g := by
  have h (i : I) := row_iso b i (hi i) (he i)
  have : IsIso (rowsMap b) := NatIso.isIso_of_isIso_app _
  have e : g = a ≫ limMap (rowsMap b) ≫ (limitIsoLimitCurryCompLim D).inv := by
    apply limit.hom_ext
    rintro ⟨i,k⟩
    rw [Category.assoc, Category.assoc, limitIsoLimitCurryCompLim_inv_π,
      limMap_π_assoc]
    erw [limit.lift_π]
    exact (hg i k).symm
  rw [e]
  infer_instance

end Rows
end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
