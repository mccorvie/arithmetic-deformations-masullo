module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Rows

/-!
# The strict limit of a column

Paper: Complete I.3.5.5.1, pp. 107–108. An alternating homotopy identifies the
degree-zero compatible tuples with the given augmentation object.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M
open Masullo.ADII.Higher
variable (F : CosimplicialObject (ModuleCat.{0} R))

theorem cone_cycle (c : Cone F) :
    c.π.app ⦋0⦌ ≫ ((Alt).obj F).d 0 1 = 0 := by
  rw [show ((Alt).obj F).d 0 1 = AlternatingCofaceMapComplex.objD F 0 from
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD F) 0]
  rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_smul,
    CosimplicialObject.δ]
  erw [Preadditive.comp_add, Preadditive.comp_neg, c.w, c.w, add_neg_cancel]

theorem cone_fixed (c : Cone F) (t : F ⟶ F)
    (h : Homotopy ((Alt).map t) (𝟙 _)) :
    c.π.app ⦋0⦌ ≫ t.app ⦋0⦌ = c.π.app ⦋0⦌ := by
  have e := h.comm 0
  rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
    prevD_eq_zero h.hom 0 (by simp), add_zero, HomologicalComplex.id_f] at e
  change c.π.app ⦋0⦌ ≫ (((Alt).map t).f 0) = _
  erw [e, Preadditive.comp_add, ← Category.assoc, cone_cycle, zero_comp,
    zero_add, Category.comp_id]

/-- The cone inserting the right block, with the left block varying. -/
@[expose] def columnCone (n : Δ) : Cone (ordinalSum.flip.obj n ⋙ F) where
  pt := F.obj n
  π := backColumn F n

/-- The ordinary limit before passage to complexes. -/
def columnLimit (n : Δ) : IsLimit (columnCone F n) where
  lift c := c.π.app ⦋0⦌ ≫ (backColumnRetraction F n).app ⦋0⦌
  fac c i := by
    let r := backColumnRetraction F n
    let b := backColumn F n
    have ht : Homotopy ((Alt).map (r ≫ b)) (𝟙 _) := by
      rw [Functor.map_comp]
      exact backColumnHomotopy F n
    have he := cone_fixed _ c (r ≫ b) ht
    rw [NatTrans.comp_app] at he
    let f := SimplexCategory.const ⦋0⦌ i 0
    have hn := b.naturality f
    erw [Functor.const_obj_map, Category.id_comp] at hn
    change (_ ≫ r.app ⦋0⦌) ≫ b.app i = _
    erw [hn, ← Category.assoc, Category.assoc (c.π.app _), he, c.w]
  uniq c m h := by
    erw [← h ⦋0⦌, Category.assoc]
    exact (Category.comp_id m).symm.trans
      (congrArg (m ≫ ·) (NatTrans.congr_app (backColumn_retraction F n) ⦋0⦌).symm)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
