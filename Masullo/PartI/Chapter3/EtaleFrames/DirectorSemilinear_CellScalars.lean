module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellProjective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Changing the coefficients of a cellular weight
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

variable {R S : Type} [CommRing R] [CommRing S]
variable {I : Type} [Fintype I] (φ : R →+* S) (r : LinearOrder I)

local notation "Res" => (ModuleCat.restrictScalars φ : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1))
local notation "W" T:max => cellWeight T r

private def onCells (n : ℕ) : (W R).X (-(n : ℤ)) ⟶ (W S).X (-(n : ℤ)) ⋙ Res :=
  cellWeightDesc R r (fun _ x => cellWeightGen S r x)
    (fun {_ _} g x => cellWeight_map_gen S r g x)

/-- The map of free weight modules sending each cell to the same cell. -/
def incl : ∀ i : ℤ, (W R).X i ⟶ (W S).X i ⋙ Res
  | .ofNat 0 => onCells φ r 0
  | .ofNat (_+1) => 0
  | .negSucc n => onCells φ r (n+1)

private theorem incl_neg (n : ℕ) : incl φ r (-(n : ℤ)) = onCells φ r n := by
  cases n <;> rfl

theorem incl_gen {n : ℕ} {b : SimplexCategory} (x : Cells I b n) :
    ((incl φ r (-(n : ℤ))).app b).hom (cellWeightGen R r x) = cellWeightGen S r x := by
  rw [incl_neg]
  exact cellWeightDesc_gen R r (F := (W S).X (-(n : ℤ)) ⋙ Res)
    (fun _ y => cellWeightGen S r y) (fun {_ _} g y => cellWeight_map_gen S r g y) x
/-- A linear map from the weight is determined by its restriction to the
original coefficient ring. -/
theorem cancel {i : ℤ} {Z : SimplexCategory ⥤ ModuleCat.{0} S} {f g : (W S).X i ⟶ Z}
    (h : incl φ r i ≫ Functor.whiskerRight f Res = incl φ r i ≫ Functor.whiskerRight g Res) :
    f = g := by
  by_cases hi : 0 < i
  · exact ((W S).isZero_of_isStrictlyLE 0 i hi).eq_of_src _ _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply cellWeight_hom_ext S r
  intro b x
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h b) (cellWeightGen R r x)
  simp only [NatTrans.comp_app, ModuleCat.comp_apply] at hx
  erw [incl_gen φ r] at hx
  exact hx

private theorem exists_lift {i : ℤ} {Z : SimplexCategory ⥤ ModuleCat.{0} S}
    (f : (W R).X i ⟶ Z ⋙ Res) :
    ∃ g : (W S).X i ⟶ Z, incl φ r i ≫ Functor.whiskerRight g Res = f := by
  by_cases hi : 0 < i
  · exact ⟨0, ((W R).isZero_of_isStrictlyLE 0 i hi).eq_of_src _ _⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  let v : ∀ b, Cells I b n → Z.obj b := fun b x => (f.app b).hom (cellWeightGen R r x)
  have hv : ∀ ⦃b c⦄ (g : b ⟶ c) (x : Cells I b n), (Z.map g).hom (v b x) = v c (post g x) := by
    intro b c g x
    have hx := ConcreteCategory.congr_hom (f.naturality g) (cellWeightGen R r x)
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, cellWeight_map_gen] at hx
    exact hx.symm
  refine ⟨cellWeightDesc S r v hv, cellWeight_hom_ext R r ?_⟩
  intro b x
  erw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, incl_gen]
  exact cellWeightDesc_gen S r v hv x
/-- Linear extension on one weight term, in an arbitrary target diagram. -/
def linearize {i : ℤ} {Z : SimplexCategory ⥤ ModuleCat.{0} S}
    (f : (W R).X i ⟶ Z ⋙ Res) : (W S).X i ⟶ Z :=
  (exists_lift φ r f).choose

theorem linearize_spec {i : ℤ} {Z : SimplexCategory ⥤ ModuleCat.{0} S}
    (f : (W R).X i ⟶ Z ⋙ Res) :
    incl φ r i ≫ Functor.whiskerRight (linearize φ r f) Res = f :=
  (exists_lift φ r f).choose_spec

theorem linearize_apply {i : ℤ} {Z : SimplexCategory ⥤ ModuleCat.{0} S}
    (f : (W R).X i ⟶ Z ⋙ Res) (b : SimplexCategory) (z : ((W R).X i).obj b) :
    (linearize φ r f).app b ((incl φ r i).app b z) = f.app b z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (linearize_spec φ r f) b) z

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
