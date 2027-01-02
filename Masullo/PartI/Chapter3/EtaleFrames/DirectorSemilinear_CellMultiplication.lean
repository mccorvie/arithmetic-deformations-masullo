module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellExt
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellTransport

/-!
# Transport of a product on the total complex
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

open CochainComplex.HomComplex

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
variable {X : SimplexCategory ⥤ Ch R} {Y : SimplexCategory ⥤ Ch S}
variable (u : X ⟶ Y ⋙ UC φ)
variable {J L : Type} [Fintype J] [Fintype L] (s : LinearOrder J) (t : LinearOrder L)
  {X' Z : SimplexCategory ⥤ Ch R} {Y' Z' : SimplexCategory ⥤ Ch S}
  (v : X' ⟶ Y' ⋙ UC φ) (w : Z ⟶ Z' ⋙ UC φ)

local notation "wt" T:max o:max => cellWeight T o
local notation "tr" T:max F:max => Functor.obj (transpose T) F
local notation "G" T:max o:max z:max => cellWeightGen T o z

theorem move_product
    {A : Pairing (wt R r) (wt R s) (wt R t)}
    {B : Pairing (wt S r) (wt S s) (wt S t)}
    (U : A.Universal) (V : B.Universal)
    (C : Pairing (tr R X) (tr R X') (tr R Z))
    (D : Pairing (tr S Y) (tr S Y') (tr S Z'))
    (hA : ∀ {a n m} (x : Cells I a n) (y : Cells J a m),
      (incl φ t (-(n : ℤ) + -(m : ℤ))).app a
        (A.mul a (-(n : ℤ)) (-(m : ℤ)) (G R r x) (G R s y)) =
        B.mul a (-(n : ℤ)) (-(m : ℤ)) (G S r x) (G S s y))
    (hC : ∀ a i j x y, (w.app a).f (i+j) (C.mul a i j x y) =
      D.mul a i j ((u.app a).f i x) ((v.app a).f j y))
    (p q : ℤ) (x : ((total (wt R r)).obj X).X p) (y : ((total (wt R s)).obj X').X q) :
    move φ t w (p+q) (totalMul U C p q x y) =
      totalMul V D p q (move φ r u p x) (move φ s v q y) := by
  apply ext_pair r s V
  intro a n m l k
  dsimp only
  refine projection_eq_of_eq (r := -(n : ℤ) + p + (-(m : ℤ) + q)) (by omega) rfl a _ ?_
  rw [projection_totalMul V D, ← hA l k, move_apply, projection_totalMul U C,
    ← show (incl φ r (-(n : ℤ))).app a (G R r l) = G S r l from incl_gen φ r l,
    ← show (incl φ s (-(m : ℤ))).app a (G R s k) = G S s k from incl_gen φ s k,
    move_apply, move_apply]
  erw [Units.smul_def, map_zsmul, hC]
  rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
