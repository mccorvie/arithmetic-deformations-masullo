module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellBoundary
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellProducts

/-!
# Transport of a product of cellular generators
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

variable {J : Type} [Fintype J] (s : LinearOrder J)
variable {a : SimplexCategory} {n m : ℕ}

private theorem incl_pairAt (k : ℕ) (e : n + m = k) (x : Cells I a n) (y : Cells J a m) :
    (incl φ (sumLexOrder r s) (-(k : ℤ))).app a
      ((pairing R r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (cellWeightGen R r x) (cellWeightGen R s y)) =
    (pairing S r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
      (cellWeightGen S r x) (cellWeightGen S s y) := by
  have h (B : Type) [CommRing B] :
      (pairing B r s).mulAt a (-(n : ℤ)) (-(m : ℤ)) (-(k : ℤ)) (by omega)
        (cellWeightGen B r x) (cellWeightGen B s y) =
      cellWeightGen B (sumLexOrder r s) (join e x y) := pairing_mulAt_gen B r s e x y
  rw [h R, h S]
  exact incl_gen φ _ _

private theorem incl_pair (x : Cells I a n) (y : Cells J a m) :
    (incl φ (sumLexOrder r s) (-(n : ℤ) + -(m : ℤ))).app a
      ((pairing R r s).mul a (-(n : ℤ)) (-(m : ℤ)) (cellWeightGen R r x) (cellWeightGen R s y)) =
    (pairing S r s).mul a (-(n : ℤ)) (-(m : ℤ)) (cellWeightGen S r x) (cellWeightGen S s y) := by
  have h (t : ℤ) (e : -(n : ℤ) + -(m : ℤ) = t) :
      (incl φ (sumLexOrder r s) t).app a
        ((pairing R r s).mulAt a _ _ t e (cellWeightGen R r x) (cellWeightGen R s y)) =
      (pairing S r s).mulAt a _ _ t e (cellWeightGen S r x) (cellWeightGen S s y) := by
    obtain rfl : t = -((n+m : ℕ) : ℤ) := by omega
    exact incl_pairAt φ r s (n+m) rfl x y
  simpa only [Pairing.mulAt_rfl] using h _ rfl

section
attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

theorem incl_products (o : Orders) (B C : FintypeCat.{0}) (x : Cells B a n) (y : Cells C a m) :
    (@incl R S _ _ (B ⊕ C) (@FintypeCat.fintype sumI(B,C)) φ (o sumI(B,C)) (-(n : ℤ) + -(m : ℤ))).app a
      (((products (CommRingCat.of R) o).pair B C).mul a (-(n : ℤ)) (-(m : ℤ))
        (cellWeightGen R (o B) x) (cellWeightGen R (o C) y)) =
    ((products (CommRingCat.of S) o).pair B C).mul a (-(n : ℤ)) (-(m : ℤ))
        (cellWeightGen S (o B) x) (cellWeightGen S (o C) y) := by
  have h := @incl_restrict_apply R S _ _ (B ⊕ C) (@FintypeCat.fintype sumI(B,C))
    φ (o sumI(B,C)) (B ⊕ C) (instFintypeSum B C) (sumLexOrder (o B) (o C))
    (.refl _) (-(n : ℤ) + -(m : ℤ)) a
    ((pairing R (o B) (o C)).mul a (-(n : ℤ)) (-(m : ℤ))
      (cellWeightGen R (o B) x) (cellWeightGen R (o C) y))
  rw [incl_pair] at h
  exact h

end

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
