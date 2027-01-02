module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexNaturality

/-!
# Joining diagrams of indexed simplices

Paper: Complete I.1.6.4.3, p. 46. A family of mixed coherences natural in
all parameters gives an indexed simplex on the join.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


namespace Indexed

theorem natural_tot (X : Indexed R C n) {a b : C} (f : a ⟶ b)
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) :
    mul (X.edge i f) (tot (X.value b) i j S d) d =
      mul (tot (X.value a) i j S d) (X.edge j f) d := by
  by_cases h : i ≤ j ∧ S ⊆ Ioo i j ∧ d + #S = 0
  · exact X.natural f h.1 h.2.1 h.2.2
  · rw [tot, tot, dite_eq_right h, dite_eq_right h, mul_zero_left, mul_zero_right]

/-- The two indexed simplices together with the mixed components of their join. -/
structure Bridge (X : Indexed R C n) (Y : Indexed R C m) where
  link : ∀ a : C, Link (X.value a) (Y.value a)
  coherent : ∀ a : C, (link a).IsCoherent
  natural : ∀ {a b : C} (f : a ⟶ b) i S j T d,
    mul (X.edge i f) (link b i S j T d) d = mul (link a i S j T d) (Y.edge j f) d

namespace Bridge

variable {X : Indexed R C n} {Y : Indexed R C m}
  (B : Bridge X Y)

private def arrow (X : Indexed R C n) (Y : Indexed R C m) (i : Fin (n + m + 1 + 1))
    {a b : C} (f : a ⟶ b) : ∀ l : Fin 2,
    DGHom R 0 (objAt (X.value a) (Y.value a) i l) (objAt (X.value b) (Y.value b) i l)
  | 0 => X.edge (toL n m i) f
  | 1 => Y.edge (toR n m i) f

private theorem arrow_closed (i : Fin (n + m + 1 + 1)) {a b : C} (f : a ⟶ b) :
    ∀ l : Fin 2, dgDifferential R 0 (arrow X Y i f l) = 0
  | 0 => X.closed _ f
  | 1 => Y.closed _ f

private theorem arrow_id (i : Fin (n + m + 1 + 1)) (a : C) :
    ∀ l : Fin 2, arrow X Y i (𝟙 a) l = dgId R (objAt (X.value a) (Y.value a) i l)
  | 0 => X.identity _ a
  | 1 => Y.identity _ a

private theorem arrow_comp (i : Fin (n + m + 1 + 1)) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ∀ l : Fin 2, arrow X Y i (f ≫ g) l = mul (arrow X Y i f l) (arrow X Y i g l) 0
  | 0 => X.comp _ f g
  | 1 => Y.comp _ f g

private theorem square {a b : C} (f : a ⟶ b) (i j : Fin (n + m + 1 + 1))
    (S : Finset (Fin (n + m + 1 + 1))) (d : ℤ) : ∀ l r : Fin 2,
    mul (arrow X Y i f l) ((B.link b).side i j S d l r) d =
      mul ((B.link a).side i j S d l r) (arrow X Y j f r) d
  | 0, 0 => X.natural_tot f _ _ _ _
  | 0, 1 => B.natural f _ _ _ _ _
  | 1, 0 => (mul_zero_right _ _).trans (mul_zero_left _ _).symm
  | 1, 1 => Y.natural_tot f _ _ _ _

/-- An indexed simplex on the join, preserving all parameter morphisms. -/
def combine : Indexed R C (n + m + 1) where
  value a := joined (B.link a) (B.coherent a)
  edge i {_ _} f := arrow X Y i f (cut n m i)
  closed i {_ _} f := arrow_closed i f _
  identity i a := arrow_id i a _
  comp i {_ _ _} f g := arrow_comp i f g _
  natural {a b} f {i j S d} hij hS hd := by
    rw [tot_joined _ _ hij hS hd, tot_joined _ _ hij hS hd]
    exact B.square f i j S d _ _

theorem combine_value (a : C) :
    B.combine.value a = joined (B.link a) (B.coherent a) := by
  rfl

theorem edge_lv (i : Fin (n + 1)) {a b : C} (f : a ⟶ b) :
    B.combine.edge (lv i) f ≍ X.edge i f := by
  change arrow X Y (lv i) f (cut n m (lv i)) ≍ _
  rw [cut_lv]
  change X.edge (toL n m (lv i)) f ≍ _
  rw [toL_lv]

theorem edge_rv (j : Fin (m + 1)) {a b : C} (f : a ⟶ b) :
    B.combine.edge (rv j) f ≍ Y.edge j f := by
  change arrow X Y (rv j) f (cut n m (rv j)) ≍ _
  rw [cut_rv]
  change Y.edge (toR n m (rv j)) f ≍ _
  rw [toR_rv]

theorem combine_left : B.combine.pullback (lh n m) = X :=
  ext_data (fun a ↦ joined_left (B.link a) (B.coherent a)) (fun i {_ _} f ↦ B.edge_lv i f)

theorem combine_right : B.combine.pullback (rh n m) = Y :=
  ext_data (fun a ↦ joined_right (B.link a) (B.coherent a)) (fun j {_ _} f ↦ B.edge_rv j f)

end Bridge

end Indexed
end Masullo.Complete.EInfinity.Holim
