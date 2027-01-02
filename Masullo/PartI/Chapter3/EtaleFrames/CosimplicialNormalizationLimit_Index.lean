module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cone

/-!
# Simplices natural in a category of parameters

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43 and 46.
Strict maps at the vertices commute with every coherent component.
We can therefore evaluate simplicially on varying parameters.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}

/-- A simplex for each object of the parameter category, with closed arrows
between corresponding vertices commuting with all higher components. -/
structure Indexed (R : Type) [CommRing R] (C : Type 1) [Category.{0} C] (n : ℕ) where
  value : C → Simplex R (KInj R) n
  edge : ∀ (i : Fin (n + 1)) {a b : C}, (a ⟶ b) →
    DGHom R 0 ((value a).obj i) ((value b).obj i)
  closed : ∀ i {a b : C} (f : a ⟶ b), dgDifferential R 0 (edge i f) = 0
  identity : ∀ i (a : C), edge i (𝟙 a) = dgId R ((value a).obj i)
  comp : ∀ i {a b c : C} (f : a ⟶ b) (g : b ⟶ c), edge i (f ≫ g) = mul (edge i f) (edge i g) 0
  natural : ∀ {a b : C} (f : a ⟶ b) {i j : Fin (n + 1)} {S : Finset (Fin (n + 1))}
      {d : ℤ}, i ≤ j → S ⊆ Ioo i j → d + #S = 0 →
      mul (edge i f) (tot (value b) i j S d) d = mul (tot (value a) i j S d) (edge j f) d

namespace Indexed

variable (D : Indexed R C n)

theorem one_left {X Y : KInj R} {a : ℤ} (f : DGHom R a X Y) : mul (dgId R X) f a = f := by
  rw [mul_eq _ _ (zero_add a), zero_mul, Int.negOnePow_zero, one_smul]
  exact dgId_dgComp R f

theorem one_right {X Y : KInj R} {a : ℤ} (f : DGHom R a X Y) : mul f (dgId R Y) a = f := by
  rw [mul_eq _ _ (add_zero a), mul_zero, Int.negOnePow_zero, one_smul]
  exact dgComp_dgId R f

/-- Reindex the simplices without changing the parameter category. -/
@[expose] def pullback (β : Fin (m + 1) →o Fin (n + 1)) : Indexed R C m where
  value a := (D.value a).map β
  edge i {_ _} f := D.edge (β i) f
  closed i {_ _} f := D.closed (β i) f
  identity i a := D.identity (β i) a
  comp i {_ _ _} f g := D.comp (β i) f g
  natural {_ _} f {i j S d} hij hS hd := by
    rw [tot_map _ β hij hS, tot_map _ β hij hS]
    split_ifs with h
    · exact D.natural f (β.monotone hij) h.2 (by rw [h.1]; exact hd)
    · erw [mul_zero_left, mul_zero_right]

variable (σ : ComposableArrows C n)

/-- On an interval of the string, take the coherence at its first parameter
and transport along the parameter map at the last vertex. -/
@[expose] def component (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) :
    DGHom R d ((D.value (σ.obj i)).obj i) ((D.value (σ.obj j)).obj j) :=
  if h : i ≤ j then
    mul (tot (D.value (σ.obj i)) i j S d) (D.edge j (σ.map (homOfLE h))) d
  else 0

theorem component_eq {i j : Fin (n + 1)} (h : i ≤ j) (S : Finset (Fin (n + 1))) (d : ℤ) :
    D.component σ i j S d =
      mul (tot (D.value (σ.obj i)) i j S d) (D.edge j (σ.map (homOfLE h))) d :=
  dite_eq_left h

theorem component_self (i : Fin (n + 1)) :
    D.component σ i i ∅ 0 = dgId R ((D.value (σ.obj i)).obj i) := by
  rw [component_eq D σ le_rfl, tot_self, one_left]
  change D.edge i (σ.map (𝟙 i)) = _
  rw [σ.map_id, D.identity]

end Indexed
end Masullo.Complete.EInfinity.Holim
