module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexEquation

/-!
# Reindexing a simplex of functors

Paper: Complete I.1.6.4.3, p. 46. The diagonal construction is
compatible with all faces and degeneracies, including repeated indices.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


namespace Indexed

theorem ext_data {D E : Indexed R C n}
    (h : ∀ a, D.value a = E.value a)
    (he : ∀ (i : Fin (n + 1)) {a b : C} (f : a ⟶ b), D.edge i f ≍ E.edge i f) : D = E := by
  cases D with | mk d p dp ip cp np =>
  cases E with | mk e q dq iq cq nq =>
  obtain rfl : d = e := funext h
  have eq : p = q := by
    funext i a b f
    exact eq_of_heq (he i f)
  obtain rfl := eq
  rfl

variable (D : Indexed R C n)

theorem pullback_id : D.pullback OrderHom.id = D :=
  ext_data (fun a ↦ Simplex.map_id (D.value a)) (fun _ {_ _} _ ↦ HEq.rfl)

theorem pullback_comp {l : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (β : Fin (l + 1) →o Fin (m + 1)) :
    (D.pullback α).pullback β = D.pullback (α.comp β) :=
  ext_data (fun a ↦ Simplex.map_map (D.value a) α β) (fun _ {_ _} _ ↦ HEq.rfl)

/-- Reindex a possibly large string of parameters. -/
abbrev restrictString (σ : ComposableArrows C n) (α : Fin (m + 1) →o Fin (n + 1)) :
    ComposableArrows C m where
  obj i := σ.obj (α i)
  map f := σ.map (homOfLE (α.monotone f.le))
  map_id i := σ.map_id (α i)
  map_comp f g := σ.map_comp (homOfLE (α.monotone f.le)) (homOfLE (α.monotone g.le))

theorem diagonal_pull (σ : ComposableArrows C n) (α : Fin (m + 1) →o Fin (n + 1)) :
    (D.diagonal σ).map α = (D.pullback α).diagonal (restrictString σ α) := by
  refine ext_tot rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  rw [tot_map _ α hij hS, tot_diagonal _ _ hij hS hd]
  change _ = mul (tot ((D.value (σ.obj (α i))).map α) i j S d)
    (D.edge (α j) (σ.map (homOfLE (α.monotone hij)))) d
  rw [tot_map _ α hij hS]
  split_ifs with h
  · exact D.tot_diagonal σ (α.monotone hij) h.2 (by rw [h.1]; exact hd)
  · exact (mul_zero_left _ _).symm

theorem diagonal_const (a : C) :
    D.diagonal ((Functor.const _).obj a) = D.value a := by
  refine ext_tot rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  rw [tot_diagonal _ _ hij hS hd]
  change mul (tot (D.value a) i j S d) (D.edge j (𝟙 a)) d = _
  rw [D.identity, one_right]

end Indexed
end Masullo.Complete.EInfinity.Holim
