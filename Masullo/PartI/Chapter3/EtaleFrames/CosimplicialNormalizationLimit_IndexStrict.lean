module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexCell

/-!
# The simplex of a family of strict diagrams

Paper: Complete I.1.6.4.3, p. 46. On the diagram at the base of the
cone, the simplicial construction is the ordinary evaluation on strings.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


open Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Indexed


theorem mul_closed {X Y Z : ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mul (dgClosedHom R f) (dgClosedHom R g) 0 = dgClosedHom R (f ≫ g) := by
  rw [mul_eq _ _ (zero_add _), zero_mul, Int.negOnePow_zero, one_smul,
    dgClosedHom_comp, dgCompZero_def]

variable {J : Type*} [Category.{0} J] (F : C ⥤ J ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R)) (κ : ComposableArrows J n)

/-- Evaluate the parameterized strict diagram along a fixed string. -/
@[expose] def strict : Indexed R C n where
  value a := Simplex.ofComposableArrows (κ ⋙ F.obj a)
  edge i {a b} f := dgClosedHom R ((F.map f).app (κ.obj i))
  closed i {_ _} f := (mem_dgCycles R).1 (dgClosedHom_mem_dgCycles R _)
  identity i a := by
    rw [F.map_id, NatTrans.id_app]
    exact dgClosedHom_id R _
  comp i {_ _ _} f g := by
    rw [F.map_comp, NatTrans.comp_app]
    exact (mul_closed _ _).symm
  natural {a b} f {i j S d} hij hS hd := by
    rw [tot_eq _ hij hS hd, tot_eq _ hij hS hd]
    rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · obtain rfl : d = 0 := by simpa using hd
      erw [Simplex.ofComposableArrows_coh_empty, Simplex.ofComposableArrows_coh_empty,
        mul_closed, mul_closed]
      exact congrArg (dgClosedHom R) ((F.map f).naturality (κ.map (homOfLE hij))).symm
    · erw [Simplex.ofComposableArrows_coh_of_ne_empty _ (ne_empty_of_mem ht),
        Simplex.ofComposableArrows_coh_of_ne_empty _ (ne_empty_of_mem ht),
        mul_zero_right, mul_zero_left]

theorem strict_pullback (α : Fin (m + 1) →o Fin (n + 1)) :
    (strict F κ).pullback α = strict F (α.monotone.functor ⋙ κ) :=
  ext_data (fun _ ↦ Simplex.map_ofComposableArrows _ α) (fun _ {_ _} _ ↦ HEq.rfl)

theorem strict_diagonal (σ : ComposableArrows C n) :
    (strict F κ).diagonal σ =
      Simplex.ofComposableArrows (Functor.prod' σ κ ⋙ Functor.uncurry.obj F) := by
  refine ext_tot rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  rw [tot_diagonal _ _ hij hS hd, tot_eq _ hij hS hd, tot_eq _ hij hS hd]
  rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · obtain rfl : d = 0 := by simpa using hd
    erw [Simplex.ofComposableArrows_coh_empty, Simplex.ofComposableArrows_coh_empty, mul_closed]
    exact congrArg (dgClosedHom R)
      ((F.map (σ.map (homOfLE hij))).naturality (κ.map (homOfLE hij)))
  · erw [Simplex.ofComposableArrows_coh_of_ne_empty _ (ne_empty_of_mem ht),
      Simplex.ofComposableArrows_coh_of_ne_empty _ (ne_empty_of_mem ht), mul_zero_left]
    rfl

end Indexed
end Masullo.Complete.EInfinity.Holim
