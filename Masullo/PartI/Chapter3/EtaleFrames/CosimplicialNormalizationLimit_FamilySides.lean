module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexPairing
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_NaturalProjection

/-!
# The two sides of the natural cone of projections

Paper: Complete I.1.6.4.3, p. 46. The vertex is the strict functor
of total complexes. The opposite face is the given diagram after
K-injective replacement, with its specified parameter maps.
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

attribute [local instance] uliftCategory

variable {J : Type} [Category.{0} J] (F : C ⥤ J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

local notation "D" => Diagram.ofFunctor

theorem vertex_unique (x : Simplex R (KInj R) 0) :
    x = Simplex.vertex (x.obj 0) := by
  refine ext_tot (funext fun i ↦ congrArg x.obj (show i = 0 by omega)) ?_
  intro i j S d hij hS hd
  obtain rfl : i = j := by omega
  obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun _ ht ↦
      (lt_irrefl _ (lt_trans (mem_Ioo.mp (hS ht)).1 (mem_Ioo.mp (hS ht)).2))
  obtain rfl : d = 0 := by simpa using hd
  rw [tot_self, tot_self]
  obtain rfl : i = 0 := by omega
  rfl

/-- The total complex as an indexed vertex, with its original object function. -/
@[expose] def pointFamily : Indexed R C 0 where
  value a := Simplex.vertex (D (F.obj a)).limit
  edge _ {_ _} f := dgClosedHom R ((totalClosed R J).map (F.map f))
  closed _ {_ _} f := (mem_dgCycles R).1 (dgClosedHom_mem_dgCycles R _)
  identity i a := by
    rw [F.map_id, CategoryTheory.Functor.map_id]
    exact dgClosedHom_id R _
  comp i {_ _ _} f g := by
    rw [F.map_comp, CategoryTheory.Functor.map_comp]
    exact (mul_closed _ _).symm
  natural {_ _} f {i j S d} hij hS hd := by
    obtain rfl : i = j := by omega
    obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun _ ht ↦
      (lt_irrefl _ (lt_trans (mem_Ioo.mp (hS ht)).1 (mem_Ioo.mp (hS ht)).2))
    obtain rfl : d = 0 := by simpa using hd
    erw [tot_self, tot_self, one_left, one_right]

theorem pointFamily_eq : pointFamily F = apexCell (F ⋙ totalClosed R J) :=
  ext_data (fun a ↦ (vertex_unique ((apexCell (F ⋙ totalClosed R J)).value a)).symm) (fun _ {_ _} _ ↦ HEq.rfl)

/-- The strict family, restricted to one string of the diagram category. -/
@[expose] def replacedFamily : C ⥤ ULift.{1} J ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R) :=
  F ⋙ (Functor.whiskeringLeft _ _ _).obj ULift.downFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj (replacementFunctor R)

variable (κ : (nerve (ULift.{1} J)) _⦋n⦌)
local notation "κ₀" => Diagram.down κ

theorem value_strict (a : C) :
    (D (F.obj a)).simplex κ₀ =
      (strict (replacedFamily F) (show ComposableArrows (ULift.{1} J) n from κ)).value a :=
  Diagram.ofSimplices_simplex _
    (fun t ↦ Simplex.ofComposableArrows (t ⋙ F.obj a ⋙ replacementFunctor R))
    (fun _ ↦ rfl)
    (fun t α ↦ Simplex.map_ofComposableArrows (t ⋙ F.obj a ⋙ replacementFunctor R) α) κ₀

/-- The original diagram simplices with the maps induced on each replacement. -/
@[expose] def baseFamily : Indexed R C n where
  value a := (D (F.obj a)).simplex κ₀
  edge i {_ _} f := dgClosedHom R
    ((replacementFunctor R).map ((F.map f).app ((κ₀).obj i)))
  closed i {_ _} f := (mem_dgCycles R).1 (dgClosedHom_mem_dgCycles R _)
  identity i a := by
    rw [F.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact dgClosedHom_id R _
  comp i {_ _ _} f g := by
    rw [F.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    exact (mul_closed _ _).symm
  natural {a b} f {i j S d} hij hS hd := by
    rw [eq_of_heq (tot_congr (value_strict F κ b) i j S d),
      eq_of_heq (tot_congr (value_strict F κ a) i j S d)]
    exact (strict (replacedFamily F)
      (show ComposableArrows (ULift.{1} J) n from κ)).natural f hij hS hd

theorem baseFamily_eq : baseFamily F κ =
    strict (replacedFamily F) (show ComposableArrows (ULift.{1} J) n from κ) :=
  ext_data (value_strict F κ) (fun _ {_ _} _ ↦ HEq.rfl)

end Indexed
end Masullo.Complete.EInfinity.Holim
