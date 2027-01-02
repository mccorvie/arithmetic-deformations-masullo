module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Arrows

/-!
# Algebraic spans

Paper: Complete I.3.5.3.1, pp. 102–103. A positive span with a weak left leg defines a morphism between the two commutative derived algebras.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}} {P A B : ChainAlgebra R}

variable (l : P ⟶ A) (r : P ⟶ B)

/-- The morphism associated to a span in the positive model, in the
homotopy category of genuine commutative derived algebras. -/
@[expose] def span (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    (realize R).obj A ⟶ (realize R).obj B := by
  have := (map_iso_iff l).mpr hl
  exact inv ((realize R).map l) ≫ (realize R).map r

theorem span_left (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    (realize R).map l ≫ span l r hl = (realize R).map r := by
  have := (map_iso_iff l).mpr hl
  unfold span
  rw [IsIso.hom_inv_id_assoc]

theorem span_iso (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    IsIso (span l r hl) ↔ QuasiIso ((ChainAlgebra.evaluation R).map r) := by
  have := (map_iso_iff l).mpr hl
  rw [← isIso_comp_left_iff ((realize R).map l), span_left, map_iso_iff]

theorem read_comp {C : ChainAlgebra R}
    (u : (realize R).obj A ⟶ (realize R).obj B)
    (v : (realize R).obj B ⟶ (realize R).obj C) :
    readMap (u ≫ v) = readMap u ≫ readMap v := by
  unfold readMap
  erw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

theorem read_span (hl : QuasiIso ((ChainAlgebra.evaluation R).map l)) :
    readMap (span l r hl) =
      roof ((ChainAlgebra.evaluation R).map l) ((ChainAlgebra.evaluation R).map r) hl := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr hl
  apply (cancel_epi (Q.map ((ChainAlgebra.evaluation R).map l))).mp
  rw [Levels.roof_left, ← read_map l, ← read_comp, span_left, read_map]

end Masullo.Complete.EInfinity.AlgebraRoof
