module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_PeriodTranspose

/-!
# Identifying an edge through the given markings
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period

open CategoryTheory

variable {C : Type*} [Category* C]
variable {X Y U V W T Z : C}

/-- The two readings of an algebra edge agree after changing the
source and target markings. Only the final comparison is cancelled. -/
theorem marking_square (d : X ≅ Y) (b : X ⟶ U) (u : U ⟶ V)
    (r : V ≅ W) (q : W ⟶ Z) [IsIso q]
    (s : Y ⟶ T) (w : T ≅ W) (t : T ⟶ Z)
    (hw : w.hom ≫ q = t)
    (h : b ≫ u ≫ r.hom ≫ q = d.hom ≫ s ≫ t) :
    (d.inv ≫ b) ≫ u = s ≫ w.hom ≫ r.inv := by
  apply (cancel_mono (r.hom ≫ q)).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hw, h]

/-- Remove the intermediate presentation of the flat comparison,
retaining the marked alternating map. -/
theorem ordinary_square (d : T ≅ Z) (a : U ≅ Z) (e : U ≅ W)
    (q : W ⟶ Z) (h : a.hom = e.hom ≫ q) :
    (d.hom ≫ a.inv ≫ e.hom) ≫ q = d.hom := by
  rw [Category.assoc, Category.assoc, ← h, Iso.inv_hom_id, Category.comp_id]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar.Period
