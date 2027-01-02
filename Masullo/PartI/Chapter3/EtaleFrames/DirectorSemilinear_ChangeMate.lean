module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Mate

/-!
# Naturality of the mate under two specified comparisons
-/

public section
namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
open CategoryTheory

/-- Transposing the arrow after changing both comparisons. The equation
on the right belongs to ordinary cochains, after localization. -/
theorem change_mate {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    {x x' z z' : C} {p q y y' : D}
    (e : x ≅ x') (f : L.obj x ⟶ p) (g : p ⟶ q) (k : q ⟶ y) (u : y ⟶ y')
    (a : x ⟶ z) (b : x' ⟶ z') (v : z ⟶ z') (s : z ⟶ U.obj y) (t : z' ⟶ U.obj y')
    (hm : adj.homEquiv _ _ (f ≫ g ≫ k) = a ≫ s)
    (hn : v ≫ t = s ≫ U.map u)
    (hc : a ≫ v = e.hom ≫ b) :
    adj.homEquiv _ _ ((L.map e.inv ≫ f) ≫ g ≫ k ≫ u) = b ≫ t := by
  rw [Category.assoc, adj.homEquiv_naturality_left, ← Category.assoc g, ← Category.assoc f,
    adj.homEquiv_naturality_right, hm, Category.assoc a, ← hn, ← Category.assoc a,
    hc, Category.assoc e.hom, Iso.inv_hom_id_assoc]

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
