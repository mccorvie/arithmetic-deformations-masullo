module

public import Mathlib.CategoryTheory.NatIso

/-!
# Pasting two comparison formulas along a common total complex

Paper: Complete, I.3.5.3.1, p. 102. Cancel the ordinary Čech edge of the
total complex after derived localization, then use the logarithmic edge
and the completion unit to compare the two period maps.
-/

public section

namespace Masullo.ADII.ToricPresentation.PeriodChange

open CategoryTheory

variable {B C A D : Type*} [Category* B] [Category* C] [Category* A] [Category* D]

theorem along_total (Q : B ⥤ C) (R : A ⥤ D) (P : C ⥤ D) (L : B ⥤ A)
    (e₀ : Q ⋙ P ⟶ L ⋙ R)
    {X Y Z F : B} {T : C} {K J U : A}
    (i : X ⟶ Z) (j : F ⟶ Z) (k : X ⟶ Y) (e : Q.obj F ≅ T)
    (r : T ⟶ Q.obj Y) (m : Q.obj Z ⟶ Q.obj Y)
    (a : L.obj Z ⟶ K) (u : L.obj F ⟶ J) (v : L.obj Y ⟶ U) (p : J ⟶ K) (q : U ⟶ K)
    (hi : Q.map i ≫ m = Q.map k) (hj : e.hom ≫ r = Q.map j ≫ m)
    (ha : L.map i ≫ a = L.map k ≫ v ≫ q)
    (hb : L.map j ≫ a = u ≫ p) (hiso : IsIso (Q.map i)) :
    P.map e.inv ≫ e₀.app F ≫ R.map u ≫ R.map p =
      P.map r ≫ e₀.app Y ≫ R.map v ≫ R.map q := by
  have hn {G H : B} (f : G ⟶ H) : P.map (Q.map f) ≫ e₀.app H =
      e₀.app G ≫ R.map (L.map f) := e₀.naturality f
  have hm : P.map m ≫ e₀.app Y ≫ R.map v ≫ R.map q = e₀.app Z ≫ R.map a := by
    apply (cancel_epi (P.map (Q.map i))).mp
    rw [← Category.assoc, ← P.map_comp, hi,
      ← Category.assoc, hn k, Category.assoc, ← R.map_comp, ← R.map_comp,
      ← Category.assoc (P.map (Q.map i)), hn i, Category.assoc, ← R.map_comp, ha]
  have hr : r = e.inv ≫ Q.map j ≫ m := by rw [← hj, e.inv_hom_id_assoc]
  rw [hr, P.map_comp, P.map_comp, Category.assoc, Category.assoc, hm,
    ← Category.assoc (P.map (Q.map j)), hn j, Category.assoc, ← R.map_comp (L.map j), hb, R.map_comp]

theorem along_unit (H : D ⥤ D) (η : 𝟭 D ⟶ H)
    {T X F Y Z K J U : D} (e : T ⟶ F) (i : F ⟶ X) (r : T ⟶ Y)
    (u : X ⟶ J) (d : Y ⟶ Z) (v : Z ⟶ U) (p : J ⟶ K) (q : U ⟶ K)
    (f : H.obj T ⟶ J) (g : H.obj Y ⟶ U)
    (hf : η.app T ≫ f = e ≫ i ≫ u) (hg : η.app Y ≫ g = d ≫ v)
    (h : e ≫ i ≫ u ≫ p = r ≫ d ≫ v ≫ q) :
    η.app T ≫ f ≫ p = η.app T ≫ H.map r ≫ g ≫ q := by
  have hn : η.app T ≫ H.map r = r ≫ η.app Y := (η.naturality r).symm
  rw [← Category.assoc, hf, ← Category.assoc (η.app T), hn]
  simp only [Category.assoc]
  rw [← Category.assoc (η.app Y), hg, Category.assoc, h]

end Masullo.ADII.ToricPresentation.PeriodChange
