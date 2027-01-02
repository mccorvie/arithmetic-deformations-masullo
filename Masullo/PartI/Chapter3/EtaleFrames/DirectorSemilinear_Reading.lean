module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_ArrowEquality
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Pre

/-!
# Values of arrows at vertices
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti CategoryOfOperators SSet HomotopyCategory
open Masullo.ADII.Higher Holim.OrdinalResolution
open scoped Simplicial CategoryTheory.Prod

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk (pt(f))
variable {K X Y Z : SSet.{1}}

/-- Value of an arrow of diagrams at a vertex, comparing the endpoints
by equality. This records the arrow itself in the homotopy category. -/
@[expose] def Reads (v : K _⦋0⦌) {a b : K ⟶ X} (f : H(a) ⟶ H(b))
    {x y : X.HomotopyCategory} (g : x ⟶ y) : Prop :=
  Arrow.mk ((mapHomotopyCategory (evalAt v X)).map f) = Arrow.mk g

namespace Reads

variable {a b c d : K ⟶ X} {f : H(a) ⟶ H(b)} {h : H(c) ⟶ H(d)}
variable {v : K _⦋0⦌} {x y z : X.HomotopyCategory} {g : x ⟶ y}

theorem of_matches (e : Matches f h) (u : Reads v h g) : Reads v f g := by
  obtain ⟨rfl, rfl, w⟩ := e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at w
  exact w ▸ u

private theorem arrow_comp {B : Type*} [Category* B] {i j k l m n : B}
    {p : i ⟶ j} {q : j ⟶ k} {r : l ⟶ m} {s : m ⟶ n}
    (a : Arrow.mk p = Arrow.mk r) (b : Arrow.mk q = Arrow.mk s) :
    Arrow.mk (p ≫ q) = Arrow.mk (r ≫ s) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp a
  obtain ⟨_, rfl, t⟩ := (Arrow.mk_eq_mk_iff _ _).mp b
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h t
  rw [h, t]

theorem comp {s : H(b) ⟶ H(c)} {t : y ⟶ z} (u : Reads v f g) (w : Reads v s t) :
    Reads v (f ≫ s) (g ≫ t) := by
  unfold Reads
  rw [Functor.map_comp]
  exact arrow_comp u w

theorem edge (e : Edge pt(a) pt(b)) {i j : X _⦋0⦌} (d : Edge i j)
    (w : (e.map (evalAt v X)).edge = d.edge) : Reads v (homMk e) (homMk d) :=
  SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (e.map (evalAt v X)).toTruncated d.toTruncated w

end Reads

end Masullo.Complete.EInfinity.AlgebraScalar
