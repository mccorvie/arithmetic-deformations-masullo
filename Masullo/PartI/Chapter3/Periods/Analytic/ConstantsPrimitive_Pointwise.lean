module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TailSequence

/-!
# Building short exact sequences of towers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The maps in a tested sequence are the actual components of the
inclusion and projection of towers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow TiltedCech

variable {C : Type 2} [Category.{1} C] [Abelian C]

/-- Assemble the short exact sequence of towers from the short exact
sequences of their levels. -/
theorem short_of_levels {X Y Z : ℕᵒᵖ ⥤ C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ k, ∃ w, (ShortComplex.mk (f.app (op k)) (g.app (op k)) w).ShortExact) :
    ∃ w, (ShortComplex.mk f g w).ShortExact := by
  have hw : f ≫ g = 0 := NatTrans.ext <| funext fun n => (h n.unop).choose
  let S := ShortComplex.mk f g hw
  have hS (n : ℕᵒᵖ) : (S.map ((evaluation _ _).obj n)).ShortExact := (h n.unop).choose_spec
  have : ∀ n, Mono (S.f.app n) := fun n => (hS n).mono_f
  have : ∀ n, Epi (S.g.app n) := fun n => (hS n).epi_g
  refine ⟨hw, ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app S.f)
    (NatTrans.epi_of_epi_app S.g)⟩
  change S.Exact
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun k => ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (hS k).exact).of_iso
    (S.mapHomologyIso ((evaluation _ _).obj k)).symm

/-- The multiple at every level gives multiplication by the same
integer on the tower. -/
theorem nsmul_tower {X : ℕᵒᵖ ⥤ C} {f : X ⟶ X} (q : ℕ)
    (h : ∀ k, f.app (op k) = q • 𝟙 (X.obj (op k))) : f = q • 𝟙 X := by
  apply NatTrans.ext
  funext n
  have hh := (h n.unop)
  change _ = ((evaluation ℕᵒᵖ C).obj n).map (q • 𝟙 X)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact hh

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
