module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Sections

/-!
# Change of root in families of test categories

Paper: Complete Theorem II.3.8.2.1, p. 208. Functoriality is needed before applying a derived limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

section General

variable {C D E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]

private theorem rooted_conj {x a b : C} (r r' : x ⟶ a) (s s' : x ⟶ b)
    (h : r = r') (k : s = s') (g : a ⟶ b) :
    (show (⟨a, r⟩ : Rooted x) ⟶ ⟨b, s⟩ from g) =
      eqToHom (congrArg (Rooted.mk a) h) ≫
        (show (⟨a, r'⟩ : Rooted x) ⟶ ⟨b, s'⟩ from g) ≫
          eqToHom (congrArg (Rooted.mk b) k.symm) := by
  subst r' s'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem rooted_id (x : C) :
    rootChange (𝟭 C) (x := x) (y := x) (𝟙 x) = 𝟭 (Rooted x) := by
  refine CategoryTheory.Functor.ext (fun t => congrArg (Rooted.mk t.obj)
    (Category.id_comp t.root)) ?_
  intro t w g
  exact rooted_conj _ _ _ _ (Category.id_comp t.root) (Category.id_comp w.root) g

theorem rooted_comp (F : D ⥤ C) (H : E ⥤ D) {x : C} {y : D} {z : E}
    (a : x ⟶ F.obj y) (b : y ⟶ H.obj z) :
    rootChange (H ⋙ F) (x := x) (y := z) (a ≫ F.map b) = rootChange H b ⋙ rootChange F a := by
  have h (t : Rooted z) : (a ≫ F.map b) ≫ F.map (H.map t.root) =
      a ≫ F.map (b ≫ H.map t.root) := by rw [Category.assoc, F.map_comp]
  refine CategoryTheory.Functor.ext (fun t => congrArg (Rooted.mk _) (h t)) ?_
  intro t w g
  exact rooted_conj _ _ _ _ (h t) (h w) (F.map (H.map g))

end General
end Masullo.ADIV.PrimeComparison.MarkedDescent
