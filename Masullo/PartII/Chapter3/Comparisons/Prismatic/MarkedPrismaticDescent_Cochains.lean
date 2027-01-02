module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_RootRestriction

/-!
# Strict pullback on complexes of rooted strings

Paper: Complete Theorem II.3.8.2.1, p. 208. The comparison is performed in diagrams of complexes, before inverting quasi-isomorphisms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite Simplicial NerveRoos ChaoticNerve
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.SectionModels Masullo.Roos SiteSquare

universe u

open TauCeti
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {X Y Z : PadicFormalTarget P}


local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℕ)
local notation "lower" => low P.obj.carrier

/-- Cochains of strings with an arbitrary root map at each vertex. -/
@[expose] def rootedRows (x : (Site P X)ᵒᵖ) :
    CochainComplex (ModuleCat.{u + 1} P.obj.carrier) ℕ :=
  (mc (lower)).obj (complexFunctor.obj (unroot x ⋙ deltaPre P X))

variable {x : (Site P X)ᵒᵖ} {y : (Site P Y)ᵒᵖ} {z : (Site P Z)ᵒᵖ}

/-- Pullback on the complexes above. -/
@[expose] def rootedPull (f : Y ⟶ X) (a : x ⟶ (siteMap f).op.obj y) :
    rootedRows x ⟶ rootedRows y :=
  (mc (lower)).map (roosPullComplex (rootChange (siteMap f).op a)
    (rootCoefficients (siteMap f).op (HodgeTateChart.restrictCoefficient f) a))

theorem rootedPull_id (f : X ⟶ X) (a : x ⟶ (siteMap f).op.obj x)
    (h : rootChange (siteMap f).op a = 𝟭 _) : rootedPull f a = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  funext σ
  have key : ∀ {F H : Rooted x ⥤ Rooted x}, F = H →
      ∀ w : Cochains (unroot x ⋙ deltaPre P X) n, HEq (w (σ ⋙ F)) (w (σ ⋙ H)) := by
    rintro _ _ rfl _
    rfl
  exact eq_of_heq (key h t)

theorem rootedPull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X)
    (a : x ⟶ (siteMap f).op.obj y) (b : y ⟶ (siteMap g).op.obj z) (c : x ⟶ (siteMap k).op.obj z)
    (h : rootChange (siteMap k).op c = rootChange (siteMap g).op b ⋙ rootChange (siteMap f).op a) :
    rootedPull k c = rootedPull f a ≫ rootedPull g b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  funext σ
  have key : ∀ {F H : Rooted z ⥤ Rooted x}, F = H →
      ∀ w : Cochains (unroot x ⋙ deltaPre P X) n, HEq (w (σ ⋙ F)) (w (σ ⋙ H)) := by
    rintro _ _ rfl _
    rfl
  exact eq_of_heq (key h t)

/-- Restriction on sections with no roots chosen. -/
theorem section_id (X : PadicFormalTarget P) : sectionMapC P (𝟙 X) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  funext σ
  have e : (siteMap (𝟙 X)).op = 𝟭 (Site P X)ᵒᵖ := congrArg Functor.op (siteMap_id X)
  have key : ∀ {F H : (Site P X)ᵒᵖ ⥤ (Site P X)ᵒᵖ}, F = H →
      ∀ w : Cochains (deltaPre P X) n, HEq (w (σ ⋙ F)) (w (σ ⋙ H)) := by
    rintro _ _ rfl _
    rfl
  exact eq_of_heq (key e t)

theorem section_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    sectionMapC P (g ≫ f) = sectionMapC P f ≫ sectionMapC P g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  funext σ
  have e : (siteMap (g ≫ f)).op = (siteMap g).op ⋙ (siteMap f).op :=
    congrArg Functor.op (siteMap_comp g f)
  have key : ∀ {F H : (Site P Z)ᵒᵖ ⥤ (Site P X)ᵒᵖ}, F = H →
      ∀ w : Cochains (deltaPre P X) n, HEq (w (σ ⋙ F)) (w (σ ⋙ H)) := by
    rintro _ _ rfl _
    rfl
  exact eq_of_heq (key e t)

/-- A change by an isomorphism on targets induces an isomorphism on strict models. -/
def sectionIso (e : X ≅ Y) : sectionObjC P Y ≅ sectionObjC P X where
  hom := sectionMapC P e.hom
  inv := sectionMapC P e.inv
  hom_inv_id := by rw [← section_comp, Iso.inv_hom_id, section_id]
  inv_hom_id := by rw [← section_comp, Iso.hom_inv_id, section_id]

end Masullo.ADIV.PrimeComparison.MarkedDescent
