module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Rooted

/-!
# Coherent changes of rooted prismatic tests

Paper: Complete Theorem II.3.8.2.1, p. 208. The compatibility on algebras suffices for compatibility on the category of pointed tests.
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

private theorem prism_arrow_ext {x y : (Site P X)ᵒᵖ} {a b : x ⟶ y}
    (h : (deltaRings P X).map a = (deltaRings P X).map b) : a = b := by
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  apply ULift.ext
  refine Functor.Elements.hom_ext (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
    (Prism.Hom.ext (RingHom.ext fun z => ?_))))
  exact ConcreteCategory.congr_hom h z

private theorem root_congr {F H : (Site P Y)ᵒᵖ ⥤ (Site P X)ᵒᵖ} (e : F = H)
    {x : (Site P X)ᵒᵖ} {y : (Site P Y)ᵒᵖ} (a : x ⟶ F.obj y) (b : x ⟶ H.obj y)
    (h : (deltaRings P X).map a ≫ eqToHom
      (congrArg (fun K => (deltaRings P X).obj (K.obj y)) e) = (deltaRings P X).map b) :
    rootChange F a = rootChange H b := by
  subst H
  rw [eqToHom_refl, Category.comp_id] at h
  exact congrArg (rootChange F) (prism_arrow_ext h)

variable {x : (Site P X)ᵒᵖ} {y : (Site P Y)ᵒᵖ} {z : (Site P Z)ᵒᵖ}

theorem rootRestriction_id (f : X ⟶ X) (hf : f = 𝟙 X)
    (a : x ⟶ (siteMap f).op.obj x)
    (ha : (deltaRings P X).map a = 𝟙 ((deltaRings P X).obj x)) :
    rootChange (siteMap f).op a = 𝟭 _ := by
  have e : (siteMap f).op = 𝟭 (Site P X)ᵒᵖ :=
    congrArg Functor.op ((congrArg siteMap hf).trans (siteMap_id X))
  refine (root_congr e (y := x) a (𝟙 x) ?_).trans (rooted_id x)
  exact (Category.comp_id _).trans (ha.trans ((deltaRings P X).map_id _).symm)

theorem rootRestriction_comp (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (hk : k = g ≫ f)
    (a : x ⟶ (siteMap f).op.obj y) (b : y ⟶ (siteMap g).op.obj z) (c : x ⟶ (siteMap k).op.obj z)
    (hc : (deltaRings P X).map c = (deltaRings P X).map a ≫ (deltaRings P Y).map b) :
    rootChange (siteMap k).op c = rootChange (siteMap g).op b ⋙ rootChange (siteMap f).op a := by
  have e : (siteMap k).op = (siteMap g).op ⋙ (siteMap f).op :=
    congrArg Functor.op ((congrArg siteMap hk).trans (siteMap_comp g f))
  refine (root_congr e (y := z) c (a ≫ (siteMap f).op.map b) ?_).trans
    (rooted_comp (siteMap f).op (siteMap g).op a b)
  exact (Category.comp_id _).trans (hc.trans ((deltaRings P X).map_comp a
    ((siteMap f).op.map b)).symm)

end Masullo.ADIV.PrimeComparison.MarkedDescent
