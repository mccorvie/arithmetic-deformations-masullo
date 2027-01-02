module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Sheafification

/-!
# Pasting changes of exact functors on diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. The equality of the strict maps before deriving passes to the entire diagram via the compatibility of the localization factors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


variable {A B C E : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} E]
  [Abelian A] [Abelian B] [Abelian C] [Abelian E]
  (P : A ⥤ B) (R : B ⥤ C) (S : A ⥤ C) (V : C ⥤ E) (G : B ⥤ E) (W : A ⥤ E)
  [P.Additive] [R.Additive] [S.Additive] [V.Additive] [G.Additive] [W.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteLimits R] [PreservesFiniteLimits S]
  [PreservesFiniteLimits V] [PreservesFiniteLimits G] [PreservesFiniteLimits W]
  [PreservesFiniteColimits P] [PreservesFiniteColimits R] [PreservesFiniteColimits S]
  [PreservesFiniteColimits V] [PreservesFiniteColimits G] [PreservesFiniteColimits W]

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

theorem forward_transfer (s : S ⟶ P ⋙ R) (a : R ⋙ V ⟶ G) (b : P ⋙ G ⟶ W) (c : S ⋙ V ⟶ W)
    (eq : ∀ X, V.map (s.app X) ≫ a.app (P.obj X) ≫ b.app X = c.app X)
    (X : DerivedCategory A) :
    (D V).map ((exactTransfer P R S s).app X) ≫
        (forward R V G a).app ((D P).obj X) ≫ (forward P G W b).app X =
      (forward S V W c).app X := by
  have h := ((represents_exactTransfer P R S s).whiskerRight (φ V)).comp
    ((represents_associator (φ P) (φ R) (φ V)).comp
      ((Represents.whiskerLeft (φ P) (forward_represents R V G a)).comp
        (forward_represents P G W b)))
  have e := Represents.ext h (s := _) (by
    apply (forward_represents S V W c).congr
    apply NatTrans.ext
    funext K
    apply HomologicalComplex.Hom.ext
    funext n
    change 𝟙 _ ≫ c.app (K.X n) =
      V.map (s.app (K.X n) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (𝟙 _ ≫ a.app (P.obj (K.X n))) ≫ 𝟙 _ ≫ b.app (K.X n)
    rw [Category.comp_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.id_comp, eq] : Represents _ _ (forward S V W c) _)
  have z := NatTrans.congr_app e X
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] using z

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
