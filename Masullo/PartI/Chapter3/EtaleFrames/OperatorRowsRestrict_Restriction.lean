module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsRestrict_Paste
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsWitt_Naturality

/-!
# Restriction to an isomorphic diagram

Paper: Complete I.3.5.3.1, pp. 102–103. A natural isomorphism between the ordinary diagrams gives the
comparison of the two derived restrictions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open ProperPullback PrincipalOpens

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
    [Abelian X] [Abelian Y] [Abelian Z] (F : X ⥤ Y) (G : Y ⥤ Z) (H : X ⥤ Z)
    [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits H]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits H]

theorem forward_eq (t : F ⋙ G ⟶ H) :
    forward F G H t =
      (Functor.mapDerivedCategoryCompIso F G).hom ≫ NatTrans.mapDerivedCategory t := by
  unfold forward
  refine congrArg (_ ≫ ·) ?_
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso X (.up ℤ))
  intro K
  rw [derivedNatTrans_app_Q, NatTrans.mapDerivedCategory_app_Q_obj]

theorem forward_isIso (t : F ⋙ G ⟶ H) [IsIso t] : IsIso (forward F G H t) := by
  rw [forward_eq]
  have h : IsIso (NatTrans.mapDerivedCategory t) := (derivedIso (asIso t)).isIso_hom
  infer_instance

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
