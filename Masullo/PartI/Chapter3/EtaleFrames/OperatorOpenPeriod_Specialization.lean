module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenPeriod_Inverse

/-!
# Restricting the specialized complex and its décalage

Paper: Complete I.3.5.3.1, pp. 102–103. A square of functors of sites which commutes up to isomorphism suffices on the underlying presheaves of derived sections. The comparison of coefficients is required on the chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace OpenRows


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck


variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (L : B ⥤ C)

    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {A : Type 1} [CommRing A]
    {C' B' : Type 1} [Category.{0} C'] [Category.{0} B'] (M : B' ⥤ C')
    (J' : GrothendieckTopology C') (K' : GrothendieckTopology B')
    (u : C ⥤ C') [u.IsContinuous J J'] [RepresentablyFlat u]
    (v : B ⥤ B') [v.IsContinuous K K'] [RepresentablyFlat v]
local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ V) u
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "T" N:max => totalRightDerived (sheafToPresheaf N V)

/-- Interchange restriction along an open and the presheaves of derived sections of a pushforward. -/
def sectionComparison (i : L ⋙ u ≅ v ⋙ M)
    {P : DerivedCategory (Sheaf J' (ModuleCat.{1} A))}
    {Q : DerivedCategory (Sheaf K' (ModuleCat.{1} A))}
    (e : (D (ρ M.op)).obj ((T J').obj P) ≅ (T K').obj Q) :
    (D (ρ L.op)).obj ((T J).obj ((derivedPush J J' A u).obj P)) ≅
      (T K).obj ((derivedPush K K' A v).obj Q) := by
  let j : ρ u.op ⋙ ρ L.op ≅ ρ M.op ⋙ ρ v.op :=
    (Functor.whiskeringLeft _ _ V).mapIso (NatIso.op i.symm)
  exact (D (ρ L.op)).mapIso ((sectionsReindex J J' A u).app P) ≪≫
    (Functor.mapDerivedCategoryCompIso (ρ u.op) (ρ L.op) ≪≫ derivedIso j ≪≫
      (Functor.mapDerivedCategoryCompIso (ρ M.op) (ρ v.op)).symm).app ((T J').obj P) ≪≫
    (D (ρ v.op)).mapIso e ≪≫ ((sectionsReindex K K' A v).app Q).symm

/-- Restriction along a functor commutes with the presheaf décalage. -/
def etaComparison (x : A) {P : DerivedCategory (Cᵒᵖ ⥤ V)}
    {Q : DerivedCategory (Bᵒᵖ ⥤ V)}
    (e : (D (ρ L.op)).obj P ≅ Q) :
    (D (ρ L.op)).obj ((presheafEta C A x).obj P) ≅ (presheafEta B A x).obj Q :=
  (presheafEtaReindex A x L).symm.app P ≪≫ (presheafEta B A x).mapIso e

end OpenRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
