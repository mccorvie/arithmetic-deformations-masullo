module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRows

/-!
# Strict representatives on the entire diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Select the ambient columns associated to a diagram
of marked factors and compare the resulting complexes with the raised cochains.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple AtlasOpens PointwiseEta
attribute [local instance] uliftCategory
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S : Space c} {s : I ⥤ Factor} {t : J ⥤ Factor}
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)

namespace Family
variable {c} (A : Family c R s)

open Masullo.Complete.EInfinity
open AlgebraicTopology
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ V) v
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "M" U:max => siteAinfModules c U
/-- Selected cochains on the presheaf of Witt vectors. -/
@[expose] def raw : DerivedCategory (I ⥤ V) :=
  pickedCochains c R (choose I) A.nerves
/-- Strict representatives of the selected ambient cochains. -/
@[expose] def rawPresentation :
    Q.obj (collectQ.obj (ambientComplexes A)) ≅ raw A :=
  selectedRows (choose I) (M R) (A.nerves)

variable {A} {B : Family c S t} (w : Change A B)

/-- The cochain map induced by restriction and the change of coefficients. -/
@[expose] def rawChange : (D (ρ w.index)).obj A.raw ⟶ B.raw :=
  sourceRestriction (parent w) (choose I) w.index (choose J) (rowIndex w)
    (M R) A.nerves ≫ pickedChange c w.site (choose J) (changeNerves w)

theorem rawPresentation_change :
    strictArrow w.index (ambientArrow w) ≫ (rawPresentation B).hom =
      (D (ρ w.index)).map (rawPresentation A).hom ≫ rawChange w := by
  have e := selectedSite_change (parent w) (choose I) w.index (choose J)
    (rowIndex w) (M R) (M S) (A.nerves) (B.nerves) _ (siteWittBase c w.site)
    (changeNerves w) (ambientRowsChange w) (fun _ => rfl)
  exact e

variable (c s) in
/-- The strict raised diagram before applying décalage. -/
@[expose] def raised : DerivedCategory (I ⥤ V) :=
  Q.obj (collectQ.obj (s ⋙ raisedFactors c))

/-- The chosen map of factors with the Kummer coefficients. -/
@[expose] def raisedChange : (D (ρ w.index)).obj (raised c s) ⟶ raised c t :=
  strictArrow w.index (T := s ⋙ raisedFactors c) (X := t ⋙ raisedFactors c)
    (Functor.whiskerRight w.selection (raisedFactors c))

variable (A) in
/-- The comparison with the ambient presheaf cochains on all tuples at once. -/
@[expose] def raisedToRaw (h : ∀ T, Marked.CoverCriterion c T) :
    raised c s ≅ raw A :=
  (Q.mapIso (collectQ.mapIso (strictRows A h))).symm ≪≫ rawPresentation A

section

private theorem both {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) {a b c : C} {d e f : B}
    (i : a ≅ b) (j : a ≅ c) (k : d ≅ e) (l : d ≅ f)
    {u : F.obj a ⟶ d} {v : F.obj b ⟶ e} {w : F.obj c ⟶ f}
    (h : u ≫ k.hom = F.map i.hom ≫ v) (g : u ≫ l.hom = F.map j.hom ≫ w) :
    v ≫ (k.symm ≪≫ l).hom = F.map (i.symm ≪≫ j).hom ≫ w := by
  rw [← cancel_epi (F.map i.hom), ← Category.assoc, ← h, Category.assoc]
  change u ≫ k.hom ≫ k.inv ≫ l.hom = _ ≫ F.map (i.inv ≫ j.hom) ≫ w
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc, g]

end

theorem raisedToRaw_change (h : ∀ T, Marked.CoverCriterion c T) :
    raisedChange w ≫ (raisedToRaw B h).hom =
      (D (ρ w.index)).map (raisedToRaw A h).hom ≫ rawChange w :=
  both (D (ρ w.index)) (Q.mapIso (collectQ.mapIso (strictRows A h))) (rawPresentation A)
    (Q.mapIso (collectQ.mapIso (strictRows B h))) (rawPresentation B)
    (strictArrow_square w.index (strictRows A h).hom (strictRows B h).hom
      (ambientArrow w) (Functor.whiskerRight w.selection (raisedFactors c))
      (strictRows_change w h))
    (rawPresentation_change w)

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
