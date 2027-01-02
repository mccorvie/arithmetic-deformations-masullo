module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Frames
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Unique
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Detection

/-!
# Recognition after scalar extension on the framed diagram

Paper: Complete I.3.5.3.1, p. 102. For an algebra edge induced by
the unit of the finite model, the completion equation determines the
underlying map and proves the edge is an equivalence.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)

open SSet SSet.HomotopyCategory OperatorDescent.Strings OperatorSingleton AlgebraRoof.Family
open Masullo.Foundations.ChartSite.NormalizedLimit

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "U" => Marked.readModules c
local notation "Al" => OperatorRealization.algebras RW
local notation "L" => CategoryTheory.Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor (Ainf c) : (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
variable {I : Type 1} [SmallCategory I] (P : Frames I)

/-- The coherent algebra on the given frames before collapse. -/
@[expose] def framed : nerve I ⟶ (D₀).obj :=
  nerveMap (P.algebra c) ≫ Al

/-- Read the specified normalization on the underlying modules. -/
@[expose] def frameRead :
    P.nerves c ⋙ liftNormalizedFunctor (Ainf c) ≅ read (framed c P) ⋙ U :=
  Functor.isoWhiskerLeft (P.nerves c)
    (Functor.isoWhiskerRight (OperatorOrdinal.cochainMark (Ainf c)) (L)) ≪≫
  Functor.isoWhiskerRight (eqToIso (read_pre (P.algebra c) (Al)).symm) (U)

section

private theorem cancel_marks {C : Type*} [Category* C] {a b x y : C}
    (f : a ≅ x) (g : b ≅ y) (u : a ≅ b) (v : x ⟶ y)
    (e : f.hom ≫ v ≫ g.inv = u.hom) :
    IsIso v ∧ f.hom ≫ v = u.hom ≫ g.hom := by
  have h : v = (f.symm ≪≫ u ≪≫ g).hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← e, Category.assoc,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨h.symm ▸ (f.symm ≪≫ u ≪≫ g).isIso_hom, by
    rw [← e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

end

/-- No invertibility, descent or named comparison is required of the
input edge. Its behavior on the unit suffices. -/
theorem recognize_frame {X : nerve I ⟶ (D₀).obj}
    (x : P.rings ⋙ taylorOverPeriod c ≅ read X ⋙ U)
    (e : Edge pt(X) pt(framed c P))
    (h : ∀ i, ReadsUnit c ((units c P).app i)
      (((completedStage c P).hom ≫ x.hom ≫ Functor.whiskerRight (readMap e) (U) ≫
        (frameRead c P).inv).app i)) :
    e.IsEquivalence ∧ x.hom ≫ Functor.whiskerRight (readMap e) (U) =
      (onFrames c P).hom ≫ (frameRead c P).hom := by
  have eq : x.hom ≫ Functor.whiskerRight (readMap e) (U) ≫ (frameRead c P).inv =
      (onFrames c P).hom := by
    apply (cancel_epi (completedStage c P).hom).mp
    refine NatTrans.ext (funext fun i => ?_)
    exact (ReadsUnit.unique c (normalizedUnits_spec c P i) (h i)
      ((normalizedUnits c P).app i).isIso_hom).symm
  obtain ⟨hv, he⟩ := cancel_marks x (frameRead c P) (onFrames c P)
    (Functor.whiskerRight (readMap e) (U)) eq
  exact ⟨detect_modules c e hv, he⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
