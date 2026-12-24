module

import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Mixed_Imports
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Crystals
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed
public import Masullo.PartI.Chapter3.FrameChange.SiteEquivalence

/-!
# Evaluated connections on the Chatzistamatiou site

Start with the actual fixed-list evaluation of a completed crystal and
the comparison of the two systems of chart rings. An association on
one side gives an association on the other with the same lift and
the same crystal on tests. The overlap calculation allows unrelated
choices of the mixed envelope.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Opposite ModuleCat
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.Crystals Masullo.Complete.Crystals.ListDescent
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Scholze.PComplete Masullo.ADII.Scholze.PComplete.Ch
open MixedTest MixedFrameJets

variable {R : Type} [CommRing R] {d e : ℕ} {p : Nat.Primes}

section Association
variable {F : ZFrame d R} {X Y : QObj F}

@[expose] def qModuleIso (i : Y ≅ X) : Y.M ≅ X.M where
  hom := ofHom i.hom.f
  inv := ofHom i.inv.f
  hom_inv_id := by
    apply ModuleCat.hom_ext
    exact (QObj.comp_f i.hom i.inv).symm.trans
      ((congrArg QObj.Hom.f i.hom_inv_id).trans (QObj.id_f _))
  inv_hom_id := by
    apply ModuleCat.hom_ext
    exact (QObj.comp_f i.inv i.hom).symm.trans
      ((congrArg QObj.Hom.f i.inv_hom_id).trans (QObj.id_f _))

private theorem gen_map {A B : Type} [CommRing A] [CommRing B]
    (a : A →+* B) {M N : ModuleCat.{0} A} (f : M ⟶ N) (v : M) :
    (extendScalars a).map f (gen a M v) = gen a N (f v) :=
  ConcreteCategory.congr_hom ((extendRestrictScalarsAdj.{0,0,0} a).unit.naturality f).symm v

/-- Reindex an association by a horizontal isomorphism. The operators
on the lifted crystal are unchanged. -/
@[expose] def reindexAssociation (i : Y ≅ X) (A : ChAssociated p X) : ChAssociated p Y where
  crystal := A.crystal
  source := A.source
  op := A.op
  iso := (extendScalars A.source.includeBase).mapIso (qModuleIso i) ≪≫ A.iso
  recover j v := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, gen_map]
    change A.op.D j (A.iso.hom (gen _ _ (i.hom.f v))) =
      A.iso.hom (gen _ _ (i.hom.f (Y.conn.D j v)))
    rw [A.recover, i.hom.horizontal]

end Association

local notation "RX(" U ")" => etaleRings (smoothSpec.obj (op U))

variable (F : ZFrame d R) (V : generatingSets F.toSiteFrame.R.obj)

/-- The integral connection of the completed B system, in the
coordinates of §I.3.5.6. -/
@[expose] def qEvaluationB (hV : HasCoords F.toSiteFrame V) :
    Sys RX(F.toSiteFrame.R) ⥤ QObj F :=
  evalList F.toSiteFrame.R V ⋙ (framedListEquiv F.toSiteFrame V hV).functor ⋙
    (toSiteEquiv F).inverse

/-- The corresponding evaluation starting with the F quotient system. -/
@[expose] def qEvaluationF (hV : HasCoords F.toSiteFrame V) :
    SysF RX(F.toSiteFrame.R) ⥤ QObj F :=
  nativeList F.toSiteFrame.R V ⋙ (nativeFrameEquiv F.toSiteFrame V hV).functor ⋙ (toSiteEquiv F).inverse

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. The integral change
is horizontal and natural on the completed crystals. -/
def qEvaluationChange (hV : HasCoords F.toSiteFrame V) :
    (completedCrystalChange RX(F.toSiteFrame.R)).functor ⋙ qEvaluationF F V hV ≅
      qEvaluationB F V hV :=
  Functor.isoWhiskerRight (nativeFrame_evaluation F.toSiteFrame V hV) (toSiteEquiv F).inverse

section Mixed
variable {G : ZFrame e R}
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. An associated crystal
for the B evaluation recovers the F connection on generators under
the actual integral change of evaluation. -/
@[expose] def associatedF (hV : HasCoords F.toSiteFrame V) (M : Sys RX(F.toSiteFrame.R))
    (A : ChAssociated p ((qEvaluationB F V hV).obj M)) :
    ChAssociated p ((qEvaluationF F V hV).obj
      ((completedCrystalChange RX(F.toSiteFrame.R)).functor.obj M)) :=
  reindexAssociation ((qEvaluationChange F V hV).app M) A

private theorem mixed_independent {X : QObj F} (A : ChAssociated p X) (b : Lift p G)
    (P Q : ChMixed A.source b) (m : ℕ) (hm : 1 ≤ m) :
    (chComparison A.crystal P m hm).hom = (chComparison A.crystal Q m hm).hom := by
  let T := chosenMixed b b
  apply (cancel_epi (chComparison A.crystal T m hm).hom).mp
  exact (chComparison_mul A P T P m hm).trans (chComparison_mul A Q T P m hm).symm

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. After reindexing the
association, even independent choices of overlap yield the same mixed
comparison, and the triple comparison agrees with the B one. -/
theorem mixedEvaluation_change (hV : HasCoords F.toSiteFrame V) (M : Sys RX(F.toSiteFrame.R))
    (A : ChAssociated p ((qEvaluationB F V hV).obj M)) (b : Lift p G)
    (P Q : ChMixed A.source b) (m : ℕ) (hm : 1 ≤ m) :
    let C := (associatedF F V hV M A).crystal
    (chComparison C Q m hm).hom = (chComparison A.crystal P m hm).hom ∧
    ∀ {k : ℕ} {H : ZFrame k R} (c : Lift p H) (T : ChMixed b c) (W : ChMixed A.source c),
      (chComparison C T m hm).hom ≫ (chComparison C Q m hm).hom =
        (chComparison A.crystal W m hm).hom :=
  ⟨mixed_independent F A b Q P m hm, fun _ T W => chComparison_mul A Q T W m hm⟩

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The same integral
horizontal isomorphism induces both rational mixed comparisons. -/
theorem mixedEvaluation_integral (hV : HasCoords F.toSiteFrame V) (M : Sys RX(F.toSiteFrame.R))
    (A : ChAssociated p ((qEvaluationB F V hV).obj M)) (b : Lift p G)
    (P Q : ChMixed A.source b) (m : ℕ) (hm : 1 ≤ m) (hp : m + 1 < p.val) :
    let C := (associatedF F V hV M A).crystal
    ∃ f : (extendScalars ι(b,m)).obj (chValue A.crystal b.chTest) ≅
        (extendScalars ι(A.source,m)).obj (chValue A.crystal A.source.chTest),
      ChHorizontal A.crystal A.source b m ι(A.source,m) ι(b,m) f.hom ∧
      ∀ v, (chComparison A.crystal P m hm).hom
        (changeScalars (diagonalInclusion p.val R m) (reduce_inclusion b m) _ v) =
        changeScalars (diagonalInclusion p.val R m) (reduce_inclusion A.source m) _ (f.hom v) ∧
        (chComparison C Q m hm).hom
        (changeScalars (diagonalInclusion p.val R m) (reduce_inclusion b m) _ v) =
        changeScalars (diagonalInclusion p.val R m) (reduce_inclusion A.source m) _ (f.hom v) := by
  intro C
  obtain ⟨f, hf, hw⟩ := chComparison_integral A P m hm hp
  exact ⟨f, hf, fun v => ⟨hw v, (ConcreteCategory.congr_hom
    (mixed_independent F A b Q P m hm) _).trans (hw v)⟩⟩

end Mixed

section Integral
open QObj

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Even when the two
integral frame changes are chosen independently, there is a unique
horizontal isomorphism on evaluated objects inducing the given change
of coefficients at every open precision. -/
theorem integralFrame_change (hV : HasCoords F.toSiteFrame V) (M : Sys RX(F.toSiteFrame.R))
    {G : ZFrame e R} (P Q : CanonicalFrameChange F G) :
    let i := (qEvaluationChange F V hV).app M
    let X := (qEvaluationF F V hV).obj ((completedCrystalChange RX(F.toSiteFrame.R)).functor.obj M)
    let Y := (qEvaluationB F V hV).obj M
    ∃! j : P.equiv.functor.obj X ≅ Q.equiv.functor.obj Y, ∀ (m : ℕ) v,
      Q.precIso m Y (precOf m (j.hom.f v)) =
        precTensorMap m i.hom.f (P.precIso m X (precOf m v)) := by
  intro i X Y
  obtain ⟨a, ha, -⟩ := CanonicalFrameChange.exists_frameChange_unique P Q
  let j : P.equiv.functor.obj X ≅ Q.equiv.functor.obj Y :=
    P.equiv.functor.mapIso i ≪≫ a.app Y
  have hj (m : ℕ) (v : (P.equiv.functor.obj X).M) :
      Q.precIso m Y (precOf m (j.hom.f v)) =
        precTensorMap m i.hom.f (P.precIso m X (precOf m v)) :=
    (ha m Y ((P.equiv.functor.map i.hom).f v)).trans
      (CanonicalFrameChange.precIso_map_precOf P m i.hom v)
  refine ⟨j, hj, fun l hl => Iso.ext (hom_ext (LinearMap.ext fun v => ?_))⟩
  exact (Q.equiv.functor.obj Y).precOf_ext fun m =>
    (Q.precIso m Y).injective ((hl m v).trans (hj m v).symm)

end Integral
end Masullo.Complete.Globalisation
