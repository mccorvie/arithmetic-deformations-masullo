module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalMarkings
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSpan
import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalTransfer

/-!
# Coherent algebra equivalences for both period maps

Paper: Complete I.3.5.3.1, pp. 102–103. Use the same triangle to
identify the two arrows individually and their composite.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Masullo.Complete.EInfinity
open Masullo.ADII.Higher SSet AlgebraRoof.Family CechLimit OperatorDescent
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "readM" => Marked.readModules c
local notation "mark" h:max => AtlasOpens.targetMarking c h

local notation "P" => Atlas.projection
local notation "L" => ULiftHom.down

open OperatorSingleton Strings SSet.HomotopyCategory

/-- Read the underlying module map of a coherent algebra edge on smooth rings. -/
@[expose] def periodModules {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (i : Edge pt(U) pt(V)) :
    read U ⋙ (readM) ⟶ read V ⋙ (readM) :=
  Functor.whiskerRight (readMap i) (readM)

theorem periodModules_iso {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (i : Edge pt(U) pt(V))
    (hi : i.IsEquivalence) : IsIso (periodModules c i) := by
  have := readMap_iso i hi
  exact (Functor.isoWhiskerRight (asIso (readMap i)) (readM)).isIso_hom

theorem periodModules_triangle (t : Ex)
    {U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
    (h : Rows.Joint t i j) :
    periodModules c i ≫ smoothComparison c t = periodModules c j := by
  have := (D₀).property
  have hw := Rows.read_triangle i t.descent.arrow j (Rows.joint_faces t h).1
  exact (Functor.whiskerRight_comp _ _ (readM)).symm.trans
    (congrArg (Functor.whiskerRight · (readM)) hw)

/-- The three algebraic edges on smooth rings and the equivalence with the
triangle of totalizations before descent. -/
theorem period_triangle (h : ∀ X, Marked.CoverCriterion c X) :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source))
      (j : Edge pt(U) pt(t.descent.target)),
      Rows.Joint t i j ∧ i.IsEquivalence ∧ j.IsEquivalence := by
  obtain ⟨t, _, _, _⟩ := global_algebra_lift c h
  exact Rows.joint_realization t Atlas.contractions Atlas.hits
    (independent_of_cover c) (good_envelope c) (good_witt c h)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Functorial algebra equivalences
realizing the two named period arrows. The vertices are the descents of the
common preimage, the envelopes and the divided Witt cochains respectively.
The three module markings have prescribed restrictions to the atlas. -/
theorem period_algebra_comparisons (h : ∀ X, Marked.CoverCriterion c X) :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
      (e : Arrow.mk (strictComparison c) ≅
        Arrow.mk (Functor.whiskerLeft P (smoothComparison c t)))
      (o : commonTotal c ≅ P ⋙ read U ⋙ (readM))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (readM))
      (y : L ⋙ taylorOverPeriod c ≅ read t.descent.source ⋙ (readM))
      (z : read t.descent.target ⋙ (readM) ≅ L ⋙ F₀),
      Rows.Joint t i j ∧ i.IsEquivalence ∧ t.descent.arrow.IsEquivalence ∧ j.IsEquivalence ∧
      homMk i ≫ homMk t.descent.arrow = homMk j ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c i) =
        (envelopeInclusion c).hom ≫ e.hom.left ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c j) = wittEvaluation c ≫ e.hom.right ∧
      Functor.whiskerLeft P x.hom = (habiroMarking c).hom ≫ o.hom ∧
      Functor.whiskerLeft P y.hom = (taylorMarking c).hom ≫ e.hom.left ∧
      Functor.whiskerLeft P z.hom = e.inv.right ≫ (mark h).hom ∧
      x.hom ≫ periodModules c i = Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom ∧
      y.hom ≫ smoothComparison c t ≫ z.hom = Functor.whiskerLeft L (secondPeriod c h).hom ∧
      x.hom ≫ periodModules c j ≫ z.hom = Functor.whiskerLeft L (habiroPeriod c h).hom := by
  obtain ⟨t, U, i, j, w, hi, hj⟩ := period_triangle c h
  obtain ⟨e⟩ := smooth_square c t
  obtain ⟨o, x, y, z, ho, hjw, hx, hy, hz, hf, hg, hk⟩ :=
    Union.transfer_triangle P Atlas.reachable Atlas.addition
      (Functor.whiskerLeft L (firstComparison c).hom)
      (Functor.whiskerLeft L (secondPeriod c h).hom)
      (periodModules c i) (smoothComparison c t) (periodModules c j)
      (periodModules_iso c i hi) (periodModules_triangle c t i j w)
      (envelopeInclusion c) (strictComparison c) (wittEvaluation c) (inclusion_comparison c)
      (habiroMarking c) (taylorMarking c) (mark h)
      (firstPeriod_atlas c) (taylorMarking_comparison c h) e
  exact ⟨t, U, i, j, e, o, x, y, z, w, hi, t.descent.invertible, hj,
    (Rows.joint_faces t w).1, ho, hjw, hx, hy, hz, hf, hg, hk⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
