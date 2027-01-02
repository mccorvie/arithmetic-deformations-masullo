module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Marking
import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalTransfer

/-!
# The integral triangle with its Taylor unit

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the augmented presentation
when descending the three markings and comparing the named maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open Principal Principal.Tuple Masullo.ADII.Scholze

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

local notation "H₀" => Marked.coverCriterion c

open ToricNerve.BlockEvaluation
attribute [local instance] blockEvalNonunit blockEvalComplete

local notation "b" => ![(p.val : Ainf c), xi p.val c.C c.ε c.roots]

section

variable {C : Type*} [Category* C] {X Y Z A B : C}

private theorem pin_left (f : Y ⟶ Z) (g : A ⟶ B)
    (hf : IsIso f) (hg : IsIso g) (l : X ≅ Y) (r : X ≅ A) :
    ∃ e : Arrow.mk f ≅ Arrow.mk g, r.hom = l.hom ≫ e.hom.left := by
  let a := l.symm ≪≫ r
  let d := (asIso f).symm ≪≫ a ≪≫ asIso g
  have h : a.hom ≫ g = f ≫ d.hom := by
    change _ = f ≫ inv f ≫ a.hom ≫ g
    rw [IsIso.hom_inv_id_assoc]
  refine ⟨Arrow.isoMk' _ _ a d h, ?_⟩
  change r.hom = l.hom ≫ l.inv ≫ r.hom
  rw [Iso.hom_inv_id_assoc]

end

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The two module comparisons
and their composite lift together to equivalences of derived commutative
algebras on smooth rings. The restrictions along the atlas projection are
the given envelope and Witt evaluations. -/
theorem pinned_triangle :
    ∃ (t : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target))
      (a : Edge pt(ordinarySmooth c) pt(t.descent.source))
      (e : Arrow.mk (strictComparison c) ≅
        Arrow.mk (Functor.whiskerLeft P (smoothComparison c t)))
      (o : commonTotal c ≅ P ⋙ read U ⋙ (readM))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (readM))
      (y : L ⋙ taylorOverPeriod c ≅ read t.descent.source ⋙ (readM))
      (z : read t.descent.target ⋙ (readM) ≅ L ⋙ F₀),
      Geometric c t a ∧ Completes b a ∧ OnUnit c y a ∧
      Augmented c t ∧ Rows.Joint t i j ∧ i.IsEquivalence ∧ t.descent.arrow.IsEquivalence ∧ j.IsEquivalence ∧
      homMk i ≫ homMk t.descent.arrow = homMk j ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c i) =
        (envelopeInclusion c).hom ≫ e.hom.left ∧
      o.hom ≫ Functor.whiskerLeft P (periodModules c j) = Tuple.wittEvaluation c ≫ e.hom.right ∧
      Functor.whiskerLeft P x.hom = (habiroMarking c).hom ≫ o.hom ∧
      Functor.whiskerLeft P y.hom = (taylorMarking c).hom ≫ e.hom.left ∧
      Functor.whiskerLeft P z.hom = e.inv.right ≫ (mark H₀).hom ∧
      x.hom ≫ periodModules c i = Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom ∧
      y.hom ≫ smoothComparison c t ≫ z.hom = Functor.whiskerLeft L (taylorToAOmega c).hom ∧
      x.hom ≫ periodModules c j ≫ z.hom = Functor.whiskerLeft L (habiroToAOmega c).hom := by
  obtain ⟨t, U, i, j, g, w, hi, hj⟩ := joint_augmented c
  obtain ⟨a, v, ha, hv, hu⟩ := Augmented.marked c g
  have hm : IsIso (smoothComparison c t) := periodModules_iso c _ t.descent.invertible
  obtain ⟨e, he⟩ := pin_left (strictComparison c) (Functor.whiskerLeft P (smoothComparison c t))
    (strictComparison_iso c H₀) (Functor.isoWhiskerLeft P (asIso (smoothComparison c t))).isIso_hom
    (taylorMarking c) (Functor.isoWhiskerLeft P v)
  obtain ⟨o, x, y, z, ho, hjw, hx, hy, hz, hf, hg, hk⟩ :=
    Union.transfer_triangle P Atlas.reachable Atlas.addition
      (Functor.whiskerLeft L (firstComparison c).hom)
      (Functor.whiskerLeft L (taylorToAOmega c).hom)
      (periodModules c i) (smoothComparison c t) (periodModules c j)
      (periodModules_iso c i hi) (periodModules_triangle c t i j w)
      (envelopeInclusion c) (strictComparison c) (Tuple.wittEvaluation c) (inclusion_comparison c)
      (habiroMarking c) (taylorMarking c) (mark H₀)
      (firstPeriod_atlas c) (taylorMarking_comparison c H₀) e
  have h : y = v := Iso.ext (Union.nat_eq P Atlas.reachable (hy.trans he.symm))
  have hw : OnUnit c y a := h.symm ▸ hu
  exact ⟨t, U, i, j, a, e, o, x, y, z, ha, hv, hw, g, w, hi, t.descent.invertible, hj,
    (Rows.joint_faces t w).1, ho, hjw, hx, hy, hz, hf, hg, hk⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
