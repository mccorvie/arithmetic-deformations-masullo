module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePoint

/-!
# The arity-one map at every label

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the two strict maps
to alternating cochains after evaluation, then cancel the arity-one
map by its quasi-isomorphism property.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "B" => QBase.period c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor (Ainf c) : M ⥤ N)
local notation "T" => Functor.mapHomologicalComplex U (ComplexShape.up ℤ)
local notation "QF" => qLowerComplex B

section

private theorem cancelLast {C : Type*} [Category* C] {a b d e : C}
    (x : a ⟶ b) (y : b ⟶ d) (i : e ≅ d) : (x ≫ y ≫ i.inv) ≫ i.hom = x ≫ y := by
  rw [Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]

private theorem liftSquare {C E : Type*} [Category* C] [Category* E] {L R : C ⥤ E} (t : L ≅ R)
    {a b d : C} {z : E} (u : z ⟶ L.obj a) (f : a ⟶ d) (g : b ⟶ d)
    (x : L.obj a ⟶ L.obj b) (h : x ≫ L.map g = L.map f) :
    (u ≫ t.hom.app a) ≫ R.map f = (u ≫ x ≫ t.hom.app b) ≫ R.map g := by
  rw [Category.assoc, Category.assoc, Category.assoc, ← t.hom.naturality,
    ← t.hom.naturality, ← Category.assoc x, h]

end

namespace Frames

variable {I : Type} [SmallCategory I] (P : Frames I)

/-- The map to arity one through the alternating cochains. -/
@[expose] def coherentPoint :
    Q.obj (collectQ.obj (P.rings ⋙ QF)) ≅ (realize c).obj (P.complexes c) :=
  P.coherentNormalized c ≪≫
    @asIso _ _ _ _ _ (realize_inverts c (P.fromNormalized c) (P.fromNormalized_quasiIso c)) ≪≫
      (@asIso _ _ _ _ _ (realize_inverts c (P.toAlternating c) (P.toAlternating_quasiIso c))).symm

theorem pointSquare (i : I) :
    (P.pointNormalized c).hom.app i ≫ Q.map ((T).map ((P.fromNormalized c).app i)) =
      (P.pointMap c).hom.app i ≫ Q.map ((T).map ((P.toAlternating c).app i)) := by
  let Z := (P.nerves c).obj i
  let v := (qLowerComplexIso B).hom.app (P.rings.obj i)
  let u := (P.pointRestriction c).hom.app i
  let w := (normalizationLimitIso (Ainf c)).inv.app Z
  have h := liftSquare (Functor.mapDerivedCategoryFactors U) w ((P.fromNormalized c).app i)
    ((P.toAlternating c).app i) ((P.mark c).hom.app i) (P.mark_factorization c i)
  exact (Category.assoc v _ _).trans ((congrArg (v ≫ ·) ((Category.assoc u _ _).trans
    ((congrArg (u ≫ ·) h).trans (Category.assoc u _ _).symm))).trans (Category.assoc v _ _).symm)

theorem coherentPoint_evaluates : Evaluates (P.coherentPoint c).hom (P.pointMap c).hom := by
  let a := Functor.whiskerRight (P.toAlternating c) T
  let b := Functor.whiskerRight (P.fromNormalized c) T
  have g : (P.coherentPoint c).hom ≫ Q.map (collectQ.map a) =
      (P.coherentNormalized c).hom ≫ Q.map (collectQ.map b) := by
    let e := @asIso _ _ _ _ _ (realize_inverts c (P.toAlternating c) (P.toAlternating_quasiIso c))
    change ((P.coherentNormalized c).hom ≫ Q.map (collectQ.map b) ≫ e.inv) ≫ e.hom = _
    exact cancelLast (P.coherentNormalized c).hom (Q.map (collectQ.map b)) e
  intro i
  have h := Evaluates.comp (P.normalized_evaluates c) (Evaluates.strict b) i
  erw [← g, Functor.map_comp, Category.assoc, Evaluates.strict a i] at h
  have hi : IsIso (Q.map (a.app i)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr ((collectQ_isIso_iff a).mp
      (realize_inverts c (P.toAlternating c) (P.toAlternating_quasiIso c)) i)
  apply (cancel_mono (Q.map (a.app i))).mp
  erw [Category.assoc, Category.assoc]
  exact h.trans (congrArg (_ ≫ ·) (P.pointSquare c i))

end Frames

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
