module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Limits
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyAlike

/-!
# Scalar extension of families of limits

Paper: Complete I.1.6.4.3, p. 46. Keep a parameter category in the
levelwise comparison. The preservation criterion is still pointwise,
while the induced edge lives in the functor quasicategory.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory SSet SSet.HomotopyCategory TauCeti
open MonoidalCategory MonoidalClosed CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory

variable {T : Type 1} [Category.{0} T]
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

section Product
variable {J D E : Type 1} [Category.{0} J] [Category.{0} D] [Category.{0} E]
  {X : SSet.{1}} {P : T ⥤ J ⥤ D} {Q : T ⥤ J ⥤ E} {f : nerve D ⟶ X} {g : nerve E ⟶ X}

/-- Pair of composable strings as a string of pairs. -/
@[expose] def combine (T J : Type 1) [Category.{0} T] [Category.{0} J] :
    nerve T ⊗ nerve J ⟶ nerve (T × J) where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

theorem curry_pair (P : T ⥤ J ⥤ D) (f : nerve D ⟶ X) :
    (ihomCurry (nerve T) (nerve J) X).app _
      (((pre (combine T J)).app X).app _ pt(nerveMap (Functor.uncurry.obj P) ≫ f)) =
    pt(families P f) := by
  rw [pre_app_app_ihomObj₀Equiv_symm, currying_vertex]
  rfl

/-- Currying the specified level edge, including its higher simplices. -/
@[expose] def familyEdge
    (b : Edge pt(nerveMap (Functor.uncurry.obj P) ≫ f) pt(nerveMap (Functor.uncurry.obj Q) ≫ g)) :
    Edge pt(families P f) pt(families Q g) :=
  (b.map ((pre (combine T J)).app X ≫ ihomCurry (nerve T) (nerve J) X)).ofEq
    (curry_pair P f) (curry_pair Q g)

theorem familyEdge_equiv
    (b : Edge pt(nerveMap (Functor.uncurry.obj P) ≫ f) pt(nerveMap (Functor.uncurry.obj Q) ≫ g))
    (h : b.IsEquivalence) : (familyEdge b).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr (h.map _)

end Product

section Algebra
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
  {P : T ⥤ SimplexCategory ⥤ CommAlgCat.{0} R} {Q : T ⥤ SimplexCategory ⥤ CommAlgCat.{0} S}
  (L : TotalFamily (R := CommRingCat.of R) P) (M : TotalFamily (R := CommRingCat.of S) Q)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve J
local notation "A" R:max => TotalLoc.derivedAlgebras R
local notation "ex" => extend φ
local notation "Z" => Functor.uncurry.obj (levels (R := CommRingCat.of R) P)
local notation "W" => Functor.uncurry.obj (levels (R := CommRingCat.of S) Q)
local notation "left" => TotalFamily.cone L ≫ CategoryTheory.Functor.map (ihom (nerve T)) (ex)
local notation "right" => TotalFamily.cone M
local notation "src" => nerveMap (Z) ≫ toCAlg (CommRingCat.of R) ≫ ex
local notation "tgt" => nerveMap (W) ≫ toCAlg (CommRingCat.of S)

/-- Extension at every parameter preserves this family of limits. -/
theorem family_limit
    (h : ∀ t, IsLimitCone ((L.cone ≫ evalAt (nerveEquiv.symm t) _) ≫ ex)) :
    IsLimitCone (left) := by
  have := (A S).property
  exact isLimitCone_map h

private theorem point_family {X : SSet.{1}} (c : join Δ[0] K ⟶ (ihom (nerve T)).obj X) :
    c.app _ (joinApex K) = pt(apexFunctor c) :=
  (SSet.yonedaEquiv_comp _ c).symm.trans (apexFunctor_symm c).symm

/-- Compare any two total families by the specified arrow of level diagrams.
The witness includes the extension of its curried edge to the full cone. -/
theorem family_compare
    (h : ∀ t, IsLimitCone ((L.cone ≫ evalAt (nerveEquiv.symm t) _) ≫ ex))
    (b : Edge pt(src) pt(tgt)) (hb : b.IsEquivalence) :
    ∃ a : Edge pt(L.functor ≫ ex) pt(M.functor), a.IsEquivalence ∧
      ∃ (v : Edge pt(join.inr _ _ ≫ left) pt(join.inr _ _ ≫ right))
        (e : Edge ((left).app _ (joinApex K)) ((right).app _ (joinApex K))),
        v.edge = (familyEdge b).edge ∧ e.edge = a.edge ∧ Induced (left) (right) v e := by
  have := (A S).property
  let v := (familyEdge b).ofEq
    (congrArg (ihomObj₀Equiv _ _).symm (over_map L.over (ex)).symm)
    (congrArg (ihomObj₀Equiv _ _).symm M.over.symm)
  have hv : v.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).mpr (familyEdge_equiv b hb)
  obtain ⟨e, he, hi, _⟩ := compare_limits (family_limit φ L h) M.isLimit v hv
  have hc : (left).app _ (joinApex K) = pt(L.functor ≫ ex) :=
    (point_family (left)).trans (congrArg (ihomObj₀Equiv _ _).symm (apexFunctor_map _ _))
  exact ⟨e.ofEq hc (point_family M.cone), (Edge.isEquivalence_ofEq_iff _ _).mpr he,
    v, e, rfl, rfl, hi⟩

end Algebra

end Masullo.Complete.EInfinity.AlgebraScalar
