module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.PeriodEnvelopeLocal
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockSmallEnvelope

/-!
# Period blocks and a chosen family of small envelopes

Complete, Theorem I.3.5.3.1, p. 102, with BS, Remark 16.16, pp. 112–113.
The universal property of the period block identifies the comparison of
nerves for the chosen family with the comparison for the period blocks
followed by the unique map of envelopes. Hence the local comparison built
from the period blocks satisfies the restriction equation of the chosen
family. This module does not import the local comparison of that family,
so it can be used in its definition.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "b" => QBase.period c
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "P" => period p c.C c.ε c.roots

local instance envelopeSmallNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance envelopeSmallComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
  (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

local notation "t₁" => present c q A φ

section Change

variable {B : QBase p} (A : SmoothZ) (t : QPresentation B A)

private theorem coord_id (j : Fin t.n) :
    ((qTarget B).map (𝟙 A)).hom (t.coord B A j) = t.coord B A (id j) := by
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The unique map between two families of envelopes of one presentation. -/
private def familyChange (a d : SmallEnvelopes B A t) :
    @smallNerve _ _ B A t a ⟶ @smallNerve _ _ B A t d :=
  @envelopeNerveSubstitution _ _ B A A t t a d (𝟙 A) id (coord_id A t)

/-- Restriction to the small nerve does not depend on the family, up to
the unique map of envelopes. -/
private theorem smallRes_family (a d : SmallEnvelopes B A t) :
    @smallRes _ _ B A t a ≫ nerveTotalMap (familyChange A t a d) =
      @smallRes _ _ B A t d := by
  have e := @smallRes_envelopeSubstitution _ _ B A A t t a d (𝟙 A) id (coord_id A t)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact e.symm

end Change

private theorem pull_id {C : Type*} [Category* C] {F : C ⥤ Type} (a : F ⟶ F) (ha : a = 𝟙 F)
    (X : F.Elements) : F.map (𝟙 X.obj) X.val = ((NatTrans.mapElements a).obj X).val := by
  subst ha
  exact CategoryTheory.Functor.map_id_apply F _ _

private theorem pull_val {C : Type*} [Category* C] {F : C ⥤ Type} (a : F ⟶ F) (ha : a = 𝟙 F)
    (X : F.Elements) : X.val = ((NatTrans.mapElements a).obj X).val := by
  subst ha
  rfl

/-- Forgetting the points, the comparison with the chosen envelope is the
unique map of envelopes over the identity. -/
private theorem blockIso_family (m : SimplexCategory) :
    (blockIso c q A φ m).hom.hom =
      (@envelopeSubstitution _ _ b A A t₁ t₁ (periodEnvelopes c q A φ)
        (chosenSmallEnvelopes c t₁) (𝟙 A) id (coord_id A t₁) m).hom := by
  let pull := NatTrans.mapElements ((qPoints b).map (𝟙 A : A ⟶ A).op)
  have hp : (qPoints b).map (𝟙 A : A ⟶ A).op = 𝟙 ((qPoints b).obj (op A)) :=
    CategoryTheory.Functor.map_id (qPoints b) (op A)
  let s := (chosenSmall c t₁ m).test
  let w : s ⟶ pull.obj s := ⟨𝟙 s.obj, pull_id _ hp s⟩
  let y : QLifts b A t₁ m (pull.obj s) :=
    ⟨(chosenSmall c t₁ m).lift.x, (chosenSmall c t₁ m).lift.delta, fun i j => by
      refine ((chosenSmall c t₁ m).lift.reduce i j).trans ?_
      refine congrArg (fun z => qPointHom b (R := A) (E := s.obj) z ((t₁).coord b A j)) ?_
      exact pull_val _ hp s⟩
  have h : (blockIso c q A φ m).hom ≫ w =
      @envelopeSubstitution _ _ b A A t₁ t₁ (periodEnvelopes c q A φ)
        (chosenSmallEnvelopes c t₁) (𝟙 A) id (coord_id A t₁) m := by
    refine (periodTest_universal c q A φ m _ y).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply w.hom.map.right.hom
        (blockIso c q A φ m).hom.hom.map.right.hom _).trans
          ((Prism.Hom.id_apply _ _).trans (blockIso_hom_apply c q A φ m i j))
    · exact @envelopeSubstitution_apply _ _ b A A t₁ t₁ (periodEnvelopes c q A φ)
        (chosenSmallEnvelopes c t₁) (𝟙 A) id (coord_id A t₁) m
  exact (Category.comp_id _).symm.trans (congrArg Functor.Elements.Hom.hom h)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison of nerves for
the chosen envelopes factors through the one for the period blocks. -/
private theorem blockNerveIso_family :
    (blockNerveIso c q A φ).hom = (periodBlockNerveIso c q A φ).hom ≫
      familyChange A t₁ (periodEnvelopes c q A φ) (chosenSmallEnvelopes c t₁) := by
  apply NatTrans.ext
  funext m
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  let g := (familyChange A t₁ (periodEnvelopes c q A φ) (chosenSmallEnvelopes c t₁)).app m
  have e₁ : ((blockNerveIso c q A φ).hom.app m).hom x =
      (blockIso c q A φ m).hom.hom.map.right.hom.toRingHom x :=
    (congrArg (fun z => z.hom x) (blockNerveIso_hom_app c q A φ m)).trans
      (RingHom.congr_fun (blockAlgebraIso_hom c q A φ m) x)
  have e₂ : ((periodBlockNerveIso c q A φ).hom.app m).hom x = x :=
    (congrArg (fun z => z.hom x) (periodBlockNerveIso_hom_app c q A φ m)).trans
      (periodBlockAlgebraIso_hom_apply c q A φ m x)
  exact e₁.trans ((congrArg (fun u => u.map.right.hom.toRingHom x)
    (blockIso_family c q A φ m)).trans (congrArg g.hom e₂).symm)

private theorem normalized_family {D : Type} [CommRing D]
    {X Y Z : SimplexCategory ⥤ CommAlgCat.{0} D} (i : X ⟶ Y) (a : Y ⟶ Z) (j : X ⟶ Z)
    (h : j = i ≫ a) :
    (liftNormalizedMap i ≫ (normalizationLimit Y).hom) ≫ nerveTotalMap a =
      liftNormalizedMap j ≫ (normalizationLimit Z).hom := by
  subst h
  have e : liftNormalizedMap (i ≫ a) = liftNormalizedMap i ≫ liftNormalizedMap a :=
    (liftNormalizedFunctor D).map_comp i a
  rw [e, Category.assoc, Category.assoc, normalizationLimit_natural]

attribute [local instance] chosenSmallEnvelopes

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
The comparison built from the period blocks also satisfies the restriction
equation of the chosen family of small envelopes. -/
theorem periodLabelledIso_restrict_chosen :
    (periodLabelledIso c q A φ).hom ≫ smallRes b A t₁ =
      (labelledComparison c q A φ).hom ≫ liftNormalizedMap (blockNerveIso c q A φ).hom ≫
        (normalizationLimit (smallNerve b A t₁)).hom := by
  have h := normalized_family (periodBlockNerveIso c q A φ).hom _ _ (blockNerveIso_family c q A φ)
  rw [← smallRes_family A t₁ (periodEnvelopes c q A φ) (chosenSmallEnvelopes c t₁),
    ← Category.assoc, periodLabelledIso_restrict, Category.assoc, periodLabelledN_hom]
  exact congrArg (fun z => (labelledComparison c q A φ).hom ≫ z) h

end Masullo.Foundations.PrismaticSite
