module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Realizations
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period_Blocks
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period_Imports

/-!
# The coherent period comparison on the period envelopes themselves

Complete, Theorems I.3.5.3.2 and I.3.5.3.3, pp. 103–105; BS, Lemma 16.10(2),
p. 110, and Remark 16.16, pp. 112–113.

The completed period blocks are small q-PD envelopes of the labelled
presentations, so no choice of envelopes is needed to compare the normalized
period cochains with the q-crystalline complex of a finite diagram. The
construction takes a labelled system with any family of small envelopes, and
is natural for all label maps between two such systems. Naturality for the
identity label map shows that the comparison does not depend on the family.
The unconditional comparison uses the family of period blocks.

The comparison of the alternating cochains with the site is the inverse of a
map defined without choosing an injective replacement. Only the proof that
this map is invertible uses BS Remark 16.16.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

namespace PeriodLabels

/-! ### Label maps between simultaneous presentations -/

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A map of labelled systems over
the same poset: a natural map of smooth rings and a natural map of labels,
compatible with the values of the labels. The label maps need not be injective. -/
structure LabelMap {I : Type} [PartialOrder I] (P Q : System I) where
  map : ∀ i, (P.B i).A ⟶ (Q.B i).A
  naturality : ∀ {i j : I} (f : i ⟶ j), P.map f ≫ map j = map i ≫ Q.map f
  label : ∀ i, Fin (P.B i).l → Fin (Q.B i).l
  label_naturality : ∀ {i j : I} (f : i ⟶ j) (a : Fin (P.B i).l),
    label j (P.label f a) = Q.label f (label i a)
  value : ∀ (i : I) (a : Fin (P.B i).l),
    (map i).hom.hom ((P.B i).φ (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a)))) =
      (Q.B i).φ (Ideal.Quotient.mk _ ((Q.B i).V.ε (MvPolynomial.X (label i a))))

variable {I : Type} [PartialOrder I]

/-- The underlying natural transformation of smooth ring diagrams. -/
@[expose] def LabelMap.rings {P Q : System I} (φ : LabelMap P Q) : P.rings ⟶ Q.rings where
  app := φ.map
  naturality _ _ f := φ.naturality f

/-- The identity morphism of a labelled system. -/
@[expose] def LabelMap.id (P : System I) : LabelMap P P where
  map _ := 𝟙 _
  naturality f := by rw [Category.comp_id, Category.id_comp]
  label _ := _root_.id
  label_naturality _ _ := rfl
  value _ _ := rfl

/-- The identity label map is the identity on rings. -/
theorem LabelMap.id_rings (P : System I) : (LabelMap.id P).rings = 𝟙 P.rings := rfl

/-- Special-fibre compatibility in the form required by `ToricNerve.substitution`. -/
theorem LabelMap.compatible {P Q : System I} (φ : LabelMap P Q) (i : I) (a : Fin (P.B i).l) :
    ((Q.B i).φ.symm.toRingHom.comp ((φ.map i).hom.hom.comp (P.B i).φ.toRingHom))
      (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a))) =
      Ideal.Quotient.mk _ ((Q.B i).V.ε (MvPolynomial.X (φ.label i a))) :=
  (congrArg (Q.B i).φ.symm (φ.value i a)).trans ((Q.B i).φ.symm_apply_apply _)

section WhiskerHelpers

private theorem whiskerRight_id_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) : Functor.whiskerRight (𝟙 F) G = 𝟙 (F ⋙ G) := by
  apply NatTrans.ext
  funext x
  exact G.map_id (F.obj x)

private theorem whiskerRight_comp_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ F₂ F₃ : C ⥤ D} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (G : D ⥤ E) :
    Functor.whiskerRight (α ≫ β) G =
      Functor.whiskerRight α G ≫ Functor.whiskerRight β G := by
  apply NatTrans.ext
  funext x
  exact G.map_comp (α.app x) (β.app x)

end WhiskerHelpers

section Charts

private theorem chart_ext_via {D E : Chart}
    (f g : PresentationMap D.pres.toAmbient D.pres.J E.pres.toAmbient E.pres.J)
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have hh : f = g := PreLambdaHom.ext (RingHom.congr_fun h)
      subst g
      rfl

private theorem chart_comp_via {D E F : Chart} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).toRingHom = g.toRingHom.comp f.toRingHom := by
  apply RingHom.ext
  intro x
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply, RingHom.comp_apply]

private theorem chart_id_via (D : Chart) :
    (PresentationMap.id D.pres.toAmbient D.pres.J).toRingHom = RingHom.id _ := by
  apply RingHom.ext
  intro x
  change PreLambdaHom.id _ x = x
  rw [PreLambdaHom.coe_id, id_eq]

/-- Strict map of cosimplicial chart diagrams induced by a `LabelMap`. -/
@[expose] def LabelMap.chartsMap {P Q : System I} (φ : LabelMap P Q) : P.charts ⟶ Q.charts where
  app i := ToricNerve.substitution (P.B i).q (Q.B i).q _ (φ.label i) (φ.compatible i)
  naturality i j f := by
    apply NatTrans.ext
    funext m
    apply chart_ext_via (D := (cech (P.B i).q).obj m) (E := (cech (Q.B j).q).obj m)
    dsimp only [System.charts, System.substitute, ToricNerve.substitution]
    rw [NatTrans.comp_app, NatTrans.comp_app, chart_comp_via, chart_comp_via,
      onBlock_map, onBlock_map, onBlock_map, onBlock_map]
    have hr : relabel (φ.label j) m.len ∘ relabel (P.label f) m.len =
        relabel (Q.label f) m.len ∘ relabel (φ.label i) m.len := by
      funext a
      simp only [relabel, Function.comp_apply, Equiv.symm_apply_apply, φ.label_naturality f]
    exact congrArg AlgHom.toRingHom
      ((MvPolynomial.rename_comp_rename _ _).trans
        ((congrArg (MvPolynomial.rename (R := S)) hr).trans
          (MvPolynomial.rename_comp_rename _ _).symm))

/-- The identity label map is the identity on charts. -/
theorem LabelMap.chartsMap_id (P : System I) : (LabelMap.id P).chartsMap = 𝟙 P.charts := by
  apply NatTrans.ext
  funext i
  apply NatTrans.ext
  funext m
  apply chart_ext_via (D := (cech (P.B i).q).obj m) (E := (cech (P.B i).q).obj m)
  have hr : relabel ((LabelMap.id P).label i) m.len = _root_.id := by
    funext a
    exact finProdFinEquiv.apply_symm_apply a
  change (onBlock (P.B i).q (P.B i).q _ ((LabelMap.id P).label i)
    ((LabelMap.id P).compatible i) m).toRingHom =
      (PresentationMap.id ((cech (P.B i).q).obj m).pres.toAmbient
        ((cech (P.B i).q).obj m).pres.J).toRingHom
  rw [onBlock_map, hr, MvPolynomial.rename_id, chart_id_via]
  rfl

end Charts

section Enveloped

variable {p : Nat.Primes} [Fact p.val.Prime]

/-- Paper: BS Lemma 16.10(2), p. 110, and Remark 16.16, p. 113. A labelled
system together with a family of small envelopes for the presentation at
every index. No compatibility between the families is imposed: it follows
from their universal properties. -/
structure EnvelopedSystem (c : Cyclo p) (I : Type) [PartialOrder I] where
  sys : System I
  env : ∀ i, SmallEnvelopes (.period c) (sys.B i).A (sys.presentation c i)

attribute [instance] EnvelopedSystem.env

variable (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "A_per" => period p c.C c.ε c.roots
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))
local notation "F(" X ")" => CategoryTheory.Functor.obj (qPoints b) (op (PeriodBasis.A X))

local instance envelopedNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance envelopedComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- The family of envelopes, read on the explicit form of the presentation. -/
@[expose, instance_reducible] def EnvelopedSystem.envPresent (P : EnvelopedSystem c I) (i : I) :
    SmallEnvelopes b (P.sys.B i).A
      (present c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ) := P.env i

attribute [local instance] EnvelopedSystem.envPresent

/-! ### Diagrams of nerves -/

/-- Map of cosimplicial period algebras induced by a `LabelMap`. -/
@[expose] def LabelMap.periodNervesMap {P Q : System I} (φ : LabelMap P Q) :
    P.periodNerves c ⟶ Q.periodNerves c :=
  Functor.whiskerRight φ.chartsMap ((Functor.whiskeringRight _ _ _).obj A_per)

/-- The identity label map is the identity on the period nerves. -/
theorem LabelMap.periodNervesMap_id (P : System I) :
    (LabelMap.id P).periodNervesMap c = 𝟙 (P.periodNerves c) := by
  dsimp only [LabelMap.periodNervesMap, System.periodNerves]
  rw [LabelMap.chartsMap_id]
  exact whiskerRight_id_eq _ _

/-- Strict map on normalized period cochain complexes induced by a `LabelMap`. -/
@[expose] def LabelMap.normalizedMap {P Q : System I} (φ : LabelMap P Q) :
    P.normalized c ⟶ Q.normalized c :=
  Functor.whiskerRight φ.chartsMap (periodCochains p c.C c.ε c.roots)

/-- The identity label map is the identity on normalized period cochains. -/
theorem LabelMap.normalizedMap_id (P : System I) :
    (LabelMap.id P).normalizedMap c = 𝟙 (P.normalized c) := by
  dsimp only [LabelMap.normalizedMap, System.normalized]
  rw [LabelMap.chartsMap_id]
  exact whiskerRight_id_eq _ _

/-- Induced morphism on coherent realizations of normalized period envelopes. -/
@[expose] def LabelMap.periodRealizationMap {P Q : System I} (φ : LabelMap P Q) :
    P.periodRealization c ⟶ Q.periodRealization c :=
  (qRealize W).map (φ.normalizedMap c)

/-- The identity label map is the identity on the period realization. -/
theorem LabelMap.periodRealizationMap_id (P : System I) :
    (LabelMap.id P).periodRealizationMap c = 𝟙 (P.periodRealization c) := by
  dsimp only [LabelMap.periodRealizationMap, System.periodRealization]
  rw [LabelMap.normalizedMap_id, (qRealize W).map_id]

/-- Induced morphism on the localized q-crystalline complex of diagrams. -/
@[expose] def LabelMap.qDiagramMap {P Q : System I} (φ : LabelMap P Q) :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      DerivedCategory.Q.obj (collectQ.obj (Q.rings ⋙ qLowerComplex b)) :=
  DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight φ.rings (qLowerComplex b)))

/-- The identity label map is the identity on the q-crystalline complex. -/
theorem LabelMap.qDiagramMap_id (P : System I) :
    (LabelMap.id P).qDiagramMap c = 𝟙 _ := by
  dsimp only [LabelMap.qDiagramMap]
  rw [LabelMap.id_rings, whiskerRight_id_eq, collectQ.map_id, DerivedCategory.Q.map_id]

/-- Substitution of labels on the small nerves at two indices. -/
@[expose] def EnvelopedSystem.smallMap (P : EnvelopedSystem c I) {i j : I} (f : i ⟶ j) :
    smallNerve b (P.sys.B i).A (P.sys.presentation c i) ⟶
      smallNerve b (P.sys.B j).A (P.sys.presentation c j) :=
  smallNerveSubstitution (t := P.sys.presentation c i) (s := P.sys.presentation c j)
    (P.sys.map f) (P.sys.label f) (present_coord_map c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
      (P.sys.B j).q (P.sys.B j).φ (P.sys.map f) (P.sys.label f) (P.sys.compatible f))

/-- The comparison of period blocks and small envelopes at one index. -/
def EnvelopedSystem.block (P : EnvelopedSystem c I) (i : I) :
    (P.sys.periodNerves c).obj i ≅ smallNerve b (P.sys.B i).A (P.sys.presentation c i) :=
  periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ

/-- The comparison of period blocks and small envelopes commutes with substitutions. -/
theorem EnvelopedSystem.block_natural (P : EnvelopedSystem c I) {i j : I} (f : i ⟶ j) :
    (P.sys.periodNerves c).map f ≫ (P.block c j).hom = (P.block c i).hom ≫ P.smallMap c f :=
  periodNerveIso_substitution c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
    (P.sys.B j).q (P.sys.B j).φ (P.sys.map f) (P.sys.label f) (P.sys.compatible f)

/-- The identity substitution acts as the identity on small nerves. -/
theorem EnvelopedSystem.smallMap_id (P : EnvelopedSystem c I) (i : I) :
    P.smallMap c (𝟙 i) = 𝟙 _ := by
  apply (cancel_epi (P.block c i).hom).mp
  rw [← P.block_natural, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Composite substitutions act by composition on small nerves. -/
theorem EnvelopedSystem.smallMap_comp (P : EnvelopedSystem c I) {i j k : I}
    (f : i ⟶ j) (g : j ⟶ k) :
    P.smallMap c (f ≫ g) = P.smallMap c f ≫ P.smallMap c g := by
  apply (cancel_epi (P.block c i).hom).mp
  rw [← P.block_natural, CategoryTheory.Functor.map_comp, Category.assoc, P.block_natural,
    ← Category.assoc, P.block_natural, Category.assoc]

/-- Paper: BS Remark 16.16, p. 113. The cosimplicial small envelopes at all
indices with the substitution maps. -/
@[expose] def EnvelopedSystem.exactNerves (P : EnvelopedSystem c I) :
    I ⥤ CosimplicialObject (CommAlgCat.{0} W) where
  obj i := smallNerve b (P.sys.B i).A (P.sys.presentation c i)
  map f := P.smallMap c f
  map_id := P.smallMap_id c
  map_comp := P.smallMap_comp c

/-- The underlying cosimplicial modules. -/
@[expose] def EnvelopedSystem.nerveModules (P : EnvelopedSystem c I) :
    I ⥤ CosimplicialObject (ModuleCat.{0} W) :=
  P.exactNerves c ⋙ (Functor.whiskeringRight _ _ _).obj (modules W)

/-- The realization of the normalized small nerves in the derived category of
diagrams. -/
@[expose] def EnvelopedSystem.exactRealization (P : EnvelopedSystem c I) :
    DerivedCategory (I ⥤ Mw) :=
  (qRealize W).obj (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)

/-- Pointwise small-envelope nerve substitution at index `i`. -/
@[expose] def LabelMap.smallMapAt {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) (i : I) :
    smallNerve b (P.sys.B i).A (P.sys.presentation c i) ⟶
      smallNerve b (Q.sys.B i).A (Q.sys.presentation c i) :=
  smallNerveSubstitution (t := P.sys.presentation c i) (s := Q.sys.presentation c i)
    (φ.map i) (φ.label i)
    (present_coord_map c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
      (Q.sys.B i).q (Q.sys.B i).φ (φ.map i) (φ.label i) (φ.compatible i))

/-- Pointwise naturality of `periodNerveIso` with respect to a `LabelMap`. -/
theorem LabelMap.periodNerveIso_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys)
    (i : I) :
    (φ.periodNervesMap c).app i ≫ (periodNerveIso c (Q.sys.B i).q (Q.sys.B i).A (Q.sys.B i).φ).hom =
      (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom ≫ φ.smallMapAt c i :=
  periodNerveIso_substitution c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
    (Q.sys.B i).q (Q.sys.B i).φ (φ.map i) (φ.label i) (φ.compatible i)

/-- Label maps commute with the substitutions between small nerves. -/
theorem LabelMap.smallMapAt_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) {i j : I}
    (f : i ⟶ j) :
    P.smallMap c f ≫ φ.smallMapAt c j = φ.smallMapAt c i ≫ Q.smallMap c f := by
  apply (Iso.cancel_iso_hom_left (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ) _ _).mp
  have hP : (P.sys.periodNerves c).map f ≫ (periodNerveIso c (P.sys.B j).q (P.sys.B j).A (P.sys.B j).φ).hom =
      (periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ).hom ≫ P.smallMap c f :=
    periodNerveIso_substitution c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
      (P.sys.B j).q (P.sys.B j).φ (P.sys.map f) (P.sys.label f) (P.sys.compatible f)
  have hQ : (Q.sys.periodNerves c).map f ≫ (periodNerveIso c (Q.sys.B j).q (Q.sys.B j).A (Q.sys.B j).φ).hom =
      (periodNerveIso c (Q.sys.B i).q (Q.sys.B i).A (Q.sys.B i).φ).hom ≫ Q.smallMap c f :=
    periodNerveIso_substitution c (Q.sys.B i).q (Q.sys.B i).A (Q.sys.B i).φ
      (Q.sys.B j).q (Q.sys.B j).φ (Q.sys.map f) (Q.sys.label f) (Q.sys.compatible f)
  have hφi := φ.periodNerveIso_natural c i
  have hφj := φ.periodNerveIso_natural c j
  have hnat := (φ.periodNervesMap c).naturality f
  erw [← Category.assoc, ← hP, Category.assoc, ← hφj, ← Category.assoc, hnat, Category.assoc,
    hQ, ← Category.assoc, hφi, Category.assoc]

/-- Strict map on the diagram `exactNerves` of cosimplicial small envelopes. -/
@[expose] def LabelMap.exactNervesMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.exactNerves c ⟶ Q.exactNerves c where
  app := φ.smallMapAt c
  naturality _ _ f := φ.smallMapAt_natural c f

/-- The block comparison between `periodNerves` and `exactNerves`,
built directly from `periodNerveIso` and `periodNerveIso_substitution`. -/
@[expose] def EnvelopedSystem.blockNervesIso
    (P : EnvelopedSystem c I) : P.sys.periodNerves c ≅ P.exactNerves c :=
  NatIso.ofComponents
    (fun i => periodNerveIso c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ)
    (fun f => periodNerveIso_substitution c (P.sys.B _).q (P.sys.B _).A (P.sys.B _).φ
      (P.sys.B _).q (P.sys.B _).φ (P.sys.map f) (P.sys.label f) (P.sys.compatible f))

/-- The block comparison is natural for label maps. -/
theorem LabelMap.blockNervesIso_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    φ.periodNervesMap c ≫ (Q.blockNervesIso c).hom =
      (P.blockNervesIso c).hom ≫ φ.exactNervesMap c := by
  apply NatTrans.ext
  funext i
  exact φ.periodNerveIso_natural c i

/-- Map of underlying cosimplicial modules of small envelopes. -/
@[expose] def LabelMap.nerveModulesMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.nerveModules c ⟶ Q.nerveModules c :=
  Functor.whiskerRight (φ.exactNervesMap c) ((Functor.whiskeringRight _ _ _).obj (modules W))

/-- Strict map on normalized small-envelope cochain complexes. -/
@[expose] def LabelMap.normalizedExactMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⟶
      Q.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W :=
  Functor.whiskerRight (φ.nerveModulesMap c) (Hab.PeriodNormalization.moduleNormalization W)

/-- The normalized block comparison `P.sys.normalized c ≅ P.nerveModules c ⋙ moduleNormalization`. -/
@[expose] def EnvelopedSystem.normalizedExactIso (P : EnvelopedSystem c I) :
    P.sys.normalized c ≅ P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W :=
  Functor.isoWhiskerRight (P.blockNervesIso c)
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W)

/-- The normalized block comparison is natural for label maps. -/
theorem LabelMap.normalizedExactIso_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    φ.normalizedMap c ≫ (Q.normalizedExactIso c).hom =
      (P.normalizedExactIso c).hom ≫ φ.normalizedExactMap c := by
  let F := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} W) (ModuleCat.{0} W)).obj
    (modules W) ⋙ Hab.PeriodNormalization.moduleNormalization W
  change Functor.whiskerRight (φ.periodNervesMap c) F ≫
      Functor.whiskerRight (Q.blockNervesIso c).hom F =
    Functor.whiskerRight (P.blockNervesIso c).hom F ≫
      Functor.whiskerRight (φ.exactNervesMap c) F
  rw [← whiskerRight_comp_eq, ← whiskerRight_comp_eq, φ.blockNervesIso_natural c]

/-- Induced morphism on coherent realizations of `exactNerves`. -/
@[expose] def LabelMap.exactRealizationMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.exactRealization c ⟶ Q.exactRealization c :=
  (qRealize W).map (φ.normalizedExactMap c)

/-- The block comparison after normalization and realization. -/
@[expose] def EnvelopedSystem.periodExactRealizationIso (P : EnvelopedSystem c I) :
    P.sys.periodRealization c ≅ P.exactRealization c :=
  (qRealize W).mapIso (P.normalizedExactIso c)

/-- The realized block comparison is natural for label maps. -/
theorem LabelMap.periodExactRealizationIso_natural {P Q : EnvelopedSystem c I}
    (φ : LabelMap P.sys Q.sys) :
    φ.periodRealizationMap c ≫ (Q.periodExactRealizationIso c).hom =
      (P.periodExactRealizationIso c).hom ≫ φ.exactRealizationMap c := by
  dsimp only [LabelMap.periodRealizationMap, LabelMap.exactRealizationMap,
    EnvelopedSystem.periodExactRealizationIso, System.periodRealization, EnvelopedSystem.exactRealization,
    Functor.mapIso_hom]
  rw [← (qRealize W).map_comp, ← (qRealize W).map_comp, φ.normalizedExactIso_natural c]

/-! ### The pointed tests, restriction and alternating cochains -/

local instance envelopedLimAdditive : (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance envelopedLimAllAdditive : (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance envelopedLowerAllLimits : PreservesFiniteLimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance envelopedLowerAllColimits : PreservesFiniteColimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem test_ext_via {T U : AsSmall.{1} (QTest b)} (f g : T ⟶ U)
    (h : (AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P).map f =
      (AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P).map g) : f = g := by
  apply ULift.ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (congrArg (fun u => u.hom.toRingHom) h)

/-- The diagram of pointed tests at one index. -/
@[expose] def EnvelopedSystem.index (P : EnvelopedSystem c I) (i : I) :
    AsSmall.{1} SimplexCategory ⥤ (QSite b (P.sys.B i).A)ᵒᵖ :=
  AsSmall.down ⋙ SmallEnvelopes.tests b (P.sys.B i).A (P.sys.presentation c i) ⋙ AsSmall.up ⋙
    (opOpEquivalence (AsSmall.{1} F(P.sys.B i).Elements)).inverse

/-- Substitution of labels in the category of pointed tests. -/
@[expose] def EnvelopedSystem.indexMap (P : EnvelopedSystem c I) {i j : I} (f : i ⟶ j) :
    P.index c i ⟶ P.index c j ⋙ (onPoints ((qPoints b).map (P.sys.map f).op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight (smallSubstitutionNat (t := P.sys.presentation c i)
      (s := P.sys.presentation c j) (P.sys.map f) (P.sys.label f)
      (present_coord_map c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
        (P.sys.B j).q (P.sys.B j).φ (P.sys.map f) (P.sys.label f) (P.sys.compatible f)))
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- Paper: BS Remark 16.16, p. 113. The small envelopes as a diagram of
q-PD tests, with the simplex operators and all substitutions. -/
@[expose] def EnvelopedSystem.testFamily (P : EnvelopedSystem c I) :
    I ⥤ AsSmall.{1} SimplexCategory ⥤ AsSmall.{1} (QTest b) where
  obj i := P.index c i ⋙ projection F(P.sys.B i)
  map {i _} f := Functor.whiskerRight (P.indexMap c f) (projection F(P.sys.B i))
  map_id i := by
    apply NatTrans.ext
    funext m
    apply test_ext_via c
    erw [NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact NatTrans.congr_app (P.smallMap_id c i) (ULift.down m)
  map_comp f g := by
    apply NatTrans.ext
    funext m
    apply test_ext_via c
    erw [NatTrans.comp_app, CategoryTheory.Functor.map_comp]
    exact NatTrans.congr_app (P.smallMap_comp c f g) (ULift.down m)

/-- Restriction of the big injective resolution to the family of tests. -/
@[expose] def EnvelopedSystem.restricted (P : EnvelopedSystem c I) :
    I ⥤ CochainComplex.Plus (AsSmall.{1} SimplexCategory ⥤ M) :=
  P.testFamily c ⋙ evaluateOn N

/-- Restriction of the sections to the family of tests. -/
@[expose] def EnvelopedSystem.restrictMap (P : EnvelopedSystem c I) :
    P.sys.rings ⋙ (qPoints b).rightOp ⋙ sections N ⟶
      P.restricted c ⋙ (lim (J := AsSmall.{1} SimplexCategory) (C := M)).mapCochainComplexPlus where
  app i := submap F(P.sys.B i) N (P.index c i)
  naturality _ _ f := submap_square N ((qPoints b).map (P.sys.map f).op) (P.indexMap c f)

/-- Spread a coefficient diagram on tests over all the small envelopes. -/
@[expose] def EnvelopedSystem.spread (P : EnvelopedSystem c I) :
    (AsSmall.{1} (QTest b) ⥤ M) ⥤ (Δ₁ ⥤ I ⥤ M) :=
  Functor.whiskeringRight I (AsSmall.{1} (QTest b)) M ⋙
    (Functor.whiskeringLeft Δ₁ (I ⥤ (AsSmall.{1} (QTest b))) (I ⥤ M)).obj (P.testFamily c).flip

local instance envelopedSpreadAdditive (P : EnvelopedSystem c I) : (P.spread c).Additive where
  map_add := by
    intros
    rfl

/-- The small nerve modules, raised to the universe of the site. -/
@[expose] def EnvelopedSystem.raisedNerves (P : EnvelopedSystem c I) : Δ₁ ⥤ I ⥤ M :=
  (P.spread c).obj (AsSmall.down ⋙ N)

/-- The restriction of the resolution to all the small envelopes. -/
@[expose] def EnvelopedSystem.restrictedAll (P : EnvelopedSystem c I) :
    CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) :=
  (P.spread c).mapCochainComplexPlus.obj (model N)

/-- The alternating cochains of the raised diagram of nerves. -/
@[expose] def EnvelopedSystem.alternatingAll (P : EnvelopedSystem c I) :
    CochainComplex (I ⥤ M) ℕ :=
  (alternatingCofaceMapComplex (I ⥤ M)).obj ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))

/-- Pointwise transformation on pointed test indexing diagrams induced by a `LabelMap`. -/
@[expose] def LabelMap.indexMapAt {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) (i : I) :
    P.index c i ⟶ Q.index c i ⋙ (onPoints ((qPoints b).map (φ.map i).op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight
      (smallSubstitutionNat (t := P.sys.presentation c i) (s := Q.sys.presentation c i)
        (φ.map i) (φ.label i)
        (present_coord_map c (P.sys.B i).q (P.sys.B i).A (P.sys.B i).φ
          (Q.sys.B i).q (Q.sys.B i).φ (φ.map i) (φ.label i) (φ.compatible i)))
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- Strict map on the simultaneous test families induced by a `LabelMap`. -/
@[expose] def LabelMap.testFamilyMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.testFamily c ⟶ Q.testFamily c where
  app i := Functor.whiskerRight (φ.indexMapAt c i)
    (projection ((qPoints b).obj (op (P.sys.B i).A)))
  naturality i j f := by
    apply NatTrans.ext
    funext m
    apply test_ext_via c
    let G := AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P
    let a := ((P.testFamily c).map f).app m
    let b₁ := (Functor.whiskerRight (φ.indexMapAt c j)
      (projection ((qPoints b).obj (op (P.sys.B j).A)))).app m
    let a' := (Functor.whiskerRight (φ.indexMapAt c i)
      (projection ((qPoints b).obj (op (P.sys.B i).A)))).app m
    let b' := ((Q.testFamily c).map f).app m
    exact (G.map_comp a b₁).trans
      ((NatTrans.congr_app (φ.smallMapAt_natural c f) (ULift.down m)).trans
        (G.map_comp a' b').symm)

/-- Strict map on the restricted injective resolutions. -/
@[expose] def LabelMap.restrictedMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.restricted c ⟶ Q.restricted c :=
  Functor.whiskerRight (φ.testFamilyMap c) (evaluateOn N)

/-- Strict naturality of `restrictMap` with respect to any `LabelMap`. -/
theorem LabelMap.restrictMap_naturality {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    Functor.whiskerRight φ.rings ((qPoints b).rightOp ⋙ sections N) ≫ Q.restrictMap c =
      P.restrictMap c ≫ Functor.whiskerRight (φ.restrictedMap c)
        (lim (J := Δ₁) (C := M)).mapCochainComplexPlus := by
  apply NatTrans.ext
  funext i
  exact submap_square N ((qPoints b).map (φ.map i).op) (φ.indexMapAt c i)

/-- Flip a natural transformation between two curried bifunctors. -/
@[expose] def viaFlipNat {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D ⥤ E} (α : F ⟶ G) : F.flip ⟶ G.flip where
  app d :=
    { app c := (α.app c).app d
      naturality _ _ f := congrArg (fun t => t.app d) (α.naturality f) }
  naturality _ _ g := NatTrans.ext (funext fun c => (α.app c).naturality g)

/-- Natural transformation between the spreading functors `P.spread c ⟶ Q.spread c`. -/
@[expose] def LabelMap.spreadMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.spread c ⟶ Q.spread c where
  app X := Functor.whiskerRight (viaFlipNat (φ.testFamilyMap c))
    ((Functor.whiskeringRight I (AsSmall.{1} (QTest b)) M).obj X)
  naturality X Y f := by
    apply NatTrans.ext
    funext d
    apply NatTrans.ext
    funext i
    exact (f.naturality (((φ.testFamilyMap c).app i).app d)).symm

/-- Map on raised cosimplicial nerve modules induced by a `LabelMap`. -/
@[expose] def LabelMap.raisedNervesMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.raisedNerves c ⟶ Q.raisedNerves c :=
  (φ.spreadMap c).app (AsSmall.down ⋙ N)

/-- Map on the spread restricted resolutions induced by a `LabelMap`. -/
@[expose] def LabelMap.restrictedAllMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.restrictedAll c ⟶ Q.restrictedAll c :=
  (φ.spreadMap c).mapCochainComplexPlus.app (model N)

/-- Map on alternating cochain complexes of raised nerves induced by a `LabelMap`. -/
@[expose] def LabelMap.alternatingAllMap {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    P.alternatingAll c ⟶ Q.alternatingAll c :=
  (alternatingCofaceMapComplex (I ⥤ M)).map ((genericReadΔ (I ⥤ M)).map (φ.raisedNervesMap c))

/-! ### Normalized and alternating cochains -/

section Inclusion
open Hab.PeriodNormalization

variable {R : Type} [CommRing R] (Y : CosimplicialObject (ModuleCat.{0} R))

/-- The joint kernels of the codegeneracies inside all cochains. -/
@[expose] def viaInclusion :
    normalizedComplex Y ⟶ (alternatingCofaceMapComplex _).obj Y :=
  CochainComplex.ofHom (fun n => inclusion Y n) (fun n => by
    have h : (normalizedComplex Y).d n (n+1) = normalizedD Y n :=
      CochainComplex.of_d _ (normalizedD Y) n
    rw [h, alternating_d]
    rfl)

private theorem via_jointKernel (n : ℕ) : jointKernel Y n = cosimplicialNormSubmodule Y n := by
  cases n <;> rfl

private def viaIsoNorm : normalizedComplex Y ≅ normComplex Y :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofEq (jointKernel Y n) (cosimplicialNormSubmodule Y n)
      (via_jointKernel Y n)).toModuleIso)
    (by
      intro n m h
      obtain rfl : n + 1 = m := h
      have h₁ : (normalizedComplex Y).d n (n+1) = normalizedD Y n :=
        CochainComplex.of_d _ (normalizedD Y) n
      have h₂ : (normComplex Y).d n (n+1) = normD Y n := CochainComplex.of_d _ (normD Y) n
      rw [h₁, h₂]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext rfl))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The joint kernels compute the
cohomology of the alternating cochains, by the dual Dold–Kan homotopy. -/
theorem viaInclusion_quasiIso : QuasiIso (viaInclusion Y) := by
  have h : viaInclusion Y = (viaIsoNorm Y).hom ≫ NormalizedLimit.inclusion Y := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have := NormalizedLimit.inclusion_quasiIso Y
  rw [h]
  infer_instance

end Inclusion

private def loweredAlternatingE (P : EnvelopedSystem c I) : CochainComplex (I ⥤ Mw) ℕ :=
  ((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)

private theorem lowered_eval_via (P : EnvelopedSystem c I) (i : I) :
    (genericReadΔ (I ⥤ M)).obj (P.raisedNerves c) ⋙ ((evaluation I M).obj i ⋙ qLower b) =
      (P.nerveModules c).obj i ⋙ U₁ := rfl

private def alternatingAtE (P : EnvelopedSystem c I) (i : I) :
    ((U₁).mapHomologicalComplex upN).obj
      ((alternatingCofaceMapComplex _).obj ((P.nerveModules c).obj i)) ≅
      (loweredAlternatingE c P).asFunctor.obj i :=
  changeAltIso U₁ ((P.nerveModules c).obj i) ≪≫
    eqToIso (congrArg (alternatingCofaceMapComplex Mw).obj (lowered_eval_via c P i).symm) ≪≫
    (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).symm

/-- The strict cochain map from normalized small nerves to lowered alternating cochains. -/
def EnvelopedSystem.toAlternating (P : EnvelopedSystem c I) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
      (U₁).mapHomologicalComplex upN ⟶
      (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor where
  app i := ((U₁).mapHomologicalComplex upN).map
      (viaInclusion ((P.nerveModules c).obj i)) ≫
    (alternatingAtE c P i).hom
  naturality i j f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Functorial action of `HomologicalComplex.asFunctor` on a morphism of nonnegative complexes
of `I`-indexed diagrams. -/
@[expose] def viaAsFunctorMap {K L : CochainComplex (I ⥤ Mw) ℕ} (f : K ⟶ L) :
    K.asFunctor ⟶ L.asFunctor where
  app i := (((evaluation I Mw).obj i).mapHomologicalComplex upN).map f
  naturality _ _ u := by
    ext n : 1
    exact (f.f n).naturality u

/-- The inclusion of normalized in alternating cochains is natural for label maps. -/
theorem LabelMap.toAlternating_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    Functor.whiskerRight (φ.normalizedExactMap c) ((U₁).mapHomologicalComplex upN) ≫
        Q.toAlternating c =
      P.toAlternating c ≫
        viaAsFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)) := by
  apply NatTrans.ext
  funext i
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private def liftExtendE :
    qLiftChains W ≅ (U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw :=
  NatIso.ofComponents (fun K => (U₁).mapExtendIso K emb)
    (fun f => (U₁).mapExtendIso_hom_naturality f emb)

/-- The strict extended cochain map from normalized small nerves to extended
lowered alternating cochains. -/
def EnvelopedSystem.toExtended (P : EnvelopedSystem c I) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W ⟶
      (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw :=
  Functor.whiskerLeft (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
      (liftExtendE c).hom ≫
    Functor.whiskerRight (P.toAlternating c) ((emb).extendFunctor Mw)

/-- Strict complex-level naturality of `toExtended` with respect to any `LabelMap`. -/
theorem LabelMap.toExtended_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W) ≫ Q.toExtended c =
      P.toExtended c ≫
        Functor.whiskerRight
          (viaAsFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)))
          ((emb).extendFunctor Mw) := by
  dsimp only [EnvelopedSystem.toExtended]
  have h1 : Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W) ≫
      Functor.whiskerLeft (Q.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
        (liftExtendE c).hom =
      Functor.whiskerLeft (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
        (liftExtendE c).hom ≫
      Functor.whiskerRight (φ.normalizedExactMap c)
        ((U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) := by
    apply NatTrans.ext
    funext i
    exact (liftExtendE c).hom.naturality ((φ.normalizedExactMap c).app i)
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : Functor.whiskerRight (φ.normalizedExactMap c)
        ((U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) ≫
      Functor.whiskerRight (Q.toAlternating c) ((emb).extendFunctor Mw) =
      Functor.whiskerRight (P.toAlternating c) ((emb).extendFunctor Mw) ≫
      Functor.whiskerRight
        (viaAsFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)))
        ((emb).extendFunctor Mw) := by
    apply NatTrans.ext
    funext i
    have hi := NatTrans.congr_app (φ.toAlternating_natural c) i
    exact (((emb).extendFunctor Mw).map_comp _ _).symm.trans
      ((congrArg ((emb).extendFunctor Mw).map hi).trans (((emb).extendFunctor Mw).map_comp _ _))
  rw [h2, Category.assoc]

private theorem toExtended_quasiIso (P : EnvelopedSystem c I) (i : I) :
    QuasiIso ((P.toExtended c).app i) := by
  have h1 : QuasiIso ((P.toAlternating c).app i) := by
    have ha := viaInclusion_quasiIso ((P.nerveModules c).obj i)
    have hb : QuasiIso (((U₁).mapHomologicalComplex upN).map
        (viaInclusion ((P.nerveModules c).obj i))) := inferInstance
    exact (quasiIso_iff_comp_right _ (alternatingAtE c P i).hom).mpr hb
  have h2 : QuasiIso (HomologicalComplex.extendMap ((P.toAlternating c).app i) emb) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ emb).mpr h1
  change QuasiIso (_ ≫ HomologicalComplex.extendMap ((P.toAlternating c).app i) emb)
  infer_instance

/-- Derived comparison between normalized small nerves and lowered alternating cochains,
with explicit naturality in `LabelMap`. -/
def EnvelopedSystem.normalizedAlternating (P : EnvelopedSystem c I) :
    P.exactRealization c ≅
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  @asIso _ _ _ _ (DerivedCategory.Q.map (collectQ.map (P.toExtended c)))
      ((collectQ_isIso_iff _).mpr (toExtended_quasiIso c P)) ≪≫
    DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c P)).symm ≪≫
    DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm

private theorem collectExtendIso_natural {K L : CochainComplex (I ⥤ Mw) ℕ} (f : K ⟶ L) :
    HomologicalComplex.extendMap f emb ≫ (collectExtendIso L).hom =
      (collectExtendIso K).hom ≫
        collectQ.map (Functor.whiskerRight (viaAsFunctorMap c f) ((emb).extendFunctor Mw)) := by
  ext n : 1
  apply NatTrans.ext
  funext i
  exact congrArg (fun h => h.f n) (((evaluation I Mw).obj i).mapExtendIso_hom_naturality f emb)

private theorem paste4 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) (h₄ : f₄ ≫ b₄ = a₄ ≫ f₅) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ := by
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

private theorem paste5 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ A₆ B₁ B₂ B₃ B₄ B₅ B₆ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅} {f₆ : A₆ ⟶ B₆}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅} {a₅ : A₅ ⟶ A₆}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅} {b₅ : B₅ ⟶ B₆}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) (h₄ : f₄ ≫ b₄ = a₄ ≫ f₅)
    (h₅ : f₅ ≫ b₅ = a₅ ≫ f₆) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ f₆ := by
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]

/-- Naturality of `normalizedAlternating` with respect to any `LabelMap`. -/
theorem LabelMap.normalizedAlternating_natural {P Q : EnvelopedSystem c I}
    (φ : LabelMap P.sys Q.sys) :
    φ.exactRealizationMap c ≫ (Q.normalizedAlternating c).hom =
      (P.normalizedAlternating c).hom ≫
        (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) := by
  let g := ((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)
  have h1 : DerivedCategory.Q.map
        (collectQ.map (Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W))) ≫
      DerivedCategory.Q.map (collectQ.map (Q.toExtended c)) =
    DerivedCategory.Q.map (collectQ.map (P.toExtended c)) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (viaAsFunctorMap c g)
        ((emb).extendFunctor Mw))) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
      ← collectQ.map_comp, ← collectQ.map_comp, φ.toExtended_natural c]
  have h2 : DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (viaAsFunctorMap c g)
        ((emb).extendFunctor Mw))) ≫
      (DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c Q)).symm).hom =
    (DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c P)).symm).hom ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap g emb) := by
    dsimp only [Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv, loweredAlternatingE]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    rw [Iso.comp_inv_eq, Category.assoc, collectExtendIso_natural c g,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 : DerivedCategory.Q.map (HomologicalComplex.extendMap g emb) ≫
      (DerivedCategory.Q.mapIso ((Lw).mapExtendIso (Q.alternatingAll c) emb).symm).hom =
    (DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm).hom ≫
      DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)) := by
    dsimp only [Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    rw [Iso.comp_inv_eq, Category.assoc,
      (Lw).mapExtendIso_hom_naturality (φ.alternatingAllMap c) emb,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h4 : DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)) ≫
      ((Lw).mapDerivedCategoryFactors.app ((Q.alternatingAll c).extend emb)).inv =
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).inv ≫
      (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) :=
    (Lw).mapDerivedCategoryFactors.inv.naturality
      (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)
  exact paste4 h1 h2 h3 h4

/-! ### The alternating cochains and the site -/

section CanonicalSite

private theorem viaEnoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

local instance viaEnoughAllInst : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := viaEnoughAll c

private def spreadSingleE (P : EnvelopedSystem c I) :
    (P.spread c).mapCochainComplexPlus.obj (inDegreeZero (AsSmall.down ⋙ N)) ≅
      inDegreeZero (P.raisedNerves c) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).app
    (AsSmall.down ⋙ N))

/-- The augmentation of the raised nerves into the restricted resolution. -/
def EnvelopedSystem.augmentAll (P : EnvelopedSystem c I) : inDegreeZero
    (P.raisedNerves c) ⟶ P.restrictedAll c :=
  (spreadSingleE c P).inv ≫ (P.spread c).mapCochainComplexPlus.map (unit N)

/-- The augmentation is a quasi-isomorphism. -/
theorem EnvelopedSystem.augmentAll_quasiIso (P : EnvelopedSystem c I) : QuasiIso
    (P.augmentAll c).hom := by
  let e := spreadSingleE c P
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  have hsp : QuasiIso (((P.spread c).mapHomologicalComplex upZ).map (unit N).hom) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    exact (HomologicalComplex.quasiIso_iff_evaluation (unit N).hom).mp (unit_quasiIso N)
      (((P.testFamily c).obj i).obj n)
  exact (quasiIso_iff_comp_left e.inv.hom _).mpr hsp

/-- Defining formula of `augmentAll`. -/
theorem EnvelopedSystem.augmentAll_hom (P : EnvelopedSystem c I) : (P.augmentAll c).hom =
    (HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).inv.app (AsSmall.down ⋙ N) ≫
      ((P.spread c).mapHomologicalComplex upZ).map (unit N).hom := by rfl

private theorem via_augment_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    genericAtZero (φ.raisedNervesMap c) ≫ Q.augmentAll c =
      P.augmentAll c ≫ φ.restrictedAllMap c := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  apply NatTrans.ext
  funext d
  apply NatTrans.ext
  funext i
  exact ((unit N).hom.f 0).naturality (((φ.testFamilyMap c).app i).app d)

private def limRestrictedE (P : EnvelopedSystem c I) :
    (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
      collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))

private theorem limRestrictedE_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom ≫ (limRestrictedE c Q).hom =
      (limRestrictedE c P).hom ≫
        collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
          (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) := by
  ext n : 1
  apply NatTrans.ext
  funext i
  exact limit_eval_natural ((φ.restrictedAllMap c).hom.f n) i

private def restrictRaw (P : EnvelopedSystem c I) :
    collectQ.obj (P.sys.rings ⋙ qComplex b) ⟶
      (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj :=
  collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (limRestrictedE c P).inv

private theorem restrictRaw_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    collectQ.map (Functor.whiskerRight φ.rings (qComplex b)) ≫ restrictRaw c Q =
      restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom := by
  dsimp only [restrictRaw]
  have h1 : collectQ.map (Functor.whiskerRight φ.rings (qComplex b)) ≫
      collectQ.map (Functor.whiskerRight (Q.restrictMap c) (CochainComplex.Plus.ι M)) =
    collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
      collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
        (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) := by
    ext n : 1
    apply NatTrans.ext
    funext i
    have hi := congrArg (fun t => (t.hom).f n) (NatTrans.congr_app (φ.restrictMap_naturality c) i)
    exact hi
  have h2 : collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
        (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) ≫
      (limRestrictedE c Q).inv =
    (limRestrictedE c P).inv ≫
      (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, limRestrictedE_natural c φ,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (limRestrictedE c Q).inv) h1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

private theorem plusQ_iso_via {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Paper: BS Remark 16.16, p. 113. Choice-free canonical morphism from `Q.obj (collectQ.obj (P.sys.rings ⋙ qLowerComplex b))`
to `(Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c))`. -/
def EnvelopedSystem.siteToAlternating (P : EnvelopedSystem c I) :
    DerivedCategory.Q.obj (collectQ.obj (P.sys.rings ⋙ qLowerComplex b)) ⟶
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) := by
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentAll c)) :=
    plusQ_iso_via c (P.augmentAll c) (P.augmentAll_quasiIso c)
  exact ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
    (Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
            (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).inv ≫
        (genericCompare (P.raisedNerves c)).inv)

/-- Naturality of `siteToAlternating` for every label map. -/
theorem LabelMap.siteToAlternating_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    φ.qDiagramMap c ≫ Q.siteToAlternating c =
      P.siteToAlternating c ≫
        (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) := by
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentAll c)) :=
    plusQ_iso_via c (P.augmentAll c) (P.augmentAll_quasiIso c)
  have : IsIso (DerivedCategory.Plus.Q.map (Q.augmentAll c)) :=
    plusQ_iso_via c (Q.augmentAll c) (Q.augmentAll_quasiIso c)
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let fSite := collectQ.map (Functor.whiskerRight φ.rings (qComplex b))
  let fRes := φ.restrictedAllMap c
  have hL : φ.qDiagramMap c ≫
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (Q.sys.rings ⋙ qComplex b))).inv =
    ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map (DerivedCategory.Q.map fSite) :=
    (Lw).mapDerivedCategoryFactors.inv.naturality fSite
  have h1 : DerivedCategory.Q.map fSite ≫ DerivedCategory.Q.map (restrictRaw c Q) =
      DerivedCategory.Q.map (restrictRaw c P) ≫
        DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map fRes.hom) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, restrictRaw_natural c φ]
  have h2 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map fRes.hom) ≫
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj (Q.restrictedAll c)) =
    (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map fRes)) :=
    (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map fRes)
  have h3 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map fRes)) ≫
      DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (Q.restrictedAll c)) =
    DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
      (genericDerived limAll).map fRes := by
    dsimp only [genericDerived]
    erw [← DerivedCategory.Plus.ι.map_comp, ← DerivedCategory.Plus.ι.map_comp]
    exact congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality fRes)
  have h4 : (genericDerived limAll).map fRes ≫
      (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
        (asIso (DerivedCategory.Plus.Q.map (Q.augmentAll c))))).inv =
    (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).inv ≫
      (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) := by
    dsimp only [genericDerived]
    rw [Iso.comp_inv_eq, Category.assoc]
    have haug : (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) ≫
        (genericDerived limAll).map (Q.augmentAll c) =
      (genericDerived limAll).map (P.augmentAll c) ≫ (genericDerived limAll).map fRes := by
      rw [← (genericDerived limAll).map_comp, ← (genericDerived limAll).map_comp,
        via_augment_natural c φ]
    have hl : (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).hom =
        (genericDerived limAll).map (P.augmentAll c) := rfl
    have hr : (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (Q.augmentAll c))))).hom =
        (genericDerived limAll).map (Q.augmentAll c) := rfl
    erw [hr, haug, ← hl, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  have h5 : (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) ≫
      (genericCompare (Q.raisedNerves c)).inv =
    (genericCompare (P.raisedNerves c)).inv ≫
      (positive (I ⥤ M)).map (φ.alternatingAllMap c) := by
    dsimp only [limAll, EnvelopedSystem.alternatingAll, LabelMap.alternatingAllMap]
    rw [Iso.comp_inv_eq, Category.assoc, genericCompare_natural (φ.raisedNervesMap c),
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hmid : DerivedCategory.Q.map fSite ≫
      (DerivedCategory.Q.map (restrictRaw c Q) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (Q.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (Q.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (Q.augmentAll c))))).inv ≫
        (genericCompare (Q.raisedNerves c)).inv) =
      (DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).inv ≫
        (genericCompare (P.raisedNerves c)).inv) ≫
      (positive (I ⥤ M)).map (φ.alternatingAllMap c) :=
    paste5 h1 h2 h3 h4 h5
  dsimp only [EnvelopedSystem.siteToAlternating]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hL).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·)
          (((Lw).mapDerivedCategory.map_comp _ _).symm.trans
            ((congrArg (Lw).mapDerivedCategory.map hmid).trans
              ((Lw).mapDerivedCategory.map_comp _ _)))).trans
          (Category.assoc _ _ _).symm)))

private theorem restrict_resolve_quasiIso (P : EnvelopedSystem c I)
    (R : (P.restrictedAll c).obj.InjectiveResolution) :
    QuasiIso (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map R.ι)) := by
  let J : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) := ⟨R.cocomplex, R.boundedBelow⟩
  let rAll : P.restrictedAll c ⟶ J := ObjectProperty.homMk R.ι
  let full := restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map rAll.hom
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have heval : (((evaluation I M).obj i).mapHomologicalComplex upZ).map full =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map rAll.hom)) ≫ (limEvalIso J.obj i).inv := by
    have h₀ : (((evaluation I M).obj i).mapHomologicalComplex upZ).map (limRestrictedE c P).inv =
        (limEvalIso (P.restrictedAll c).obj i).inv := by
      ext n : 1
      rfl
    have h₁ := limEvalIso_natural rAll.hom i
    have h₂ : (limEvalIso (P.restrictedAll c).obj i).inv ≫
        (((evaluation I M).obj i).mapHomologicalComplex upZ).map
          ((lim.mapHomologicalComplex upZ).map rAll.hom) =
        (lim.mapHomologicalComplex upZ).map
          ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
            upZ).map rAll.hom) ≫ (limEvalIso J.obj i).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h₁
    let E := ((evaluation I M).obj i).mapHomologicalComplex upZ
    dsimp only [full, restrictRaw]
    rw [Category.assoc, E.map_comp, E.map_comp, h₀]
    erw [h₂]
    exact (Category.assoc _ _ _).symm
  have hpt : QuasiIso (((qLower b).mapHomologicalComplex upZ).map (((P.restrictMap c).app i).hom ≫
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map rAll.hom))) := by
    let G := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((evaluation I M).obj i)
    let w : (P.restricted c).obj i ⟶ G.mapCochainComplexPlus.obj J :=
      G.mapCochainComplexPlus.map rAll
    have hw : QuasiIso w.hom := by
      rw [HomologicalComplex.quasiIso_iff_evaluation]
      intro n
      have h := (HomologicalComplex.quasiIso_iff_evaluation R.ι).mp R.quasiIso n
      exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    have hT (n : ℤ) : Injective ((G.mapCochainComplexPlus.obj J).obj.X n) := by
      have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
      have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
      have := whiskerEvaluation_injective (D := Δ₁) (B := M) i
      exact G.injective_obj_of_injective (R.injective n)
    obtain ⟨e, he⟩ := submap_transfer ((qPoints b).obj (op (P.sys.B i).A)) N (P.index c i) w hw hT
    have hi : IsIso ((lowerSections W).map
        (diagramRestriction (qO b (P.sys.B i).A).obj (P.index c i))) :=
      smallRes_isIso_period c (P.sys.B i).A (P.sys.presentation c i)
    have hq : Plus.Q.map (submap ((qPoints b).obj (op (P.sys.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w) =
        (((sectionsIso N).app (op ((qPoints b).obj (op (P.sys.B i).A)))).hom ≫
          diagramRestriction ((forgetPoint ((qPoints b).obj (op (P.sys.B i).A))).leftOp ⋙ N)
            (P.index c i)) ≫ e.inv :=
      (Iso.eq_comp_inv e).mpr he
    have e₁ : (lowerSections W).map
        (Plus.Q.map (submap ((qPoints b).obj (op (P.sys.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w)) =
        ((lowerSections W).map (((sectionsIso N).app (op ((qPoints b).obj (op (P.sys.B i).A)))).hom) ≫
          (lowerSections W).map
            (diagramRestriction ((forgetPoint ((qPoints b).obj (op (P.sys.B i).A))).leftOp ⋙ N)
              (P.index c i))) ≫
            (lowerSections W).map e.inv :=
      (congrArg (lowerSections W).map hq).trans (((lowerSections W).map_comp _ _).trans
        (congrArg (· ≫ _) ((lowerSections W).map_comp _ _)))
    have hl : IsIso ((lowerSections W).map
        (Plus.Q.map (submap ((qPoints b).obj (op (P.sys.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w))) :=
      (congrArg IsIso e₁).mpr (IsIso.comp_isIso' (IsIso.comp_isIso'
        ((lowerSections W).mapIso ((sectionsIso N).app (op ((qPoints b).obj (op (P.sys.B i).A))))).isIso_hom hi)
        ((lowerSections W).mapIso e.symm).isIso_hom)
    have hQ : IsIso (DerivedCategory.Q.map ((lowerChains b).map
        (submap ((qPoints b).obj (op (P.sys.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w))) :=
      (NatIso.isIso_map_iff (lowerChainsIso b) _).mpr hl
    exact (isIso_Q_map_iff_quasiIso _ _).mp hQ
  have key : QuasiIso (((qLower b).mapHomologicalComplex upZ).map
      ((((evaluation I M).obj i).mapHomologicalComplex upZ).map full)) := by
    rw [heval]
    erw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr hpt
  exact key

/-- Paper: BS Remark 16.16, p. 113. Restriction to the small envelopes computes
the diagram of sections. This is where the literature result enters. -/
theorem EnvelopedSystem.siteToAlternating_isIso (P : EnvelopedSystem c I) :
    IsIso (P.siteToAlternating c) := by
  have hge : (P.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (P.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (P.restrictedAll c).obj
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let J : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) := ⟨R.cocomplex, R.boundedBelow⟩
  let rAll : P.restrictedAll c ⟶ J := ObjectProperty.homMk R.ι
  have : IsIso (DerivedCategory.Plus.Q.map (P.augmentAll c)) :=
    plusQ_iso_via c (P.augmentAll c) (P.augmentAll_quasiIso c)
  have : IsIso (DerivedCategory.Plus.Q.map rAll) :=
    plusQ_iso_via c rAll R.quasiIso
  have : IsIso (limAll.rightDerivedFunctorPlusUnit.app J) :=
    unit_isIso_of_injective limAll J R.injective
  have hq : QuasiIso (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom)) :=
    restrict_resolve_quasiIso c P R
  have hQiso : IsIso (DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr hq
  have hLwIso : IsIso ((Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom))) :=
    (NatIso.isIso_map_iff (Lw).mapDerivedCategoryFactors _).mpr hQiso
  have hfac : DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
      DerivedCategory.Q.map (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
    have hnat1 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) =
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) :=
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map rAll)
    have hnat2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map rAll)) := by
      have hn := congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality rAll)
      rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at hn
      exact hn
    have hnat3 : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hnat2.symm
    rw [hnat3, ← Category.assoc ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app _),
      ← hnat1, DerivedCategory.Q.map_comp]
    simp only [Category.assoc]
  let m1 := DerivedCategory.Q.map (restrictRaw c P) ≫
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
        (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
      DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c))
  let m2 := (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (P.augmentAll c))))).inv
  let m3 := (genericCompare (P.raisedNerves c)).inv
  have hmidIso : IsIso ((Lw).mapDerivedCategory.map m1) := by
    dsimp only [m1]
    rw [hfac, (Lw).mapDerivedCategory.map_comp, (Lw).mapDerivedCategory.map_comp,
      (Lw).mapDerivedCategory.map_comp]
    infer_instance
  have hsplit : P.siteToAlternating c =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map m1 ≫
        (Lw).mapDerivedCategory.map m2 ≫
        (Lw).mapDerivedCategory.map m3 := by
    have hcomp : (Lw).mapDerivedCategory.map (m1 ≫ m2 ≫ m3) =
        (Lw).mapDerivedCategory.map m1 ≫ (Lw).mapDerivedCategory.map m2 ≫
          (Lw).mapDerivedCategory.map m3 :=
      ((Lw).mapDerivedCategory.map_comp m1 (m2 ≫ m3)).trans
        (congrArg (_ ≫ ·) ((Lw).mapDerivedCategory.map_comp m2 m3))
    have hassoc : m1 ≫ m2 ≫ m3 =
        DerivedCategory.Q.map (restrictRaw c P) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          m2 ≫ m3 := by
      dsimp only [m1]
      simp only [Category.assoc]
    exact congrArg (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫ ·)
      ((congrArg (Lw).mapDerivedCategory.map hassoc.symm).trans hcomp)
  have hm2 : IsIso ((Lw).mapDerivedCategory.map m2) := inferInstance
  have hm3 : IsIso ((Lw).mapDerivedCategory.map m3) := inferInstance
  have hinv : IsIso (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv) :=
    inferInstance
  have hall : IsIso (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map m1 ≫ (Lw).mapDerivedCategory.map m2 ≫
        (Lw).mapDerivedCategory.map m3) :=
    IsIso.comp_isIso' hinv (IsIso.comp_isIso' hmidIso (IsIso.comp_isIso' hm2 hm3))
  exact (congrArg IsIso hsplit).mpr hall

/-- Paper: BS Remark 16.16, p. 113. Choice-free canonical isomorphism from lowered
alternating cochains to the coherent q-crystalline complex of diagrams. -/
def EnvelopedSystem.alternatingSite (P : EnvelopedSystem c I) :
    (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≅
      DerivedCategory.Q.obj (collectQ.obj (P.sys.rings ⋙ qLowerComplex b)) :=
  (@asIso _ _ _ _ (P.siteToAlternating c) (P.siteToAlternating_isIso c)).symm

/-- Naturality of `alternatingSite` with respect to any `LabelMap`. -/
theorem LabelMap.alternatingSite_natural {P Q : EnvelopedSystem c I} (φ : LabelMap P.sys Q.sys) :
    (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) ≫
        (Q.alternatingSite c).hom =
      (P.alternatingSite c).hom ≫ φ.qDiagramMap c := by
  have : IsIso (P.siteToAlternating c) := P.siteToAlternating_isIso c
  have : IsIso (Q.siteToAlternating c) := Q.siteToAlternating_isIso c
  dsimp only [EnvelopedSystem.alternatingSite, Iso.symm_hom, asIso_inv]
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (φ.siteToAlternating_natural c).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Canonical coherent comparison between the realized normalized period envelopes and
the localized q-crystalline diagram, functorial in all strict `LabelMap`s. -/
def EnvelopedSystem.canonicalPeriodSiteIso (P : EnvelopedSystem c I) :
    P.sys.periodRealization c ≅ DerivedCategory.Q.obj (collectQ.obj (P.sys.rings ⋙ qLowerComplex b)) :=
  P.periodExactRealizationIso c ≪≫
    P.normalizedAlternating c ≪≫
    P.alternatingSite c

/-- Full strict naturality of `canonicalPeriodSiteIso` with respect to any `LabelMap`. -/
theorem LabelMap.canonicalPeriodSiteIso_natural {P Q : EnvelopedSystem c I}
    (φ : LabelMap P.sys Q.sys) :
    φ.periodRealizationMap c ≫ (Q.canonicalPeriodSiteIso c).hom =
      (P.canonicalPeriodSiteIso c).hom ≫ φ.qDiagramMap c := by
  dsimp only [EnvelopedSystem.canonicalPeriodSiteIso, Iso.trans_hom]
  rw [← Category.assoc, φ.periodExactRealizationIso_natural c, Category.assoc,
    ← Category.assoc (φ.exactRealizationMap c), φ.normalizedAlternating_natural c,
    Category.assoc, φ.alternatingSite_natural c, Category.assoc, Category.assoc]

/-- Evaluation naturality of `canonicalPeriodSiteIso` along arrows of `I`. -/
theorem EnvelopedSystem.canonicalPeriodSiteIso_eval_natural (P : EnvelopedSystem c I) {i j : I}
    (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app (P.sys.periodRealization c) ≫
        ((evaluation I Mw).obj j).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app
          (DerivedCategory.Q.obj (collectQ.obj (P.sys.rings ⋙ qLowerComplex b))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).naturality _).symm

/-- Componentwise formula for `toAlternating`. -/
theorem EnvelopedSystem.toAlternating_app_f (P : EnvelopedSystem c I) (i : I) (n : ℕ) :
    ((P.toAlternating c).app i).f n =
      (U₁).map ((viaInclusion ((P.nerveModules c).obj i)).f n) := by
  rfl

/-- Defining formula of `toExtended` at an index. -/
theorem EnvelopedSystem.toExtended_app (P : EnvelopedSystem c I) (i : I) :
    (P.toExtended c).app i =
      ((U₁).mapExtendIso
          ((Hab.PeriodNormalization.moduleNormalization W).obj ((P.nerveModules c).obj i))
          emb).hom ≫
        HomologicalComplex.extendMap ((P.toAlternating c).app i) emb := by
  rfl

/-- Defining formula of `normalizedAlternating`. -/
theorem EnvelopedSystem.normalizedAlternating_hom (P : EnvelopedSystem c I) :
    (P.normalizedAlternating c).hom =
      DerivedCategory.Q.map (collectQ.map (P.toExtended c)) ≫
      DerivedCategory.Q.map
        (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).inv ≫
      DerivedCategory.Q.map ((Lw).mapExtendIso (P.alternatingAll c) emb).inv ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).inv := by
  rfl

/-- Evaluated at an index, `normalizedAlternating` is the lift of the inclusion
of joint kernels; on alternating cochains all the identifications are identities. -/
theorem EnvelopedSystem.normalizedAlternating_eval (P : EnvelopedSystem c I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map ((P.normalizedAlternating c).hom ≫
        ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
      (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw) i).hom =
    (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
        qLiftChains W) i).hom ≫
      DerivedCategory.Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
        (((U₁).mapHomologicalComplex upN).map (viaInclusion ((P.nerveModules c).obj i)) ≫
          (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
          (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
            ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
  have h₀ : (P.normalizedAlternating c).hom ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom) =
      DerivedCategory.Q.map (collectQ.map (P.toExtended c)) := by
    let E := DerivedCategory.Q.mapIso
        (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).symm ≪≫
      DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm
    have e₁ : (P.normalizedAlternating c).hom ≫ E.inv =
        DerivedCategory.Q.map (collectQ.map (P.toExtended c)) := by
      show (@asIso _ _ _ _ (DerivedCategory.Q.map (collectQ.map (P.toExtended c)))
        ((collectQ_isIso_iff _).mpr (toExtended_quasiIso c P)) ≪≫ E).hom ≫ E.inv = _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) E.hom_inv_id).trans (Category.comp_id _))
    simp only [E, Iso.trans_inv, Iso.symm_inv, Category.assoc] at e₁
    rw [DerivedCategory.Q.map_comp]
    exact e₁
  have h₁ := ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map (P.toExtended c))
  exact (congrArg (fun x => ((evaluation I Mw).obj i).mapDerivedCategory.map x ≫
    ((evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app _) h₀).trans h₁

/-- Defining formula of `siteToAlternating`. -/
theorem EnvelopedSystem.siteToAlternating_eq (P : EnvelopedSystem c I) :
    P.siteToAlternating c =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.sys.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map
        (DerivedCategory.Q.map
            (collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
              (HomologicalComplex.Hom.isoOfComponents
                (fun n => NatIso.ofComponents
                  (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
                  (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom
                    ((P.restrictedAll c).obj.X n) f))
                (fun n m _ => NatTrans.ext (funext fun i =>
                  (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))).inv) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map
            ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          (DerivedCategory.Plus.ι.mapIso
            ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
              (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map (P.augmentAll c))
                (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
                  (P.augmentAll_quasiIso c))))).inv ≫
          (genericCompare (P.raisedNerves c)).inv) := by rfl

/-- The inverse of `alternatingSite` is the canonical map from the site. -/
theorem EnvelopedSystem.alternatingSite_inv (P : EnvelopedSystem c I) :
    (P.alternatingSite c).inv = P.siteToAlternating c := by rfl

/-- Defining formula of `canonicalPeriodSiteIso`. -/
theorem EnvelopedSystem.canonicalPeriodSiteIso_hom (P : EnvelopedSystem c I) :
    (P.canonicalPeriodSiteIso c).hom =
      (P.periodExactRealizationIso c).hom ≫ (P.normalizedAlternating c).hom ≫
        (P.alternatingSite c).hom := by rfl

end CanonicalSite

/-! ### Independence of the envelopes, and the period envelopes -/

/-- Paper: BS Remark 16.16, p. 113. Two families of small envelopes for the
same labelled system give the same comparison with the site, as an equality
of isomorphisms in the derived category of diagrams. -/
theorem EnvelopedSystem.canonicalPeriodSiteIso_unique (P : System I)
    (E E' : ∀ i, SmallEnvelopes b (P.B i).A (P.presentation c i)) :
    EnvelopedSystem.canonicalPeriodSiteIso c ⟨P, E⟩ =
      EnvelopedSystem.canonicalPeriodSiteIso c ⟨P, E'⟩ := by
  have h := LabelMap.canonicalPeriodSiteIso_natural c (P := ⟨P, E⟩) (Q := ⟨P, E'⟩) (LabelMap.id P)
  apply Iso.ext
  exact (((congrArg (· ≫ _) (LabelMap.periodRealizationMap_id c P)).trans
    (Category.id_comp _)).symm.trans (h.trans
      ((congrArg (_ ≫ ·) (LabelMap.qDiagramMap_id c P)).trans (Category.comp_id _)))).symm

namespace System
variable (P : System I)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
A labelled system with its own period blocks as the small envelopes. -/
@[expose, reducible] def periodEnveloped : EnvelopedSystem c I where
  sys := P
  env i := periodEnvelopes c (P.B i).q (P.B i).A (P.B i).φ

/-- The period blocks as a diagram of q-PD tests. -/
@[expose] def periodTestFamily :
    I ⥤ AsSmall.{1} SimplexCategory ⥤ AsSmall.{1} (QTest b) :=
  (P.periodEnveloped c).testFamily c

/-- The nerves of the period envelopes, with all substitutions. -/
@[expose] def periodSmallNerves : I ⥤ CosimplicialObject (CommAlgCat.{0} W) :=
  (P.periodEnveloped c).exactNerves c

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The normalized period cochains
and the normalized nerve of the period envelopes, after realization. -/
def periodExactRealizationIso_unconditional :
    P.periodRealization c ≅ (P.periodEnveloped c).exactRealization c :=
  (P.periodEnveloped c).periodExactRealizationIso c

/-- The normalized and the alternating cochains of the period envelopes. -/
def periodNormalizedAlternating : (P.periodEnveloped c).exactRealization c ≅
    (Lw).mapDerivedCategory.obj
      ((positive (I ⥤ M)).obj ((P.periodEnveloped c).alternatingAll c)) :=
  (P.periodEnveloped c).normalizedAlternating c

/-- Paper: BS Remark 16.16, p. 113. The canonical map from the site to the
alternating cochains of the period envelopes. Its definition uses no result
quoted from the literature. -/
def periodSiteToAlternating :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      (Lw).mapDerivedCategory.obj
        ((positive (I ⥤ M)).obj ((P.periodEnveloped c).alternatingAll c)) :=
  (P.periodEnveloped c).siteToAlternating c

/-- Paper: BS Remark 16.16, p. 113. The alternating cochains of the period
envelopes compute the coherent q-crystalline complex. -/
def periodAlternatingSite :
    (Lw).mapDerivedCategory.obj
        ((positive (I ⥤ M)).obj ((P.periodEnveloped c).alternatingAll c)) ≅
      DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  (P.periodEnveloped c).alternatingSite c

/-- The inverse of `periodAlternatingSite` is the canonical map. -/
theorem periodAlternatingSite_inv :
    (P.periodAlternatingSite c).inv = P.periodSiteToAlternating c := by rfl

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark
16.16. The canonical comparison of the realized normalized period envelopes
with the q-crystalline complex of the diagram, through the period envelopes. -/
def canonicalPeriodSiteIso_unconditional :
    P.periodRealization c ≅
      DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  (P.periodEnveloped c).canonicalPeriodSiteIso c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The coherent comparison through
the period envelopes. It is the canonical comparison: the construction makes
no choice of an injective replacement. -/
def periodSiteIso_unconditional :
    P.periodRealization c ≅
      DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  P.canonicalPeriodSiteIso_unconditional c

/-- The two names denote the same comparison. -/
theorem periodSiteIso_unconditional_eq_canonical :
    P.periodSiteIso_unconditional c = P.canonicalPeriodSiteIso_unconditional c := by rfl

/-- Defining formula of `canonicalPeriodSiteIso_unconditional`. -/
theorem canonicalPeriodSiteIso_unconditional_hom :
    (P.canonicalPeriodSiteIso_unconditional c).hom =
      (P.periodExactRealizationIso_unconditional c).hom ≫
        (P.periodNormalizedAlternating c).hom ≫ (P.periodAlternatingSite c).hom := by rfl

/-- Paper: BS Remark 16.16, p. 113. Any family of small envelopes of the
labelled presentations computes the same comparison. -/
theorem canonicalPeriodSiteIso_unconditional_eq_of_envelopes
    (E : ∀ i, SmallEnvelopes b (P.B i).A (P.presentation c i)) :
    P.canonicalPeriodSiteIso_unconditional c =
      EnvelopedSystem.canonicalPeriodSiteIso c ⟨P, E⟩ :=
  EnvelopedSystem.canonicalPeriodSiteIso_unique c P _ E

/-- Naturality of the comparison along the arrows of the poset, after
evaluation at the two indices. -/
theorem canonicalPeriodSiteIso_unconditional_eval_natural {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app (P.periodRealization c) ≫
        ((evaluation I Mw).obj j).mapDerivedCategory.map
          (P.canonicalPeriodSiteIso_unconditional c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map
          (P.canonicalPeriodSiteIso_unconditional c).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app
          (DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).naturality _).symm

end System

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Strict naturality of the
unconditional comparison for every map of labelled systems, including label
maps which are not injective. -/
theorem LabelMap.canonicalPeriodSiteIso_unconditional_natural {P Q : System I}
    (φ : LabelMap P Q) :
    φ.periodRealizationMap c ≫ (Q.canonicalPeriodSiteIso_unconditional c).hom =
      (P.canonicalPeriodSiteIso_unconditional c).hom ≫ φ.qDiagramMap c :=
  LabelMap.canonicalPeriodSiteIso_natural c (P := P.periodEnveloped c)
    (Q := Q.periodEnveloped c) φ

end Enveloped

end PeriodLabels
end Masullo.Foundations.PrismaticSite
