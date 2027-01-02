module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeDetection
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalMates

/-!
# Kummer nerves inside an ambient analytic space

Paper: Complete I.3.5.3.1, pp. 102–103. Use the column of a framed ring over an ambient
space to transport its Kummer cover and the simplicial powers of that cover.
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

open Principal Principal.Tuple
open scoped Simplicial
variable {E : Space c}
local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "Site" B:max => AnalyticProEtale (Space.space B) (Space.analytic B)
local notation "J" B:max => ProEtale.analyticTopology (Space.space B) (Space.analytic B)

/-- A framed factor embedded as an open in the ambient space. -/
structure Column (E : Space c) where
  factor : Factor
  projection : Map c E (affine c (Factor.rings.obj factor))
  [immersion : PreAdicSpace.IsOpenImmersion projection.hom.hom]

attribute [instance] Column.immersion

namespace Column
variable {c} (X : Column c E)
local notation "R" => Factor.rings.obj (Column.factor X)
local notation "F" => Factor.frames (Column.factor X)

/-- The inclusion with the affine source written explicitly. -/
@[expose] def incl : affineGeneric c R ⟶ E.space := X.projection.hom

instance incl_open : PreAdicSpace.IsOpenImmersion X.incl.hom := X.immersion

local notation "j" => Column.incl X
local notation "hX" => Space.analytic E
local notation "post" => analyticProPost j hX (hA R)
local notation "tower" => TiltedCech.periodNerveCover c (E := R) F ⊥
local notation "baseIso" => analyticProPostTerminal j hX (hA R) (TiltedCech.Cover.top tower)

/-- The affine chart as an object of the small étale site. -/
@[expose] def analyticObject : AnalyticEtale E.space :=
  AnalyticEtale.mk j (.of_isOpenImmersion j (hX).isAnalytic)

/-- The same chart as a constant pro-object. -/
@[expose] def analyticProObject := (ν_X E.space hX).obj X.analyticObject

/-- Paper: Complete I.3.5.3.1, p. 102. The period diagram of the localized
frame, viewed as a simplicial object over the original affine. -/
@[expose] def chartNerve : SimplicialObject (Site E) :=
  (TiltedCech.periodDiagram c (E := R) F ⊥).leftOp ⋙ post

/-- The enlarged Kummer tower on the piece, viewed over the original affine. -/
@[expose] def chartTower : Site E :=
  (post).obj (periodObject c (E := R) F ⊥)

/-- The map to the constant chart induced by the covering of the piece. -/
@[expose] def chartCover : X.chartTower ⟶ X.analyticProObject :=
  (post).map (ProEtale.periodCover c (E := R) F ⊥) ≫ (baseIso).hom

/-- Maps into the constant open chart agree, even for an empty open. -/
theorem analyticProObject_unique {V : Site E} (a b : V ⟶ X.analyticProObject) : a = b :=
  proImmersion_unique hX (W := X.analyticObject) X.immersion a b

/-- Augment by the map to the terminal tower of the piece in every degree. -/
@[expose] def chartAugmentation :
    X.chartNerve ⟶ (Functor.const _).obj (X.analyticProObject) where
  app _ := (post).map ((tower).top.from _) ≫ (baseIso).hom
  naturality _ _ _ := X.analyticProObject_unique _ _

/-- The vertex projections transported from the period diagram. -/
@[expose] def chartProj (n : ℕ) (i : Fin (n + 1)) :
    (X.chartNerve).obj (op ⦋n⦌) ⟶ X.chartTower :=
  (post).map ((tower).proj ⦋n⦌ i)

/-- The tower covers the constant open chart in the ambient pro-étale site. -/
theorem chartCover_mem :
    Sieve.generate (Presieve.singleton (X.chartCover)) ∈
      (J E) (X.analyticProObject) :=
  (analyticProPostNerve j hX (hA R) tower).1

/-- Every vertex gives the same augmentation. -/
theorem chartProj_cover (n : ℕ) (i : Fin (n + 1)) :
    X.chartProj n i ≫ X.chartCover = (X.chartAugmentation).app (op ⦋n⦌) :=
  X.analyticProObject_unique _ _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The fibre powers over the
open chart are absolute powers, since each tuple has a first vertex and
every vertex gives the same map to the chart. -/
theorem chartPowerNerve : IsPowerNerve (X.chartNerve) (X.chartProj) where
  power n V q := by
    obtain ⟨v, hv, uniq⟩ :=
      (analyticProPostNerve j hX (hA R) tower).2.2.2
        ⦋n⦌ V (q 0 ≫ X.chartCover) q (fun _ => X.analyticProObject_unique _ _)
    exact ⟨v, hv.2, fun w hw => uniq w ⟨X.analyticProObject_unique _ _, hw⟩⟩
  map σ i :=
    (analyticProPostNerve j hX (hA R) tower).2.1 σ i

end Column

section Transport

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  {F : C ⥤ B} {G : B ⥤ C} {U Y : C} {W : B}

private theorem chartUniqueOfIso (adj : G ⊣ F) (e : W ≅ F.obj U)
    (h : ∀ {V : C} (a b : V ⟶ U), a = b) {V : B} (a b : V ⟶ W) : a = b :=
  (cancel_mono e.hom).mp ((adj.homEquiv V U).symm.injective (h _ _))

private theorem chartSingletonOfIso {L : GrothendieckTopology C} {K : GrothendieckTopology B}
    (hf : CoverPreserving L K F) (e : W ≅ F.obj U) {f : Y ⟶ U}
    (h : Sieve.generate (Presieve.singleton f) ∈ L U) :
    Sieve.generate (Presieve.singleton (F.map f ≫ e.inv)) ∈ K W := by
  have hm := hf.cover_preserve h
  rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton] at hm
  refine K.superset_covering ?_ (K.pullback_stable e.hom hm)
  intro Z a ha
  obtain ⟨_, b, _, hg, hb⟩ := ha
  cases hg
  exact ⟨_, b, _, Presieve.singleton_self _, by
    rw [← Category.assoc, hb, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

private theorem chartPowerOfIso (adj : G ⊣ F) {Z : C} (e : W ≅ F.obj Z)
    {n : ℕ} {π : Fin (n + 1) → (Z ⟶ Y)} (h : IsPower π) :
    IsPower (fun i => e.hom ≫ F.map (π i)) := by
  intro V u
  obtain ⟨v, hv, uniq⟩ := h (G.obj V) (fun i => (adj.homEquiv V Y).symm (u i))
  refine ⟨adj.homEquiv V Z v ≫ e.inv, fun i => ?_, fun w hw => ?_⟩
  · rw [Category.assoc, e.inv_hom_id_assoc, ← adj.homEquiv_naturality_right, hv,
      Equiv.apply_symm_apply]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    apply (adj.homEquiv V Z).symm.injective
    rw [Equiv.symm_apply_apply]
    apply uniq
    intro i
    rw [← adj.homEquiv_naturality_right_symm, Category.assoc, hw]

private theorem chartNerveOfIso (adj : G ⊣ F) {P : SimplicialObject C}
    {Q : SimplicialObject B} (e : Q ≅ P ⋙ F)
    {π : ∀ n : ℕ, Fin (n + 1) → (P.obj (op ⦋n⦌) ⟶ Y)} (h : IsPowerNerve P π) :
    IsPowerNerve Q (fun n i => e.hom.app (op ⦋n⦌) ≫ F.map (π n i)) where
  power n := chartPowerOfIso adj (e.app _) (h.power n)
  map σ i := by
    rw [← Category.assoc, e.hom.naturality, Category.assoc, Functor.comp_map,
      ← F.map_comp, h.map]

end Transport

variable {D : Type 1} [Category.{0} D] (X : D → Column c E)

/-- Transport the projections and augmentation along the given isomorphisms.
Uniqueness of maps to the base gives naturality in both indices, so the
isomorphisms only need to be specified separately at each index. -/
@[expose] def columnRowsAlong {B : Type 1} [Category.{0} B]
    {F : Site E ⥤ B} {G : B ⥤ Site E} {K : GrothendieckTopology B}
    (adj : G ⊣ F) (hf : CoverPreserving (J E) K F)
    (P : SimplicialObject (D ⥤ B)) (T : D ⥤ B)
    (e : ∀ d, nerveAt P d ≅ (X d).chartNerve ⋙ F)
    (t : ∀ d, T.obj d ≅ F.obj ((X d).analyticProObject)) :
    Augments P T × CechCovering K T P :=
  have uniq : ∀ d (V : B) (a b : V ⟶ T.obj d), a = b := by
    intro d V a b
    exact chartUniqueOfIso adj (t d) ((X d).analyticProObject_unique) a b
  let H : CechCovering K T P :=
    { cover := fun d => F.obj ((X d).chartTower)
      toBase := fun d => F.map ((X d).chartCover) ≫ (t d).inv
      covers := by
        intro d
        exact chartSingletonOfIso hf (t d) ((X d).chartCover_mem)
      proj := fun d n i => (e d).hom.app (op ⦋n⦌) ≫ F.map ((X d).chartProj n i)
      nerve := by
        intro d
        exact chartNerveOfIso adj (e d) ((X d).chartPowerNerve)
      unique := uniq }
  let a : Augments P T :=
    { app := fun n =>
        { app := fun d => (e d).hom.app n ≫
            F.map (((X d).chartAugmentation).app n) ≫ (t d).inv
          naturality := fun _ d _ => uniq d _ _ _ }
      naturality := fun _ => NatTrans.ext (funext fun d => uniq d _ _ _) }
  (a, H)

/-- Package the individual columns on a common index. -/
@[expose] def columnRows (P : SimplicialObject (D ⥤ Site E)) (T : D ⥤ Site E)
    (e : ∀ d, nerveAt P d ≅ (X d).chartNerve)
    (t : ∀ d, T.obj d ≅ (X d).analyticProObject) :
    Augments P T × CechCovering (J E) T P :=
  columnRowsAlong c X (B := Site E) (F := 𝟭 _) (G := 𝟭 _) Adjunction.id
    (idCoverPreserving (J E)) P T e t

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
