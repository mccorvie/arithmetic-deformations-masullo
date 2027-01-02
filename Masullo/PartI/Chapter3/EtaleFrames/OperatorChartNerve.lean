module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPost
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFormalPieces
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Refinement
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Global
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Site
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Augmentation

/-!
# Čech nerves of framed principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. Postcompose the period tower on
each piece with its open immersion. The base is subterminal, so the
nonempty fibre powers are absolute powers. This gives augmented rows
both on the affine generic fibre and on the generic fibre of the smooth model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory Opposite AnalyticSite ProEtale DerivedCech
open AOmega.GlobalComparison AOmega.PrincipalOpens affineGeneric
open scoped Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory}

local notation "hA" B:max => affineGeneric_isLocallyNoetherianAnalytic c B
local notation "Site" B:max => AnalyticProEtale (affineGeneric c B) (hA B)
local notation "affTopology" B:max => ProEtale.analyticTopology (affineGeneric c B) (hA B)

namespace Principal.Piece

variable (X : Piece R) (s : Set.Ici (X.frame.completedUnits (.period c)))

local instance chartOpenImmersion :
    TauCeti.PreAdicSpace.IsOpenImmersion (affineGenericMap c X.base).hom :=
  isOpenImmersion_toAway c R X.a

local notation "post" => analyticProPost (affineGenericMap c X.base) (hA R) (hA X.ring)
local notation "tower" => TiltedCech.periodNerveCover c (E := X.ring) X.frame s
local notation "baseIso" => analyticProPostTerminal (affineGenericMap c X.base)
  (hA R) (hA X.ring) (TiltedCech.Cover.top tower)

/-- Paper: Complete I.3.5.3.1, p. 102. The period diagram of the localized
frame, viewed as a simplicial object over the original affine. -/
@[expose] def chartNerve : SimplicialObject (Site R) :=
  (TiltedCech.periodDiagram c (E := X.ring) X.frame s).leftOp ⋙ post

/-- The enlarged Kummer tower on the piece, viewed over the original affine. -/
@[expose] def chartTower : Site R :=
  (post).obj (periodObject c (E := X.ring) X.frame s)

/-- The map to the constant chart induced by the covering of the piece. -/
@[expose] def chartCover : X.chartTower c s ⟶ X.analyticProObject c :=
  (post).map (ProEtale.periodCover c (E := X.ring) X.frame s) ≫ (baseIso).hom

/-- Maps into the constant open chart agree, even for an empty open. -/
theorem analyticProObject_unique {V : Site R} (a b : V ⟶ X.analyticProObject c) : a = b :=
  proImmersion_unique (hA R) (W := X.analyticObject c) (chartOpenImmersion c X) a b

/-- Augment by the map to the terminal tower of the piece in every degree. -/
@[expose] def chartAugmentation :
    X.chartNerve c s ⟶ (Functor.const _).obj (X.analyticProObject c) where
  app _ := (post).map ((tower).top.from _) ≫ (baseIso).hom
  naturality _ _ _ := X.analyticProObject_unique c _ _

/-- The vertex projections transported from the period diagram. -/
@[expose] def chartProj (n : ℕ) (i : Fin (n + 1)) :
    (X.chartNerve c s).obj (op ⦋n⦌) ⟶ X.chartTower c s :=
  (post).map ((tower).proj ⦋n⦌ i)

/-- The tower covers the constant open chart in the ambient pro-étale site. -/
theorem chartCover_mem :
    Sieve.generate (Presieve.singleton (X.chartCover c s)) ∈
      (affTopology R) (X.analyticProObject c) :=
  (analyticProPostNerve (affineGenericMap c X.base) (hA R) (hA X.ring) tower).1

/-- Every vertex gives the same augmentation. -/
theorem chartProj_cover (n : ℕ) (i : Fin (n + 1)) :
    X.chartProj c s n i ≫ X.chartCover c s = (X.chartAugmentation c s).app (op ⦋n⦌) :=
  X.analyticProObject_unique c _ _

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The fibre powers over the
open chart are absolute powers, since each tuple has a first vertex and
every vertex gives the same map to the chart. -/
theorem chartPowerNerve : IsPowerNerve (X.chartNerve c s) (X.chartProj c s) where
  power n V q := by
    obtain ⟨v, hv, uniq⟩ :=
      (analyticProPostNerve (affineGenericMap c X.base) (hA R) (hA X.ring) tower).2.2.2
        ⦋n⦌ V (q 0 ≫ X.chartCover c s) q (fun _ => X.analyticProObject_unique c _ _)
    exact ⟨v, hv.2, fun w hw => uniq w ⟨X.analyticProObject_unique c _ _, hw⟩⟩
  map σ i :=
    (analyticProPostNerve (affineGenericMap c X.base) (hA R) (hA X.ring) tower).2.1 σ i

/-- The equation defining the analytic piece cuts out its marked formal open. -/
theorem principalFormalOpen_eq :
    X.principalFormalOpen c = ⟨X.formalOpen c⟩ := rfl

end Principal.Piece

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

namespace CoverRows

open Principal

variable {D : Type 1} [Category.{0} D] (X : D → Piece R)
  (s : ∀ d, Set.Ici ((X d).frame.completedUnits (.period c)))

/-- Transport the projections and augmentation along the given isomorphisms.
Uniqueness of maps to the base gives naturality in both indices, so the
isomorphisms only need to be specified separately at each index. -/
@[expose] def chartRowsAlong {B : Type 1} [Category.{0} B]
    {F : Site R ⥤ B} {G : B ⥤ Site R} {K : GrothendieckTopology B}
    (adj : G ⊣ F) (hf : CoverPreserving (affTopology R) K F)
    (P : SimplicialObject (D ⥤ B)) (T : D ⥤ B)
    (e : ∀ d, nerveAt P d ≅ (X d).chartNerve c (s d) ⋙ F)
    (t : ∀ d, T.obj d ≅ F.obj ((X d).analyticProObject c)) :
    Augments P T × CechCovering K T P :=
  have uniq : ∀ d (V : B) (a b : V ⟶ T.obj d), a = b := by
    intro d V a b
    exact chartUniqueOfIso adj (t d) ((X d).analyticProObject_unique c) a b
  let H : CechCovering K T P :=
    { cover := fun d => F.obj ((X d).chartTower c (s d))
      toBase := fun d => F.map ((X d).chartCover c (s d)) ≫ (t d).inv
      covers := by
        intro d
        exact chartSingletonOfIso hf (t d) ((X d).chartCover_mem c (s d))
      proj := fun d n i => (e d).hom.app (op ⦋n⦌) ≫ F.map ((X d).chartProj c (s d) n i)
      nerve := by
        intro d
        exact chartNerveOfIso adj (e d) ((X d).chartPowerNerve c (s d))
      unique := uniq }
  let a : Augments P T :=
    { app := fun n =>
        { app := fun d => (e d).hom.app n ≫
            F.map (((X d).chartAugmentation c (s d)).app n) ≫ (t d).inv
          naturality := fun _ d _ => uniq d _ _ _ }
      naturality := fun _ => NatTrans.ext (funext fun d => uniq d _ _ _) }
  (a, H)

section Packaging

private theorem packageChartRows {B : Type 1} [Category.{0} B]
    {P : SimplicialObject (D ⥤ B)} {T : D ⥤ B} {K : GrothendieckTopology B}
    (rows : Augments P T × CechCovering K T P) (ε : ∀ n, P.obj n ⟶ T) :
    ∃ a : Augments P T, a.app = ε ∧ Nonempty (CechCovering K T P) :=
  ⟨rows.1, funext fun _ => NatTrans.ext (funext fun d => rows.2.unique d _ _ _), ⟨rows.2⟩⟩

end Packaging

section Affine

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Augmented Čech rows for a
diagram of framed pieces over one affine generic fibre. -/
@[expose] def chartRows (P : SimplicialObject (D ⥤ Site R)) (T : D ⥤ Site R)
    (e : ∀ d : D, nerveAt (D := D) (C := Site R) P d ≅ (X d).chartNerve c (s d))
    (t : ∀ d, T.obj d ≅ (X d).analyticProObject c) :
    Augments P T × CechCovering (affTopology R) T P :=
  chartRowsAlong c X s (B := Site R) (F := 𝟭 _) (G := 𝟭 _) Adjunction.id
    (idCoverPreserving (affTopology R)) P T e t

/-- Any given family of natural augmentation maps agrees with the transported
ones and supplies the augmentation for the same Čech covering. -/
theorem chartRows_package (P : SimplicialObject (D ⥤ Site R)) (T : D ⥤ Site R)
    (ε : ∀ n, P.obj n ⟶ T)
    (e : ∀ d : D, nerveAt (D := D) (C := Site R) P d ≅ (X d).chartNerve c (s d))
    (t : ∀ d, T.obj d ≅ (X d).analyticProObject c) :
    ∃ a : Augments P T, a.app = ε ∧ Nonempty (CechCovering (affTopology R) T P) :=
  packageChartRows (chartRows c X s P T e t) ε

end Affine

local notation "model" => smoothModel c R
local notation "rigidMap" => Iso.hom (smoothModelRigidIso c R)
local notation "changeSite" => proChange rigidMap (hA R) (rigid_analytic model)
local notation "modelSite" => AnalyticProEtale (Analytification.ModelCover.rigid model)
  (rigid_analytic model)
local notation "modelTopology" => ProEtale.analyticTopology (Analytification.ModelCover.rigid model)
  (rigid_analytic model)

section Model

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The rows on the generic fibre
of the smooth model augment to the images of the marked formal opens under
formal specialization. -/
@[expose] def formalChartRows (P : SimplicialObject (D ⥤ modelSite)) (T : D ⥤ modelSite)
    (e : ∀ d : D, nerveAt (D := D) (C := modelSite) P d ≅
      (X d).chartNerve c (s d) ⋙ changeSite)
    (t : ∀ d, T.obj d ≅ (ν_formal model).obj ⟨(X d).formalOpen c⟩) :
    Augments P T × CechCovering modelTopology T P :=
  letI : (changeSite).IsEquivalence := by
    exact FixedCech.Rigid.proEquivalence rigidMap (hA R) (rigid_analytic model)
  chartRowsAlong c X s (B := modelSite) (F := changeSite)
    (changeSite).asEquivalence.symm.toAdjunction
    (proChange_coverPreserving rigidMap (hA R) (rigid_analytic model)) P T e
    (fun d => t d ≪≫ ((X d).analyticFormalIso c).symm)

/-- Package prescribed natural augmentation maps on the smooth model with
the covering transported along the rigid isomorphism. -/
theorem formalChartRows_package (P : SimplicialObject (D ⥤ modelSite)) (T : D ⥤ modelSite)
    (ε : ∀ n, P.obj n ⟶ T)
    (e : ∀ d : D, nerveAt (D := D) (C := modelSite) P d ≅
      (X d).chartNerve c (s d) ⋙ changeSite)
    (t : ∀ d, T.obj d ≅ (ν_formal model).obj ⟨(X d).formalOpen c⟩) :
    ∃ a : Augments P T, a.app = ε ∧ Nonempty (CechCovering modelTopology T P) :=
  packageChartRows (formalChartRows c X s P T e t) ε

end Model
end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
