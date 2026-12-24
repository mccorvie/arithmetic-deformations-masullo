module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Period

/-!
# Base change of integral functions on towers

Paper: Complete, Theorem I.3.5.3.1, p. 102, BMS §5.2.
The chart projections pull integral functions back. Extend this map to
pro-objects using all their projections to constant towers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {D : Type*} [Category* D] [HasCofilteredLimitsOfSize.{0,0} D]
    (F : C ⥤ B) (G : B ⥤ D) (H : C ⥤ D) (e : F ⋙ G ⟶ H)

private def projectionCone (X : Pro C) : Cone (Pro.diagram H X) :=
  let a := Functor.whiskerLeft (CostructuredArrow.proj yoneda (Pro.stages X)).leftOp
    (Functor.whiskerLeft F (Pro.extendConst G).hom ≫ e)
  (Cone.postcompose a).obj
    ((Pro.extend G).mapCone (limit.cone (Pro.diagram (F ⋙ constPro B) X)))

/-- The map on realizations induced by a map at each finite stage. -/
def proRealizationChange : Pro.map F ⋙ Pro.extend G ⟶ Pro.extend H where
  app X := limit.lift _ (projectionCone F G H e X)
  naturality X Y f := by
    apply limit.hom_ext
    intro a
    change ((Pro.extend G).map ((Pro.map F).map f) ≫
        limit.lift _ (projectionCone F G H e Y)) ≫
        limit.π (Pro.diagram H Y) a =
      (limit.lift _ (projectionCone F G H e X) ≫ (Pro.extend H).map f) ≫ limit.π (Pro.diagram H Y) a
    erw [Category.assoc, Category.assoc, Pro.extend_map_π, limit.lift_π, limit.lift_π]
    let T := F ⋙ constPro B
    change (Pro.extend G).map ((Pro.extend T).map f) ≫
        (Pro.extend G).map (limit.π (Pro.diagram T Y) a) ≫ _ =
      (Pro.extend G).map (limit.π (Pro.diagram T X) ((Pro.reindex f).obj a)) ≫ _
    erw [← Category.assoc, ← Functor.map_comp, Pro.extend_map_π]
    rfl

end

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)

/-- Projection on the topological realizations of towers, natural in all
pro-étale objects and arrows. -/
def proChangePoints (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    proChange m hX hY ⋙ proPoints (ProEtale.analyticData Y hY) ⟶
      proPoints (ProEtale.analyticData X hX) := by
  let F := baseChange m hY
  let f : F ⋙ toAdic Y ⟶ toAdic X :=
    { app := proj m hY
      naturality := fun _ _ a => baseChange_proj m hY a }
  let e : F ⋙ adicSpaces (toAdic Y) ⟶ adicSpaces (toAdic X) :=
    Functor.whiskerRight f (PreAdicSpace.isAdic.ι ⋙ PreAdicSpace.forgetToTop)
  exact Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι
    (Functor.whiskerRight (proRealizationChange F _ _ e) (forget TopCat))

/-- Integral sections pull back along the cartesian projection of a chart. -/
@[expose] def chartSectionsChange (hY : Y.IsLocallyNoetherianAnalytic) :
    Γ X ⟶ (baseChange m hY).op ⋙ Γ Y where
  app U := adicPlus.map (proj m hY U.unop).op
  naturality U V f := by
    change adicPlus.map ((toAdic X).map f.unop).op ≫ adicPlus.map (proj m hY V.unop).op =
      adicPlus.map (proj m hY U.unop).op ≫
        adicPlus.map ((toAdic Y).map ((baseChange m hY).map f.unop)).op
    erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, baseChange_proj]
    rfl

/-- The integral pullback before sheafification. This is natural in
all arrows of pro-objects, independently of the choice of presentations. -/
def integralChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    integralPresheaf (ProEtale.analyticData X hX) (Γ X) ⟶
      (proChange m hX hY).op ⋙ integralPresheaf (ProEtale.analyticData Y hY) (Γ Y) :=
  Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι.op
    (NatTrans.leftOp (proRealizationChange (baseChange m hY) (Γ Y).rightOp (Γ X).rightOp
      (NatTrans.rightOp (chartSectionsChange m hY))))

section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (u : C ⥤ B) [u.IsContinuous J K] {P : Cᵒᵖ ⥤ CommRingCat.{0}} {Q : Bᵒᵖ ⥤ CommRingCat.{0}}
    (α : P ⟶ u.op ⋙ Q)

/-- Apply a functor to the ring of sections and lift to the coefficient universe. -/
@[expose] def ringOperations (P : Cᵒᵖ ⥤ CommRingCat.{0}) :
    (CommRingCat.{0} ⥤ CommRingCat.{0}) ⥤ Cᵒᵖ ⥤ CommRingCat.{1} :=
  (Functor.whiskeringLeft _ _ _).obj P ⋙ (Functor.whiskeringRight _ _ _).obj liftRing

/-- Sheafify a change of rings, naturally in the operation on sections.
This applies both to reduction maps and to Frobenius. -/
def sectionsChange :
    ringOperations P ⋙ presheafToSheaf J _ ⟶
      (ringOperations Q ⋙ presheafToSheaf K _) ⋙ u.sheafPushforwardContinuous _ J K := by
  let L := sheafificationAdjunction J CommRingCat.{1}
  let σ := sheafificationAdjunction K CommRingCat.{1}
  let v := (Functor.whiskeringLeft _ _ CommRingCat.{1}).obj u.op
  let β : ringOperations P ⟶ ringOperations Q ⋙ v :=
    Functor.whiskerRight ((Functor.whiskeringLeft _ _ CommRingCat.{0}).map α)
      ((Functor.whiskeringRight _ _ _).obj liftRing)
  let γ : ringOperations P ⟶ (ringOperations Q ⋙ presheafToSheaf K _) ⋙
      u.sheafPushforwardContinuous _ J K ⋙ sheafToPresheaf J _ :=
    β ≫ Functor.whiskerRight (Functor.whiskerLeft (ringOperations Q) σ.unit) v
  exact
    { app := fun A => (L.homEquiv _ _).symm (γ.app A)
      naturality := fun _ _ a => L.homEquiv_naturality_right_square _ _ _ _ (γ.naturality a) }

/-- On sections prior to sheafification, the change is the given map. -/
theorem sectionsChange_unit (T : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    toSheafify J ((P ⋙ T) ⋙ liftRing) ≫ (sectionsChange J K u α |>.app T).hom =
      Functor.whiskerRight (Functor.whiskerRight α T) liftRing ≫
        Functor.whiskerLeft u.op (toSheafify K ((Q ⋙ T) ⋙ liftRing)) := by
  let L := sheafificationAdjunction J CommRingCat.{1}
  exact (L.homEquiv _ _).apply_symm_apply _

private theorem ringsPushTower :
    PreservesLimitsOfShape ℕᵒᵖ (u.sheafPushforwardContinuous CommRingCat.{1} J K) := by
  have : PreservesLimitsOfShape ℕᵒᵖ (u.sheafPushforwardContinuous CommRingCat.{1} J K ⋙
      sheafToPresheaf J _) := preservesLimitsOfShape_of_natIso
        (u.sheafPushforwardContinuousCompSheafToPresheafIso CommRingCat.{1} J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J _)

private def mappedLimit (F : ℕᵒᵖ ⥤ Sheaf J CommRingCat.{1})
    (G : ℕᵒᵖ ⥤ Sheaf K CommRingCat.{1})
    (δ : F ⟶ G ⋙ u.sheafPushforwardContinuous CommRingCat.{1} J K) :
    limit F ⟶ (u.sheafPushforwardContinuous CommRingCat.{1} J K).obj (limit G) :=
  have := ringsPushTower J K u
  (isLimitOfPreserves (u.sheafPushforwardContinuous CommRingCat.{1} J K)
    (limit.isLimit G)).lift ((Cone.postcompose δ).obj (limit.cone F))

private theorem mappedLimit_π (F : ℕᵒᵖ ⥤ Sheaf J CommRingCat.{1})
    (G : ℕᵒᵖ ⥤ Sheaf K CommRingCat.{1})
    (δ : F ⟶ G ⋙ u.sheafPushforwardContinuous CommRingCat.{1} J K) (n : ℕᵒᵖ) :
    mappedLimit J K u F G δ ≫
      (u.sheafPushforwardContinuous CommRingCat.{1} J K).map (limit.π G n) =
    limit.π F n ≫ δ.app n :=
  have := ringsPushTower J K u
  (isLimitOfPreserves (u.sheafPushforwardContinuous CommRingCat.{1} J K)
    (limit.isLimit G)).fac ((Cone.postcompose δ).obj (limit.cone F)) n

end

section

local notation "JX" hx:max => ProEtale.analyticTopology X hx
local notation "JY" hy:max => ProEtale.analyticTopology Y hy
local notation "SX" hx:max => ProEtale.analyticData X hx
local notation "SY" hy:max => ProEtale.analyticData Y hy

/-- The geometric integral sheaf map given continuity on the full pro-étale site. -/
def integralSheafChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] :
    analyticIntegral hX ⟶
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
        (analyticIntegral hY) :=
  (sectionsChange (JX hX) (JY hY) (proChange m hX hY) (integralChange m hX hY)).app (𝟭 _)

/-- The same map at all finite precisions, followed by inverse limit. -/
def completedChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] (p : ℕ) :
    analyticCompleted hX p ⟶
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
        (analyticCompleted hY p) :=
  let T := Functor.ofOpSequence (X := fun n => reduction (p ^ n)) (precision p)
  mappedLimit (JX hX) (JY hY) (proChange m hX hY)
    (T ⋙ onSections (SX hX) (Γ X)) (T ⋙ onSections (SY hY) (Γ Y))
    (Functor.whiskerLeft T (sectionsChange (JX hX) (JY hY) (proChange m hX hY) (integralChange m hX hY)))

/-- The map on inverse Frobenius limits. -/
def tiltedChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] (p : ℕ) [Fact p.Prime] :
    analyticTilted hX p ⟶
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
        (analyticTilted hY p) := by
  let δ : onSections (SX hX) (Γ X) ⟶ onSections (SY hY) (Γ Y) ⋙
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)) :=
    sectionsChange (JX hX) (JY hY) (proChange m hX hY) (integralChange m hX hY)
  refine mappedLimit (JX hX) (JY hY) (proChange m hX hY)
    (tiltTower (SX hX) (Γ X) p) (tiltTower (SY hY) (Γ Y) p)
    (NatTrans.ofOpSequence (fun _ => δ.app (reduction p)) ?_)
  intro n
  erw [CategoryTheory.Functor.comp_map (tiltTower (SY hY) (Γ Y) p)]
  simp only [tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
  exact δ.naturality (specialFrob p)

/-- The map on Witt sheaves of rings before derived completion. -/
def wittChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] (p : ℕ) [Fact p.Prime] :
    analyticWitt hX p ⟶
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
        (analyticWitt hY p) :=
  ⟨Functor.whiskerRight (tiltedChange m hX hY p).hom (witt p)⟩

/-- Compute restriction on sections pulled from a constant stage. -/
theorem integralChange_constant (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    (Pro.atConstant (Γ X).rightOp V).unop ≫
        (integralChange m hX hY).app (op ((ν (SX hX)).obj V)) =
      (chartSectionsChange m hY).app (op V) ≫
        (Pro.atConstant (Γ Y).rightOp ((baseChange m hY).obj V)).unop ≫
          ((Pro.extend (Γ Y).rightOp).map
            (Pro.atConstant (baseChange m hY ⋙ constPro _) V)).unop := by
  exact congrArg Quiver.Hom.unop
    (limit.lift_π (projectionCone (baseChange m hY) (Γ Y).rightOp (Γ X).rightOp
      (NatTrans.rightOp (chartSectionsChange m hY)) ((constPro _).obj V))
        (op (CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (op V)))))

/-- Projection to one level of the Frobenius tower. -/
theorem tiltedChange_proj (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    tiltedChange m hX hY p ≫
      ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).map
        (limit.π (tiltTower (SY hY) (Γ Y) p) (op n)) =
    limit.π (tiltTower (SX hX) (Γ X) p) (op n) ≫
      (sectionsChange (JX hX) (JY hY) (proChange m hX hY)
        (integralChange m hX hY)).app (reduction p) := by
  unfold tiltedChange
  apply mappedLimit_π

/-- Witt vectors act on the map of tilted sections. -/
theorem wittChange_hom (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] (p : ℕ) [Fact p.Prime] :
    (wittChange m hX hY p).hom =
      Functor.whiskerRight (tiltedChange m hX hY p).hom (witt p) := by rfl

end

end Masullo.Foundations.PrismaticSite.AOmega
