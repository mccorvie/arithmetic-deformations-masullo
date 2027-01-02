module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Functoriality
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_WittPullback
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Witt

/-!
# Composition on enlarged Kummer towers and their Čech powers

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison on charts is
contravariant on generic fibres. We compare the maps before taking sections,
using the projections of the pullbacks and the legs of each finite power.

The maps with suffix `_comp_stages` use the extension of the ordinary comparison
and require no stage hypothesis. For the previously defined site isomorphism
`proChangeOf`, we state the required computation on projections explicitly.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open AnalyticEtale FormalLeg.PushComposition DirectComparison.BasePowers
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open Masullo.Foundations.ChartSite

section Pullbacks

variable {X Y Z : AdicSpace.{0}}

/-- Comparison for a specified composite of analytic maps. -/
@[expose] def towerBaseComp (m : Y ⟶ X) (n : Z ⟶ Y) (r : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (e : n ≫ m = r) :
    baseChange m hY ⋙ baseChange n hZ ≅ baseChange r hZ :=
  e ▸ baseChangeComp m n hY hZ

private def chartProjection (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticEtale X) : (toAdic Y).obj ((baseChange m hY).obj U) ⟶ (toAdic X).obj U :=
  proj m hY U

private theorem towerBaseComp_proj (m : Y ⟶ X) (n : Z ⟶ Y) (r : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (e : n ≫ m = r) (U : AnalyticEtale X) :
    (toAdic Z).map ((towerBaseComp m n r hY hZ e).hom.app U) ≫ chartProjection r hZ U =
      chartProjection n hZ ((baseChange m hY).obj U) ≫ chartProjection m hY U := by
  subst r
  exact baseChangeComp_proj m n hY hZ U

private theorem projectComp (m : Y ⟶ X) (n : Z ⟶ Y) (r : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (e : n ≫ m = r) {U : AnalyticEtale X} {V : AnalyticEtale Y} {W : AnalyticEtale Z}
    (a : V ⟶ (baseChange m hY).obj U) (b : W ⟶ (baseChange n hZ).obj V) :
    (toAdic Z).map (b ≫ (baseChange n hZ).map a ≫ (towerBaseComp m n r hY hZ e).hom.app U) ≫
        chartProjection r hZ U =
      ((toAdic Z).map b ≫ chartProjection n hZ V) ≫ (toAdic Y).map a ≫ chartProjection m hY U := by
  have he : (toAdic Z).map ((baseChange n hZ).map a) ≫
      chartProjection n hZ ((baseChange m hY).obj U) =
      chartProjection n hZ V ≫ (toAdic Y).map a := baseChange_proj n hZ a
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    towerBaseComp_proj, reassoc_of% he, Category.assoc]

/-- Projection back to the original chart over a map equal to the identity. -/
@[expose] def towerBaseId (m : X ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (e : m = 𝟙 X) : baseChange m hX ⟶ 𝟭 (AnalyticEtale X) where
  app U := homMk (proj m hX U) (by
    have h := (changeSquare m hX U).w.symm
    exact h.trans ((congrArg ((changeObj m hX U).π ≫ ·) e).trans (Category.comp_id _)))
  naturality U V a := by
    apply (toAdic X).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact baseChange_proj m hX a

end Pullbacks

section Charts

open FiniteModel AdicSpace

variable {A B C : TateChart.{0}} {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
  {i : A.R →+* K} {j : B.R →+* L} {l : C.R →+* M}
  (P : FiniteModel A i) (Q : FiniteModel B j) (R : FiniteModel C l)

private theorem acrossComp (φ : Pair.Hom A.pair B.pair) (ψ : Pair.Hom B.pair C.pair)
    (χ : Pair.Hom A.pair C.pair) (a : K →+* L) (b : L →+* M) (d : K →+* M)
    (ha : a.comp i = j.comp φ.toRingHom) (hb : b.comp j = l.comp ψ.toRingHom)
    (hd : d.comp i = l.comp χ.toRingHom) (e : d = b.comp a) :
    across Q R ψ b hb ≫ across P Q φ a ha = across P R χ d hd := by
  erw [across, across, across, ← comapOfPair_comp P.chart.sheaf Q.chart.sheaf R.chart.sheaf]
  congr 1
  apply Pair.Hom.ext
  ext x
  apply R.coord.injective
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, acrossPair_apply, acrossPair_apply,
    acrossPair_apply, e, RingHom.comp_apply]

private theorem acrossId (φ : Pair.Hom A.pair A.pair) (a : K →+* K)
    (ha : a.comp i = i.comp φ.toRingHom) (e : a = RingHom.id _) :
    across P P φ a ha = 𝟙 _ := by
  have h : acrossPair P P φ a ha = Pair.Hom.id P.chart.pair := by
    apply Pair.Hom.ext
    ext x
    apply P.coord.injective
    rw [acrossPair_apply, e, Pair.Hom.toRingHom_id, RingHom.id_apply, RingHom.id_apply]
  rw [across, h, comapOfPair_id]
  rfl

end Charts

section Representations

variable {C : Type 1} [Category.{0} C] {X Y Z : Pro C}
  {A : Stages X ℕᵒᵖ} {B : Stages Y ℕᵒᵖ} {D : Stages Z ℕᵒᵖ}

private theorem repComp {u : X ⟶ Y} {v : Y ⟶ Z} {a : A.F ⟶ B.F} {b : B.F ⟶ D.F}
    (hu : A.Represents B u a) (hv : B.Represents D v b) :
    A.Represents D (u ≫ v) (a ≫ b) := by
  intro i
  rw [Category.assoc, hv i, ← Category.assoc, hu i, Category.assoc,
    ← Functor.map_comp, NatTrans.comp_app]

private theorem repExt {u v : X ⟶ Y} {a b : A.F ⟶ B.F}
    (hu : A.Represents B u a) (hv : A.Represents B v b) (e : a = b) : u = v := by
  subst b
  exact B.lim.hom_ext fun i => (hu i).trans (hv i).symm

private theorem repId (A : Stages X ℕᵒᵖ) : A.Represents A (𝟙 X) (𝟙 A.F) := by
  intro i
  rw [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (Category.comp_id _).symm

end Representations

section Legs

private theorem composeLeg {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
    (L : C ⥤ D) (M : D ⥤ B) (N : C ⥤ B) (u : L ⋙ M ⟶ N)
    {X Y : C} {U V : D} {S T : B} (x : X ⟶ Y) (y : U ⟶ V) (z : S ⟶ T)
    {a : U ⟶ L.obj X} {b : S ⟶ M.obj U} {d : S ⟶ N.obj X}
    {α : V ⟶ L.obj Y} {β : T ⟶ M.obj V} {δ : T ⟶ N.obj Y}
    (ha : a ≫ L.map x = y ≫ α) (hb : b ≫ M.map y = z ≫ β) (hd : d ≫ N.map x = z ≫ δ)
    (e : β ≫ M.map α ≫ u.app Y = δ) :
    (b ≫ M.map a ≫ u.app X) ≫ N.map x = d ≫ N.map x := by
  rw [Category.assoc, Category.assoc, ← u.naturality, Functor.comp_map, ← Category.assoc (M.map a),
    ← M.map_comp, ha, M.map_comp, Category.assoc (M.map y), reassoc_of% hb, e, hd]

end Legs

section Extension

variable {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
  (L : C ⥤ D) (M : D ⥤ B) (N : C ⥤ B) (u : L ⋙ M ⟶ N)

private def extendComparison : Pro.map L ⋙ Pro.map M ⟶ Pro.map N :=
  stageChange L (M ⋙ constPro B) (N ⋙ constPro B) (Functor.whiskerRight u (constPro B))

private theorem extendComparison_rep {X : Pro C} (A : Stages X ℕᵒᵖ) :
    (mappedStages M (mappedStages L A)).Represents (mappedStages N A)
      ((extendComparison L M N u).app X) (Functor.whiskerLeft A.F u) := by
  intro i
  let V := A.F.obj i
  let e := extendComparison L M N u
  have hc : e.app ((constPro C).obj V) ≫ (Pro.mapConst N).hom.app V =
      (Pro.map M).map ((Pro.mapConst L).hom.app V) ≫ (Pro.mapConst M).hom.app (L.obj V) ≫
        (constPro B).map (u.app V) := by
    rw [Pro.mapConst_hom_app, Pro.mapConst_hom_app, Pro.mapConst_hom_app]
    exact stageChange_constant L (M ⋙ constPro B) (N ⋙ constPro B)
      (Functor.whiskerRight u (constPro B)) V
  let a : X ⟶ (constPro C).obj V := A.π.app i
  change e.app X ≫ (Pro.map N).map a ≫ (Pro.mapConst N).hom.app V =
    ((Pro.map M).map ((Pro.map L).map a ≫ (Pro.mapConst L).hom.app V) ≫
      (Pro.mapConst M).hom.app (L.obj V)) ≫ (constPro B).map (u.app V)
  rw [← Category.assoc, ← e.naturality, Functor.comp_map, Category.assoc, hc]
  simp only [Functor.map_comp, Category.assoc]

end Extension

attribute [local instance] analyticPowerLimits analyticPowerPreserves

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E₁ E₂ : smoothZ.FullSubcategory} (f : E ⟶ E₁) (g : E₁ ⟶ E₂)
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E₁.obj) (H : VerySmallFrame E₂.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "h₀" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "h₁" => affineGeneric_isLocallyNoetherianAnalytic c E₁
local notation "h₂" => affineGeneric_isLocallyNoetherianAnalytic c E₂
local notation "m₁" => affineGenericMap c f
local notation "m₂" => affineGenericMap c g
local notation "m₁₂" => affineGenericMap c (f ≫ g)
local notation "m₀" => affineGenericMap c (𝟙 E)
local notation "bc₁" => baseChange m₁ h₁
local notation "bc₂" => baseChange m₂ h₂
local notation "bc₁₂" => baseChange m₁₂ h₂
local notation "bc₀" => baseChange m₀ h₀
local notation "κ" => Iso.hom (towerBaseComp m₁ m₂ m₁₂ h₁ h₂ (Eq.symm (affineGenericMap_comp c f g)))
local notation "ε" => towerBaseId m₀ h₀ (affineGenericMap_id c E)
local notation "P" d:max => periodFibrePowers c F s d
local notation "Q" d:max => periodFibrePowers c G t d
local notation "R" d:max => periodFibrePowers c H v d

/-- Two successive changes of the analytic tower agree with the change along the composite. -/
theorem analyticTower_comp (h : Carries c f F G s t) (k : Carries c g G H t v) :
    analyticTower c g G H t v k ≫ Functor.whiskerRight (analyticTower c f F G s t h) bc₂ ≫
        Functor.whiskerLeft (periodTower c F s) κ =
      analyticTower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  apply NatTrans.ext
  funext i
  obtain ⟨n⟩ := i
  apply (toAdic (affineGeneric c E₂)).map_injective
  apply (changeSquare m₁₂ h₂ (periodModel c F s n).obj).hom_ext
  · exact (AnalyticEtale.w _).trans (AnalyticEtale.w _).symm
  · dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    have hproj := projectComp m₁ m₂ m₁₂ h₁ h₂ (affineGenericMap_comp c f g).symm
      ((analyticTower c f F G s t h).app (op n)) ((analyticTower c g G H t v k).app (op n))
    refine hproj.trans ?_
    refine (congrArg₂ (· ≫ ·) (analyticTower_proj c g G H t v k n)
      (analyticTower_proj c f F G s t h n)).trans ?_
    refine Eq.trans ?_ (analyticTower_proj c (f ≫ g) F H s v _ n).symm
    apply acrossComp
    rw [chartChange_comp c f g F G H s t v h k]
    apply generic_ext p.val
    intro x
    rw [Change.atK_apply, Change.atLevel_comp, RingHom.comp_apply, RingHom.comp_apply,
      Change.atK_apply, Change.atK_apply]

/-- Over the identity the tower map followed by projection is the identity. -/
theorem analyticTower_id :
    analyticTower c (𝟙 E) F F s s (Carries.refl c F s) ≫
        Functor.whiskerLeft (periodTower c F s) ε = 𝟙 (periodTower c F s) := by
  apply NatTrans.ext
  funext i
  obtain ⟨n⟩ := i
  apply (toAdic (affineGeneric c E)).map_injective
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app]
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  refine (analyticTower_proj c (𝟙 E) F F s s (Carries.refl c F s) n).trans ?_
  apply acrossId
  rw [chartChange_id]
  apply generic_ext p.val
  intro x
  rw [Change.atK_apply, Change.atLevel_id, RingHom.id_apply, RingHom.id_apply]

section

private theorem finiteMap_leg (h : Carries c f F G s t) (d : ℕ) (i : ℕᵒᵖ) (j : Fin (d+1)) :
    (finiteMap c f F G s t h d).app i ≫ (bc₁).map (((P d).leg j).app i) =
      ((Q d).leg j).app i ≫ (analyticTower c f F G s t h).app i := by
  let hPres := AnalyticEtale.baseChange_preservesFiniteLimits m₁ h₀ h₁
  exact stages_leg bc₁ (analyticTower c f F G s t h) (P d) (Q d) i j

end

/-- Composition on the ordinary stages of the power of degree `d`. -/
theorem finiteMap_comp (h : Carries c f F G s t) (k : Carries c g G H t v) (d : ℕ) :
    finiteMap c g G H t v k d ≫ Functor.whiskerRight (finiteMap c f F G s t h d) bc₂ ≫
        Functor.whiskerLeft (P d).W.F κ =
      finiteMap c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d := by
  apply NatTrans.ext
  funext i
  apply (mappedPower bc₁₂ ((P d).finitePower i)).ext
  intro j
  have ht := NatTrans.congr_app (analyticTower_comp c f g F G H s t v h k) i
  exact composeLeg bc₁ bc₂ bc₁₂ κ (((P d).leg j).app i) (((Q d).leg j).app i)
    (((R d).leg j).app i)
    (finiteMap_leg c f F G s t h d i j) (finiteMap_leg c g G H t v k d i j)
    (finiteMap_leg c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d i j) ht

/-- Projection over the identity on every ordinary power. -/
theorem finiteMap_id (d : ℕ) :
    finiteMap c (𝟙 E) F F s s (Carries.refl c F s) d ≫
        Functor.whiskerLeft (P d).W.F ε = 𝟙 (P d).W.F := by
  apply NatTrans.ext
  funext i
  apply ((P d).finitePower i).ext
  intro j
  have ht := NatTrans.congr_app (analyticTower_id c F s) i
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app, finiteMap] at ht ⊢
  erw [Category.assoc, ← (ε).naturality (((P d).leg j).app i), ← Category.assoc, stages_leg,
    Category.assoc, ht, Category.comp_id]

/-- After projection to the adic spaces the two ordinary changes compose strictly. -/
theorem actMap_comp (h : Carries c f F G s t) (k : Carries c g G H t v) (d n : ℕ) :
    actMap c g G H t v k d n ≫ actMap c f F G s t h d n =
      actMap c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d n := by
  rw [actMap_formula, actMap_formula, actMap_formula]
  have he := projectComp m₁ m₂ m₁₂ h₁ h₂ (affineGenericMap_comp c f g).symm
    ((finiteMap c f F G s t h d).app (op n)) ((finiteMap c g G H t v k d).app (op n))
  refine he.symm.trans ?_
  exact congrArg (fun a => (toAdic (affineGeneric c E₂)).map a ≫
    chartProjection m₁₂ h₂ ((P d).W.F.obj (op n)))
    (NatTrans.congr_app (finiteMap_comp c f g F G H s t v h k d) (op n))

/-- Strict identity on the underlying adic spaces in every degree and at every level. -/
theorem actMap_id (d n : ℕ) :
    actMap c (𝟙 E) F F s s (Carries.refl c F s) d n = 𝟙 _ := by
  rw [actMap_formula]
  have he := NatTrans.congr_app (finiteMap_id c F s d) (op n)
  have hh := congrArg (toAdic (affineGeneric c E)).map he
  rw [NatTrans.comp_app, NatTrans.id_app, Functor.map_comp, CategoryTheory.Functor.map_id] at hh
  exact hh

local notation "pc₁" => proChange m₁ h₀ h₁
local notation "pc₂" => proChange m₂ h₁ h₂
local notation "pc₁₂" => proChange m₁₂ h₀ h₂
local notation "pc₀" => proChange m₀ h₀ h₀
local notation "κπ" => Iso.hom (proChangeOf m₁ m₂ m₁₂ h₀ h₁ h₂
  (Eq.symm (affineGenericMap_comp c f g)))

/-- Composition for any comparison represented by the ordinary pullback comparison. -/
theorem analyticPower_comp_of_rep (h : Carries c f F G s t) (k : Carries c g G H t v)
    (d : ℕ) (u : (pc₂).obj ((pc₁).obj (P d).Z) ⟶ (pc₁₂).obj (P d).Z)
    (hu : (mappedStages bc₂ (mappedStages bc₁ (P d).W)).Represents
      (mappedStages bc₁₂ (P d).W) u.hom (Functor.whiskerLeft (P d).W.F κ)) :
    analyticPower c g G H t v k d ≫ (pc₂).map (analyticPower c f F G s t h d) ≫ u =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d := by
  apply InducedCategory.hom_ext
  exact repExt (repComp (finiteMap_rep c g G H t v k d)
    (repComp (mappedRepresents bc₂ (finiteMap_rep c f F G s t h d)) hu))
    (finiteMap_rep c (f ≫ g) F H s v _ d) (finiteMap_comp c f g F G H s t v h k d)

/-- The site comparison needs only its action on the stages of this power. -/
theorem analyticPower_comp (h : Carries c f F G s t) (k : Carries c g G H t v)
    (d : ℕ) (hstage : (mappedStages bc₂ (mappedStages bc₁ (P d).W)).Represents
      (mappedStages bc₁₂ (P d).W) ((κπ).app (P d).Z).hom (Functor.whiskerLeft (P d).W.F κ)) :
    analyticPower c g G H t v k d ≫ (pc₂).map (analyticPower c f F G s t h d) ≫
        (κπ).app (P d).Z =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d :=
  analyticPower_comp_of_rep c f g F G H s t v h k d _ hstage

open DirectComparison.Refinement

/-- The projection on a power obtained from the ordinary identity projections. -/
@[expose] def powerIdProjection (d : ℕ) : (pc₀).obj (P d).Z ⟶ (P d).Z :=
  realizeStages (Y := (P d).Z) (Y' := (pc₀).obj (P d).Z)
    (V := (P d).W) (V' := mappedStages bc₀ (P d).W)
    (Functor.whiskerLeft (P d).W.F ε)

section

private theorem powerIdProjection_rep (d : ℕ) :
    (mappedStages bc₀ (P d).W).Represents (P d).W (powerIdProjection c F s d).hom
      (Functor.whiskerLeft (P d).W.F ε) :=
  realizeStages_rep (Y := (P d).Z) (Y' := (pc₀).obj (P d).Z)
    (V := (P d).W) (V' := mappedStages bc₀ (P d).W) (Functor.whiskerLeft (P d).W.F ε)

end

/-- Projection cancels the identity change of the pro-étale power. -/
theorem analyticPower_id (d : ℕ) :
    analyticPower c (𝟙 E) F F s s (Carries.refl c F s) d ≫ powerIdProjection c F s d =
      𝟙 (P d).Z := by
  apply InducedCategory.hom_ext
  exact repExt (repComp (finiteMap_rep c (𝟙 E) F F s s _ d)
    (powerIdProjection_rep c F s d)) (repId (P d).W) (finiteMap_id c F s d)

/-- The comparison of iterated with single base change, extended from ordinary charts. -/
@[expose] def towerProComp : pc₁ ⋙ pc₂ ⟶ pc₁₂ where
  app U := ObjectProperty.homMk ((stageChange bc₁ (bc₂ ⋙ constPro _) (bc₁₂ ⋙ constPro _)
    (Functor.whiskerRight κ (constPro _))).app U.obj)
  naturality U V a := by
    apply InducedCategory.hom_ext
    exact (extendComparison bc₁ bc₂ bc₁₂ κ).naturality a.hom

/-- Computation of the extended comparison on each ordinary stage of a power. -/
theorem towerProComp_rep (d : ℕ) :
    (mappedStages bc₂ (mappedStages bc₁ (P d).W)).Represents
      (mappedStages bc₁₂ (P d).W) ((towerProComp c f g).app (P d).Z).hom
        (Functor.whiskerLeft (P d).W.F κ) :=
  extendComparison_rep bc₁ bc₂ bc₁₂ κ (P d).W

/-- The two maps of pro-objects agree for the comparison extended from the charts. -/
theorem analyticPower_comp_stages (h : Carries c f F G s t) (k : Carries c g G H t v) (d : ℕ) :
    analyticPower c g G H t v k d ≫ (pc₂).map (analyticPower c f F G s t h d) ≫
        (towerProComp c f g).app (P d).Z =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) d :=
  analyticPower_comp_of_rep c f g F G H s t v h k d _ (towerProComp_rep c f g F s d)

/-- Every vertex selection commutes with the two-step change followed by comparison. -/
theorem analyticPower_comp_select (h : Carries c f F G s t) (k : Carries c g G H t v)
    (d l : ℕ) (σ : Fin (d+1) → Fin (l+1)) :
    (R d).select (R l) σ ≫ analyticPower c g G H t v k d ≫
        (pc₂).map (analyticPower c f F G s t h d) ≫ (towerProComp c f g).app (P d).Z =
      analyticPower c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) l ≫
        (pc₁₂).map ((P d).select (P l) σ) := by
  rw [analyticPower_comp_stages]
  exact analyticPower_select c (f ≫ g) F H s v _ d l σ

/-- Composition of the actual transformations of opposite Čech nerves. -/
theorem analyticDiagram_comp_stages (h : Carries c f F G s t) (k : Carries c g G H t v) :
    (Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op (towerProComp c f g)) ≫
        Functor.whiskerRight (analyticDiagram c f F G s t h) (pc₂).op) ≫
      analyticDiagram c g G H t v k =
        analyticDiagram c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  apply NatTrans.ext
  funext i
  apply Quiver.Hom.unop_inj
  exact analyticPower_comp_stages c f g F G H s t v h k i.len

/-- Composition for the site isomorphism given its stage formula in each degree. -/
theorem analyticDiagram_comp (h : Carries c f F G s t) (k : Carries c g G H t v)
    (hstage : ∀ d, (mappedStages bc₂ (mappedStages bc₁ (P d).W)).Represents
      (mappedStages bc₁₂ (P d).W) ((κπ).app (P d).Z).hom (Functor.whiskerLeft (P d).W.F κ)) :
    (Functor.whiskerLeft (TiltedCech.periodDiagram c F s) (NatTrans.op κπ) ≫
        Functor.whiskerRight (analyticDiagram c f F G s t h) (pc₂).op) ≫
      analyticDiagram c g G H t v k =
        analyticDiagram c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  apply NatTrans.ext
  funext i
  apply Quiver.Hom.unop_inj
  exact analyticPower_comp c f g F G H s t v h k i.len (hstage i.len)

section Identity

private theorem powerIdProjection_select (d l : ℕ) (σ : Fin (d+1) → Fin (l+1)) :
    (pc₀).map ((P d).select (P l) σ) ≫ powerIdProjection c F s d =
      powerIdProjection c F s l ≫ (P d).select (P l) σ := by
  apply InducedCategory.hom_ext
  have hs := (P d).represents_select (P l) σ
  refine repExt (repComp (mappedRepresents bc₀ hs) (powerIdProjection_rep c F s d))
    (repComp (powerIdProjection_rep c F s l) hs) ?_
  apply NatTrans.ext
  funext i
  exact (ε).naturality (((P d).selectStages (P l) σ).app i)

/-- Opposite of the degreewise projection over the identity, on the whole Čech nerve. -/
@[expose] def diagramIdProjection :
    TiltedCech.periodDiagram c F s ⟶ TiltedCech.periodDiagram c F s ⋙ (pc₀).op where
  app i := (powerIdProjection c F s i.len).op
  naturality i j a := by
    apply Quiver.Hom.unop_inj
    exact (powerIdProjection_select c F s i.len j.len a.toOrderHom).symm

/-- Identity law for the transformation of opposite Čech nerves. -/
theorem analyticDiagram_id :
    diagramIdProjection c F s ≫ analyticDiagram c (𝟙 E) F F s s (Carries.refl c F s) =
      𝟙 (TiltedCech.periodDiagram c F s) := by
  apply NatTrans.ext
  funext i
  apply Quiver.Hom.unop_inj
  exact analyticPower_id c F s i.len

end Identity

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
