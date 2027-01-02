module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Agree
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Site
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence

/-!
# Restricting scheme presheaves by local agreement

Paper: Complete I.3.5.3.2–3, pp. 103–104. We construct the map on sections for
the algebraic–analytic comparison. Local scheme maps need only coincide on an
open refinement. The analytic target sheaf glues the resulting homomorphisms.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.GluedAgreement

open CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite ProEtale
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec)

local notation "Ab₁" => (AddCommGrpCat : Type 2)

/-- Spectrum of the global analytic functions, covariantly on the small analytic site. -/
@[expose] def specFunctions (Y : AdicSpace.{0}) : AnalyticEtale Y ⥤ Scheme.{0} :=
  ((AnalyticEtale.toAdic Y).op ⋙ globalFunctions).rightOp ⋙ Scheme.Spec

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s)
  {P Q : Scheme.{0}ᵒᵖ ⥤ Ab₁}

section Gluing

variable {Y : AdicSpace.{0}} {V W : AnalyticEtale Y}
  {F : Sheaf (AnalyticEtale.topology Y) Ab₁} (τ : (specFunctions Y).op ⋙ P ⟶ F.obj)
  (m : (AnalyticEtale.toAdic Y).obj V ⟶ D.space)

private def charts : Sieve V where
  arrows W b := ∃ l : (specFunctions Y).obj W ⟶ X,
    Agrees D ((AnalyticEtale.toAdic Y).map b ≫ m) l
  downward_closed := by
    rintro W T b ⟨l, hl⟩ a
    refine ⟨(specFunctions Y).map a ≫ l, ?_⟩
    rw [Functor.map_comp, Category.assoc]
    exact hl.pull ((AnalyticEtale.toAdic Y).map a)

private theorem charts_cover (hY : Y.IsLocallyNoetherianAnalytic) :
    charts D m ∈ AnalyticEtale.topology Y V := by
  refine (AnalyticEtale.mem_topology hY).mpr fun x ↦ ?_
  obtain ⟨B, b, l, hb, hx, hl⟩ := agrees_exists D m x
  let W := AnalyticEtale.mk (b ≫ V.π) (V.etale.isOpenImmersion_comp b)
  exact ⟨W, AnalyticEtale.homMk b rfl, ⟨l, hl⟩, hx⟩

private theorem local_pull (l : (specFunctions Y).obj V ⟶ X) (b : W ⟶ V) :
    (P.map l.op ≫ τ.app (op V)) ≫ F.obj.map b.op =
      P.map ((specFunctions Y).map b ≫ l).op ≫ τ.app (op W) := by
  rw [Category.assoc, ← τ.naturality, op_comp, P.map_comp, Category.assoc]
  rfl

variable {D m}

private theorem local_eq (hY : Y.IsLocallyNoetherianAnalytic) {l r : (specFunctions Y).obj V ⟶ X}
    (hl : Agrees D m l) (hr : Agrees D m r) :
    P.map l.op ≫ τ.app (op V) = P.map r.op ≫ τ.app (op V) := by
  let S : Sieve V :=
    { arrows := fun W b ↦ (specFunctions Y).map b ≫ l = (specFunctions Y).map b ≫ r
      downward_closed := fun {_ _ b} hb a ↦ by
        rw [Functor.map_comp, Category.assoc, Category.assoc, hb] }
  have hS : S ∈ AnalyticEtale.topology Y V := by
    refine (AnalyticEtale.mem_topology hY).mpr fun x ↦ ?_
    obtain ⟨B, b, hb, hx, e⟩ := hl.unique hr x
    let W := AnalyticEtale.mk (b ≫ V.π) (V.etale.isOpenImmersion_comp b)
    exact ⟨W, AnalyticEtale.homMk b rfl, e, hx⟩
  refine (F.property _).isSeparated S hS |>.ext fun W b hb ↦ ?_
  exact (local_pull τ l b).trans ((congrArg (fun f ↦ P.map f.op ≫ τ.app (op W))
    (show (specFunctions Y).map b ≫ l = (specFunctions Y).map b ≫ r from hb)).trans
      (local_pull τ r b).symm)

variable (D m)

private theorem glue (hY : Y.IsLocallyNoetherianAnalytic) :
    ∃! t : P.obj (op X) ⟶ F.obj.obj (op V),
      ∀ ⦃W : AnalyticEtale Y⦄ (b : W ⟶ V) (l : (specFunctions Y).obj W ⟶ X),
        Agrees D ((AnalyticEtale.toAdic Y).map b ≫ m) l →
          t ≫ F.obj.map b.op = P.map l.op ≫ τ.app (op W) := by
  have hc : ∀ ⦃W : AnalyticEtale Y⦄ (b : W ⟶ V), charts D m b →
      ∃ l : (specFunctions Y).obj W ⟶ X,
        Agrees D ((AnalyticEtale.toAdic Y).map b ≫ m) l := fun _ _ h ↦ h
  choose l hl using hc
  let x : Presieve.FamilyOfElements (F.obj ⋙ coyoneda.obj (op (P.obj (op X))))
      (charts D m).arrows := fun W b hb ↦ P.map (l b hb).op ≫ τ.app (op W)
  have hx : x.Compatible := by
    intro W₁ W₂ T a c b d hb hd e
    refine (local_pull τ (l b hb) a).trans (Eq.trans ?_ (local_pull τ (l d hd) c).symm)
    have he := congrArg (AnalyticEtale.toAdic Y).map e
    rw [Functor.map_comp, Functor.map_comp] at he
    have h := (hl b hb).pull ((AnalyticEtale.toAdic Y).map a)
    rw [← Category.assoc, he, Category.assoc] at h
    exact local_eq τ hY h ((hl d hd).pull ((AnalyticEtale.toAdic Y).map c))
  obtain ⟨t, ht, hu⟩ := F.property _ _ (charts_cover D m hY) x hx
  refine ⟨t, fun W b r hr ↦ ?_, fun u h ↦ hu u fun W b hb ↦ h b _ (hl b hb)⟩
  exact (ht b ⟨r, hr⟩).trans (local_eq τ hY (hl b ⟨r, hr⟩) hr)

/-- Paper: Complete I.3.5.3.2, p. 103. Restriction along a map to the
analytification, evaluated on any object of the analytic site. -/
def restriction (hY : Y.IsLocallyNoetherianAnalytic) : P.obj (op X) ⟶ F.obj.obj (op V) :=
  (glue D τ m hY).choose

/-- On every agreeing chart the glued map is evaluation followed by the given map. -/
theorem restriction_chart (hY : Y.IsLocallyNoetherianAnalytic)
    (b : W ⟶ V) (l : (specFunctions Y).obj W ⟶ X)
    (hl : Agrees D ((AnalyticEtale.toAdic Y).map b ≫ m) l) :
    restriction D τ m hY ≫ F.obj.map b.op = P.map l.op ≫ τ.app (op W) :=
  (glue D τ m hY).choose_spec.1 b l hl

/-- A single agreeing scheme map computes the whole restriction. -/
theorem restriction_agrees (hY : Y.IsLocallyNoetherianAnalytic)
    (l : (specFunctions Y).obj V ⟶ X) (hl : Agrees D m l) :
    restriction D τ m hY = P.map l.op ≫ τ.app (op V) := by
  have e := restriction_chart D τ m hY (𝟙 V) l (by
    erw [(AnalyticEtale.toAdic Y).map_id, Category.id_comp]
    exact hl)
  rwa [op_id, F.obj.map_id, Category.comp_id] at e

private theorem chart_ext (hY : Y.IsLocallyNoetherianAnalytic) {A : Ab₁}
    {a b : A ⟶ F.obj.obj (op V)}
    (h : ∀ ⦃W : AnalyticEtale Y⦄ (i : W ⟶ V) (l : (specFunctions Y).obj W ⟶ X),
      Agrees D ((AnalyticEtale.toAdic Y).map i ≫ m) l →
        a ≫ F.obj.map i.op = b ≫ F.obj.map i.op) : a = b := by
  refine (F.property A).isSeparated _ (charts_cover D m hY) |>.ext fun W i hi ↦ ?_
  obtain ⟨l, hl⟩ := hi
  exact h i l hl

/-- Paper: Complete I.3.5.3.2, p. 104. Restriction commutes with a square
of an analytic site arrow and a morphism of schemes over the field. -/
theorem restriction_natural (hY : Y.IsLocallyNoetherianAnalytic)
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (E : SchemeCover t)
    (n : (AnalyticEtale.toAdic Y).obj W ⟶ E.space)
    (f : X ⟶ T) (hf : f ≫ t = s) (a : V ⟶ W)
    (e : (AnalyticEtale.toAdic Y).map a ≫ n = m ≫ D.map E f hf) :
    P.map f.op ≫ restriction D τ m hY = restriction E τ n hY ≫ F.obj.map a.op := by
  refine chart_ext D m hY fun R b l hl ↦ ?_
  have h : Agrees E ((AnalyticEtale.toAdic Y).map (b ≫ a) ≫ n) (l ≫ f) := by
    rw [Functor.map_comp, Category.assoc, e, ← Category.assoc]
    exact hl.post f hf
  rw [Category.assoc, restriction_chart D τ m hY b l hl, Category.assoc, ← F.obj.map_comp,
    ← op_comp, restriction_chart E τ n hY _ (l ≫ f) h]
  exact (P.map_comp_assoc f.op l.op _).symm

end Gluing

section Comparison

variable [Geometry D] {F H : Sheaf (AnalyticEtale.topology D.space) Ab₁}
  (τ : (specFunctions D.space).op ⋙ P ⟶ F.obj)

local notation "forgetX" => Scheme.Etale.forget X ⋙ Over.forget X

private theorem app_naturality {U T : X.Etale} (a : T ⟶ U) :
    P.map a.left.op ≫ restriction (etaleCover D T) τ (V := (anEtale D).obj T)
      (𝟙 _) (locallyNoetherian D) =
    restriction (etaleCover D U) τ (V := (anEtale D).obj U)
      (𝟙 _) (locallyNoetherian D) ≫ F.obj.map ((anEtale D).map a).op := by
  have hf : a.left ≫ U.hom ≫ s = T.hom ≫ s := by
    rw [← Category.assoc, MorphismProperty.Over.w a]
  have e : (AnalyticEtale.toAdic D.space).map ((anEtale D).map a) ≫
      𝟙 (etaleCover D U).space = 𝟙 (etaleCover D T).space ≫ anMap D a :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact restriction_natural (etaleCover D T) τ (V := (anEtale D).obj T)
    (W := (anEtale D).obj U) (𝟙 _) (locallyNoetherian D)
    (etaleCover D U) (𝟙 _) a.left hf ((anEtale D).map a) e

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The comparison on the small étale
site, from a scheme presheaf to the analytic sheaf evaluated on analytifications. -/
def comparison : (forgetX).op ⋙ P ⟶ (anEtale D).op ⋙ F.obj where
  app U := restriction (etaleCover D U.unop) τ (V := (anEtale D).obj U.unop) (𝟙 _)
    (locallyNoetherian D)
  naturality _ _ a := app_naturality D τ a.unop

/-- Evaluate the comparison on any agreeing chart, independently of all choices. -/
theorem comparison_chart {U : X.Etale} {V : AnalyticEtale D.space}
    (b : V ⟶ (anEtale D).obj U) (l : (specFunctions D.space).obj V ⟶ U.left)
    (hl : Agrees (etaleCover D U) ((AnalyticEtale.toAdic D.space).map b) l) :
    (comparison D τ).app (op U) ≫ F.obj.map b.op = P.map l.op ≫ τ.app (op V) :=
  restriction_chart (etaleCover D U) τ (V := (anEtale D).obj U) (W := V)
    (𝟙 (etaleCover D U).space) (locallyNoetherian D) b l
    ((Category.comp_id ((AnalyticEtale.toAdic D.space).map b)).symm ▸ hl)

private theorem comparison_ext {R : X.Etaleᵒᵖ ⥤ Ab₁} {a b : R ⟶ (anEtale D).op ⋙ F.obj}
    (h : ∀ (U : X.Etale) ⦃V : AnalyticEtale D.space⦄ (i : V ⟶ (anEtale D).obj U)
      (l : (specFunctions D.space).obj V ⟶ U.left),
      Agrees (etaleCover D U) ((AnalyticEtale.toAdic D.space).map i) l →
        a.app (op U) ≫ F.obj.map i.op = b.app (op U) ≫ F.obj.map i.op) : a = b := by
  apply NatTrans.ext
  funext U
  refine chart_ext (etaleCover D U.unop) (V := (anEtale D).obj U.unop) (F := F)
    (𝟙 _) (locallyNoetherian D) fun V i l hl ↦ h U.unop i l ?_
  erw [Category.comp_id] at hl
  exact hl

/-- The chart formula characterizes the comparison uniquely. -/
theorem comparison_unique (a : (forgetX).op ⋙ P ⟶ (anEtale D).op ⋙ F.obj)
    (h : ∀ (U : X.Etale) ⦃V : AnalyticEtale D.space⦄ (i : V ⟶ (anEtale D).obj U)
      (l : (specFunctions D.space).obj V ⟶ U.left),
      Agrees (etaleCover D U) ((AnalyticEtale.toAdic D.space).map i) l →
        a.app (op U) ≫ F.obj.map i.op = P.map l.op ≫ τ.app (op V)) :
    a = comparison D τ :=
  comparison_ext D fun U _ i l hl ↦ (h U i l hl).trans (comparison_chart D τ i l hl).symm

/-- Precomposition in the scheme presheaf commutes with comparison. -/
theorem comparison_pre (u : Q ⟶ P) :
    Functor.whiskerLeft (forgetX).op u ≫ comparison D τ =
      comparison D (F := F) (Functor.whiskerLeft (specFunctions D.space).op u ≫ τ) := by
  refine comparison_unique D _ _ fun U V i l hl ↦ ?_
  rw [NatTrans.comp_app, Category.assoc, comparison_chart D τ i l hl, NatTrans.comp_app]
  exact (u.naturality_assoc l.op (τ.app (op V))).symm

/-- Postcomposition in the target sheaf commutes with comparison. -/
theorem comparison_post (v : F ⟶ H) :
    comparison D τ ≫ Functor.whiskerLeft (anEtale D).op v.hom =
      comparison D (F := H) (τ ≫ v.hom) := by
  refine comparison_unique D _ _ fun U V i l hl ↦ ?_
  rw [NatTrans.comp_app, Category.assoc, Functor.whiskerLeft_app, ← v.hom.naturality,
    ← Category.assoc, comparison_chart D τ i l hl]
  exact Category.assoc _ _ _

/-- Paper: Complete I.3.5.3.2, p. 104. A commuting square of input maps
induces a commuting square of comparisons on the small site. -/
theorem comparison_square (σ : (specFunctions D.space).op ⋙ Q ⟶ H.obj)
    (u : P ⟶ Q) (v : F ⟶ H)
    (h : τ ≫ v.hom = Functor.whiskerLeft (specFunctions D.space).op u ≫ σ) :
    comparison D τ ≫ Functor.whiskerLeft (anEtale D).op v.hom =
      Functor.whiskerLeft (forgetX).op u ≫ comparison D σ := by
  rw [comparison_post, comparison_pre, h]

/-- The operation on input transformations is additive. -/
theorem comparison_add (σ : (specFunctions D.space).op ⋙ P ⟶ F.obj) :
    comparison D (F := F) (τ + σ) = comparison D τ + comparison D σ := by
  symm
  refine comparison_unique D _ _ fun U V i l hl ↦ ?_
  rw [NatTrans.app_add, Preadditive.add_comp, comparison_chart D τ i l hl,
    comparison_chart D σ i l hl, NatTrans.app_add, Preadditive.comp_add]
  rfl

/-- The canonical arrow to the analytification of the identity étale scheme. -/
def toIdentity (V : AnalyticEtale D.space) :
    V ⟶ (anEtale D).obj (Scheme.Etale.mk (𝟙 X)) :=
  let U := Scheme.Etale.mk (𝟙 X)
  let f := D.map (etaleCover D U) (𝟙 X)
    ((Category.id_comp (𝟙 X ≫ s)).trans (Category.id_comp s))
  AnalyticEtale.homMk (V.π ≫ f) (by
    change (V.π ≫ f) ≫ (etaleCover D U).map D (𝟙 X) _ = _
    erw [Category.assoc, SchemeCover.map_comp]
    have e : D.map D (𝟙 X ≫ 𝟙 X) (by simp only [Category.id_comp]) = 𝟙 _ := by
      refine Eq.trans ?_ D.map_id
      congr 1
    erw [e, Category.comp_id])

/-- On the identity étale scheme, restriction to an analytic object with an agreeing
map is the ordinary pullback by that scheme map followed by the input transformation. -/
theorem comparison_identity (V : AnalyticEtale D.space)
    (l : (specFunctions D.space).obj V ⟶ X) (hl : Agrees D V.π l) :
    (comparison D τ).app (op (Scheme.Etale.mk (𝟙 X))) ≫ F.obj.map (toIdentity D V).op =
      P.map l.op ≫ τ.app (op V) := by
  let U := Scheme.Etale.mk (𝟙 X)
  have h : Agrees (etaleCover D U) ((AnalyticEtale.toAdic D.space).map (toIdentity D V))
      (l ≫ 𝟙 X) :=
    hl.post (𝟙 X) ((Category.id_comp (𝟙 X ≫ s)).trans (Category.id_comp s))
  erw [Category.comp_id l] at h
  exact comparison_chart D τ (U := U) (toIdentity D V) l h

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "J" => AnalyticEtale.topology D.space
local notation "G" => Functor.op (specFunctions D.space)

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison for the unit of analytic
sheafification of the presheaf evaluated on spectra of functions. -/
def unitComparison (P : Scheme.{0}ᵒᵖ ⥤ Ab₁) :
    (forgetX).op ⋙ P ⟶ (anEtale D).op ⋙ sheafify J (G ⋙ P) :=
  comparison D (F := (presheafToSheaf J Ab₁).obj (G ⋙ P)) (toSheafify J (G ⋙ P))

/-- Evaluation on an agreeing chart before passing to the associated sheaf. -/
theorem unitComparison_chart {U : X.Etale} {V : AnalyticEtale D.space}
    (b : V ⟶ (anEtale D).obj U) (l : (specFunctions D.space).obj V ⟶ U.left)
    (hl : Agrees (etaleCover D U) ((AnalyticEtale.toAdic D.space).map b) l) :
    (unitComparison D P).app (op U) ≫ (sheafify J (G ⋙ P)).map b.op =
      P.map l.op ≫ (toSheafify J (G ⋙ P)).app (op V) :=
  comparison_chart D (F := (presheafToSheaf J Ab₁).obj (G ⋙ P))
    (toSheafify J (G ⋙ P)) b l hl

/-- On the identity étale scheme the unit comparison restricts by the
agreeing map and then takes the image in the associated analytic sheaf. -/
theorem unitComparison_identity (V : AnalyticEtale D.space)
    (l : (specFunctions D.space).obj V ⟶ X) (hl : Agrees D V.π l) :
    (unitComparison D P).app (op (Scheme.Etale.mk (𝟙 X))) ≫
      (sheafify J (G ⋙ P)).map (toIdentity D V).op =
    P.map l.op ≫ (toSheafify J (G ⋙ P)).app (op V) :=
  comparison_identity D (F := (presheafToSheaf J Ab₁).obj (G ⋙ P))
    (toSheafify J (G ⋙ P)) V l hl

/-- The unit comparison is natural in the input presheaf. -/
theorem unitComparison_natural (u : P ⟶ Q) :
    unitComparison D P ≫ Functor.whiskerLeft (anEtale D).op
      (sheafifyMap J (Functor.whiskerLeft G u)) =
    Functor.whiskerLeft (forgetX).op u ≫ unitComparison D Q :=
  comparison_square D (F := (presheafToSheaf J Ab₁).obj (G ⋙ P))
    (H := (presheafToSheaf J Ab₁).obj (G ⋙ Q)) (toSheafify J _) (toSheafify J _) u
    ((presheafToSheaf J Ab₁).map (Functor.whiskerLeft G u))
    (toSheafify_naturality J _).symm

/-- Every comparison factors through the unit comparison via the unique sheaf lift. -/
theorem unitComparison_lift :
    unitComparison D P ≫ Functor.whiskerLeft (anEtale D).op (sheafifyLift J τ F.property) =
      comparison D τ := by
  let v : (presheafToSheaf J Ab₁).obj (G ⋙ P) ⟶ F := ⟨sheafifyLift J τ F.property⟩
  exact (comparison_post D (toSheafify J (G ⋙ P)) v).trans
    (congrArg (fun t ↦ comparison D (F := F) t) (toSheafify_sheafifyLift J τ F.property))

end Comparison

end Masullo.Complete.BettiLattices.FormalGluing.GluedAgreement
