module

public import Masullo.Foundations.PrismaticSite.SectionDiagram
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models

/-!
# Marked projections of the derived limit of a section diagram

Complete, Theorem II.3.8.2.1, p. 208 (TeX 17242–17261); BS Remark 4.3 and Construction 4.4, p. 37.

`diagramRlim` is the derived limit on the diagrams of `sectionDiagram`. For a diagram of formal
targets over `X` we construct the canonical map `toRlim` from derived sections on `X`, and check
that its composite with each marked projection `rlimAt` is the pullback map (`toRlim_at`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open DerivedCategory SectionModels

attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section DiagramLimit

variable (R : Type u) [CommRing R] (D₀ : Type (u + 1)) [SmallCategory D₀]

/-- Lowering the coefficients along `ULift.{u+1} R ≃+* R` is an equivalence on diagrams. -/
@[expose] def lowerDiagEquiv :
    (D₀ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)) ≌ (D₀ ⥤ ModuleCat.{u + 1} R) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u + 1, u + 1}
    (ULift.ringEquiv.{u, u + 1} (R := R)).symm).congrRight

/-- The equivalence of diagram categories has the restriction of scalars as its functor. -/
theorem lowerDiagEquiv_functor : (lowerDiagEquiv R D₀).functor = lowerDiagFunctor R := by rfl

/-- Limits of large modules over the small coefficient ring. -/
instance instHasLimitsLowModule : HasLimitsOfSize.{u + 1, u + 1} (ModuleCat.{u + 1} R) :=
  ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1, u}

/-- Diagrams of large modules over the small coefficient ring have enough injectives. -/
instance instEnoughInjectivesLowDiagram : EnoughInjectives (D₀ ⥤ ModuleCat.{u + 1} R) :=
  EnoughInjectives.of_equivalence (lowerDiagEquiv R D₀).inverse

instance instLimAdditiveLowDiagram :
    (lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- The derived limit functor on bounded below diagrams, with the coefficient ring of
`sectionDiagram`. -/
@[expose] def diagramRlim :
    Plus (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ Plus (ModuleCat.{u + 1} R) :=
  (lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R).rightDerivedFunctorPlus

variable {D₀}

/-- Evaluation of a compatible family. -/
@[expose] def limitEval (i : D₀) :
    (lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R) ⟶ (evaluation D₀ _).obj i where
  app F := limit.π F i
  naturality _ _ f := limMap_π f i

/-- The canonical projection from the derived limit to an entry of the diagram. -/
@[expose] def rlimProjection (i : D₀) :
    diagramRlim R D₀ ⟶ ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i).mapDerivedCategoryPlus :=
  (lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R).rightDerivedFunctorPlus.rightDerivedDesc
    lim.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _
    (Functor.whiskerRight (limitEval R i).mapCochainComplexPlus Plus.Q ≫ (plusFactors _).inv)

/-- The projection is characterized by the ordinary projection on a diagram of complexes. -/
theorem rlimProjection_unit (i : D₀) (K : CochainComplex.Plus (D₀ ⥤ ModuleCat.{u + 1} R)) :
    lim.rightDerivedFunctorPlusUnit.app K ≫ (rlimProjection R i).app (Plus.Q.obj K) =
      Plus.Q.map ((limitEval R i).mapCochainComplexPlus.app K) ≫
        (plusFactors ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i)).inv.app K :=
  congrArg (fun t => NatTrans.app t K)
    ((lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤
      ModuleCat.{u + 1} R).rightDerivedFunctorPlus.rightDerived_fac
      lim.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _ _)

/-- Transition between evaluations of a bounded below derived diagram. -/
private def evTransition {i j : D₀} (g : i ⟶ j) :
    ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i).mapDerivedCategoryPlus ⟶
      ((evaluation D₀ (ModuleCat.{u + 1} R)).obj j).mapDerivedCategoryPlus where
  app K := ObjectProperty.homMk
    ((NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} R)).map g)).app (Plus.ι.obj K))
  naturality _ _ f := ObjectProperty.hom_ext _
    ((NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} R)).map g)).naturality f.hom)

private theorem evTransition_factors {i j : D₀} (g : i ⟶ j)
    (K : CochainComplex.Plus (D₀ ⥤ ModuleCat.{u + 1} R)) :
    (plusFactors ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i)).inv.app K ≫
        (evTransition R g).app (Plus.Q.obj K) =
      Plus.Q.map (((evaluation D₀ (ModuleCat.{u + 1} R)).map g).mapCochainComplexPlus.app K) ≫
        (plusFactors ((evaluation D₀ (ModuleCat.{u + 1} R)).obj j)).inv.app K := by
  apply ObjectProperty.hom_ext
  change (((evaluation D₀ (ModuleCat.{u + 1} R)).obj i).mapDerivedCategoryFactors).inv.app K.obj ≫
      (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} R)).map g)).app
        (Q.obj K.obj) =
    Q.map ((((evaluation D₀ (ModuleCat.{u + 1} R)).map g).mapHomologicalComplex
        (.up ℤ)).app K.obj) ≫
      (((evaluation D₀ (ModuleCat.{u + 1} R)).obj j).mapDerivedCategoryFactors).inv.app K.obj
  rw [NatTrans.mapDerivedCategory_app_Q_obj, Iso.inv_hom_id_app_assoc]

private theorem limitEval_transition {i j : D₀} (g : i ⟶ j)
    (K : CochainComplex.Plus (D₀ ⥤ ModuleCat.{u + 1} R)) :
    (limitEval R i).mapCochainComplexPlus.app K ≫
        ((evaluation D₀ (ModuleCat.{u + 1} R)).map g).mapCochainComplexPlus.app K =
      (limitEval R j).mapCochainComplexPlus.app K := by
  apply ObjectProperty.hom_ext
  ext n : 1
  exact limit.w (K.obj.X n) g

/-- The projections commute with the transition maps of the diagram. -/
theorem rlimProjection_transition {i j : D₀} (g : i ⟶ j) (K : Plus (D₀ ⥤ ModuleCat.{u + 1} R)) :
    Plus.ι.map ((rlimProjection R i).app K) ≫
        (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} R)).map g)).app
          (Plus.ι.obj K) =
      Plus.ι.map ((rlimProjection R j).app K) := by
  have h : rlimProjection R i ≫ evTransition R g = rlimProjection R j := by
    apply (lim : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤
      ModuleCat.{u + 1} R).rightDerivedFunctorPlus.rightDerived_ext
      lim.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _)
    ext1; funext L
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (evTransition R g).app (Plus.Q.obj L))
      (rlimProjection_unit R i L)).trans (Eq.trans ?_ (rlimProjection_unit R j L).symm))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (evTransition_factors R g L)).trans ?_)
    rw [← Category.assoc, ← Plus.Q.map_comp, limitEval_transition]
  exact congrArg (fun t => Plus.ι.map (NatTrans.app t K)) h

private theorem after_nat {F G : (D₀ ⥤ ModuleCat.{u + 1} R) ⥤
      ModuleCat.{u + 1} R} [F.Additive] [G.Additive]
    (t : F ⟶ G) {K : CochainComplex (ModuleCat.{u + 1} R) ℕ}
    {L : CochainComplex (D₀ ⥤ ModuleCat.{u + 1} R) ℕ}
    (f : K ⟶ (mc F).obj L) :
    extendAfter F f ≫ (t.mapHomologicalComplex (.up ℤ)).app (L.extend emb) =
      extendAfter G (f ≫ (t.mapHomologicalComplex (.up ℕ)).app L) := by
  apply SectionModels.ext_nat
  intro n
  rw [← cancel_mono (G.map (L.extendXIso emb (i := n) rfl).hom), extendAfter_f,
    HomologicalComplex.comp_f, Category.assoc, NatTrans.mapHomologicalComplex_app_f, ← t.naturality,
    ← Category.assoc, extendAfter_f, Category.assoc]
  rfl

private theorem generic_model (i : D₀) {S : CochainComplex (D₀ ⥤ ModuleCat.{u + 1} R) ℕ}
    {K : CochainComplex (ModuleCat.{u + 1} R) ℕ} (f : K ⟶ (mc lim).obj S) :
    Plus.ι.map (Plus.Q.map (posAfter lim f) ≫ lim.rightDerivedFunctorPlusUnit.app (pos S)) ≫
        Plus.ι.map ((rlimProjection R i).app (Plus.Q.obj (pos S))) =
      act ((evaluation D₀ (ModuleCat.{u + 1} R)).obj i)
          (f ≫ ((limitEval R i).mapHomologicalComplex (.up ℕ)).app S) ≫
        (evalDerived i).map ((Plus.QCompιIso _).inv.app (pos S)) := by
  refine (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map ((Category.assoc _ _ _).trans
    (congrArg (Plus.Q.map (posAfter lim f) ≫ ·) (rlimProjection_unit R i (pos S))))).trans ?_)
  unfold act
  rw [← after_nat, Q.map_comp, Category.assoc]
  erw [(evalDerived i).map_id, Category.comp_id]
  rfl

end DiagramLimit

section Cone

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) {D₀ : Type (u + 1)} [SmallCategory D₀]

private theorem comp_square {C : Type*} [Category* C] {A B L L' E E' : C} {a : A ⟶ L} {m : L ⟶ L'}
    {q' : L' ⟶ E'} {q : L ⟶ E} {e : E ⟶ E'} {d : A ⟶ B} {b : B ⟶ L'} {r : A ⟶ E} {r' : B ⟶ E'}
    (h₁ : m ≫ q' = q ≫ e) (h₂ : a ≫ q = r) (h₃ : b ≫ q' = r') (h : r ≫ e = d ≫ r') :
    (a ≫ m) ≫ q' = (d ≫ b) ≫ q' := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, h, Category.assoc, h₃]

private theorem comp_chain {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ Y : C} {a : X₀ ⟶ X₁}
    {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {q : X₁ ⟶ Y} {e : Y ⟶ X₃} {r : Y ⟶ X₄}
    {a' : X₁ ⟶ X₀} {x : X₀ ⟶ X₄} (h₁ : b ≫ c = q ≫ e) (h₂ : e ≫ d = r) (h₃ : q ≫ r = a' ≫ x)
    (h₄ : a ≫ a' = 𝟙 _) : (a ≫ b) ≫ c ≫ d = x := by
  rw [Category.assoc, ← Category.assoc b, h₁, Category.assoc, h₂, h₃, ← Category.assoc, h₄,
    Category.id_comp]

/-- The functor of strict section complexes on formal targets, as a map in degree `n`. -/
private theorem sectionMapC_comp {X Y Z : PadicFormalTarget P} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (sectionMapC P (f ≫ g)).f n = (sectionMapC P g).f n ≫ (sectionMapC P f).f n := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext σ
  have h : (onPoints (pointMap (f ≫ g))).op =
      (onPoints (pointMap f)).op ⋙ (onPoints (pointMap g)).op :=
    congrArg Functor.op (siteMap_comp f g)
  have key : ∀ {F₁ F₂ : (Site P X)ᵒᵖ ⥤ (Site P Z)ᵒᵖ}, F₁ = F₂ →
      ∀ x : Masullo.Roos.Cochains (deltaPre P Z) n, HEq (x (σ ⋙ F₁)) (x (σ ⋙ F₂)) := by
    rintro _ _ rfl _; rfl
  exact eq_of_heq (key h x)

variable (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (X : PadicFormalTarget P)
  (c : (Functor.const D₀).obj (op X) ⟶ V)

/-- The cone of sections over `X` in one Roos degree. -/
@[expose] def familyCone (n : ℕ) : Cone ((sectionComplex P V).X n) where
  pt := (sectionObjC P X).X n
  π :=
    { app := fun i => (sectionMapC P (c.app i).unop).f n
      naturality := fun i j g => by
        have h := congrArg Quiver.Hom.unop (c.naturality g)
        have h' : (c.app j).unop = (V.map g).unop ≫ (c.app i).unop :=
          (Category.comp_id _).symm.trans h
        exact (Category.id_comp _).trans
          ((congrArg (fun u => (sectionMapC P u).f n) h').trans (sectionMapC_comp P _ _ n)) }

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The strict map from sections over `X` to compatible
families over the targets of a diagram lying over `X`. -/
@[expose] def familyComplex :
    sectionObjC P X ⟶ (mc lim).obj (sectionComplex P V) where
  f n := limit.lift ((sectionComplex P V).X n) (familyCone P V X c n)
  comm' n m _ := by
    refine limit.hom_ext fun i => ?_
    have h1 : limMap ((sectionComplex P V).d n m) ≫ limit.π ((sectionComplex P V).X m) i =
        limit.π ((sectionComplex P V).X n) i ≫ ((sectionComplex P V).d n m).app i := limMap_π _ _
    have h2 (k : ℕ) : limit.lift ((sectionComplex P V).X k) (familyCone P V X c k) ≫
        limit.π ((sectionComplex P V).X k) i = (sectionMapC P (c.app i).unop).f k :=
      limit.lift_π _ _
    exact comp_square h1 (h2 n) (h2 m) ((sectionMapC P (c.app i).unop).comm n m)

/-- The projections of the map to compatible families are the pullback maps of Roos models. -/
theorem familyComplex_π (n : ℕ) (i : D₀) :
    (familyComplex P V X c).f n ≫ limit.π ((sectionComplex P V).X n) i =
      (sectionMapC P (c.app i).unop).f n :=
  limit.lift_π _ _

/-- The value of a section diagram at an index, by the strict evaluation of the Roos model and its
comparison with derived sections. This is the formula behind `sectionDiagramAt`. -/
@[expose] def sectionEval (i : D₀) :
    (evalDerived i).obj (Plus.ι.obj (sectionDiagram P V)) ≅ RGammaDelta P (V.obj i).unop :=
  evalSectionObjIso P V i ≪≫ roosToDelta P (V.obj i).unop

/-- The marked projection of the derived limit onto the prismatic cohomology of an entry. -/
@[expose] def rlimAt (i : D₀) :
    Plus.ι.obj ((diagramRlim P.obj.carrier D₀).obj (sectionDiagram P V)) ⟶
      RGammaDelta P (V.obj i).unop :=
  Plus.ι.map ((rlimProjection P.obj.carrier i).app (sectionDiagram P V)) ≫
    (sectionEval P V i).hom

/-- The canonical map from sections over `X` to the derived limit over any diagram over `X`. -/
@[expose] def toRlim :
    RGammaDelta P X ⟶ Plus.ι.obj ((diagramRlim P.obj.carrier D₀).obj (sectionDiagram P V)) :=
  (roosToDelta P X).inv ≫
    Plus.ι.map (Plus.Q.map (posAfter lim (familyComplex P V X c)) ≫
      lim.rightDerivedFunctorPlusUnit.app (sectionComplexPlus P V))

private theorem at_inv (i : D₀) :
    (evalSectionObjIso P V i).inv =
      act ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
          (evalSectionComplexIso P V i).inv ≫
        (evalDerived i).map ((Plus.QCompιIso _).inv.app (sectionComplexPlus P V)) := by
  unfold evalSectionObjIso act extendAfter
  erw [Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_inv, Iso.trans_inv,
    Category.assoc]

private theorem evalIso_natural {i j : D₀} (g : i ⟶ j) :
    (evalSectionObjIso P V i).inv ≫
        (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).app
          (Plus.ι.obj (sectionDiagram P V)) =
      Q.map (HomologicalComplex.extendMap (sectionMapC P (V.map g).unop) emb) ≫
        (evalSectionObjIso P V j).inv := by
  have h : (evalSectionComplexIso P V i).inv ≫
      (((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g).mapHomologicalComplex (.up ℕ)).app
        (sectionComplex P V) =
      sectionMapC P (V.map g).unop ≫ (evalSectionComplexIso P V j).inv := by
    ext n : 1
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  erw [at_inv, at_inv, Category.assoc, (NatTrans.mapDerivedCategory
    ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).naturality, ← Category.assoc,
    act_nat, h, ← act_pre, Category.assoc]
  rfl

/-- The evaluation isomorphisms commute with the transition maps of the diagram. -/
theorem sectionEval_natural {i j : D₀} (g : i ⟶ j) :
    (NatTrans.mapDerivedCategory
        ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).map g)).app
          (Plus.ι.obj (sectionDiagram P V)) ≫ (sectionEval P V j).hom =
      (sectionEval P V i).hom ≫ deltaPullback P (V.map g).unop := by
  apply (cancel_epi (evalSectionObjIso P V i).inv).mp
  have h (k : D₀) : (evalSectionObjIso P V k).inv ≫ (sectionEval P V k).hom =
      (roosToDelta P (V.obj k).unop).hom :=
    Iso.inv_hom_id_assoc _ _
  erw [← Category.assoc _ ((NatTrans.mapDerivedCategory _).app _), evalIso_natural P V g,
    Category.assoc, h j, ← Category.assoc (evalSectionObjIso P V i).inv, h i, roosToDelta_natural]

/-- The marked projections commute with pullback along the transition maps. -/
theorem rlimAt_transition {i j : D₀} (g : i ⟶ j) :
    rlimAt P V i ≫ deltaPullback P (V.map g).unop = rlimAt P V j := by
  have h := rlimProjection_transition P.obj.carrier g (sectionDiagram P V)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sectionEval_natural P V g).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)))

/-- On strict models, a marked projection is evaluation of a compatible family. -/
theorem familyComplex_eval (i : D₀) :
    familyComplex P V X c ≫ ((limitEval P.obj.carrier i).mapHomologicalComplex (.up ℕ)).app
        (sectionComplex P V) =
      sectionMapC P (c.app i).unop ≫ (evalSectionComplexIso P V i).inv := by
  ext n : 1
  exact (familyComplex_π P V X c n i).trans (Category.comp_id _).symm

private theorem toRlim_model (i : D₀) :
    Plus.ι.map (Plus.Q.map (posAfter lim (familyComplex P V X c)) ≫
      lim.rightDerivedFunctorPlusUnit.app (sectionComplexPlus P V)) ≫
        Plus.ι.map ((rlimProjection P.obj.carrier i).app (sectionDiagram P V)) =
      Q.map (HomologicalComplex.extendMap (sectionMapC P (c.app i).unop) emb) ≫
        (evalSectionObjIso P V i).inv := by
  refine (generic_model P.obj.carrier i (S := sectionComplex P V) (familyComplex P V X c)).trans ?_
  rw [at_inv, familyComplex_eval, ← act_pre]
  exact Category.assoc _ _ _

/-- The composite with every marked projection is the usual pullback. -/
theorem toRlim_at (i : D₀) :
    toRlim P V X c ≫ rlimAt P V i = deltaPullback P (c.app i).unop := by
  have h : (evalSectionObjIso P V i).inv ≫ (sectionEval P V i).hom =
      (roosToDelta P (V.obj i).unop).hom := Iso.inv_hom_id_assoc _ _
  exact comp_chain (toRlim_model P V X c i) h (roosToDelta_natural P _) (Iso.inv_hom_id _)

end Cone

end Masullo.Foundations.PrismaticSite

end
end
