module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free

/-!
# Pullback from the slice of one site to the slice of another

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Let `ν` be a functor of sites
such as the projection from the pro-étale site to the étale site, and let `u` be a morphism from
`U` to the image of `V`. Cohomology of the slice over `V` is pulled back to the slice over the image
of `V` and restricted along `u`. On extension classes out of free sheaves this is the action of the
inverse image functor.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
open Masullo.Complete.BettiLattices.ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

private theorem chase {B : Type 2} [Category.{1} B] {X Y Z Z' W S T : B} (a : X ⟶ Y) (e : Y ⟶ Z)
    (h : Z ⟶ Z') (i : Z' ⟶ Z) (q : Z ⟶ W) (b : W ⟶ T) (t : Y ⟶ S) (e' : S ⟶ W) (r : S ⟶ T)
    (h₂ : h ≫ i = 𝟙 Z) (h₃ : e ≫ q = t ≫ e') (h₄ : e' ≫ b = r) :
    (a ≫ e ≫ h) ≫ i ≫ q ≫ b = (a ≫ t) ≫ r := by
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃, h₄]

section Naturality
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsContinuous J K] [PreservesFiniteLimits G]
  [HasFiniteLimits C] {T : C} {U : D} (t : IsTerminal T) (u : IsTerminal U)

private theorem siteMap_along (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n) :
    ((siteMap J K G t u n).app A x : Sheaf.H.{2} ((constantSheaf K Ab₁).obj A) n) =
      along.{2} (G.sheafPullback Ab₁ J K) ((constantIso J K G t u).inv.app ℤ₁)
        ((constantIso J K G t u).hom.app A) n x :=
  (siteMap_apply J K G t u n A x).trans (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

private theorem siteMap_naturality (n : ℕ) {A B : Ab₁} (f : A ⟶ B)
    (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n) :
    ((siteMap J K G t u n).app B (Sheaf.H.map.{2} ((constantSheaf J Ab₁).map f) n x) :
      Sheaf.H.{2} ((constantSheaf K Ab₁).obj B) n) =
        Sheaf.H.map.{2} ((constantSheaf K Ab₁).map f) n ((siteMap J K G t u n).app A x) :=
  (siteMap_along J K G t u n B _).trans ((along_comp (G.sheafPullback Ab₁ J K) _ _ _ _ _
    ((constantIso J K G t u).hom.naturality f) n x).trans
      (congrArg (Sheaf.H.map.{2} ((constantSheaf K Ab₁).map f) n)
        (siteMap_along J K G t u n A x).symm))

end Naturality

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (ν : C ⥤ D) [ν.IsContinuous J K]

/-- The functor induced on slices is continuous. -/
theorem post_continuous (V : C) :
    (Over.post (X := V) ν).IsContinuous (J.over V) (K.over (ν.obj V)) :=
  Functor.isContinuous_overPost J K ν V

attribute [local instance] post_continuous

variable [PreservesFiniteLimits ν] [HasFiniteLimits C] {U U' : D} {V V' : C}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of the cohomology of a constant sheaf from
the slice over `V` to the slice over its image, followed by restriction along `u`. -/
@[expose] def pullOver (u : U ⟶ ν.obj V) (n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf (K.over U) Ab₁).obj A) n :=
  (restrictOver.{2} K u n A).comp
    ((siteMap (J.over V) (K.over (ν.obj V)) (Over.post ν) Over.mkIdTerminal
      Over.mkIdTerminal n).app A).hom

/-- The pullback between slices is natural in the coefficients. -/
theorem pullOver_naturality (u : U ⟶ ν.obj V) (n : ℕ) {A B : Ab₁} (f : A ⟶ B)
    (x : Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj A) n) :
    pullOver J K ν u n B (Sheaf.H.map.{2} ((constantSheaf (J.over V) Ab₁).map f) n x) =
      Sheaf.H.map.{2} ((constantSheaf (K.over U) Ab₁).map f) n (pullOver J K ν u n A x) := by
  refine (congrArg (restrictOver.{2} K u n B) (siteMap_naturality (J.over V) (K.over (ν.obj V))
    (Over.post ν) Over.mkIdTerminal Over.mkIdTerminal n f x)).trans ?_
  exact restrictH_naturality (K.over U) (K.over (ν.obj V)) (Over.map u) n f _

/-- The pullback between slices fixes the classes of the coefficient group. -/
theorem pullOver_constantClass (u : U ⟶ ν.obj V) (A : Ab₁) (a : A) :
    pullOver J K ν u 0 A (constantClass.{2} (J.over V) A a) =
      constantClass.{2} (K.over U) A a := by
  let c := constantIso (J.over V) (K.over (ν.obj V)) (Over.post ν : Over V ⥤ Over (ν.obj V))
    Over.mkIdTerminal Over.mkIdTerminal
  have h : (siteMap (J.over V) (K.over (ν.obj V)) (Over.post ν) Over.mkIdTerminal
      Over.mkIdTerminal 0).app A (constantClass.{2} (J.over V) A a) =
        constantClass.{2} (K.over (ν.obj V)) A a := by
    refine (siteMap_apply (J.over V) (K.over (ν.obj V)) (Over.post ν) Over.mkIdTerminal
      Over.mkIdTerminal 0 A _).trans ?_
    unfold constantClass
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    refine congrArg Ext.mk₀ ?_
    refine (congrArg (_ ≫ ·) (c.hom.naturality _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (Iso.inv_hom_id_app c _)).trans (Category.id_comp _)
  exact (congrArg (restrictOver.{2} K u 0 A) h).trans
    (restrictH_constantClass (K.over U) (K.over (ν.obj V)) (Over.map u) A a)

local notation "P" => ν.sheafPullback Ab₁ J K
local notation "adj" => ν.sheafAdjunctionContinuous Ab₁ J K

/-- The value of the unit on sections. -/
@[expose] def unitAt (F : Sheaf J Ab₁) (V : C) :
    F.obj.obj (op V) ⟶ ((P).obj F).obj.obj (op (ν.obj V)) :=
  ((adj).unit.app F).hom.app (op V)

theorem unitAt_natural (F : Sheaf J Ab₁) (f : V' ⟶ V) :
    F.obj.map f.op ≫ unitAt J K ν F V' = unitAt J K ν F V ≫ ((P).obj F).obj.map (ν.map f).op :=
  ((adj).unit.app F).hom.naturality f.op

theorem unitAt_map {F G : Sheaf J Ab₁} (g : F ⟶ G) (V : C) :
    g.hom.app (op V) ≫ unitAt J K ν G V =
      unitAt J K ν F V ≫ ((P).map g).hom.app (op (ν.obj V)) :=
  congrArg (fun k ↦ k.hom.app (op V)) ((adj).unit.naturality g)

/-- The canonical sections of constant sheaves correspond under inverse image. -/
theorem constant_unitAt (A : Ab₁) (V : C) (u : IsTerminal (ν.obj (⊤_ C))) :
    constantSheafSection J Ab₁ A V ≫ unitAt J K ν ((constantSheaf J Ab₁).obj A) V ≫
        ((constantIso J K ν terminalIsTerminal u).hom.app A).hom.app (op (ν.obj V)) =
      constantSheafSection K Ab₁ A (ν.obj V) := by
  let h := ((adj).homEquiv _ _) ((constantIso J K ν terminalIsTerminal u).hom.app A)
  have e : h.hom.app (op V) = unitAt J K ν ((constantSheaf J Ab₁).obj A) V ≫
      ((constantIso J K ν terminalIsTerminal u).hom.app A).hom.app (op (ν.obj V)) :=
    congrArg (fun k : (constantSheaf J Ab₁).obj A ⟶ (ν.sheafPushforwardContinuous Ab₁ J K).obj
      ((constantSheaf K Ab₁).obj A) ↦ k.hom.app (op V)) (Adjunction.homEquiv_unit _ _ _ _)
  rw [← e]
  refine (constantSheafSection_comp J Ab₁ A h (terminalIsTerminal.from V)).trans ?_
  refine (congrArg (· ≫ _) (constantIso_section J K ν terminalIsTerminal u A)).trans ?_
  exact constantSheafSection_restrict K Ab₁ A _

section Transfer
variable (V)

local notation "post" => (Over.post ν : Over V ⥤ Over (ν.obj V))
local notation "Q" => Functor.sheafPullback (post) Ab₁ (J.over V) (K.over (ν.obj V))
local notation "adjQ" =>
  Functor.sheafAdjunctionContinuous (post) Ab₁ (J.over V) (K.over (ν.obj V))

/-- Restriction to the slice of the unit. -/
private def sliceUnit (F : Sheaf J Ab₁) : (toSlice J V).obj F ⟶
    ((post).sheafPushforwardContinuous Ab₁ (J.over V) (K.over (ν.obj V))).obj
      ((toSlice K (ν.obj V)).obj ((P).obj F)) :=
  (toSlice J V).map ((adj).unit.app F)

/-- The inverse image of the restriction to a slice maps to the restriction of the inverse
image. -/
private def baseChange : toSlice J V ⋙ Q ⟶ P ⋙ toSlice K (ν.obj V) where
  app F := ((adjQ).homEquiv _ _).symm (sliceUnit J K ν V F)
  naturality F G f := by
    apply ((adjQ).homEquiv _ _).injective
    refine ((adjQ).homEquiv_naturality_left _ _).trans ?_
    refine Eq.trans ?_ ((adjQ).homEquiv_naturality_right _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ((toSlice J V).map_comp _ _).symm.trans
      ((congrArg (toSlice J V).map ((adj).unit.naturality f)).trans ((toSlice J V).map_comp _ _))

private theorem baseChange_section (F : Sheaf J Ab₁) (W : Over V) :
    ((adjQ).unit.app ((toSlice J V).obj F)).hom.app (op W) ≫
        ((baseChange J K ν V).app F).hom.app (op ((Over.post ν).obj W)) =
      unitAt J K ν F W.left := by
  have h := ((adjQ).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply ((adjQ).homEquiv _ _) (sliceUnit J K ν V F))
  exact congrArg (fun k ↦ k.hom.app (op W)) h

local notation "c" => constantIso (J.over V) (K.over (ν.obj V)) (post)
  Over.mkIdTerminal Over.mkIdTerminal

/-- The section defined by a map out of the constant sheaf on a slice after inverse image. -/
private theorem transferred {A : Ab₁} (F : Sheaf J Ab₁)
    (t : (constantSheaf (J.over V) Ab₁).obj A ⟶ (toSlice J V).obj F) :
    constantSheafSection (K.over (ν.obj V)) Ab₁ A ((Over.post ν).obj (Over.mk (𝟙 V))) ≫
        ((c).inv.app A ≫ (Q).map t ≫ (baseChange J K ν V).app F).hom.app
          (op ((Over.post ν).obj (Over.mk (𝟙 V)))) =
      (constantSheafSection (J.over V) Ab₁ A (Over.mk (𝟙 V)) ≫ t.hom.app (op (Over.mk (𝟙 V)))) ≫
        unitAt J K ν F V := by
  let W := op (Over.mk (𝟙 V))
  let W' := op ((Over.post ν).obj (Over.mk (𝟙 V)))
  let a := constantSheafSection (J.over V) Ab₁ A (Over.mk (𝟙 V))
  let η := (adjQ).unit
  have h₁ : a ≫ (η.app _).hom.app W ≫ ((c).hom.app A).hom.app W' =
      constantSheafSection (K.over (ν.obj V)) Ab₁ A ((Over.post ν).obj (Over.mk (𝟙 V))) := by
    refine Eq.trans ?_ (constantIso_section (J.over V) (K.over (ν.obj V)) (Over.post ν)
      Over.mkIdTerminal Over.mkIdTerminal A)
    exact congrArg (a ≫ ·) (congrArg (fun k : (constantSheaf (J.over V) Ab₁).obj A ⟶
      ((post).sheafPushforwardContinuous Ab₁ (J.over V) (K.over (ν.obj V))).obj
        ((constantSheaf (K.over (ν.obj V)) Ab₁).obj A) ↦ k.hom.app W)
          (Adjunction.homEquiv_unit (adjQ) _ _ ((c).hom.app A))).symm
  have h₂ : ((c).hom.app A).hom.app W' ≫ ((c).inv.app A).hom.app W' = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app W') ((c).hom_inv_id_app A)
  have h₃ : (η.app _).hom.app W ≫ ((Q).map t).hom.app W' = t.hom.app W ≫ (η.app _).hom.app W :=
    (congrArg (fun k ↦ k.hom.app W) (η.naturality t)).symm
  have h₄ := baseChange_section J K ν V F (Over.mk (𝟙 V))
  exact (congrArg (· ≫ _) h₁).symm.trans (chase a _ _ _ _ _ _ _ _ h₂ h₃ h₄)

/-- The comparison of the inverse image on slices with the inverse image of the whole sheaf. -/
private def transfer (u : U ⟶ ν.obj V) :
    (toSlice J V ⋙ Q) ⋙ siteRestrict (K.over U) (K.over (ν.obj V)) (Over.map u) ⟶
      P ⋙ toSlice K U :=
  Functor.whiskerRight (baseChange J K ν V) _ ≫ Functor.whiskerLeft P (sliceMap K u)

private theorem transfer_section (u : U ⟶ ν.obj V) {A : Ab₁} (F : Sheaf J Ab₁)
    (t : (constantSheaf (J.over V) Ab₁).obj A ⟶ (toSlice J V).obj F) :
    constantSheafSection (K.over U) Ab₁ A (Over.mk (𝟙 U)) ≫
        ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app A ≫
          (siteRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).map
            ((c).inv.app A ≫ (Q).map t) ≫ (transfer J K ν V u).app F).hom.app
              (op (Over.mk (𝟙 U))) =
      ((constantSheafSection (J.over V) Ab₁ A (Over.mk (𝟙 V)) ≫ t.hom.app (op (Over.mk (𝟙 V)))) ≫
        unitAt J K ν F V) ≫ ((P).obj F).obj.map u.op := by
  let g := (c).inv.app A ≫ (Q).map t ≫ (baseChange J K ν V).app F
  let W : Over (ν.obj V) := (Over.map u).obj (Over.mk (𝟙 U))
  let T : Over (ν.obj V) := (post).obj (Over.mk (𝟙 V))
  have ht : IsTerminal T := Over.mkIdTerminal.isTerminalObj (post) _
  have h₁ : constantSheafSection (K.over U) Ab₁ A (Over.mk (𝟙 U)) ≫
      ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app A).hom.app
        (op (Over.mk (𝟙 U))) ≫ g.hom.app (op W) =
      constantSheafSection (K.over (ν.obj V)) Ab₁ A W ≫ g.hom.app (op W) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (constantRestrict_section (K.over U) (K.over (ν.obj V)) (Over.map u) A (Over.mk (𝟙 U))))
  have h₂ : (ht.from W).left = u := by
    have h := Over.w (ht.from W)
    have h' : (ht.from W).left ≫ ν.map (𝟙 V) = 𝟙 U ≫ u := h
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (ν.map_id V).symm).trans
      (h'.trans (Category.id_comp u)))
  refine Eq.trans ?_ (h₁.trans ((constantSheafSection_comp (K.over (ν.obj V)) Ab₁ A g
    (ht.from W)).trans ?_))
  · refine congrArg (constantSheafSection (K.over U) Ab₁ A (Over.mk (𝟙 U)) ≫ ·) ?_
    refine congrArg (((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app
      A).hom.app (op (Over.mk (𝟙 U))) ≫ ·) ?_
    change (((c).inv.app A).hom.app (op W) ≫ ((Q).map t).hom.app (op W)) ≫
      ((baseChange J K ν V).app F).hom.app (op W) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.assoc]
    rfl
  · refine (congrArg (· ≫ _) (transferred J K ν V F t)).trans ?_
    exact congrArg (fun k : U ⟶ ν.obj V ↦ _ ≫ ((P).obj F).obj.map k.op) h₂

private theorem transfer_free (u : U ⟶ ν.obj V) (s : freeOn K U ⟶ (P).obj (freeOn J V))
    (hs : freeSection K U ≫ s.hom.app (op U) =
      (freeSection J V ≫ unitAt J K ν (freeOn J V) V) ≫ ((P).obj (freeOn J V)).obj.map u.op) :
    ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app ℤ₁ ≫
      (siteRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).map
        ((c).inv.app ℤ₁ ≫ (Q).map (freeUnit J V))) ≫ (transfer J K ν V u).app (freeOn J V) =
      freeUnit K U ≫ (toSlice K U).map s := by
  refine constantSheaf_hom_ext_terminal _ (Over.mkIdTerminal (X := U)) _ _ ?_
  refine Eq.trans ?_ ((transfer_section J K ν V u (freeOn J V) (freeUnit J V)).trans
    (hs.symm.trans (Category.assoc _ _ _)))
  exact congrArg (fun k : (constantSheaf (K.over U) Ab₁).obj ℤ₁ ⟶
    (toSlice K U).obj ((P).obj (freeOn J V)) ↦
      constantSheafSection (K.over U) Ab₁ ℤ₁ (Over.mk (𝟙 U)) ≫ k.hom.app (op (Over.mk (𝟙 U))))
        (Category.assoc _ _ _)

private theorem transfer_constant (u : U ⟶ ν.obj V) (t : IsTerminal (ν.obj (⊤_ C))) (A : Ab₁) :
    ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app A ≫
      (siteRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).map
        ((c).inv.app A ≫ (Q).map ((constantRestrict (J.over V) J (Over.forget V)).hom.app A))) ≫
        (transfer J K ν V u).app ((constantSheaf J Ab₁).obj A) ≫
          (toSlice K U).map ((constantIso J K ν terminalIsTerminal t).hom.app A) =
      (constantRestrict (K.over U) K (Over.forget U)).hom.app A := by
  refine constantSheaf_hom_ext_terminal _ (Over.mkIdTerminal (X := U)) _ _ ?_
  refine Eq.trans ?_ (constantRestrict_section (K.over U) K (Over.forget U) A (Over.mk (𝟙 U))).symm
  let F := (constantSheaf J Ab₁).obj A
  let r := (constantRestrict (J.over V) J (Over.forget V)).hom.app A
  let i := (constantIso J K ν terminalIsTerminal t).hom.app A
  have h := transfer_section J K ν V u F r
  have h' : constantSheafSection (J.over V) Ab₁ A (Over.mk (𝟙 V)) ≫
      r.hom.app (op (Over.mk (𝟙 V))) = constantSheafSection J Ab₁ A V :=
    constantRestrict_section (J.over V) J (Over.forget V) A (Over.mk (𝟙 V))
  have hn : ((P).obj F).obj.map u.op ≫ i.hom.app (op U) =
      i.hom.app (op (ν.obj V)) ≫ ((constantSheaf K Ab₁).obj A).obj.map u.op :=
    i.hom.naturality u.op
  have hc := constant_unitAt J K ν A V t
  refine Eq.trans ?_ ((congrArg (· ≫ i.hom.app (op U)) h).trans ?_)
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun k : (constantSheaf (K.over U) Ab₁).obj A ⟶
      (toSlice K U).obj ((constantSheaf K Ab₁).obj A) ↦
        constantSheafSection (K.over U) Ab₁ A (Over.mk (𝟙 U)) ≫ k.hom.app (op (Over.mk (𝟙 U))))
          ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
            (Category.assoc _ _ _).symm))
  · refine (congrArg (fun k ↦ ((k ≫ unitAt J K ν F V) ≫ _) ≫ _) h').trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans hc)).trans ?_
    exact constantSheafSection_restrict K Ab₁ A u

private theorem inverse_of_comp {B : Type 2} [Category.{1} B] {X Y Z W : B} (a : X ≅ Y) (b : Y ≅ Z)
    (g : Z ⟶ W) (d : X ≅ W) (h : (a.hom ≫ b.hom) ≫ g = d.hom) :
    g ≫ d.inv = b.inv ≫ a.inv := by
  rw [Iso.comp_inv_eq, ← h]
  simp

end Transfer

/-- The map of free sheaves attached to a morphism into the image of an object. -/
def pullFree (u : U ⟶ ν.obj V) : freeOn K U ⟶ (P).obj (freeOn J V) :=
  ofSection K U ((freeSection J V ≫ unitAt J K ν (freeOn J V) V) ≫
    ((P).obj (freeOn J V)).obj.map u.op)

theorem freeSection_pullFree (u : U ⟶ ν.obj V) :
    freeSection K U ≫ (pullFree J K ν u).hom.app (op U) =
      (freeSection J V ≫ unitAt J K ν (freeOn J V) V) ≫ ((P).obj (freeOn J V)).obj.map u.op :=
  freeSection_ofSection K U _

/-- The value on the canonical section of the inverse image of a map out of a free sheaf. -/
theorem freeSection_pullFree_map (u : U ⟶ ν.obj V) {F : Sheaf J Ab₁} (f : freeOn J V ⟶ F) :
    freeSection K U ≫ (pullFree J K ν u ≫ (P).map f).hom.app (op U) =
      ((freeSection J V ≫ f.hom.app (op V)) ≫ unitAt J K ν F V) ≫ ((P).obj F).obj.map u.op := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (freeSection_pullFree J K ν u)).trans ?_)
  have h := ((P).map f).hom.naturality u.op
  have h' := unitAt_map J K ν f V
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h'.symm).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- A change of stage does not change the map from the free sheaf. -/
theorem pullFree_freeMap (f : V' ⟶ V) (u' : U ⟶ ν.obj V') (u : U ⟶ ν.obj V)
    (h : u' ≫ ν.map f = u) : pullFree J K ν u' ≫ (P).map (freeMap J f) = pullFree J K ν u := by
  refine free_hom_ext K U ?_
  refine (freeSection_pullFree_map J K ν u' (freeMap J f)).trans
    (Eq.trans ?_ (freeSection_pullFree J K ν u).symm)
  subst h
  rw [freeSection_freeMap, Category.assoc (freeSection J V), unitAt_natural, op_comp,
    Functor.map_comp]
  simp only [Category.assoc]

/-- The action of inverse image on extension classes out of free sheaves. -/
@[expose] def pullExt (u : U ⟶ ν.obj V) (F : Sheaf J Ab₁) (n : ℕ) :
    Ext.{2} (freeOn J V) F n →+ Ext.{2} (freeOn K U) ((P).obj F) n :=
  extMapAlong.{2, 2} P (pullFree J K ν u) F n

/-- A change of stage is compatible with the inverse image on extension classes. -/
theorem pullExt_freeMap (f : V' ⟶ V) (u' : U ⟶ ν.obj V') (u : U ⟶ ν.obj V)
    (h : u' ≫ ν.map f = u) (F : Sheaf J Ab₁) (n : ℕ) (x : Ext.{2} (freeOn J V) F n) :
    pullExt J K ν u' F n ((Ext.mk₀ (freeMap J f)).comp x (zero_add n)) = pullExt J K ν u F n x := by
  refine (extMapAlong_mk₀_comp P (pullFree J K ν u') (pullFree J K ν u) (freeMap J f) (𝟙 _)
    ((pullFree_freeMap J K ν f u' u h).trans (Category.id_comp _).symm) x).trans ?_
  exact Ext.mk₀_id_comp _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. On the cohomology of slices the inverse image on
extension classes is the pullback to the slice over `U`. -/
theorem pullOver_onSlice (u : U ⟶ ν.obj V) (t : IsTerminal (ν.obj (⊤_ C))) (A : Ab₁) (n : ℕ)
    (x : Ext.{2} (freeOn J V) ((constantSheaf J Ab₁).obj A) n) :
    pullOver J K ν u n A
        (onSlice J V ((constantRestrict (J.over V) J (Over.forget V)).inv.app A) n x) =
      onSlice K U ((toSlice K U).map ((constantIso J K ν terminalIsTerminal t).hom.app A) ≫
        (constantRestrict (K.over U) K (Over.forget U)).inv.app A) n
          (pullExt J K ν u ((constantSheaf J Ab₁).obj A) n x) := by
  have := sheaves_enoughInjectives J
  let q := siteRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)
  let Q := (Over.post ν : Over V ⥤ Over (ν.obj V)).sheafPullback Ab₁ (J.over V) (K.over (ν.obj V))
  let c := constantIso (J.over V) (K.over (ν.obj V)) (Over.post ν : Over V ⥤ Over (ν.obj V))
    Over.mkIdTerminal Over.mkIdTerminal
  let r := (constantRestrict (J.over V) J (Over.forget V)).app A
  let y := onSlice J V r.inv n x
  have h₁ : ((siteMap (J.over V) (K.over (ν.obj V)) (Over.post ν) Over.mkIdTerminal
      Over.mkIdTerminal n).app A y : Sheaf.H.{2} ((constantSheaf (K.over (ν.obj V)) Ab₁).obj A) n) =
      along.{2} Q (c.inv.app ℤ₁) (c.hom.app A) n y :=
    (siteMap_apply (J.over V) (K.over (ν.obj V)) (Over.post ν) Over.mkIdTerminal
      Over.mkIdTerminal n A y).trans (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  have h₂ := along_along (toSlice J V) Q (freeUnit J V) r.inv (c.inv.app ℤ₁) (c.hom.app A) n x
  have h₃ := along_along (toSlice J V ⋙ Q) q (c.inv.app ℤ₁ ≫ Q.map (freeUnit J V))
    (Q.map r.inv ≫ c.hom.app A)
    ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).hom.app ℤ₁)
    ((constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).inv.app A) n x
  have h₄ : pullExt J K ν u ((constantSheaf J Ab₁).obj A) n x =
      along.{2} (P) (pullFree J K ν u) (𝟙 _) n x := (Ext.comp_mk₀_id _).symm
  have h₅ := along_along (P) (toSlice K U) (pullFree J K ν u) (𝟙 _) (freeUnit K U)
    ((toSlice K U).map ((constantIso J K ν terminalIsTerminal t).hom.app A) ≫
        (constantRestrict (K.over U) K (Over.forget U)).inv.app A) n x
  refine (congrArg (restrictOver.{2} K u n A) (h₁.trans h₂)).trans (h₃.trans (Eq.trans ?_
    ((congrArg _ h₄).trans h₅).symm))
  refine along_congr (transfer J K ν V u) (transfer_free J K ν V u _ (freeSection_pullFree J K ν u))
    ?_ n x
  let a := (constantRestrict (K.over U) (K.over (ν.obj V)) (Over.map u)).app A
  let b := q.mapIso ((c.app A).symm ≪≫ Q.mapIso r)
  refine Eq.trans ?_ (inverse_of_comp a b ((transfer J K ν V u).app ((constantSheaf J Ab₁).obj A) ≫
    (toSlice K U).map ((constantIso J K ν terminalIsTerminal t).hom.app A))
      ((constantRestrict (K.over U) K (Over.forget U)).app A) (transfer_constant J K ν V u t A))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (congrArg (· ≫ _) ((toSlice K U).map_id _)).trans (Category.id_comp _)
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
