module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Detection
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Powers

/-!
# Restriction of free sheaves to a smaller site

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. Let `i : C ⥤ E` be a functor of sites
along which sheaves are restricted exactly, and let `V` be a model in `C` of an object `Z` of `E`.

* `freeIso`: the sheaf free on one section over `V` is the free abelian sheaf on the presheaf represented by `V`.
* `freeOnResolution`: the free Čech resolution of a Galois covering, for the sheaves free on one section.
* `modelFree_isIso`: the restriction to `C` of the free sheaf on `Z` is the free sheaf on `V`. This is the
  sheafification step on the side of `C`.
* `restrictH_onSlice`: restriction of cohomology classes from the slice over `Z` to the slice over `V` is the
  action of the restriction functor on extension classes out of the free sheaf on `Z`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf
open KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Sections
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- The section of the free abelian sheaf on a presheaf of sets given by an element. -/
@[expose] def element (P : Cᵒᵖ ⥤ Type 1) {X : C} (x : P.obj (op X)) :
    ((Presheaf.freeAbelianSheaf.{1} J).obj P).obj.obj (op X) :=
  ((Presheaf.freeAbelianSheafAdj.{1} J).unit.app P).app (op X) x

theorem map_element {P Q : Cᵒᵖ ⥤ Type 1} (g : P ⟶ Q) {X : C} (x : P.obj (op X)) :
    ((Presheaf.freeAbelianSheaf.{1} J).map g).hom.app (op X) (element J P x) =
      element J Q (g.app (op X) x) :=
  congrArg (fun k : P ⟶ _ ↦ k.app (op X) x) ((Presheaf.freeAbelianSheafAdj.{1} J).unit.naturality g).symm

theorem restrict_element (P : Cᵒᵖ ⥤ Type 1) {X Y : C} (k : Y ⟶ X) (x : P.obj (op X)) :
    ((Presheaf.freeAbelianSheaf.{1} J).obj P).obj.map k.op (element J P x) = element J P (P.map k.op x) :=
  (NatTrans.naturality_apply ((Presheaf.freeAbelianSheafAdj.{1} J).unit.app P) k.op x).symm

variable (V : C)

/-- Maps out of the free abelian sheaf on a representable presheaf are sections. -/
theorem element_bijective (M : Sheaf J Ab₁) : Function.Bijective
    fun f : (Presheaf.freeAbelianSheaf.{1} J).obj (uliftYoneda.{1}.obj V) ⟶ M ↦
      f.hom.app (op V) (element J (uliftYoneda.{1}.obj V) (ULift.up (𝟙 V))) :=
  (((Presheaf.freeAbelianSheafAdj.{1} J).homEquiv _ M).trans uliftYonedaEquiv).bijective

/-- The canonical section of the free sheaf, as an element. -/
@[expose] def generator : (freeOn J V).obj.obj (op V) := freeSection J V (ULift.up 1)

/-- Maps out of the free sheaf are sections over the object, as elements. -/
theorem generator_bijective (M : Sheaf J Ab₁) :
    Function.Bijective fun f : freeOn J V ⟶ M ↦ f.hom.app (op V) (generator J V) :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv (M.obj.obj (op V))).bijective.comp (freeSection_bijective J V M)

/-- The sheaf free on one section over `V` is the free abelian sheaf on the presheaf represented by `V`. -/
theorem freeIso_exists : ∃ e : freeOn J V ≅ (Presheaf.freeAbelianSheaf.{1} J).obj (uliftYoneda.{1}.obj V),
    e.hom.hom.app (op V) (generator J V) = element J (uliftYoneda.{1}.obj V) (ULift.up (𝟙 V)) := by
  obtain ⟨f, hf⟩ := (generator_bijective J V _).2 (element J (uliftYoneda.{1}.obj V) (ULift.up (𝟙 V)))
  obtain ⟨g, hg⟩ := (element_bijective J V _).2 (generator J V)
  exact ⟨⟨f, g, (generator_bijective J V _).1 ((congrArg (g.hom.app (op V)) hf).trans hg),
    (element_bijective J V _).1 ((congrArg (f.hom.app (op V)) hg).trans hf)⟩, hf⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification of the two free sheaves on an object. -/
def freeIso : freeOn J V ≅ (Presheaf.freeAbelianSheaf.{1} J).obj (uliftYoneda.{1}.obj V) :=
  (freeIso_exists J V).choose

theorem freeIso_generator : (freeIso J V).hom.hom.app (op V) (generator J V) =
    element J (uliftYoneda.{1}.obj V) (ULift.up (𝟙 V)) := (freeIso_exists J V).choose_spec

theorem freeIso_inv_element {X : C} (k : X ⟶ V) :
    (freeIso J V).inv.hom.app (op X) (element J (uliftYoneda.{1}.obj V) (ULift.up k)) =
      (freeOn J V).obj.map k.op (generator J V) := by
  have h : (freeIso J V).inv.hom.app (op V) (element J (uliftYoneda.{1}.obj V) (ULift.up (𝟙 V))) =
      generator J V := by
    rw [← freeIso_generator]
    exact congrArg (fun e : freeOn J V ⟶ freeOn J V ↦ e.hom.app (op V) (generator J V)) (freeIso J V).hom_inv_id
  refine Eq.trans ?_ (congrArg _ h)
  refine Eq.trans ?_ (NatTrans.naturality_apply (freeIso J V).inv.hom k.op _)
  refine congrArg ((freeIso J V).inv.hom.app (op X)) (Eq.trans ?_ (restrict_element J _ k _).symm)
  exact congrArg (fun l ↦ element J (uliftYoneda.{1}.obj V) (ULift.up l)) (Category.comp_id k).symm

variable {V} {V' : C} (f : V' ⟶ V)

theorem freeMap_generator : (freeMap J f).hom.app (op V') (generator J V') =
    (freeOn J V).obj.map f.op (generator J V) :=
  congrArg (fun k : ℤ₁ ⟶ (freeOn J V).obj.obj (op V') ↦ k (ULift.up 1)) (freeSection_freeMap J f)

/-- The identification of free sheaves is natural. -/
theorem freeIso_natural : freeMap J f ≫ (freeIso J V).hom =
    (freeIso J V').hom ≫ (Presheaf.freeAbelianSheaf.{1} J).map (uliftYoneda.{1}.map f) := by
  refine (Iso.eq_comp_inv _).mp ((generator_bijective J V' _).1 ?_)
  refine (freeMap_generator J f).trans ?_
  have h : ((Presheaf.freeAbelianSheaf.{1} J).map (uliftYoneda.{1}.map f)).hom.app (op V')
      ((freeIso J V').hom.hom.app (op V') (generator J V')) =
        element J (uliftYoneda.{1}.obj V) (ULift.up f) := by
    rw [freeIso_generator, map_element]
    exact congrArg (fun l ↦ element J (uliftYoneda.{1}.obj V) (ULift.up l)) (Category.id_comp f)
  exact (freeIso_inv_element J V f).symm.trans (congrArg ((freeIso J V).inv.hom.app (op V')) h.symm)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Stacks 01GC. The free Čech resolution of a Galois covering, for
the sheaves which are free on one section. -/
def freeOnResolution {Γ : Type} [Finite Γ] {s : Γ → (V' ⟶ V')} (h : GaloisCover J f Γ s) :
    Resolution (freeMap J f) := by
  classical
  have := Fintype.ofFinite Γ
  exact h.resolution.transport (freeIso J V').symm (freeIso J V).symm
    ((Iso.comp_inv_eq _).mpr (((Iso.inv_comp_eq _).mpr (freeIso_natural J f)).symm.trans
      (Category.assoc _ _ _).symm))

end Sections

section Restriction
variable {C E : Type 1} [Category.{0} C] [Category.{0} E] (J : GrothendieckTopology C)
  (L : GrothendieckTopology E) (i : C ⥤ E) [i.IsContinuous J L] [i.IsCocontinuous J L]

/-- The restriction of the free abelian sheaf on a presheaf is the free abelian sheaf on its restriction. -/
def restrictFree (P : Eᵒᵖ ⥤ Type 1) : (Presheaf.freeAbelianSheaf.{1} J).obj (i.op ⋙ P) ≅
    (siteRestrict J L i).obj ((Presheaf.freeAbelianSheaf.{1} L).obj P) :=
  (i.pushforwardContinuousSheafificationCompatibility _ J L).app (Presheaf.freeAbelian.obj P)

theorem restrictFree_element (P : Eᵒᵖ ⥤ Type 1) {X : C} (x : P.obj (op (i.obj X))) :
    (restrictFree J L i P).hom.hom.app (op X) (element J (i.op ⋙ P) x) = element L P x :=
  congrArg (fun k : i.op ⋙ Presheaf.freeAbelian.obj P ⟶ _ ↦ k.app (op X) (AddCommGrpCat.adj.unit.app _ x))
    (i.toSheafify_pullbackSheafificationCompatibility _ J L (Presheaf.freeAbelian.obj P))

variable {J i} {Z : E} (M : Model i J Z)

/-- The presheaf represented by a model maps to the restriction of the presheaf represented by the object. -/
@[expose] def modelYoneda : uliftYoneda.{1}.obj M.obj ⟶ i.op ⋙ uliftYoneda.{1}.obj Z where
  app X := ↾fun g ↦ ULift.up (i.map g.down ≫ M.map)
  naturality X Y k := by
    ext g
    exact ULift.ext ((congrArg (· ≫ M.map) (i.map_comp _ _)).trans (Category.assoc _ _ _))

/-- The presheaf represented by a model is locally the restriction of the presheaf represented by the object. -/
theorem modelYoneda_bijective : J.W (modelYoneda M) := by
  refine (GrothendieckTopology.WEqualsLocallyBijective.iff _).mpr ⟨⟨fun {X} x x' h ↦ ?_⟩, ⟨fun {X} a ↦ ?_⟩⟩
  · obtain rfl : x = x' := ULift.ext (M.ext (congrArg ULift.down h))
    exact J.superset_covering (fun _ _ _ ↦ rfl) (J.top_mem _)
  · obtain ⟨S, hS, h⟩ := M.lift a.down
    exact J.superset_covering (fun Y k hk ↦ ⟨ULift.up (h k hk).choose, ULift.ext (h k hk).choose_spec⟩) hS

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map from the free sheaf on a model to the restriction of the free
sheaf on the object. -/
def modelFree : freeOn J M.obj ⟶ (siteRestrict J L i).obj (freeOn L Z) :=
  ofSection J M.obj (freeSection L Z ≫ (freeOn L Z).obj.map M.map.op)

theorem freeSection_modelFree : freeSection J M.obj ≫ (modelFree L M).hom.app (op M.obj) =
    freeSection L Z ≫ (freeOn L Z).obj.map M.map.op := freeSection_ofSection J M.obj _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **The sheafification step.** The restriction to the smaller
site of the free sheaf on an object is the free sheaf on a model of the object. -/
theorem modelFree_isIso : IsIso (modelFree L M) := by
  have := Presheaf.isIso_freeAbelianSheaf_map_of_W J _ (modelYoneda_bijective M)
  have h : modelFree L M = (freeIso J M.obj).hom ≫ (Presheaf.freeAbelianSheaf.{1} J).map (modelYoneda M) ≫
      (restrictFree J L i _).hom ≫ (siteRestrict J L i).map (freeIso L Z).inv := by
    refine (generator_bijective J M.obj _).1 ?_
    refine (congrArg (fun k : ℤ₁ ⟶ (freeOn L Z).obj.obj (op (i.obj M.obj)) ↦ k (ULift.up 1))
      (freeSection_modelFree L M)).trans ?_
    refine (freeIso_inv_element L Z M.map).symm.trans (congrArg ((freeIso L Z).inv.hom.app _) ?_)
    refine (restrictFree_element J L i _ _).symm.trans
      (congrArg ((restrictFree J L i _).hom.hom.app (op M.obj)) ?_)
    change _ = ((Presheaf.freeAbelianSheaf.{1} J).map (modelYoneda M)).hom.app (op M.obj)
      ((freeIso J M.obj).hom.hom.app (op M.obj) (generator J M.obj))
    rw [freeIso_generator, map_element]
    exact congrArg (fun l ↦ element J (i.op ⋙ uliftYoneda.{1}.obj Z) (ULift.up l))
      ((congrArg (· ≫ M.map) (i.map_id _)).trans (Category.id_comp _)).symm
  rw [h]
  infer_instance

section Classes
variable (A : Ab₁) (n : ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extension classes out of the restriction of the free sheaf on an
object, viewed on the slice over the model. -/
@[expose] def onModel : Ext.{2} ((siteRestrict J L i).obj (freeOn L Z))
      ((siteRestrict J L i).obj ((constantSheaf L Ab₁).obj A)) n →+
    Sheaf.H.{2} ((constantSheaf (J.over M.obj) Ab₁).obj A) n :=
  (onSlice J M.obj ((constantRestrict (J.over M.obj) J (Over.forget M.obj)).inv.app A) n).comp
    (((Ext.mk₀ ((constantRestrict J L i).inv.app A)).postcomp _ (add_zero n)).comp
      ((Ext.mk₀ (modelFree L M)).precomp _ (zero_add n)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extension classes out of the restricted free sheaf are the cohomology
of the slice over the model. This uses that the restricted free sheaf is free on the model. -/
theorem onModel_bijective : Function.Bijective (onModel L M A n) := by
  have := modelFree_isIso L M
  have h₁ : IsIso ((constantRestrict (J.over M.obj) J (Over.forget M.obj)).inv.app A) :=
    ((constantRestrict (J.over M.obj) J (Over.forget M.obj)).app A).isIso_inv
  have h₂ : IsIso ((constantRestrict J L i).inv.app A) := ((constantRestrict J L i).app A).isIso_inv
  exact (@onSlice_bijective _ _ J M.obj _ _ _ h₁ n).comp ((push_bijective _ n).comp (pull_bijective (modelFree L M) n))

variable {Z' : E} (M' : Model i J Z') (f : Z' ⟶ Z) (r : M'.obj ⟶ M.obj)

/-- The identification of the restricted free sheaves is natural. -/
theorem modelFree_natural (h : i.map r ≫ M.map = M'.map ≫ f) :
    modelFree L M' ≫ (siteRestrict J L i).map (freeMap L f) = freeMap J r ≫ modelFree L M := by
  refine free_hom_ext J M'.obj ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (freeSection_modelFree L M)).symm.trans
    (freeSection_freeMap_comp J r (modelFree L M)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (freeSection_modelFree L M')).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((freeMap L f).hom.naturality M'.map.op)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (freeSection_freeMap L f)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (freeSection L Z ≫ ·) (((freeOn L Z).obj.map_comp _ _).symm.trans (Eq.trans ?_
    ((freeOn L Z).obj.map_comp _ _)))
  exact congrArg (fun k ↦ (freeOn L Z).obj.map k.op) h.symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction to another model is composition with the restricted map of
free sheaves. -/
theorem restrictOver_onModel (h : i.map r ≫ M.map = M'.map ≫ f)
    (y : Ext.{2} ((siteRestrict J L i).obj (freeOn L Z))
      ((siteRestrict J L i).obj ((constantSheaf L Ab₁).obj A)) n) :
    restrictOver.{2} J r n A (onModel L M A n y) =
      onModel L M' A n (pull ((siteRestrict J L i).map (freeMap L f)) y) := by
  refine (restrictOver_onSlice J r A n _).trans
    (congrArg (onSlice J M'.obj ((constantRestrict (J.over M'.obj) J (Over.forget M'.obj)).inv.app A) n) ?_)
  change (Ext.mk₀ (freeMap J r)).comp (((Ext.mk₀ (modelFree L M)).comp y (zero_add n)).comp _ (add_zero n))
    (zero_add n) = ((Ext.mk₀ (modelFree L M')).comp ((Ext.mk₀ _).comp y (zero_add n)) (zero_add n)).comp _
      (add_zero n)
  rw [Ext.mk₀_comp_mk₀_assoc, modelFree_natural L M M' f r h, ← Ext.mk₀_comp_mk₀_assoc]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm

end Classes

section Slices
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable (G : Over M.obj ⥤ Over Z) [G.IsContinuous (J.over M.obj) (L.over Z)]
  [G.IsCocontinuous (J.over M.obj) (L.over Z)] (e : G ⋙ Over.forget Z ≅ Over.forget M.obj ⋙ i)

/-- The two ways to restrict a sheaf to the slice over the model. -/
private def sliceSquare : toSlice L Z ⋙ siteRestrict (J.over M.obj) (L.over Z) G ⟶
    siteRestrict J L i ⋙ toSlice J M.obj where
  app N := ⟨{ app := fun U ↦ N.obj.map (e.inv.app U.unop).op
              naturality := fun U V k ↦ by
                refine (N.obj.map_comp _ _).symm.trans (Eq.trans ?_ (N.obj.map_comp _ _))
                exact congrArg (fun l ↦ N.obj.map l.op) (e.inv.naturality k.unop).symm }⟩
  naturality N N' g := by
    apply Sheaf.hom_ext
    ext U : 2
    exact (g.hom.naturality (e.inv.app U.unop).op).symm

private theorem constant_square (A : Ab₁) :
    ((constantRestrict (J.over M.obj) (L.over Z) G).hom.app A ≫ (siteRestrict (J.over M.obj) (L.over Z) G).map
        ((constantRestrict (L.over Z) L (Over.forget Z)).hom.app A)) ≫
          (sliceSquare L M G e).app ((constantSheaf L Ab₁).obj A) =
      (constantRestrict (J.over M.obj) J (Over.forget M.obj)).hom.app A ≫
        (toSlice J M.obj).map ((constantRestrict J L i).hom.app A) := by
  refine constantSheaf_hom_ext _ _ _ fun U ↦ ?_
  have h₁ : constantSheafSection (J.over M.obj) _ A U ≫ (((constantRestrict (J.over M.obj) (L.over Z) G).hom.app A ≫
      (siteRestrict (J.over M.obj) (L.over Z) G).map
        ((constantRestrict (L.over Z) L (Over.forget Z)).hom.app A)).hom.app (op U)) =
      constantSheafSection L _ A (G.obj U).left := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (constantRestrict_section (J.over M.obj) (L.over Z) G A U)).trans
      (constantRestrict_section (L.over Z) L (Over.forget Z) A (G.obj U))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (constantSheafSection_restrict L _ A (e.inv.app U)).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (constantRestrict_section (J.over M.obj) J (Over.forget M.obj) A U)).trans
    (constantRestrict_section J L i A U.left)

private theorem free_square (h : e.inv.app (Over.mk (𝟙 M.obj)) ≫ (G.obj (Over.mk (𝟙 M.obj))).hom = M.map) :
    ((constantRestrict (J.over M.obj) (L.over Z) G).hom.app ℤ₁ ≫
        (siteRestrict (J.over M.obj) (L.over Z) G).map (freeUnit L Z)) ≫ (sliceSquare L M G e).app (freeOn L Z) =
      freeUnit J M.obj ≫ (toSlice J M.obj).map (modelFree L M) := by
  refine constantSheaf_hom_ext_terminal _ (Over.mkIdTerminal (X := M.obj)) _ _ ?_
  let U := Over.mk (𝟙 M.obj)
  have hU : (Over.mkIdTerminal.from (G.obj U)).left = (G.obj U).hom :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from (G.obj U)))
  have h₁ : constantSheafSection (J.over M.obj) _ ℤ₁ U ≫
      (((constantRestrict (J.over M.obj) (L.over Z) G).hom.app ℤ₁ ≫
        (siteRestrict (J.over M.obj) (L.over Z) G).map (freeUnit L Z)).hom.app (op U)) =
      freeSection L Z ≫ (freeOn L Z).obj.map (G.obj U).hom.op := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (constantRestrict_section (J.over M.obj) (L.over Z) G ℤ₁ U)).trans ?_
    refine (constantSheafSection_comp (L.over Z) Ab₁ ℤ₁ (freeUnit L Z)
      (Over.mkIdTerminal.from (G.obj U))).trans ?_
    exact congrArg (fun k : (G.obj U).left ⟶ Z ↦ freeSection L Z ≫ (freeOn L Z).obj.map k.op) hU
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((freeSection_modelFree L M).symm.trans (Category.assoc _ _ _)))
  refine congrArg (freeSection L Z ≫ ·) (((freeOn L Z).obj.map_comp _ _).symm.trans ?_)
  exact congrArg (fun k ↦ (freeOn L Z).obj.map k.op) h

private theorem inverse_square {𝒜 : Type*} [Category* 𝒜] {X Y Y' W : 𝒜} (a : X ≅ Y) (b : Y ≅ Y')
    (c : X ≅ W) (t : Y' ⟶ W) (h : (a.hom ≫ b.hom) ≫ t = c.hom) : t ≫ c.inv = b.inv ≫ a.inv := by
  rw [Iso.comp_inv_eq, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The square of restrictions.** A class on the slice
over the object of the larger site is restricted to the slice over the model by applying the restriction functor to
the corresponding extension class of the free sheaf. -/
theorem restrictH_onSlice (h : e.inv.app (Over.mk (𝟙 M.obj)) ≫ (G.obj (Over.mk (𝟙 M.obj))).hom = M.map)
    (A : Ab₁) (n : ℕ) (x : Ext.{2} (freeOn L Z) ((constantSheaf L Ab₁).obj A) n) :
    restrictH.{2} (J.over M.obj) (L.over Z) G n A
        (onSlice L Z ((constantRestrict (L.over Z) L (Over.forget Z)).inv.app A) n x) =
      onModel L M A n (x.mapExactFunctor (siteRestrict J L i)) := by
  have := sheaves_enoughInjectives L
  refine (along_along (toSlice L Z) (siteRestrict (J.over M.obj) (L.over Z) G) _ _ _ _ n x).trans (Eq.trans ?_
    (along_along (siteRestrict J L i) (toSlice J M.obj) _ _ _ _ n x).symm)
  refine along_congr (sliceSquare L M G e) (free_square L M G e h) ?_ n x
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).trans (inverse_square ((constantRestrict (J.over M.obj) (L.over Z) G).app A)
    ((siteRestrict (J.over M.obj) (L.over Z) G).mapIso ((constantRestrict (L.over Z) L (Over.forget Z)).app A))
    ((constantRestrict (J.over M.obj) J (Over.forget M.obj)).app A ≪≫
      (toSlice J M.obj).mapIso ((constantRestrict J L i).app A)) _ (constant_square L M G e A))

end Slices
end Restriction

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
