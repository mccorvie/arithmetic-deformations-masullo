module

public import Masullo.PartI.Chapter3.CompletedCrystals.FixedListNerve
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Change
import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Charts_Imports

/-! # Charts at equal precision and their substitutions -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.ListDescent

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open scoped CategoryTheory.Prod
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => ℕ+ᵒᵖ
local notation "K" => (Δ × J)
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation:max "over" A:arg => Equivalence.functor (opOpEquivalence _) ⋙ A

section Restriction
variable {D L : Type} [SmallCategory D] [SmallCategory L] (V : L ⥤ D)
  (O : Dᵒᵖ ⥤ CommRingCat.{0})

private theorem finite_iff (M : PresheafOfModulesOfCommRing.{0} O) :
    finiteCartesian O M ↔ Masullo.ADIV.FiniteCartesian O M := by
  constructor
  · intro h
    refine ⟨h.2, fun {_ _} f => ?_⟩
    rw [Masullo.ADIV.chartPullback_eq]
    exact h.1 f
  · intro h
    refine ⟨fun {_ _} f => ?_, h.1⟩
    have hf := h.2 f
    rw [Masullo.ADIV.chartPullback_eq] at hf
    exact hf

-- Extension at an unequal pair is determined by its maximum.
private theorem restrictFinite_equivalence {P : D ⥤ L} (adj : P ⊣ V) :
    (restrict V O).IsEquivalence := by
  have : V.op.Initial := Functor.initial_of_adjunction adj.op
  have hb (M N : (finiteCartesian O).FullSubcategory) :
      Function.Bijective ((PresheafOfModules.pushforward₀OfCommRingCat V O).map
        (X := M.obj) (Y := N.obj)) :=
    Masullo.ADIV.restriction_bijective V O ((finite_iff O _).mp M.property)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro M N f g e
    exact ObjectProperty.hom_ext _ ((hb M N).1 (congrArg (fun t => t.hom) e))
  · intro M N g
    obtain ⟨f, hf⟩ := (hb M N).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩
  · intro M
    have ht : ∀ (X : Dᵒᵖ) (F : CostructuredArrow V.op X ⥤ ModuleCat.{0} (O.obj X))
        [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
        ∃ (B : ModuleCat.{0} (O.obj X)) (e : ∀ i, F.obj i ≅ B),
          ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
      intro X F _
      let t := mkTerminalOfRightAdjoint P.op adj.op X
      exact ⟨_, fun i => asIso (F.map (t.from i)), fun {_ _} g =>
        (F.map_comp g _).symm.trans (congrArg F.map (t.hom_ext _ _))⟩
    obtain ⟨E, hE, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial V O
      (M := M.obj) ((finite_iff _ _).mp M.property) ht
    exact ⟨⟨E, (finite_iff _ _).mpr hE⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Restriction

variable {C : Type} [SmallCategory C] (R : C ⥤ Sm)

/-- Equal powers on the actual whole-chart category, for all labels. -/
@[expose] def indices : Label R × K ⥤ (Index R × ℕ+)ᵒᵖ :=
  ((𝟭 _).prod ((𝟭 Δ).prod (Functor.diag J))) ⋙ chartIndices R

@[expose] def levels : Label R × K ⥤ CommRingCat.{0} := indices R ⋙ modRings R

private def toMax : Index R × ℕ+ ⥤ (Label R × K)ᵒᵖ where
  obj t := op (t.1.chart.label, t.1.a, op (max t.2 t.1.chart.r))
  map f := (f.1.chart.hom ×ₘ f.1.θ ×ₘ
    (homOfLE (max_le_max (leOfHom f.2) f.1.chart.precision)).op).op
  map_id _ := rfl
  map_comp _ _ := rfl

private def adj : toMax R ⊣ (indices R).leftOp where
  unit := {
    app t := (⟨⟨𝟙 t.1.chart.label, le_max_right _ _⟩, 𝟙 _⟩, homOfLE (le_max_left _ _))
    naturality := fun _ _ f => CategoryTheory.Prod.hom_ext
      (Index.Hom.ext (Chart.Hom.ext ((Category.id_comp f.1.chart.hom).trans
        (Category.comp_id _).symm)) ((Category.id_comp f.1.θ).trans (Category.comp_id _).symm))
      (Subsingleton.elim _ _) }
  counit := {
    app _ := (𝟙 _ ×ₘ 𝟙 _ ×ₘ (homOfLE (max_le le_rfl le_rfl)).op).op
    naturality := fun _ _ f => Quiver.Hom.unop_inj (CategoryTheory.Prod.hom_ext
      ((Category.id_comp f.unop.1).trans (Category.comp_id _).symm)
      (CategoryTheory.Prod.hom_ext ((Category.id_comp f.unop.2.1).trans (Category.comp_id _).symm)
        (Subsingleton.elim _ _))) }
  left_triangle_components _ := Quiver.Hom.unop_inj (CategoryTheory.Prod.hom_ext
    (Category.id_comp _) (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subsingleton.elim _ _)))
  right_triangle_components _ := CategoryTheory.Prod.hom_ext
    (Index.Hom.ext (Chart.Hom.ext (Category.id_comp _)) (Category.id_comp _))
    (Subsingleton.elim _ _)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Restrict both precisions to
the diagonal, simultaneously on the whole site. -/
@[expose] def equalOrders : Sys R ⥤ Cart (over (levels R)) :=
  restrict (indices R).leftOp (modRings R)

theorem equalOrders_equiv : (equalOrders R).IsEquivalence :=
  restrictFinite_equivalence _ _ (adj R)

variable (i : C) (V : generatingSets (R.obj i).obj)

/-- The row over an arbitrary object of the chart diagram. -/
@[expose] def chartRow : Kᵒᵖᵒᵖ ⥤ CommRingCat.{0} :=
  (rows (levels R)).obj ⟨i,V⟩

/-- Change only the list of generators. -/
@[expose] def inclusion {V W : generatingSets (R.obj i).obj} (h : V ≤ W) :
    (⟨i,V⟩ : Label R) ⟶ ⟨i,W⟩ :=
  ⟨𝟙 i, by rw [R.map_id]; exact fun _ hx => h hx⟩

@[expose] def changeRow {V W : generatingSets (R.obj i).obj} (h : V ≤ W) :
    chartRow R i V ⟶ chartRow R i W := (rows (levels R)).map (inclusion R i h)

section Compare
variable {V W : generatingSets (R.obj i).obj}

private theorem label_eq (h : V ≤ W) (a b : Δ) (g : a ⟶ b) (n m : J) (p : n ⟶ m) :
    let f := (indices R).map (inclusion R i h ×ₘ g ×ₘ p)
    let d := (indices (inducedFunctor (chartBase (R.obj i)))).map
      (enlargeArrow (R.obj i) h ×ₘ g ×ₘ p)
    Index.Hom.labels f.unop.1 = Index.Hom.labels d.unop.1 := by
  have hh : ∀ x ∈ V.val, (R.map (𝟙 i)).hom.hom x ∈ W.val := (inclusion R i h).labels
  have e : labelMap (R.map (𝟙 i)) V W hh = labelMap (𝟙 (R.obj i)) V W (fun _ hx => h hx) := by
    revert hh
    rw [R.map_id]; intro; rfl
  exact funext fun x => congrArg (fun z => finProdFinEquiv
    (g.toOrderHom (finProdFinEquiv.symm x).1, z)) (congrFun e _)

private theorem ring_eq (h : V ≤ W) {a b : Δ} (g : a ⟶ b) {n m : J} (p : n ⟶ m) :
    let f := (indices R).map (inclusion R i h ×ₘ g ×ₘ p)
    let d := (indices (inducedFunctor (chartBase (R.obj i)))).map
      (enlargeArrow (R.obj i) h ×ₘ g ×ₘ p)
    Index.ringMap f.unop.1 = Index.ringMap d.unop.1 := by
  intro f d
  apply CommRingCat.hom_ext
  apply (Index.exists_ringMap f.unop.1).unique
  · exact Index.ringMap_spec _
  · obtain ⟨k, hk, he⟩ := Index.ringMap_spec d.unop.1
    exact ⟨k, hk.trans (congrArg (fun t => (MvPolynomial.rename t (R := Polynomial ℤ)).toRingHom)
      (label_eq R i h a b g n m p).symm), he⟩

private theorem quotient_eq (h : V ≤ W) {a b : Δ} (g : a ⟶ b) {n m : J} (p : n ⟶ m) :
    (levels R).map (inclusion R i h ×ₘ g ×ₘ p) =
      (levels (inducedFunctor (chartBase (R.obj i)))).map (enlargeArrow (R.obj i) h ×ₘ g ×ₘ p) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  let L : Label R := ⟨i,V⟩
  obtain ⟨y, rfl⟩ := modRes_surjective (listIndex L (a,n,n)) n.unop x
  exact congrArg (modRes (listIndex (⟨i,W⟩ : Label R) (b,m,m)) m.unop)
    (ConcreteCategory.congr_hom (ring_eq R i h g p) y)

end Compare

private theorem diagonal_map {a b : Δ} (g : a ⟶ b) {n m : J} (p : n ⟶ m) :
    (chartRow R i V).map (g ×ₘ p).op.op =
      (systemRings (diagonalTower (R.obj i) V)).map (g ×ₘ p).op.op := by
  refine (quotient_eq R i (le_refl V) g p).trans ?_
  let A := (chartLevels _).obj (listLabel (R.obj i) V)
  change A.map (g ×ₘ p ×ₘ p) =
    A.map (g ×ₘ 𝟙 (n,n)) ≫ A.map (𝟙 b ×ₘ p ×ₘ p)
  rw [← A.map_comp]
  change A.map _ = A.map ((g ≫ 𝟙 b) ×ₘ (𝟙 (n,n) ≫ (p ×ₘ p)))
  rw [Category.comp_id, Category.id_comp]

private theorem same_diagram {A B : Kᵒᵖᵒᵖ ⥤ CommRingCat.{0}}
    (h : ∀ t, A.obj t = B.obj t) (w : ∀ {s t} (g : s ⟶ t), HEq (A.map g) (B.map g)) :
    A = B :=
  CategoryTheory.Functor.ext h (fun s t g => (conj_eqToHom_iff_heq _ _ (h s) (h t)).mpr (w g))

private theorem same_change {A B D E : Kᵒᵖᵒᵖ ⥤ CommRingCat.{0}}
    (h : A = D) (h' : B = E) (f : A ⟶ B) (g : D ⟶ E) (w : ∀ t, HEq (f.app t) (g.app t)) :
    f ≫ (eqToIso h').hom = (eqToIso h).hom ≫ g := by
  subst D E
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact NatTrans.ext (funext fun t => eq_of_heq (w t))

private theorem row_map {t s : Kᵒᵖᵒᵖ} (g : t ⟶ s) :
    (chartRow R i V).map g = (systemRings (diagonalTower (R.obj i) V)).map g :=
  diagonal_map R i V g.unop.unop.1 g.unop.unop.2

private theorem row_eq : chartRow R i V = systemRings (diagonalTower (R.obj i) V) :=
  same_diagram (fun _ => rfl) (fun g => heq_of_eq (row_map R i V g))

/-- The diagram restricted to one label is the fixed-list system diagram.
In each degree the identification is the identity on the quotient. -/
def rowIso : chartRow R i V ≅ systemRings (diagonalTower (R.obj i) V) :=
  eqToIso (row_eq R i V)

variable (U : Sm) {V W : generatingSets U.obj}

/-- The substitution on the diagonal tower. -/
@[expose] def enlargeSystem (h : V ≤ W) :
    systemRings (diagonalTower U V) ⟶ systemRings (diagonalTower U W) :=
  Functor.whiskerLeft (opOpEquivalence K).functor
    (Functor.uncurry.map ((flipFunctor _ _ _).map
      (Functor.whiskerLeft (Functor.diag J) (enlargeLevel U h))))

private theorem change_app {V W : generatingSets (R.obj i).obj} (h : V ≤ W) (t : Kᵒᵖᵒᵖ) :
    (changeRow R i h).app t = (enlargeSystem (R.obj i) h).app t :=
  quotient_eq R i h (𝟙 t.unop.unop.1) (𝟙 t.unop.unop.2)

theorem rowIso_naturality {V W : generatingSets (R.obj i).obj} (h : V ≤ W) :
    changeRow R i h ≫ (rowIso R i W).hom =
      (rowIso R i V).hom ≫ enlargeSystem (R.obj i) h := by
  exact same_change (row_eq R i V) (row_eq R i W) (changeRow R i h) (enlargeSystem (R.obj i) h)
    (fun t => heq_of_eq (change_app R i h t))

/-- The row over a list is the diagonal tower on its affine. -/
theorem chartRow_eq (W : generatingSets (R.obj i).obj) :
    chartRow R i W = systemRings (diagonalTower (R.obj i) W) :=
  row_eq R i W

/-- The row identification transports along this equality. -/
theorem rowIso_eq (W : generatingSets (R.obj i).obj) :
    rowIso R i W = eqToIso (chartRow_eq R i W) := by rfl

end Masullo.Complete.Crystals.ListDescent
