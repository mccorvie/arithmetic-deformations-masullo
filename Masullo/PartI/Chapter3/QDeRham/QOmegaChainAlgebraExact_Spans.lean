module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_BaseChange
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Quotients
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Spans_Imports

/-!
# Strict spans of diagrams and derived completion

For a span invertible modulo h, first apply functorial regular replacement
and completion. Both maps between completions are then weak equivalences.
This leaves only the rectification of ordinary weak equivalences.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans
open CategoryTheory Localization.Construction Masullo.ADII Masullo.ADII.Hab
  Masullo.ADII.Scholze Masullo.ADII.Higher IAlgebra

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "E" => (Ev) ⋙ DerivedCategory.Q
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "red" => derivedReduction (H)

section
variable {C : Type*} [Category* C] (W : MorphismProperty C)

/-- Arrows into the codomain can be lifted after a weak change of source. -/
@[expose] public def Lifts {A B : C} (v : A ⟶ B) : Prop :=
  ∀ {D : C} (f : D ⟶ B), ∃ (T : C) (i : T ⟶ D) (g : T ⟶ A), W i ∧ i ≫ f = g ≫ v

/-- A weak right leg in a cospan can be moved to the left of the arrow.
The resulting square only needs to commute in the localization. -/
@[expose] public def Squares : Prop :=
  ∀ {A B D : C} (f : A ⟶ D) (w : B ⟶ D), W w →
    ∃ (T : C) (i : T ⟶ A) (g : T ⟶ B), W i ∧ Lifts W i ∧
      W.Q.map i ≫ W.Q.map f = W.Q.map g ≫ W.Q.map w

variable {W}

private theorem comp_lifts [W.IsMultiplicative] {A B D : C} {u : A ⟶ B} {v : B ⟶ D}
    (hu : Lifts W u) (hv : Lifts W v) : Lifts W (u ≫ v) := by
  intro X f
  obtain ⟨Y, a, g, ha, ea⟩ := hv f
  obtain ⟨Z, b, h, hb, eb⟩ := hu g
  exact ⟨Z, b ≫ a, h, W.comp_mem _ _ hb ha, by rw [Category.assoc, ea, ← Category.assoc, eb,
    Category.assoc]⟩

private theorem span [W.IsMultiplicative] (hs : Squares W) {A B : C}
    (f : W.Q.obj A ⟶ W.Q.obj B) :
    ∃ (T : C) (i : T ⟶ A) (g : T ⟶ B), W i ∧ Lifts W i ∧ W.Q.map i ≫ f = W.Q.map g := by
  induction f using hom_induction_fixed_source with
  | id =>
    exact ⟨_, 𝟙 _, 𝟙 _, W.id_mem _, fun {_} f =>
      ⟨_, 𝟙 _, f, W.id_mem _, (Category.id_comp _).trans (Category.comp_id _).symm⟩,
        Category.comp_id _⟩
  | comp_map u f ih =>
    obtain ⟨T, i, g, hi, hl, e⟩ := ih
    exact ⟨T, i, g ≫ u, hi, hl, by rw [← Category.assoc, e, W.Q.map_comp]⟩
  | comp_wInv u hu f ih =>
    obtain ⟨T, i, g, hi, hl, e⟩ := ih
    obtain ⟨S, j, k, hj, hm, r⟩ := hs g u hu
    refine ⟨S, j ≫ i, k, W.comp_mem _ _ hj hi, comp_lifts hm hl, ?_⟩
    rw [W.Q.map_comp, Category.assoc, ← Category.assoc (W.Q.map i), e,
      ← Category.assoc, r, Category.assoc, ← wIso_hom u hu, wInv, Iso.hom_inv_id, Category.comp_id]

private theorem invert {D : Type*} [Category* D] (F : C ⥤ D) (h : W.IsInvertedBy F)
    {A B : C} (u : A ⟶ B) (hu : IsIso (W.Q.map u)) : IsIso (F.map u) := by
  let e := eqToIso (fac _ h)
  exact (NatIso.isIso_map_iff e _).mp ((lift _ h).map_isIso (W.Q.map u))

end

variable {J : Type 1} [Category.{0} J]
local notation "W" => diagramEquivalences (WH) J

private theorem mult : (W).IsMultiplicative := by
  have : (WH).IsMultiplicative := by unfold RelativeAlgebra.weakEquivalences; infer_instance
  exact { id_mem := fun X j => (WH).id_mem (X.obj j)
          comp_mem := fun f g hf hg j => (WH).comp_mem _ _ (hf j) (hg j) }

private theorem detect {A B : J ⥤ CA} (u : A ⟶ B) (hu : IsIso ((W).Q.map u)) : W u := by
  intro j
  let F := (evaluation J _).obj j ⋙ E
  have h : (W).IsInvertedBy F := fun _ _ v hv =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hv j)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (invert F h u hu)

/-- Rectify an isomorphism of diagrams using squares for weak equivalences. -/
public theorem of_iso (hs : Squares (W)) {A B : J ⥤ CA} (e : (W).Q.obj A ≅ (W).Q.obj B) :
    ∃ (T : J ⥤ CA) (i : T ⟶ A) (g : T ⟶ B), W i ∧ W g := by
  have := mult (J := J)
  obtain ⟨T, i, g, hi, -, he⟩ := span hs e.hom
  refine ⟨T, i, g, hi, detect g ?_⟩
  have := (W).Q_inverts _ hi
  rw [← he]
  infer_instance

private def Mod {A B : J ⥤ CA} (u : A ⟶ B) := ∀ j, IsIso ((red).map ((E).map (u.app j)))

private def Complete (A : J ⥤ CA) := ∀ j, IsDerivedCompleteAt ((E).obj (A.obj j)) (H)

private theorem of_weak {A B : J ⥤ CA} {u : A ⟶ B} (hu : W u) : Mod u := by
  intro j
  have : IsIso ((E).map (u.app j)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hu j)
  infer_instance

private theorem comp {A B D : J ⥤ CA} {f : A ⟶ B} {g : B ⟶ D} (hf : Mod f) (hg : Mod g) :
    Mod (f ≫ g) := by
  intro j
  have := hf j
  have := hg j
  rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem cancel {A B D : J ⥤ CA} {f : A ⟶ B} {g : B ⟶ D} (h : Mod (f ≫ g)) (hg : Mod g) :
    Mod f := by
  intro j
  have := hg j
  have e := h j
  rwa [NatTrans.comp_app, Functor.map_comp, Functor.map_comp, isIso_comp_right_iff] at e

private theorem complete_weak {A B : J ⥤ CA} {f : A ⟶ B}
    (ha : Complete A) (hb : Complete B) (hf : Mod f) : W f := by
  intro j
  let u := (E).map (f.app j)
  obtain ⟨v, hv⟩ := (bijective_precomp_of_taylor_reduction (hf j) (ha j)).surjective (𝟙 _)
  change u ≫ v = 𝟙 _ at hv
  have : IsIso u := by
    refine ⟨v, hv, (bijective_precomp_of_taylor_reduction (hf j) (hb j)).injective ?_⟩
    change u ≫ v ≫ u = u ≫ 𝟙 _
    rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp this

private theorem completion :
    ∃ (R Z : (J ⥤ CA) ⥤ J ⥤ CA) (r : R ⟶ 𝟭 _) (z : R ⟶ Z),
      (∀ A, W (r.app A)) ∧ (∀ A, Mod (z.app A)) ∧ (∀ A, Complete (Z.obj A)) := by
  obtain ⟨R, r, hr, reg⟩ := BaseChange.regular
  obtain ⟨Z, z, hz⟩ := TaylorQuotients.completion (H) R reg
  let T := Functor.whiskeringRight J (CA) (CA)
  refine ⟨T.obj R, T.obj Z, T.map r, T.map z, fun A j => hr _, ?_, fun A j => (hz _).1⟩
  intro A j
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished
    ((Ev).map (z.app (A.obj j)))) (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
      (hz _).2

private theorem across (hs : Squares (W)) {A B D : J ⥤ CA} {f : A ⟶ D} {w : B ⟶ D}
    (hf : Mod f) (hw : W w) :
    ∃ (T : J ⥤ CA) (i : T ⟶ A) (g : T ⟶ B), W i ∧ Lifts (W) i ∧ Mod g := by
  obtain ⟨T, i, g, hi, hl, he⟩ := hs f w hw
  refine ⟨T, i, g, hi, hl, cancel (g := w) ?_ (of_weak hw)⟩
  rw [← (W).Q.map_comp, ← (W).Q.map_comp] at he
  intro j
  let F := (evaluation J _).obj j ⋙ (E) ⋙ red
  have h : (W).IsInvertedBy F := fun _ _ v hv => of_weak hv j
  have e := NatIso.isIso_map_iff (eqToIso (fac _ h)) (g ≫ w)
  apply e.mp
  rw [Functor.comp_map, ← he]
  exact (NatIso.isIso_map_iff (eqToIso (fac _ h)) (i ≫ f)).mpr (comp (of_weak hi) hf j)

private theorem preserve {R Z : (J ⥤ CA) ⥤ J ⥤ CA} (r : R ⟶ 𝟭 _) (z : R ⟶ Z)
    (hr : ∀ A, W (r.app A)) (hz : ∀ A, Mod (z.app A)) (hc : ∀ A, Complete (Z.obj A))
    {A B : J ⥤ CA} {f : A ⟶ B} (hf : Mod f) : W (Z.map f) := by
  have hR : Mod (R.map f) := by
    apply cancel _ (of_weak (hr B))
    rw [r.naturality]
    exact comp (of_weak (hr A)) hf
  have hZ : Mod (z.app A ≫ Z.map f) := by
    rw [← z.naturality]
    exact comp hR (hz B)
  apply complete_weak (hc A) (hc B)
  intro j
  have := hz A j
  have e := hZ j
  rwa [NatTrans.comp_app, Functor.map_comp, Functor.map_comp, isIso_comp_left_iff] at e

/-- Paper: Complete Theorem I.3.2.1.4, p. 85. Complete a span invertible
modulo h and move weak equivalences to the left. -/
public theorem extend (hs : Squares (W)) {A B Y : J ⥤ CA} (u : A ⟶ B) (v : A ⟶ Y)
    (hc : ∀ j, IsDerivedCompleteAt ((E).obj (Y.obj j)) (H))
    (hu : ∀ j, IsIso ((red).map ((E).map (u.app j))))
    (hv : ∀ j, IsIso ((red).map ((E).map (v.app j)))) :
    ∃ (F : J ⥤ CA) (i : F ⟶ B) (g : F ⟶ Y), W i ∧ Lifts (W) i ∧
      ∀ j, IsIso ((red).map ((E).map (g.app j))) := by
  have := mult (J := J)
  obtain ⟨R, Z, r, z, hr, hz, hZ⟩ := completion (J := J)
  have hR : Complete (R.obj Y) := fun j =>
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (@asIso _ _ _ _ ((E).map ((r.app Y).app j))
        ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr Y j))) _).mpr (hc j)
  have hw : W (z.app Y) := complete_weak hR (hZ Y) (hz Y)
  obtain ⟨D, i, k, hi, hl, hk⟩ := across hs (hz B) (preserve r z hr hz hZ (f := u) hu)
  obtain ⟨F, j, g, hj, hm, hg⟩ := across hs
    (comp hk (of_weak (preserve r z hr hz hZ (f := v) hv))) hw
  have hlr : Lifts (W) (r.app B) :=
    fun {C} f => ⟨_, r.app C, R.map f, hr C, (r.naturality f).symm⟩
  exact ⟨F, j ≫ i ≫ r.app B, g ≫ r.app Y,
    (W).comp_mem _ _ hj ((W).comp_mem _ _ hi (hr B)), comp_lifts hm (comp_lifts hl hlr),
    comp hg (of_weak (hr Y))⟩

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Spans
