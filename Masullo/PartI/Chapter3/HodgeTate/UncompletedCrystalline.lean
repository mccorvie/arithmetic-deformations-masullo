module

public import Masullo.PartI.Chapter2.Globalisation.Failure
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletionsExact
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline_Imports

/-! # Specialization at `q = 1`: the crystalline comparison (Complete §I.3.1.1, pp. 73–74)

Theorem I.3.1.1.1. For a smooth scheme `X` over `ℤ` there are natural equivalences

`RΓ(Cris_q(X), 𝒪_{q,X}) ⊗ᴸ_ℋ ℤ ≃ C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ ≃ RΓ_dR(X/ℤ) ≃ RΓ((X/ℤ)_cris, 𝒪_cris)`,

where `ℋ → ℤ` is evaluation at `q = 1`. On affine schemes the second one is the comparison of
`C_ℋ(A) /ᴸ h` with `Ω^•_{A/ℤ}`.

The objects are constructed in the submodules:

* `Fibre`: the functor `fibreAtOne = (−) ⊗ᴸ_ℋ ℤ` and `chartComparison`, equation (I.3.1.1.2);
* `PointCochains`, `PointSections`: derived sections over a functor of points;
* `DeRham`: `RΓ_dR(X/ℤ)` as Zariski hypercohomology and as a functor of `X`;
* `Crystalline`: `RΓ((X/ℤ)_cris, 𝒪_cris)` on the crystalline site over `(ℤ, 0)` and as a functor of `X`.

Here the first two terms are those of `Globalisation.ThreeValues`, which also contains the Zariski value
between them. `crystallineComparison` is the statement of the theorem for functors of `X`, and
`crystallineComparison_values` is the statement for one scheme and given models.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Complete.Globalisation
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)

/-! ### The three values modulo `h` -/

section Fibres

variable {Y : SmSch} (T : ThreeValues Y)

/-- Paper: Complete Theorem I.3.1.1.1 (proof), p. 73, equation (I.3.1.1.1). The map
`RΓ(Cris_q(X), 𝒪) ⟶ C_ℋ^Zar(X)` is an isomorphism after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibre_siteToZariski : IsIso (fibreAtOne.map T.siteToZariski) :=
  isIso_fibreAtOne_map _ (siteToZariski_reduction_h T)

/-- Paper: Complete Theorem I.3.1.1.1 (proof), p. 73, equation (I.3.1.1.1). The map
`C_ℋ^Zar(X) ⟶ C_ℋ^ét(X)` is an isomorphism after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibre_zariskiToEtale : IsIso (fibreAtOne.map T.zariskiToEtale) :=
  isIso_fibreAtOne_map _ (zariskiToEtale_reduction_h T)

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The first equivalence
`RΓ(Cris_q(X), 𝒪) ⊗ᴸ_ℋ ℤ ≃ C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ`, induced by the maps of (I.2.3.1.3). -/
@[expose] def fibreSiteEtale :
    fibreAtOne.obj T.site.sections ≅ fibreAtOne.obj T.et.sections :=
  @asIso _ _ _ _ _ (isIso_fibre_siteToZariski T) ≪≫
    @asIso _ _ _ _ _ (isIso_fibre_zariskiToEtale T)

variable (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74, equation (I.3.1.1.2). On an affine étale chart
the étale hypersheaf has the values `C_ℋ(A_U)` after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibre_unit (U : (Y.obj.AffineEtale)ᵒᵖ) :
    IsIso (fibreAtOne.map (DerivedCategory.Q.map (M.unit.app U))) :=
  isIso_fibreAtOne_map _ (affine_unit_reduction_h M U)

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74, equation (I.3.1.1.2). The restriction of
`C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ` to an affine étale chart `U`, followed by the comparison
`C_ℋ(A_U) ⊗ᴸ_ℋ ℤ ≃ Ω^•_{A_U/ℤ}`. -/
@[expose] def restrictToForms (U : Y.obj.AffineEtale) :
    fibreAtOne.obj M.sections ⟶
      DerivedCategory.Q.obj (forms.obj ((Descent.chartRings Y).obj (op U))) :=
  fibreAtOne.map (DerivedCategory.Q.map (limit.π M.val (op U))) ≫
    (@asIso _ _ _ _ _ (isIso_fibre_unit M (op U))).inv ≫
      chartComparison.hom.app ((Descent.chartRings Y).obj (op U))

end Fibres

/-! ### Functoriality in the scheme -/

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3), and Theorem I.3.1.1.1, p. 73. The three values
as functors on smooth schemes: functors `A, B, C` with natural transformations `u, v`, identified
with the sections of any three models on each scheme, and with the affine rule on affine schemes.
These are the data of `Globalisation.three_natural`. -/
structure NaturalValues where
  A : SmSchᵒᵖ ⥤ D
  B : SmSchᵒᵖ ⥤ D
  C : SmSchᵒᵖ ⥤ D
  u : A ⟶ B
  v : B ⟶ C
  i : ∀ Y : SmSch, ∀ T : ThreeValues Y, A.obj (op Y) ≅ T.site.sections
  j : ∀ Y : SmSch, ∀ T : ThreeValues Y, B.obj (op Y) ≅ T.zar.sections
  k : ∀ Y : SmSch, ∀ T : ThreeValues Y, C.obj (op Y) ≅ T.et.sections
  u_comm : ∀ (Y : SmSch) (T : ThreeValues Y),
    u.app (op Y) ≫ (j Y T).hom = (i Y T).hom ≫ T.siteToZariski
  v_comm : ∀ (Y : SmSch) (T : ThreeValues Y),
    v.app (op Y) ≫ (k Y T).hom = (j Y T).hom ≫ T.zariskiToEtale
  a : ∀ (X : SmSch) (R : SmoothZ), (X.obj ≅ Spec R.obj) →
    (A.obj (op X) ≅ DerivedCategory.Q.obj (habiroCohomologyComplex.obj R))
  a_unit : ∀ (X : SmSch) (R : SmoothZ) (e : X.obj ≅ Spec R.obj) (T : ThreeValues X),
    let U := op (Scheme.AffineEtale.mk e.inv)
    (a X R e).hom ≫ DerivedCategory.Q.map (T.site.unit.app U) =
      (i X T).hom ≫ DerivedCategory.Q.map (limit.π T.site.val U)
  a_natural : ∀ (X Y : SmSch) (R S' : SmoothZ) (e : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S'.obj)
    (g : Y ⟶ X) (f : R ⟶ S'), g.hom ≫ e.hom = d.hom ≫ Spec.map f.hom →
    A.map g.op ≫ (a Y S' d).hom =
      (a X R e).hom ≫ DerivedCategory.Q.map (habiroCohomologyComplex.map f)

/-- Paper: Complete §I.2.3.1, p. 63. The three values exist as functors of the smooth scheme. -/
theorem exists_naturalValues : Nonempty NaturalValues := by
  obtain ⟨A, B, C, u, v, i, j, k, huv, a, ha, hn⟩ := three_natural
  exact ⟨{ A := A, B := B, C := C, u := u, v := v, i := i, j := j, k := k
           u_comm := fun Y T => (huv Y T).1
           v_comm := fun Y T => (huv Y T).2
           a := a, a_unit := ha, a_natural := hn }⟩

namespace NaturalValues

variable (N : NaturalValues)

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The natural map from the site value to
the Zariski value is an isomorphism of functors of `X` after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibre_u : IsIso (Functor.whiskerRight N.u fibreAtOne) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro Y
  obtain ⟨T⟩ := exists_threeValues Y.unop
  have h : N.u.app Y = (N.i Y.unop T).hom ≫ T.siteToZariski ≫ (N.j Y.unop T).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact N.u_comm Y.unop T
  have := isIso_fibre_siteToZariski T
  change IsIso (fibreAtOne.map (N.u.app Y))
  rw [h, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The natural map from the Zariski value
to the étale value is an isomorphism of functors of `X` after `⊗ᴸ_ℋ ℤ`. -/
theorem isIso_fibre_v : IsIso (Functor.whiskerRight N.v fibreAtOne) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro Y
  obtain ⟨T⟩ := exists_threeValues Y.unop
  have h : N.v.app Y = (N.j Y.unop T).hom ≫ T.zariskiToEtale ≫ (N.k Y.unop T).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact N.v_comm Y.unop T
  have := isIso_fibre_zariskiToEtale T
  change IsIso (fibreAtOne.map (N.v.app Y))
  rw [h, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, equation (I.3.1.1.2). The comparison of the étale value with
de Rham cohomology restricts to the comparison (I.3.1.1.2) on every affine étale chart `U → X`, for
every choice of models. -/
@[expose] def ChartCompatible (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology) : Prop :=
  ∀ (Y : SmSch) (T : ThreeValues Y) (U : Y.obj.AffineEtale),
    d.hom.app (op Y) ≫ deRhamCohomology.map (chartMap Y U).op =
      lift.map (fibreAtOne.map (N.k Y T).hom ≫ restrictToForms T.et U) ≫
        affineDeRham.hom.app ((Descent.chartRings Y).obj (op U))

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, last sentence. For `X = Spec A` the comparison with
de Rham cohomology is the comparison of `C_ℋ(A) ⊗ᴸ_ℋ ℤ` with `Ω^•_{A/ℤ}`, through the identification
of the first value with the affine rule. -/
@[expose] def AffineCompatible (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology) : Prop :=
  ∀ A : SmoothZ,
    lift.map (fibreAtOne.map ((N.a (smoothSpec.obj (op A)) A (Iso.refl _)).inv ≫
        N.u.app _ ≫ N.v.app _)) ≫ d.hom.app (op (smoothSpec.obj (op A))) =
      lift.map (chartComparison.hom.app A) ≫ affineDeRham.hom.app A

end NaturalValues

local notation "CxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74, equations (I.3.1.1.1) and (I.3.1.1.2). The functor `C`
of `N` comes from one complex-valued functor `E` of the smooth scheme, with a strict unit `η` from the
affine rule `habiroCohomologyComplex` and, for every scheme and every model `T`, a comparison `b` of
`E` restricted to the étale charts with the étale hypersheaf of `T`. The cone equations hold before
localization, and the identification `N.k Y T` is the induced map on sections. This ties `N.C` to the
geometric pullbacks on the whole Čech diagram, as the proof on p. 74 requires. Without it the
objectwise identifications `N.k Y T` do not determine the pullback of `N.C`. -/
@[expose] def NaturalValues.Geometric (N : NaturalValues) : Prop :=
  ∃ (E : SmSchᵒᵖ ⥤ CxH) (η : habiroCohomologyComplex ⟶ smoothSpec.rightOp ⋙ E)
    (e : N.C ≅ E ⋙ DerivedCategory.Q),
    ∀ (Y : SmSch) (T : ThreeValues Y),
    ∃ (b : Descent.chartRings Y ⋙ smoothSpec.rightOp ⋙ E ⟶ T.et.val)
      (w : E.obj (op Y) ⟶ limit T.et.val),
      Functor.whiskerLeft (Descent.chartRings Y) η ≫ b = T.et.unit ∧
      (∀ U, QuasiIso (b.app U)) ∧
      (∀ U, w ≫ limit.π T.et.val (op U) =
        E.map (chartMap Y U).op ≫ b.app (op U)) ∧
      (N.k Y T).hom = e.hom.app (op Y) ≫ DerivedCategory.Q.map w

/-! ### Descent from smooth affines

We first compare diagrams of complexes localized at objectwise quasi-isomorphisms.
Only after descending the comparisons and the square with functions do we evaluate
them in the derived category. -/

section AffineDescent

open Localization.Construction
attribute [local instance] AffineCris.cochainSigns
local notation "BigCx" => CochainComplex (ModuleCat ℤ : Type 2) ℤ
local notation "BigD" => DerivedCategory (ModuleCat ℤ : Type 2)
local notation "QZ" => (DerivedCategory.Q : BigCx ⥤ BigD)
local notation "Sp" => smoothSpec.rightOp
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℤ : Type 2)
local notation "tot" => HomologicalComplex₂.totalFunctor (ModuleCat ℤ : Type 2) upN upN upN
local notation "bar" F => (smoothPoints.op ⋙ pointBicomplex F ⋙ tot ⋙ extN)

/-- Localize diagrams before passing to diagrams of derived objects. This retains the
compatibility along chains of substitutions used in (I.3.1.1.2). -/
private def diagramEquivalences (J : Type 1) [Category.{0} J] :
    MorphismProperty (J ⥤ BigCx) := fun _ _ f => ∀ X, IsIso ((QZ).map (f.app X))

local notation "Lₛ" => MorphismProperty.Q (diagramEquivalences SmSchᵒᵖ)
local notation "Lₐ" => MorphismProperty.Q (diagramEquivalences SmoothZ)

section Localization

variable {C B : Type*} [Category* C] [Category* B]
  {W : MorphismProperty C} {F : C ⥤ B}

/-- Evaluate a morphism of localized diagrams, keeping the endpoints fixed. -/
private def interpret (h : W.IsInvertedBy F) {X Y : C} (f : W.Q.obj X ⟶ W.Q.obj Y) :
    F.obj X ⟶ F.obj Y :=
  let e := eqToIso (Localization.Construction.fac F h)
  e.inv.app X ≫ (Localization.Construction.lift F h).map f ≫ e.hom.app Y

private theorem interpret_map (h : W.IsInvertedBy F) {X Y : C} (f : X ⟶ Y) :
    interpret h (W.Q.map f) = F.map f := by
  let e := eqToIso (Localization.Construction.fac F h)
  exact (congrArg (e.inv.app X ≫ ·) (e.hom.naturality f)).trans (e.inv_hom_id_app_assoc X _)

private theorem interpret_comp (h : W.IsInvertedBy F) {X Y Z : C}
    (f : W.Q.obj X ⟶ W.Q.obj Y) (g : W.Q.obj Y ⟶ W.Q.obj Z) :
    interpret h (f ≫ g) = interpret h f ≫ interpret h g := by
  simp only [interpret, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem interpret_id (h : W.IsInvertedBy F) (X : C) :
    interpret h (𝟙 (W.Q.obj X)) = 𝟙 (F.obj X) := by
  rw [← W.Q.map_id, interpret_map, F.map_id]

private def interpretIso (h : W.IsInvertedBy F) {X Y : C} (e : W.Q.obj X ≅ W.Q.obj Y) :
    F.obj X ≅ F.obj Y where
  hom := interpret h e.hom
  inv := interpret h e.inv
  hom_inv_id := by rw [← interpret_comp, e.hom_inv_id, interpret_id]
  inv_hom_id := by rw [← interpret_comp, e.inv_hom_id, interpret_id]

end Localization

private theorem realize (J : Type 1) [Category.{0} J] :
    (diagramEquivalences J).IsInvertedBy ((Functor.whiskeringRight J _ _).obj QZ) :=
  fun _ _ _ hf => (NatTrans.isIso_iff_isIso_app _).mpr hf

private theorem onAffines : (diagramEquivalences SmSchᵒᵖ).IsInvertedBy
    ((Functor.whiskeringLeft _ _ BigCx).obj Sp ⋙ Lₐ) :=
  fun _ _ f hf => (diagramEquivalences SmoothZ).Q_inverts
    (Functor.whiskerLeft Sp f) (fun A => hf ((Sp).obj A))

private theorem realize_restrict {F G : SmSchᵒᵖ ⥤ BigCx} (f : (Lₛ).obj F ⟶ (Lₛ).obj G) :
    Functor.whiskerLeft Sp (interpret (realize SmSchᵒᵖ) f) =
      interpret (realize SmoothZ) (X := Sp ⋙ F) (Y := Sp ⋙ G) (interpret onAffines f) := by
  let R := (Functor.whiskeringLeft _ _ BigD).obj Sp
  change R.map (interpret (realize SmSchᵒᵖ) f) = _
  induction f using hom_induction_fixed_source with
  | id =>
    rw [interpret_id, interpret_id, R.map_id]
    exact (interpret_id (realize SmoothZ) (Sp ⋙ F)).symm
  | comp_map g f ih =>
    erw [interpret_comp, interpret_comp, R.map_comp, interpret_comp,
      interpret_map, interpret_map, interpret_map, ih]
    rfl
  | comp_wInv w hw g ih =>
    let i := wIso w hw
    apply (cancel_mono (R.map (interpretIso (realize SmSchᵒᵖ) i).hom)).mp
    have h : R.map (interpret (realize SmSchᵒᵖ) ((Lₛ).map w)) =
        interpret (realize SmoothZ) (interpret onAffines ((Lₛ).map w)) := by
      erw [interpret_map, interpret_map, interpret_map]
      rfl
    have hi : R.map (interpretIso (realize SmSchᵒᵖ) i).hom =
        interpret (realize SmoothZ) (interpret onAffines i.hom) := by
      change R.map (interpret (realize SmSchᵒᵖ) i.hom) = _
      rw [show i.hom = _ from wIso_hom w hw]
      exact h
    erw [← R.map_comp, ← interpret_comp, Category.assoc, i.inv_hom_id, Category.comp_id,
      hi, ← interpret_comp, ← interpret_comp, Category.assoc, i.inv_hom_id, Category.comp_id]
    exact ih

/-- The derived right Kan extension property along the smooth affine spectra. -/
private def AffineDescent (F : SmSchᵒᵖ ⥤ BigCx) : Prop :=
  ∀ G : SmSchᵒᵖ ⥤ BigCx, Function.Bijective
    (interpret onAffines : ((Lₛ).obj G ⟶ (Lₛ).obj F) → _)

private theorem extendAffineIso {F G : SmSchᵒᵖ ⥤ BigCx}
    (hF : AffineDescent F) (hG : AffineDescent G)
    (i : (Lₐ).obj (Sp ⋙ F) ≅ (Lₐ).obj (Sp ⋙ G)) :
    ∃ e : (Lₛ).obj F ≅ (Lₛ).obj G, interpret onAffines e.hom = i.hom := by
  obtain ⟨a, ha⟩ := (hG F).surjective i.hom
  obtain ⟨b, hb⟩ := (hF G).surjective i.inv
  refine ⟨⟨a, b, (hF F).injective ?_, (hG G).injective ?_⟩, ha⟩
  · rw [interpret_comp, ha, hb, interpret_id]
    exact i.hom_inv_id
  · rw [interpret_comp, hb, ha, interpret_id]
    exact i.inv_hom_id

local notation "liftN" => liftModules.mapHomologicalComplex upN ⋙ extN
local notation "DR" => bar deRham
local notation "FC" => functions ⋙ CochainComplex.single₀ (ModuleCat ℤ : Type 1)
local notation "CC" => Thickening.structureModules ⋙ CochainComplex.single₀ (ModuleCat ℤ : Type 1)
local notation "CR" => crystallinePoints.op ⋙ pointBicomplex CC ⋙ tot ⋙ extN

/-- Pull back affine forms to every point of the spectrum before localization. -/
private def affineFormsUnit : deRham ⋙ liftN ⟶ Sp ⋙ DR :=
  Functor.whiskerRight (ClassicalCech.fromRow formsFamily.rows) extN

private theorem affineFormsUnit_eq (A : SmoothZ) :
    liftIso.hom.app (deRham.obj A) ≫ (QZ).map (affineFormsUnit.app A) =
      affineDeRham.hom.app A := by rfl

private def affineFormsIso : (Lₐ).obj (deRham ⋙ liftN) ≅ (Lₐ).obj (Sp ⋙ DR) :=
  wIso affineFormsUnit (fun A => by
    have h : IsIso (liftIso.hom.app (deRham.obj A) ≫ (QZ).map (affineFormsUnit.app A)) := by
      rw [affineFormsUnit_eq]
      exact (affineDeRham.app A).isIso_hom
    exact IsIso.of_isIso_comp_left (liftIso.hom.app (deRham.obj A)) _)

/-- Both maps to functions are maps of strict diagrams. -/
private def projectForms : DR ⟶ bar FC :=
  Functor.whiskerLeft smoothPoints.op
    (Functor.whiskerRight (pointBicomplexMap formsToFunctions) (tot ⋙ extN))

private def restrictTrivial : CR ⟶ bar FC :=
  Functor.whiskerRight (Functor.whiskerLeft crystallinePoints.op
      (pointBicomplexRestrict trivialThickening CC) ≫
    Functor.whiskerRight (NatTrans.op trivialPoints) (pointBicomplex FC)) (tot ⋙ extN)

private theorem realize_trivial :
    interpret (realize SmSchᵒᵖ) ((Lₛ).map restrictTrivial) = crystallineToFunctions := by
  rw [interpret_map]
  apply NatTrans.ext
  funext X
  let r := Functor.whiskerLeft crystallinePoints.op (pointBicomplexRestrict trivialThickening CC)
  let s := Functor.whiskerRight (NatTrans.op trivialPoints) (pointBicomplex FC)
  exact totalize.map_comp (r.app X) (s.app X)

private theorem realize_projection :
    interpret (realize SmSchᵒᵖ) ((Lₛ).map projectForms) = deRhamToFunctions :=
  interpret_map (realize SmSchᵒᵖ) projectForms

section

private theorem diagramEquivalences_iff {J : Type 1} [Category.{0} J]
    {F G : J ⥤ BigCx} (f : F ⟶ G) :
    diagramEquivalences J f ↔ ∀ j, QuasiIso (f.app j) :=
  forall_congr' fun _ => DerivedCategory.isIso_Q_map_iff_quasiIso _ _

private theorem descent_of_iso {F G : SmSchᵒᵖ ⥤ BigCx}
    (e : (Lₛ).obj F ≅ (Lₛ).obj G) (hG : AffineDescent G) : AffineDescent F := by
  intro X
  let a := interpretIso onAffines e
  constructor
  · intro f g h
    apply (cancel_mono e.hom).mp
    apply (hG X).injective
    rw [interpret_comp, interpret_comp, h]
  · intro f
    obtain ⟨g, hg⟩ := (hG X).surjective (f ≫ a.hom)
    refine ⟨g ≫ e.inv, ?_⟩
    rw [interpret_comp, hg]
    exact (Category.assoc f a.hom a.inv).trans
      ((congrArg (f ≫ ·) a.hom_inv_id).trans (Category.comp_id _))

private theorem descent_of_local_terms (F : SmSchᵒᵖ ⥤ BigCx) (d : ℤ)
    (hd : ∀ j, (F.obj j).IsStrictlyGE d)
    (hF : ∀ n, AffineRestriction.LocalTerm Sp (F ⋙ HomologicalComplex.eval _ _ n)) :
    AffineDescent F := fun G =>
  AffineRestriction.bijective Sp _ _ diagramEquivalences_iff diagramEquivalences_iff G F d hd hF
    (interpret onAffines) (interpret_map onAffines)

private def spectrumFullyFaithful : (Sp).FullyFaithful :=
  (show smoothSpec.FullyFaithful from
    Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
      (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)).rightOp

end

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The bar on smooth affine points
computes the derived right Kan extension of its restriction to smooth affines.
The two applications use the de Rham complex and the complex of functions in degree zero. -/
private theorem smoothBar_descent (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    AffineDescent (bar F) := by
  obtain ⟨I, t, ht, hd, hI⟩ :=
    AffineRestriction.bar_resolution smoothSpec spectrumFullyFaithful F
  exact descent_of_iso (G := bar I) (wIso t ((diagramEquivalences_iff t).mpr ht))
    (descent_of_local_terms _ 0 hd hI)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. On a fixed nonaffine scheme,
the restrictions of crystalline cochains to smooth affine points compute
the derived limit. A single K-injective model over this category of
points suffices, with no compatibility between schemes. -/
private theorem crystallinePointSections (X : SmSch) (_h : ¬ IsAffine X.obj) :
    AffineRestriction.ComputesSections Sp CR (op X) := by
  exact CrystallineSections.computes X

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. Restriction to smooth affines determines
maps into the crystalline bar. This is descent for the structure modules of thickenings. -/
private theorem crystallineBar_descent : AffineDescent CR := by
  have hd (A : SmoothZ) : CochainComplex.IsStrictlyGE ((CR).obj ((Sp).obj A)) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((((Sp ⋙ crystallinePoints.op ⋙ pointBicomplex CC ⋙ tot).obj A).extend
        ComplexShape.embeddingUpNat)) 0)
  have h (X : SmSch) : AffineRestriction.ComputesSections Sp CR (op X) := by
    by_cases ha : IsAffine X.obj
    · let U := Scheme.AffineEtale.mk X.obj.isoSpec.inv
      let A := (Descent.chartRings X).obj (op U)
      let e : X ≅ smoothSpec.obj (op A) := ObjectProperty.isoMk _ X.obj.isoSpec
      exact AffineRestriction.computes_of_iso Sp spectrumFullyFaithful CR hd (a := A) e.symm.op
    · exact crystallinePointSections X ha
  obtain ⟨G, u, hu, hd, hG⟩ :=
    AffineRestriction.kan_model Sp spectrumFullyFaithful CR hd (fun j => h j.unop)
  exact descent_of_iso (wIso u ((diagramEquivalences_iff _).mpr hu))
    (descent_of_local_terms G 0 hd hG)

/-! ### The crystalline square on smooth affine schemes

The mixed complex compares normalized PD cochains with forms. To obtain a square
on every smooth scheme we also need to track the two projections to functions. -/

private def affineLift (F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (Lₐ).obj (F ⋙ liftN)

private def affineArrow {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (t : F ⟶ G) : affineLift F ⟶ affineLift G :=
  (Lₐ).map (Functor.whiskerRight t (liftN))

private theorem affineArrow_isIso {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (t : F ⟶ G) (ht : ∀ A, QuasiIso (t.app A)) : IsIso (affineArrow t) := by
  refine (diagramEquivalences SmoothZ).Q_inverts (Functor.whiskerRight t (liftN)) ?_
  intro A
  have h : IsIso (DerivedCategory.Q.map ((ComplexShape.embeddingUpNat.extendFunctor
      (ModuleCat.{0} ℤ)).map (t.app A))) := isIso_integral_map _ (ht A)
  exact (NatIso.isIso_map_iff liftIso (t.app A)).mp (lift.map_isIso _)

open ClassicalCech in
/-- The normalized diagonal PD cochains enter the mixed complex in form degree zero. -/
private def pdToMixed : ClassicalCech.integral ⟶ classicalTotal :=
  fromRow (flatSlotConnections.oldInclude slotConnection_oldSlot)

open ClassicalCech in
private def pdMixedIso : affineLift ClassicalCech.integral ≅ affineLift classicalTotal :=
  have := affineArrow_isIso pdToMixed
    (flatSlotConnections.fromRow_oldInclude_quasiIso slotConnection_oldSlot
      Column.fullInclude_quasiIso)
  asIso (affineArrow pdToMixed)

private def formsMixedIso : affineLift deRham ≅ affineLift classicalTotal :=
  have := affineArrow_isIso classicalFromForms quasiIso_classicalFromForms
  asIso (affineArrow classicalFromForms)

local notation "πDR" => CategoryTheory.Functor.map Lₐ (Functor.whiskerLeft Sp projectForms)
local notation "πCR" => CategoryTheory.Functor.map Lₐ (Functor.whiskerLeft Sp restrictTrivial)

section AffineLifts

local notation "lifted" => LiftCech.bicomplex PdLifts.liftPoints Thickening.structureModules
local notation "fn" => Functor.whiskerRight (ClassicalCech.fromRow MixedEdge.family.rows) extN

private theorem affineArrow_comp {F G H : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : F ⟶ G) (g : G ⟶ H) :
    affineArrow (f ≫ g) = affineArrow f ≫ affineArrow g := by
  rw [affineArrow, Functor.whiskerRight_comp, Functor.map_comp]
  rfl

private theorem forms_function_edge :
    affineFormsIso.hom ≫ πDR = affineArrow formsToFunctions ≫ (Lₐ).map (fn) := by
  erw [affineFormsIso, wIso_hom, affineArrow, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (Lₐ).map (NatTrans.ext (funext fun A => ?_))
  exact ((extN).map_comp _ _).symm.trans ((congrArg (extN).map
    (MixedEdge.forms_square A)).trans ((extN).map_comp _ _))

private theorem common_projection {C : Type*} [Category* C] {A B X Y Z : C}
    (i : A ≅ X) (j : B ≅ X) (b : B ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z)
    (h : b ≫ q = j.hom ≫ p) : i.hom ≫ j.inv ≫ b ≫ q = i.hom ≫ p := by
  rw [h, Iso.inv_hom_id_assoc]

private theorem mixed_function_edge :
    pdMixedIso.hom ≫ formsMixedIso.inv ≫ affineFormsIso.hom ≫ πDR =
      affineArrow (pdToMixed ≫ MixedEdge.projection) ≫ (Lₐ).map (fn) := by
  have h : formsMixedIso.hom ≫ affineArrow MixedEdge.projection = affineArrow formsToFunctions := by
    change affineArrow classicalFromForms ≫ _ = _
    rw [← affineArrow_comp, MixedEdge.forms_projection]
  have he : affineFormsIso.hom ≫ πDR =
      formsMixedIso.hom ≫ affineArrow MixedEdge.projection ≫ (Lₐ).map (fn) :=
    forms_function_edge.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  refine (common_projection pdMixedIso formsMixedIso affineFormsIso.hom _ _ he).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (affineArrow_comp pdToMixed MixedEdge.projection).symm)

private def resolveIso : (Lₐ).obj (Sp ⋙ CR) ≅ (Lₐ).obj (lifted ⋙ tot ⋙ extN) :=
  wIso (Functor.whiskerRight PdLifts.resolve (tot ⋙ extN))
    ((diagramEquivalences_iff _).mpr fun A =>
      (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (PdLifts.quasiIso_resolve A))

private theorem resolveIso_evaluate :
    resolveIso.hom ≫ (Lₐ).map (Functor.whiskerRight PdLifts.evaluate (tot ⋙ extN)) = πCR := by
  rw [resolveIso, wIso_hom, ← Functor.map_comp]
  refine congrArg (Lₐ).map (NatTrans.ext (funext fun A => ?_))
  exact ((tot ⋙ extN).map_comp (PdLifts.resolve.app A) (PdLifts.evaluate.app A)).symm.trans
    (congrArg (tot ⋙ extN).map (PdLifts.resolve_evaluate A))

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, and GB Remark 6.3.5, p. 42.
For smooth affine spectra compute the crystalline point bar by normalized
cochains on the completed PD diagonals. Under restriction to trivial
thickenings the augmentation must be the common degree-zero edge of the
Čech–de Rham complex. All arrows are in the localization on smooth rings. -/
private theorem affinePdBar :
    ∃ e : affineLift ClassicalCech.integral ≅ (Lₐ).obj (Sp ⋙ CR),
      e.hom ≫ πCR = pdMixedIso.hom ≫ formsMixedIso.inv ≫ affineFormsIso.hom ≫ πDR := by
  obtain ⟨t, hv, ht⟩ := PdLifts.pdLift_columns
  obtain ⟨d, hd, he⟩ := PdLifts.comparison t hv ht
  have hw := (diagramEquivalences_iff (Functor.whiskerRight d extN)).mpr fun A =>
    (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr (hd A)
  refine ⟨wIso _ hw ≪≫ resolveIso.symm, ?_⟩
  erw [mixed_function_edge, ← resolveIso_evaluate, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, wIso_hom, affineArrow, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (Lₐ).map ((Functor.whiskerRight_comp _ _ (extN)).symm.trans
    ((congrArg (Functor.whiskerRight · (extN)) he).trans (Functor.whiskerRight_comp _ _ _)))

end AffineLifts

private theorem affine_crystalline_square :
    ∃ e : (Lₐ).obj (Sp ⋙ DR) ≅ (Lₐ).obj (Sp ⋙ CR), e.hom ≫ πCR = πDR := by
  obtain ⟨e, he⟩ := affinePdBar
  refine ⟨affineFormsIso.symm ≪≫ formsMixedIso ≪≫ pdMixedIso.symm ≪≫ e, ?_⟩
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- Realize the square on affine spectra directly, independently of descent on
nonaffine schemes. -/
private theorem affine_crystalline_realize :
    ∃ c : (Sp) ⋙ deRhamCohomology ≅ (Sp) ⋙ crystallineCohomology,
      c.hom ≫ Functor.whiskerLeft (Sp) crystallineToFunctions =
        Functor.whiskerLeft (Sp) deRhamToFunctions := by
  obtain ⟨e, he⟩ := affine_crystalline_square
  have h := congrArg (interpret (realize SmoothZ)) he
  rw [interpret_comp] at h
  have ht := realize_restrict ((Lₛ).map restrictTrivial)
  have hp := realize_restrict ((Lₛ).map projectForms)
  rw [realize_trivial, interpret_map onAffines] at ht
  rw [realize_projection, interpret_map onAffines] at hp
  refine ⟨interpretIso (realize SmoothZ) e, ?_⟩
  exact (congrArg (interpret (realize SmoothZ) e.hom ≫ ·) ht).trans (h.trans hp.symm)

private theorem crystalline_from_descent
    (hd : AffineDescent DR) (hc : AffineDescent CR) (hf : AffineDescent (bar FC))
    (square : ∃ e : (Lₐ).obj (Sp ⋙ DR) ≅ (Lₐ).obj (Sp ⋙ CR), e.hom ≫ πCR = πDR) :
    ∃ c : deRhamCohomology ≅ crystallineCohomology,
      c.hom ≫ crystallineToFunctions = deRhamToFunctions := by
  obtain ⟨a, ha⟩ := square
  obtain ⟨e, he⟩ := extendAffineIso hd hc a
  have h : e.hom ≫ (Lₛ).map restrictTrivial = (Lₛ).map projectForms := by
    apply (hf DR).injective
    rw [interpret_comp, interpret_map, interpret_map, he]
    exact ha
  refine ⟨interpretIso (realize SmSchᵒᵖ) e, ?_⟩
  have hh := congrArg (interpret (realize SmSchᵒᵖ)) h
  rw [interpret_comp, realize_projection] at hh
  exact (congrArg (interpret (realize SmSchᵒᵖ) e.hom ≫ ·) realize_trivial.symm).trans hh

/-! ### The cone comparison over the smooth affine diagram

First take the cone on the strict completion, the alternating nerves and the
normalized Taylor cochains. Only at the last of these do we pass to a termwise
quotient. This keeps the completion and normalization maps over the Habiro ring. -/

section FibreDiagram

open Masullo.ADII.Hab.TaylorNerve (aug)
local notation "Zmod" => (ModuleCat ℤ : Type 1)
local notation "upI" => ComplexShape.up ℤ
local notation "resZ" => ModuleCat.restrictScalars (algebraMap ℤ Habiro)
local notation "coneH" => scalarConeFunctor (algebraMap (Polynomial ℤ) Habiro h)
local notation "fib" => DerivedCategory.Q ⋙ fibreAtOne ⋙ lift

/-- Viewing the fibre as an integral complex forgets the Habiro action on the cone. -/
private def integralCone : CxH ⥤ BigCx :=
  coneH ⋙ (resZ).mapHomologicalComplex upI ⋙ liftModules.mapHomologicalComplex upI

open CochainComplex
open scoped Simplicial
local notation "valH" => algebraMap (Polynomial ℤ) Habiro h
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars aug) upI
local notation "liftI" => liftModules.mapHomologicalComplex upI

open CochainComplex.DerivedExtensionScalars

local notation "smallCone" => (coneH ⋙ Functor.mapHomologicalComplex (resZ) upI)
local notation "Q₀" => (DerivedCategory.Q : CochainComplex Zmod ℤ ⥤ DerivedCategory Zmod)
local notation "T₀" => totalDerivedExtensionScalars aug

local notation "extH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro)
local notation "Alt" => (totalComplexFunctor habiroData ⋙ extH)
local notation "Nerv" => (cochains ⋙ Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars taylor) upN)
local notation "NormH" => (Nerv ⋙ extH)
local notation "Qₙ" => (ComplexShape.embeddingUpNat.extendFunctor Zmod ⋙ Q₀)

/-- On the normalized summand, regularity follows by inclusion in the Taylor nerve. -/
private theorem nerve_regular (A : SmoothZ) (n : ℤ) :
    IsSMulRegular (((NormH).obj A).X n) valH := by
  let K := (Nerv).obj A
  by_cases hn : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hi).toLinearEquiv
    have hK : IsSMulRegular (K.X i) valH := by
      intro x y hxy
      apply Subtype.ext
      exact (TaylorNatural.taylorNerve_reduction A ⦋i⦌).right (congrArg Subtype.val hxy)
    exact IsSMulRegular.of_injective e e.injective hK
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => this.elim _ _

private theorem completion_fibre (A : SmoothZ) :
    IsIso ((fib).map (habiroCohomologyComplexUnit.app A)) := by
  have hi := isIso_habiroCohomologyComplexUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hi
  have hu : IsIso ((derivedReduction valH).map (DerivedCategory.Q.map
      (habiroCohomologyComplexUnit.app A))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight (Functor.whiskerRight
      habiroCohomologyComplexUnit DerivedCategory.Q) (derivedReduction valH)) A
  have := isIso_fibreAtOne_map _ hu
  exact lift.map_isIso _

private def interchange (K : CochainComplex (ModuleCat.{0} Habiro) ℕ) :=
  HomologicalComplex.mapHomologicalComplexExtendIso (ModuleCat.extendScalars aug) K
    ComplexShape.embeddingUpNat

private def nerveReduction (A : SmoothZ) :
    fibreAtOne.obj (DerivedCategory.Q.obj ((NormH).obj A)) ⟶
      (Qₙ).obj (restrictedNormalizedReduced.obj A) :=
  (T₀).comparison.app ((NormH).obj A) ≫ (Q₀).map (interchange ((Nerv).obj A)).inv

private def coneReduction (q : smallCone ⟶ Ec) :
    NormH ⋙ integralCone ⟶ restrictedNormalizedReduced ⋙ liftN :=
  let t : NormH ⋙ smallCone ⟶
      (restrictedNormalizedReduced ⋙ ComplexShape.embeddingUpNat.extendFunctor Zmod) :=
    { app A := q.app ((NormH).obj A) ≫ (interchange ((Nerv).obj A)).inv
      naturality A B f := by
        erw [q.naturality_assoc ((NormH).map f), Category.assoc]
        exact congrArg (q.app ((NormH).obj A) ≫ ·)
          (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality
            (ModuleCat.extendScalars aug) _ ((Nerv).map f) ComplexShape.embeddingUpNat) }
  Functor.whiskerRight t (liftI) ≫ Functor.whiskerLeft restrictedNormalizedReduced liftExtendIso.hom

private theorem coneReduction_eq (q : smallCone ⟶ Ec)
    (c : DerivedCategory.Q ⋙ fibreAtOne ≅ smallCone ⋙ Q₀)
    (hc : ∀ K : CxH, c.hom.app K ≫ (Q₀).map (q.app K) = (T₀).comparison.app K)
    (A : SmoothZ) :
    lift.map (c.hom.app ((NormH).obj A)) ≫
      liftModules.mapDerivedCategoryFactors.hom.app ((smallCone).obj ((NormH).obj A)) ≫
      (QZ).map ((coneReduction q).app A) =
      lift.map (nerveReduction A) ≫ liftIso.hom.app (restrictedNormalizedReduced.obj A) := by
  let K := (NormH).obj A
  let r := (interchange ((Nerv).obj A)).inv
  let t := q.app K ≫ r
  have hr : nerveReduction A = c.hom.app K ≫ (Q₀).map t := by
    erw [nerveReduction, ← hc, Category.assoc, ← Functor.map_comp]
    rfl
  rw [hr]
  let a := liftModules.mapDerivedCategoryFactors
  change lift.map _ ≫ a.hom.app _ ≫ (QZ).map ((liftI).map t ≫
      liftExtendIso.hom.app (restrictedNormalizedReduced.obj A)) =
    lift.map _ ≫ a.hom.app _ ≫ (QZ).map (liftExtendIso.hom.app (restrictedNormalizedReduced.obj A))
  erw [Functor.map_comp (QZ), Functor.map_comp lift, Category.assoc, a.hom.naturality_assoc]
  rfl

private theorem coneReduction_iso (q : smallCone ⟶ Ec)
    (hq : ∀ K : CxH, (∀ i, IsSMulRegular (K.X i) valH) → QuasiIso (q.app K)) :
    diagramEquivalences SmoothZ (coneReduction q) := by
  intro A
  let K := (NormH).obj A
  let t := q.app K ≫ (interchange ((Nerv).obj A)).inv
  have := hq K (nerve_regular A)
  have ht : QuasiIso t := inferInstance
  change IsIso ((QZ).map ((liftI).map t ≫ liftExtendIso.hom.app (restrictedNormalizedReduced.obj A)))
  erw [(QZ).map_comp]
  have hi : IsIso ((Q₀).map t) := inferInstance
  exact IsIso.comp_isIso' ((NatIso.isIso_map_iff liftModules.mapDerivedCategoryFactors t).mp
    (lift.map_isIso ((Q₀).map t)))
    ((QZ).map_isIso (liftExtendIso.hom.app (restrictedNormalizedReduced.obj A)))

open TaylorBaseChange (restrictionIso toTaylor baseChangeIso)
open TaylorNatural (restrictedCochains normalizationIso comparison)
local notation "T₁" => totalDerivedExtensionScalars taylor
local notation "T₂" => totalDerivedExtensionScalars completedBaseAug
local notation "compIso" => totalDerivedExtensionScalarsComp taylor completedBaseAug

/-- Extend the counit on the normalized Taylor cochains along the augmentation. -/
private def counitFibre (A : SmoothZ) :
    fibreAtOne.obj (restrictedCochains.obj A) ⟶ (Qₙ).obj (reduced.obj A) :=
  (compIso).inv.app (restrictedCochains.obj A) ≫
    (T₂).functor.map (((T₁).adjunction.homEquiv _ _).symm (restrictionIso.inv.app A)) ≫
      cochainFibre.hom.app A

/-- Paper: Complete Proposition I.1.7.2.1, p. 50, and Theorem I.3.1.1.1, p. 74.
For normalized Taylor cochains the derived change of rings from ℋ to Ŝ
followed by augmentation induces the usual map between the two quotients by h. -/
private theorem normalized_quotient (A : SmoothZ) :
    nerveReduction A ≫ (Qₙ).map (normalizedToReduced.app A) = counitFibre A := by
  have hf : cochainFibre.hom.app A = derivedFibre.app (cochains.obj A) := rfl
  erw [counitFibre, TaylorBaseChange.restrictionIso_inv_app, hf, derivedFibre_app]
  exact derived_tower_counit taylor completedBaseAug (cochains.obj A)
    (normalizedToReduced.app A) (normalizedToReduced_f A)

/-- Precompose the counit with the comparison on the common nerve. Naturality
of the adjunction then identifies the map from the completed model. -/
private theorem compare_taylor (A : SmoothZ) :
    fibreAtOne.map (comparison.app A) ≫ counitFibre A =
      fibreAtOne.map (habiroCohomologyUnit.app A) ≫
        (baseChangeIso completedBaseAug completedBaseAug_h_nilpotent).hom.app A ≫
          cochainFibre.hom.app A := by
  have h : comparison.app A = habiroCohomologyUnit.app A ≫ toTaylor.app A :=
    (NatTrans.congr_app TaylorBaseChange.toTaylor_fac A).symm
  have ht : (T₁).functor.map (toTaylor.app A) ≫
      ((T₁).adjunction.homEquiv _ _).symm (restrictionIso.inv.app A) =
      TaylorBaseChange.transpose.app A := by
    erw [← (T₁).adjunction.homEquiv_naturality_left_symm]
    rfl
  erw [h, fibreAtOne.map_comp, Category.assoc, counitFibre,
    (compIso).inv.naturality_assoc (toTaylor.app A), Functor.comp_map,
    ← Category.assoc ((T₂).functor.map ((T₁).functor.map (toTaylor.app A))), ← (T₂).functor.map_comp, ht,
    TaylorBaseChange.baseChangeIso_hom, TaylorBaseChange.baseChangeMap, NatTrans.comp_app,
    Category.assoc ((compIso).inv.app _)]
  rfl

private def toAlternating := Functor.whiskerRight TaylorNatural.alternatingComparison (extH)

private def normalizedInclusion := Functor.whiskerRight
  (Functor.whiskerLeft commonFunctor TaylorNatural.normalizedInclusion) (extH)

private theorem alt_fibre (A : SmoothZ) :
    IsIso ((fib).map (toAlternating.app A)) := by
  have hu := isIso_habiroCohomologyUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hu
  have ht := TaylorBaseChange.isIso_toTaylor_reduction 1
  rw [pow_one] at ht
  have h : DerivedCategory.Q.map (toAlternating.app A) =
      (habiroCohomologyUnit.app A ≫ toTaylor.app A) ≫ normalizationIso.inv.app A := by
    have he : comparison.app A = habiroCohomologyUnit.app A ≫ toTaylor.app A :=
      (NatTrans.congr_app TaylorBaseChange.toTaylor_fac A).symm
    erw [← he, TaylorNatural.comparison, NatTrans.comp_app, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
    rfl
  have hi : IsIso ((derivedReduction valH).map (DerivedCategory.Q.map (toAlternating.app A))) := by
    erw [h, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (IsIso.comp_isIso'
      (NatIso.isIso_app_of_isIso (Functor.whiskerRight habiroCohomologyUnit (derivedReduction valH)) A)
      (NatIso.isIso_app_of_isIso (Functor.whiskerRight toTaylor (derivedReduction valH)) A))
      ((derivedReduction valH).map_isIso _)
  have := isIso_fibreAtOne_map _ hi
  exact lift.map_isIso _

private theorem norm_fibre (A : SmoothZ) :
    IsIso ((fib).map (normalizedInclusion.app A)) :=
  lift.map_isIso (fibreAtOne.map (normalizationIso.inv.app A))

private theorem liftConeArrow (c : fib ≅ integralCone ⋙ QZ)
    {F G : SmoothZ ⥤ CxH} (t : F ⟶ G) (ht : ∀ A, IsIso ((fib).map (t.app A))) :
    ∃ e : (Lₐ).obj (F ⋙ integralCone) ≅ (Lₐ).obj (G ⋙ integralCone), ∀ A : SmoothZ,
      c.hom.app (F.obj A) ≫ (interpret (realize SmoothZ) e.hom).app A =
        (fib).map (t.app A) ≫ c.hom.app (G.obj A) := by
  refine ⟨wIso (Functor.whiskerRight t integralCone) (fun A =>
    (NatIso.isIso_map_iff c _).mp (ht A)), fun A => ?_⟩
  erw [wIso_hom, interpret_map]
  exact (c.hom.naturality (t.app A)).symm

/-- The alternating Taylor map and the inclusion of normalized cochains are
strict arrows over the Habiro ring. Invert them after applying the cone. -/
private theorem liftTaylor (c : fib ≅ integralCone ⋙ QZ) :
    ∃ e : (Lₐ).obj (Alt ⋙ integralCone) ≅ (Lₐ).obj (NormH ⋙ integralCone), ∀ A : SmoothZ,
      c.hom.app ((Alt).obj A) ≫ (interpret (realize SmoothZ) e.hom).app A =
        lift.map (fibreAtOne.map (comparison.app A)) ≫ c.hom.app ((NormH).obj A) := by
  obtain ⟨a, ha⟩ := liftConeArrow c toAlternating alt_fibre
  obtain ⟨b, hb⟩ := liftConeArrow c normalizedInclusion norm_fibre
  refine ⟨a ≪≫ b.symm, fun A => ?_⟩
  let i := interpretIso (realize SmoothZ) b
  apply (cancel_mono (i.hom.app A)).mp
  have h : comparison.app A ≫ DerivedCategory.Q.map (normalizedInclusion.app A) =
      DerivedCategory.Q.map (toAlternating.app A) := by
    change (_ ≫ normalizationIso.hom.app A) ≫ normalizationIso.inv.app A = _
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  erw [Category.assoc, ← NatTrans.comp_app, ← interpret_comp,
    Iso.trans_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, ha,
    Category.assoc, hb, ← Category.assoc (lift.map _), ← lift.map_comp,
    ← fibreAtOne.map_comp, h]
  rfl

private theorem realize_affineArrow {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (t : F ⟶ G) (A : SmoothZ) :
    liftIso.hom.app (F.obj A) ≫ (interpret (realize SmoothZ) (affineArrow t)).app A =
      lift.map (DerivedCategory.Q.map (HomologicalComplex.extendMap (t.app A)
        ComplexShape.embeddingUpNat)) ≫ liftIso.hom.app (G.obj A) := by
  rw [affineArrow, interpret_map]
  exact (liftIso.hom.naturality (t.app A)).symm


/-- The zigzag through the completion unit, alternating cochains and normalized
cochains realizes the specified derived base change before passing to forms. -/
private theorem coneToReduced_normalization :
    ∃ (c : fib ≅ integralCone ⋙ QZ)
      (e : (Lₐ).obj (habiroCohomologyComplex ⋙ integralCone) ≅ affineLift reduced),
      ∀ A : SmoothZ, c.hom.app (habiroCohomologyComplex.obj A) ≫
        (interpret (realize SmoothZ) e.hom).app A =
      lift.map (fibreAtOne.map (strictIso.inv.app A) ≫
        (TaylorBaseChange.baseChangeIso completedBaseAug completedBaseAug_h_nilpotent).hom.app A ≫
          cochainFibre.hom.app A) ≫ liftIso.hom.app (reduced.obj A) := by
  obtain ⟨q, d, hd, hq⟩ := exists_normalizedCone
  let c : fib ≅ integralCone ⋙ QZ := Functor.isoWhiskerRight d lift ≪≫
    Functor.isoWhiskerLeft (smallCone) liftModules.mapDerivedCategoryFactors
  obtain ⟨a, ha⟩ := liftConeArrow c habiroCohomologyComplexUnit completion_fibre
  obtain ⟨t, ht⟩ := liftTaylor c
  let b := wIso (coneReduction q) (coneReduction_iso q hq)
  have hr := affineArrow_isIso normalizedToReduced (fun A =>
    have := isIso_normalizedToReduced A
    inferInstance)
  let r := @asIso _ _ _ _ _ hr
  refine ⟨c, a.symm ≪≫ t ≪≫ b ≪≫ r, fun A => ?_⟩
  have hu : DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A) ≫ strictIso.inv.app A =
      habiroCohomologyUnit.app A := by
    apply (Iso.comp_inv_eq (strictIso.app A)).mpr
    exact (NatTrans.congr_app strictIso_fac A).symm
  have hc : c.hom.app ((NormH).obj A) ≫ (interpret (realize SmoothZ) b.hom).app A =
      lift.map (nerveReduction A) ≫ liftIso.hom.app (restrictedNormalizedReduced.obj A) := by
    erw [show b.hom = _ from wIso_hom _ (coneReduction_iso q hq), interpret_map]
    exact (Category.assoc (lift.map (d.hom.app _)) (liftModules.mapDerivedCategoryFactors.hom.app _)
      ((QZ).map ((coneReduction q).app A))).trans (coneReduction_eq q d hd A)
  have := completion_fibre A
  apply (cancel_epi ((fib).map (habiroCohomologyComplexUnit.app A))).mp
  erw [← Category.assoc, ← ha, Category.assoc, ← NatTrans.comp_app,
    ← interpret_comp, Iso.trans_hom, Iso.hom_inv_id_assoc,
    Iso.trans_hom, Iso.trans_hom, interpret_comp _ t.hom, interpret_comp _ b.hom,
    NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, ht, Category.assoc,
    ← Category.assoc (c.hom.app _), hc, Category.assoc, realize_affineArrow normalizedToReduced,
    ← Category.assoc (lift.map (nerveReduction A)), ← lift.map_comp, normalized_quotient,
    ← Category.assoc, ← lift.map_comp, compare_taylor]
  erw [← Category.assoc _ (lift.map _), ← lift.map_comp,
    ← Category.assoc _ (fibreAtOne.map (strictIso.inv.app A)), ← fibreAtOne.map_comp, hu]
  rfl

private def reducedMixedIso : affineLift reduced ≅ affineLift classicalTotal :=
  @asIso _ _ _ _ _ (affineArrow_isIso classicalFromCech quasiIso_classicalFromCech)

private def reducedFormsIso : affineLift reduced ≅ affineLift deRham :=
  reducedMixedIso ≪≫ formsMixedIso.symm

private theorem reducedFormsIso_eq (A : SmoothZ) :
    liftIso.hom.app (reduced.obj A) ≫ (interpret (realize SmoothZ) reducedFormsIso.hom).app A =
      lift.map (classicalIso.hom.app A) ≫ liftIso.hom.app (deRham.obj A) := by
  let q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q
  let r := interpretIso (realize SmoothZ) formsMixedIso
  have h : reducedFormsIso.hom ≫ affineArrow classicalFromForms =
      affineArrow classicalFromCech := by
    exact (Category.assoc reducedMixedIso.hom formsMixedIso.inv formsMixedIso.hom).trans
      ((congrArg (reducedMixedIso.hom ≫ ·) formsMixedIso.inv_hom_id).trans (Category.comp_id _))
  have hk : classicalIso.hom.app A ≫ q.map (classicalFromForms.app A) =
      q.map (classicalFromCech.app A) := classicalComparison_fac A
  apply (cancel_mono (r.app A).hom).mp
  change _ ≫ (interpret (realize SmoothZ) (affineArrow classicalFromForms)).app A =
    _ ≫ (interpret (realize SmoothZ) (affineArrow classicalFromForms)).app A
  erw [Category.assoc (liftIso.hom.app (reduced.obj A)), Category.assoc (lift.map _),
    ← NatTrans.comp_app, ← interpret_comp, h,
    realize_affineArrow classicalFromCech A, realize_affineArrow classicalFromForms A,
    ← Category.assoc (lift.map (classicalIso.hom.app A)), ← lift.map_comp]
  exact congrArg (fun f => lift.map f ≫ liftIso.hom.app (classicalTotal.obj A)) hk.symm

private theorem coneFormsIso_eq :
    ∃ (c : fib ≅ integralCone ⋙ QZ)
      (e : (Lₐ).obj (habiroCohomologyComplex ⋙ integralCone) ≅ (Lₐ).obj (Sp ⋙ DR)),
      ∀ A : SmoothZ, c.hom.app (habiroCohomologyComplex.obj A) ≫
        (interpret (realize SmoothZ) e.hom).app A =
      lift.map (chartComparison.hom.app A) ≫ affineDeRham.hom.app A := by
  obtain ⟨c, coneToReduced, hc⟩ := coneToReduced_normalization
  let e := coneToReduced ≪≫ reducedFormsIso ≪≫ affineFormsIso
  refine ⟨c, e, fun A => ?_⟩
  have hu : (interpret (realize SmoothZ) affineFormsIso.hom).app A =
      (QZ).map (affineFormsUnit.app A) := by
    erw [affineFormsIso, wIso_hom, interpret_map]
    rfl
  have hw : e.hom =
      coneToReduced.hom ≫ reducedFormsIso.hom ≫ affineFormsIso.hom := rfl
  erw [hw, interpret_comp _ coneToReduced.hom, interpret_comp _ reducedFormsIso.hom,
    NatTrans.comp_app (interpret (realize SmoothZ) coneToReduced.hom),
    NatTrans.comp_app (interpret (realize SmoothZ) reducedFormsIso.hom),
    hu, ← Category.assoc (c.hom.app _)
      (NatTrans.app (interpret (realize SmoothZ) coneToReduced.hom) A), hc,
    Category.assoc (lift.map _), ← Category.assoc (liftIso.hom.app (reduced.obj A)),
    reducedFormsIso_eq, Category.assoc (lift.map (classicalIso.hom.app A)), affineFormsUnit_eq,
    ← Category.assoc (lift.map _) (lift.map _), ← lift.map_comp]
  exact congrArg (fun f => lift.map f ≫ affineDeRham.hom.app A)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- Transport the affine comparison under the strict unit and extend it to schemes.
The restriction calculation takes place in the localization of diagrams. -/
private theorem compareUnderUnit (E : SmSchᵒᵖ ⥤ CxH)
    (u : habiroCohomologyComplex ⟶ Sp ⋙ E)
    (hu : ∀ A, IsIso ((fib).map (u.app A))) (hE : AffineDescent (E ⋙ integralCone)) :
    ∃ d : E ⋙ fib ≅ deRhamCohomology, ∀ A : SmoothZ,
      (fib).map (u.app A) ≫ d.hom.app ((Sp).obj A) =
        lift.map (chartComparison.hom.app A) ≫ affineDeRham.hom.app A := by
  obtain ⟨c, coneFormsIso, hc⟩ := coneFormsIso_eq
  let t := Functor.whiskerRight u integralCone
  let a : (Lₐ).obj (habiroCohomologyComplex ⋙ integralCone) ≅
      (Lₐ).obj (Sp ⋙ E ⋙ integralCone) :=
    wIso t (fun A => (NatIso.isIso_map_iff c _).mp (hu A))
  obtain ⟨e, he⟩ := extendAffineIso hE (smoothBar_descent deRham) (a.symm ≪≫ coneFormsIso)
  let l : E ⋙ integralCone ⋙ QZ ≅ deRhamCohomology := interpretIso (realize SmSchᵒᵖ) e
  have ht : (Lₐ).map t ≫ interpret onAffines e.hom = coneFormsIso.hom := by
    rw [he]
    have ha : a.hom = (Lₐ).map t := wIso_hom _ _
    exact ha ▸ a.hom_inv_id_assoc coneFormsIso.hom
  have hm : Functor.whiskerRight t QZ ≫ Functor.whiskerLeft Sp l.hom =
      interpret (realize SmoothZ) coneFormsIso.hom := by
    have w := congrArg (interpret (realize SmoothZ)) ht
    erw [interpret_comp, interpret_map, ← realize_restrict] at w
    exact w
  refine ⟨Functor.isoWhiskerLeft E c ≪≫ l, fun A => ?_⟩
  let p := c.hom.app (habiroCohomologyComplex.obj A)
  let x := l.hom.app ((Sp).obj A)
  have hn := c.hom.naturality (u.app A)
  exact (Category.assoc _ _ x).symm.trans ((congrArg (· ≫ x) hn).trans
    ((Category.assoc p _ x).trans ((congrArg (p ≫ ·) (NatTrans.congr_app hm A)).trans (hc A))))

end FibreDiagram

section EtaleCones

open DerivedCategory

local notation "Zar" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.zariskiTopology)
local notation "BigEt" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)
local notation "Rule(" Y ")" => (Functor.op (openChart Y) ⋙ Descent.chartRings Y)
local notation "Raw(" Y ")" => HyperModel ⊥ (chartRule Y)

/-- The first arrow on each scheme, with the actual unit on affine charts
and the canonical Zariski comparison. -/
private structure FirstValues {P : SmSchᵒᵖ ⥤ CxH}
    (e : habiroCohomologyComplex ≅ Sp ⋙ P) (B : HyperModel Zar P) where
  M : ∀ Y : SmSch, Raw(Y)
  u : ∀ Y : SmSch, (M Y).sections ⟶ Q.obj (B.val.obj (op Y))
  compare : ∀ (Y : SmSch) (T : ThreeValues Y)
      (b : (Rule(Y) ⋙ Sp) ⋙ B.val ⟶ T.zar.val) (w : B.val.obj (op Y) ⟶ limit T.zar.val),
    Functor.whiskerLeft Rule(Y) (e.hom ≫ Functor.whiskerLeft Sp B.unit) ≫ b = T.zar.unit →
    (∀ V, w ≫ limit.π T.zar.val V =
      B.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V) →
    ∃ i : (M Y).sections ≅ T.site.sections, u Y ≫ Q.map w = i.hom ≫ T.siteToZariski ∧
      ∀ (A : SmoothZ) (d : Y.obj ≅ Spec A.obj), let V := op (Scheme.AffineEtale.mk d.inv)
      (SmoothSite.affine_value (M Y) A d).hom ≫ Q.map (T.site.unit.app V) =
        i.hom ≫ Q.map (limit.π T.site.val V)

/-- Paper: Complete §I.2.3.1, p. 63, equation (I.2.3.1.3). Pullback on the
raw derived limits over the affine étale charts, compatible with the map
to Zariski sections and the terminal-chart evaluation on affines. -/
private theorem site_pullbacks {P : SmSchᵒᵖ ⥤ CxH}
    {e : habiroCohomologyComplex ≅ Sp ⋙ P} {B : HyperModel Zar P} (F : FirstValues e B) :
    ∃ p : ∀ {X Y : SmSch}, (Y ⟶ X) → ((F.M X).sections ⟶ (F.M Y).sections),
      (∀ X, p (𝟙 X) = 𝟙 _) ∧
      (∀ {X Y Z : SmSch} (f : Y ⟶ X) (g : Z ⟶ Y), p (g ≫ f) = p f ≫ p g) ∧
      (∀ {X Y : SmSch} (f : Y ⟶ X), p f ≫ F.u Y = F.u X ≫ Q.map (B.val.map f.op)) ∧
      ∀ (X Y : SmSch) (R S : SmoothZ) (c : X.obj ≅ Spec R.obj) (d : Y.obj ≅ Spec S.obj)
        (g : Y ⟶ X) (f : R ⟶ S), g.hom ≫ c.hom = d.hom ≫ Spec.map f.hom →
        p g ≫ (SmoothSite.affine_value (F.M Y) S d).hom =
          (SmoothSite.affine_value (F.M X) R c).hom ≫ Q.map (habiroCohomologyComplex.map f) := by
  exact RawSite.pullbacks e B F.M F.u F.compare

attribute [local instance] SmoothSite.sheafifyZar SmoothSite.sheafifyEt

private theorem geometric_of_models {P : SmSchᵒᵖ ⥤ CxH}
    (e : habiroCohomologyComplex ≅ Sp ⋙ P) (B : HyperModel Zar P) (E : HyperModel BigEt P)
    (F : FirstValues e B)
    (hb : ∀ n, Mono ((presheafToSheaf Zar (ModuleCat.{0} Habiro)).map
      (Functor.whiskerRight B.unit (HomologicalComplex.eval _ _ n))))
    (he : ∀ n, Mono ((presheafToSheaf BigEt (ModuleCat.{0} Habiro)).map
      (Functor.whiskerRight E.unit (HomologicalComplex.eval _ _ n)))) :
    ∃ N : NaturalValues, N.Geometric := by
  obtain ⟨p, pid, pcomp, pn, pa⟩ := site_pullbacks F
  let A : SmSchᵒᵖ ⥤ D := {
    obj X := (F.M X.unop).sections
    map f := p f.unop
    map_id X := pid X.unop
    map_comp f g := pcomp f.unop g.unop }
  let u : A ⟶ B.val ⋙ Q := { app X := F.u X.unop, naturality _ _ f := pn f.unop }
  obtain ⟨m, hm⟩ := SmoothSite.change_topology B hb E
  choose b w hu hw hπ using fun (Y : SmSch) (T : ThreeValues Y) =>
    SmoothSite.open_comparison B hb e Y T.zar
  choose i hi ha using fun (Y : SmSch) (T : ThreeValues Y) =>
    F.compare Y T (b Y T) (w Y T) (hu Y T) (hπ Y T)
  choose c v hc hq hv hvπ using fun (Y : SmSch) (T : ThreeValues Y) =>
    ChartResolution.simultaneous SmoothSite.site.2.2 e E he Y T.et
  let j (Y : SmSch) (T : ThreeValues Y) : Q.obj (B.val.obj (op Y)) ≅ T.zar.sections :=
    @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr (hw Y T))
  let k (Y : SmSch) (T : ThreeValues Y) : Q.obj (E.val.obj (op Y)) ≅ T.et.sections :=
    @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr (hv Y T))
  let N : NaturalValues := {
    A := A
    B := B.val ⋙ Q
    C := E.val ⋙ Q
    u := u
    v := Functor.whiskerRight m Q
    i := i
    j := j
    k := k
    u_comm := hi
    v_comm := fun Y T => SmoothSite.second_arrow T e B.unit E.unit m hm
      (SmoothSite.local_open B Y) (b Y T) (w Y T) (hu Y T) (hπ Y T)
      (c Y T) (v Y T) (hc Y T) (hvπ Y T)
    a := fun Y => SmoothSite.affine_value (F.M Y)
    a_unit := fun Y R d T => ha Y T R d
    a_natural := pa }
  refine ⟨N, E.val, e.hom ≫ Functor.whiskerLeft Sp E.unit, Iso.refl _,
    fun Y T => ⟨c Y T, v Y T, hc Y T, hq Y T, hvπ Y T, ?_⟩⟩
  exact (Category.id_comp (Q.map (v Y T))).symm

/-- Paper: Complete §I.2.3.1, p. 63, and Theorem I.3.1.1.1, p. 74. Realize the
étale term of the three functors by one strict complex of sections under the
affine rule, compatibly with the unreduced maps between the three values. -/
private theorem exists_geometric_values : ∃ N : NaturalValues, N.Geometric := by
  obtain ⟨P, e, hP⟩ := ChartResolution.extend_rule spectrumFullyFaithful
  obtain ⟨_, iz⟩ := SmoothSite.Zariski.sheaf_category
  obtain ⟨_, ie, _⟩ := SmoothSite.site
  obtain ⟨B, hb⟩ := ChartResolution.resolve_mono Zar P (-1) hP
  obtain ⟨E, he⟩ := ChartResolution.resolve_mono BigEt P (-1) hP
  choose M u h using SmoothSite.first_arrow B e
  exact geometric_of_models e B E ⟨M, u, h⟩ hb he

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. A complex computed by sections of
the étale resolutions satisfies affine descent after taking the two-term cone.
Only comparison with one model per scheme is needed here. -/
private theorem etaleCone_descent (E : SmSchᵒᵖ ⥤ CxH)
    (h : ∀ Y : SmSch, ∃ (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))
      (b : Descent.chartRings Y ⋙ Sp ⋙ E ⟶ M.val) (w : E.obj (op Y) ⟶ limit M.val),
      (∀ U, QuasiIso (b.app U)) ∧ QuasiIso w ∧
      ∀ U, w ≫ limit.π M.val (op U) = E.map (chartMap Y U).op ≫ b.app (op U)) :
    AffineDescent (E ⋙ integralCone) := by
  obtain ⟨hJ, hi, s⟩ := SmoothSite.site
  obtain ⟨I, u, d, hu, hd, hI⟩ :=
    ChartResolution.replacement s E h (algebraMap (Polynomial ℤ) Habiro Masullo.ADII.h)
  let a := Functor.whiskerRight u integralCone
  exact descent_of_iso (G := I ⋙ integralCone) (wIso a ((diagramEquivalences_iff a).mpr hu))
    (descent_of_local_terms _ d hd hI)

private theorem fibreUnit_of_chart (E : SmSchᵒᵖ ⥤ CxH)
    (u : habiroCohomologyComplex ⟶ Sp ⋙ E) (A : SmoothZ)
    (T : ThreeValues (smoothSpec.obj (op A)))
    (b : Descent.chartRings (smoothSpec.obj (op A)) ⋙ Sp ⋙ E ⟶ T.et.val)
    (h : Functor.whiskerLeft (Descent.chartRings (smoothSpec.obj (op A))) u ≫ b = T.et.unit)
    (hb : ∀ U, QuasiIso (b.app U)) :
    IsIso (lift.map (fibreAtOne.map (Q.map (u.app A)))) := by
  let Y := smoothSpec.obj (op A)
  let e : Y.obj ≅ Spec A.obj := Iso.refl _
  let U : Y.obj.AffineEtaleᵒᵖ := op (Scheme.AffineEtale.mk e.inv)
  let F := Q ⋙ fibreAtOne
  have hi : IsIso (Q.map (b.app U)) := (isIso_Q_map_iff_quasiIso _ _).mpr (hb U)
  have hcomp : F.map (u.app A) ≫ F.map (b.app U) = F.map (T.et.unit.app U) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (NatTrans.congr_app h U))
  have ht : IsIso (F.map (u.app A) ≫ F.map (b.app U)) :=
    hcomp.symm ▸ (show IsIso (F.map (T.et.unit.app U)) from isIso_fibre_unit T.et U)
  have hg : IsIso (F.map (b.app U)) := fibreAtOne.map_isIso _
  have : IsIso (F.map (u.app A)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hg ht
  exact lift.map_isIso (F.map (u.app A))

end EtaleCones

section Compatibility

open DerivedCategory

/-- Cancel the two unit isomorphisms in the square of restrictions. -/
private theorem restriction_square {C B : Type*} [Category* C] [Category* B] (F : C ⥤ B)
    {A X Y Z W : C} {L H : B} (a : A ⟶ X) (p : A ⟶ Y) (r : X ⟶ Z) (b : Y ≅ Z)
    (i : W ⟶ Y) (u : W ≅ Z) (d : F.obj A ⟶ L) (q : L ⟶ H) (e : F.obj Y ⟶ H)
    (c : F.obj W ⟶ H) (hr : a ≫ r = p ≫ b.hom) (hu : i ≫ b.hom = u.hom)
    (hd : d ≫ q = F.map p ≫ e) (hc : F.map i ≫ e = c) :
    d ≫ q = F.map (a ≫ r ≫ u.inv) ≫ c := by
  rw [hd, ← hc, ← Category.assoc, ← F.map_comp]
  have h : u.inv ≫ i = b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, hu, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [Category.assoc a, Category.assoc r, h, ← Category.assoc a, hr, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem chartCompatible_of_unit (N : NaturalValues)
    (E : SmSchᵒᵖ ⥤ CxH) (η : habiroCohomologyComplex ⟶ smoothSpec.rightOp ⋙ E)
    (e : N.C ≅ E ⋙ Q) (d : E ⋙ Q ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology)
    (hb : ∀ (Y : SmSch) (T : ThreeValues Y),
      ∃ (b : Descent.chartRings Y ⋙ smoothSpec.rightOp ⋙ E ⟶ T.et.val)
        (w : E.obj (op Y) ⟶ limit T.et.val),
        Functor.whiskerLeft (Descent.chartRings Y) η ≫ b = T.et.unit ∧
        (∀ U, QuasiIso (b.app U)) ∧
        (∀ U, w ≫ limit.π T.et.val (op U) =
          E.map (chartMap Y U).op ≫ b.app (op U)) ∧
        (N.k Y T).hom = e.hom.app (op Y) ≫ Q.map w)
    (hd : ∀ A : SmoothZ, lift.map (fibreAtOne.map (Q.map (η.app A))) ≫
      d.hom.app (op (smoothSpec.obj (op A))) =
      lift.map (chartComparison.hom.app A) ≫ affineDeRham.hom.app A) :
    N.ChartCompatible (Functor.isoWhiskerRight e (fibreAtOne ⋙ lift) ≪≫ d) := by
  intro Y T U
  obtain ⟨b, w, hη, hb', hw, hk⟩ := hb Y T
  let A := (Descent.chartRings Y).obj (op U)
  let p := (chartMap Y U).op
  let F := Q ⋙ fibreAtOne
  have hi : IsIso (Q.map (b.app (op U))) := (isIso_Q_map_iff_quasiIso _ _).mpr (hb' _)
  let g := fibreAtOne.mapIso (asIso (Q.map (b.app (op U))))
  let r := F.map (limit.π T.et.val (op U))
  let u := @asIso _ _ _ _ _ (isIso_fibre_unit T.et (op U))
  have hr : F.map w ≫ r = F.map (E.map p) ≫ g.hom :=
    (F.map_comp w _).symm.trans ((congrArg F.map (hw U)).trans (F.map_comp _ _))
  have hu : F.map (η.app A) ≫ g.hom = u.hom :=
    (F.map_comp (η.app A) _).symm.trans
      (congrArg F.map (NatTrans.congr_app hη (op U)))
  have hs := restriction_square lift (F.map w) (F.map (E.map p)) r g (F.map (η.app A)) u
    (d.hom.app (op Y)) (deRhamCohomology.map p) (d.hom.app (op (smoothSpec.obj (op A))))
    (lift.map (chartComparison.hom.app A) ≫ affineDeRham.hom.app A) hr hu
    (d.hom.naturality p).symm (hd A)
  have hx : lift.map (F.map w ≫ restrictToForms T.et U) ≫ affineDeRham.hom.app A =
      d.hom.app (op Y) ≫ deRhamCohomology.map p := by
    refine Eq.trans ?_ hs.symm
    rw [← Category.assoc, ← lift.map_comp]
    exact congrArg (fun f => lift.map f ≫ affineDeRham.hom.app A)
      ((Category.assoc (F.map w) (r ≫ u.inv) (chartComparison.hom.app A)).trans
        (congrArg (F.map w ≫ ·) (Category.assoc r u.inv (chartComparison.hom.app A)))).symm
  let t := fibreAtOne.map (e.hom.app (op Y))
  erw [hk, fibreAtOne.map_comp, Category.assoc t (F.map w) (restrictToForms T.et U),
    lift.map_comp t (F.map w ≫ restrictToForms T.et U)]
  exact (Category.assoc (lift.map t) (d.hom.app (op Y)) (deRhamCohomology.map p)).trans
    ((congrArg (lift.map t ≫ ·) hx.symm).trans
      (Category.assoc (lift.map t) (lift.map (F.map w ≫ restrictToForms T.et U))
        (affineDeRham.hom.app A)).symm)

/-- The identity chart of an affine scheme is the chart of its top affine open. -/
private theorem topChart (Y : SmSch) (A : SmoothZ) (e : Y.obj ≅ Spec A.obj) :
    ∃ V : AffOpens Y,
      Nonempty (Scheme.AffineEtale.mk e.inv ≅ (openChart Y).obj V) := by
  have : IsAffine Y.obj := (IsAffine.iff_of_isIso e.hom).mpr inferInstance
  let V : AffOpens Y := ⟨⊤, isAffineOpen_top Y.obj⟩
  let t := e.symm ≪≫ Y.obj.isoSpec
  refine ⟨V, ⟨(Scheme.AffineEtale.Spec Y.obj).preimageIso ?_⟩⟩
  have h : t.hom ≫ V.2.fromSpec = e.inv := by
    change (e.inv ≫ Y.obj.isoSpec.hom) ≫ (isAffineOpen_top Y.obj).fromSpec = _
    rw [IsAffineOpen.fromSpec_top, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact
    { hom := MorphismProperty.Over.homMk t.hom h trivial
      inv := MorphismProperty.Over.homMk t.inv ((Iso.inv_comp_eq t).mpr h.symm) trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact t.hom_inv_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact t.inv_hom_id }

/-- Evaluate the composite on a single open, using only the two maps under the unit. -/
private theorem comparison_open {Y : SmSch} (T : ThreeValues Y) (V : (AffOpens Y)ᵒᵖ) :
    let U := (openChart Y).op.obj V
    let z := (T.siteZar ≫ T.zarEt).app V
    (T.siteToZariski ≫ T.zariskiToEtale) ≫ Q.map (limit.π T.et.val U) =
      Q.map (limit.π T.site.val U) ≫ Q.map z ∧ T.site.unit.app U ≫ z = T.et.unit.app U := by
  intro U z
  constructor
  · let W := (openChart Y).op
    have h : Q.map (limit.π T.et.val U) = (restrictIso T.et).hom ≫
        Q.map (limit.π (W ⋙ T.et.val) V) :=
      (congrArg Q.map (limit.pre_π T.et.val W V).symm).trans (Q.map_comp _ _)
    rw [h]
    change ((Q.map (limit.pre T.site.val W) ≫ Q.map (limMap T.siteZar)) ≫
      Q.map (limMap T.zarEt) ≫ (restrictIso T.et).inv) ≫ _ = _
    erw [Category.assoc, Category.assoc (Q.map (limMap T.zarEt)),
      Iso.inv_hom_id_assoc, Category.assoc, ← Q.map_comp (limMap T.zarEt), limMap_π,
      Q.map_comp, ← Category.assoc (Q.map (limMap T.siteZar)), ← Q.map_comp (limMap T.siteZar),
      limMap_π, Q.map_comp, Category.assoc, ← Category.assoc, ← Q.map_comp (limit.pre _ _),
      limit.pre_π, ← Q.map_comp (T.siteZar.app V)]
    rfl
  · have h := NatTrans.congr_app T.unit_siteZar V
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.zarEt.app V) h).trans
      (NatTrans.congr_app T.unit_zarEt V))

private theorem comparison_top (Y : SmSch) (A : SmoothZ) (e : Y.obj ≅ Spec A.obj)
    (T : ThreeValues Y) :
    let U := op (Scheme.AffineEtale.mk e.inv)
    ∃ z : Q.obj (T.site.val.obj U) ⟶ Q.obj (T.et.val.obj U),
      (T.siteToZariski ≫ T.zariskiToEtale) ≫ Q.map (limit.π T.et.val U) =
        Q.map (limit.π T.site.val U) ≫ z ∧
      Q.map (T.site.unit.app U) ≫ z = Q.map (T.et.unit.app U) := by
  intro U
  obtain ⟨V, ⟨i⟩⟩ := topChart Y A e
  let W := (openChart Y).op.obj (op V)
  let f : U ≅ W := i.symm.op
  let z := (T.siteZar ≫ T.zarEt).app (op V)
  obtain ⟨hp, hu⟩ := comparison_open T (op V)
  refine ⟨Q.map (T.site.val.map f.hom ≫ z ≫ T.et.val.map f.inv), ?_, ?_⟩
  · have h : Q.map (limit.π T.et.val U) =
        Q.map (limit.π T.et.val W) ≫ Q.map (T.et.val.map f.inv) :=
      (congrArg Q.map (limit.w T.et.val f.inv).symm).trans (Q.map_comp _ _)
    erw [h, ← Category.assoc, hp, Category.assoc,
      ← Q.map_comp (limit.π T.site.val U), limit.w_assoc,
      Q.map_comp (limit.π T.site.val W), Q.map_comp z]
    rfl
  · erw [← Q.map_comp, ← Category.assoc, ← T.site.unit.naturality, Category.assoc,
      ← Category.assoc _ z, hu, ← T.et.unit.naturality, ← Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem affineCompatible_of_chart (N : NaturalValues)
    (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology)
    (hd : N.ChartCompatible d) : N.AffineCompatible d := by
  intro A
  let Y := smoothSpec.obj (op A)
  let e : Y.obj ≅ Spec A.obj := Iso.refl _
  let U : Y.obj.AffineEtale := Scheme.AffineEtale.mk e.inv
  obtain ⟨T⟩ := exists_threeValues Y
  obtain ⟨z, hm, he⟩ := comparison_top Y A e T
  let a := N.a Y A e
  let i := N.i Y T
  let j := N.j Y T
  let k := N.k Y T
  let u := N.u.app (op Y)
  let v := N.v.app (op Y)
  let Q : CxH ⥤ D := DerivedCategory.Q
  let p : T.site.sections ⟶ Q.obj (T.site.val.obj (op U)) := Q.map (limit.π T.site.val (op U))
  let q : T.et.sections ⟶ Q.obj (T.et.val.obj (op U)) := Q.map (limit.π T.et.val (op U))
  let m := T.siteToZariski ≫ T.zariskiToEtale
  let unitS := Q.map (T.site.unit.app (op U))
  let unitE := Q.map (T.et.unit.app (op U))
  have hU : chartMap Y U = 𝟙 Y := by rfl
  have ha : a.hom ≫ unitS = i.hom ≫ p := N.a_unit Y A e T
  have hu : u ≫ j.hom = i.hom ≫ T.siteToZariski := N.u_comm Y T
  have hv : v ≫ k.hom = j.hom ≫ T.zariskiToEtale := N.v_comm Y T
  have hw : (a.inv ≫ u ≫ v) ≫ k.hom = a.inv ≫ i.hom ≫ m := by
    rw [Category.assoc, Category.assoc, hv, ← Category.assoc u, hu,
      Category.assoc i.hom]
  have hπ : ((a.inv ≫ u ≫ v) ≫ k.hom) ≫ q = unitE := by
    erw [hw, Category.assoc, Category.assoc i.hom, hm, ← Category.assoc i.hom, ← ha]
    exact (congrArg (a.inv ≫ ·) (Category.assoc a.hom unitS z)).trans
      ((a.inv_hom_id_assoc (unitS ≫ z)).trans he)
  let t := @asIso _ _ _ _ _ (isIso_fibre_unit T.et (op U))
  have hr : fibreAtOne.map (a.inv ≫ u ≫ v) ≫
      fibreAtOne.map k.hom ≫ restrictToForms T.et U = chartComparison.hom.app A := by
    change fibreAtOne.map (a.inv ≫ u ≫ v) ≫ fibreAtOne.map k.hom ≫
      fibreAtOne.map q ≫ t.inv ≫ chartComparison.hom.app A = _
    calc
      _ = fibreAtOne.map (((a.inv ≫ u ≫ v) ≫ k.hom) ≫ q) ≫
          t.inv ≫ chartComparison.hom.app A := by
        simp only [Functor.map_comp, Category.assoc]
      _ = _ := by
        rw [hπ]
        exact t.hom_inv_id_assoc _
  have hid : deRhamCohomology.map (chartMap Y U).op = 𝟙 (deRhamCohomology.obj (op Y)) :=
    (congrArg (fun g : Y ⟶ Y => deRhamCohomology.map g.op) hU).trans (deRhamCohomology.map_id _)
  have hchart : d.hom.app (op Y) =
      lift.map (fibreAtOne.map k.hom ≫ restrictToForms T.et U) ≫ affineDeRham.hom.app A :=
    (Category.comp_id _).symm.trans ((congrArg (d.hom.app (op Y) ≫ ·) hid.symm).trans (hd Y T U))
  let x := fibreAtOne.map (a.inv ≫ u ≫ v)
  let y := fibreAtOne.map k.hom ≫ restrictToForms T.et U
  let w := affineDeRham.hom.app A
  exact (congrArg (lift.map x ≫ ·) hchart).trans
    ((Category.assoc (lift.map x) (lift.map y) w).symm.trans
      (congrArg (· ≫ w) ((lift.map_comp x y).symm.trans (congrArg lift.map hr))))

end Compatibility

end AffineDescent

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The second equivalence
`C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ ≃ RΓ_dR(X/ℤ)` as an isomorphism of functors of the smooth scheme `X`, compatible with
the comparison (I.3.1.1.2) on affine étale charts and equal to it on affine schemes. -/
theorem etale_deRham_natural :
    ∃ (N : NaturalValues) (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology),
      N.Geometric ∧ N.ChartCompatible d ∧ N.AffineCompatible d := by
  obtain ⟨N, hN⟩ := exists_geometric_values
  refine ⟨N, ?_⟩
  obtain ⟨E, u, e, h⟩ := hN
  have hu (A : SmoothZ) : IsIso (lift.map (fibreAtOne.map (DerivedCategory.Q.map (u.app A)))) := by
    let Y := smoothSpec.obj (op A)
    obtain ⟨T⟩ := exists_threeValues Y
    obtain ⟨b, -, he, hb, -, -⟩ := h Y T
    exact fibreUnit_of_chart E u A T b he hb
  have hE : AffineDescent (E ⋙ integralCone) := by
    apply etaleCone_descent
    intro Y
    obtain ⟨T⟩ := exists_threeValues Y
    obtain ⟨b, w, -, hb, hw, hk⟩ := h Y T
    refine ⟨T.et, b, w, hb, ?_, hw⟩
    have hi : IsIso (e.hom.app (op Y) ≫ DerivedCategory.Q.map w) := by
      rw [← hk]
      exact (N.k Y T).isIso_hom
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (IsIso.of_isIso_comp_left (e.hom.app (op Y)) _)
  obtain ⟨d, hd⟩ := compareUnderUnit E u hu hE
  have hc := chartCompatible_of_unit N E u e d h hd
  exact ⟨_, ⟨E, u, e, h⟩, hc, affineCompatible_of_chart N _ hc⟩

/-! ### Descent of the comparison along universe lift

The comparison on points takes values in the larger derived category. To recover an
isomorphism in the smaller one, we only need full faithfulness for maps into the
bounded below complexes of an integral model and their limit. -/

section LiftComparison

open DerivedCategory

private theorem sw339_32_bijective_congr {α β : Sort*} {f g : α → β}
    (h : Function.Bijective f) (e : ∀ a, f a = g a) : Function.Bijective g :=
  funext e ▸ h

private theorem sw339_32_map_transport {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) {X Y X' Y' : C} (a : X' ≅ X) (b : Y' ≅ Y)
    (h : Function.Bijective (F.map : (X' ⟶ Y') → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  rw [← Function.Bijective.of_comp_iff _ (a.homCongr b).bijective]
  exact sw339_32_bijective_congr (((F.mapIso a).homCongr (F.mapIso b)).bijective.comp h)
    (fun f => (F.map_homCongr a b f).symm)

private theorem sw339_32_map_injective_complex {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] [HasDerivedCategory C] [HasDerivedCategory B]
    (F : C ⥤ B) [F.Full] [F.Faithful] [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesInjectiveObjects]
    (X : HomotopyCategory C (.up ℤ)) (L : CochainComplex C ℤ)
    (n : ℤ) [L.IsStrictlyGE n] [∀ i, Injective (L.X i)] :
    Function.Bijective (F.mapDerivedCategory.map :
      (Qh.obj X ⟶ Qh.obj ((HomotopyCategory.quotient _ _).obj L)) → _) := by
  let G := F.mapHomotopyCategory (.up ℤ)
  let Y := (HomotopyCategory.quotient _ _).obj L
  let L' : CochainComplex B ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L n
  have : L'.IsStrictlyGE n := (L.isStrictlyGE_mapHomologicalComplex_obj_iff F n).mpr inferInstance
  have (i : ℤ) : Injective (L'.X i) := F.injective_obj (L.X i)
  have : L'.IsKInjective := CochainComplex.isKInjective_of_injective L' n
  have h : Function.Bijective (G.map : (X ⟶ Y) → _) := ⟨G.map_injective, G.map_surjective⟩
  let e := F.mapDerivedCategoryFactorsh
  rw [← Function.Bijective.of_comp_iff _ (CochainComplex.IsKInjective.Qh_map_bijective X L),
    ← Function.Bijective.of_comp_iff' ((e.app X).homCongr (e.app Y)).bijective]
  exact sw339_32_bijective_congr ((CochainComplex.IsKInjective.Qh_map_bijective (G.obj X) L').comp h)
    (fun f => (NatIso.naturality_1 e f).symm)

local notation "IntCx" => (CochainComplex (ModuleCat ℤ) ℤ : Type 1)
local notation "IntD" => (DerivedCategory (ModuleCat ℤ) : Type 1)

/-- Universe lift is fully faithful on maps into a bounded below complex. -/
private theorem sw339_32_lift_bijective (X : IntD) (K : IntCx) (n : ℤ)
    (hn : K.IsStrictlyGE n) :
    Function.Bijective (lift.map : (X ⟶ Q.obj K) → _) := by
  obtain ⟨L, i, _, _, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  exact sw339_32_map_transport lift (Qh.objObjPreimageIso X)
    ((quotientCompQhIso _).app L ≪≫ (asIso (Q.map i)).symm)
    (sw339_32_map_injective_complex (ModuleCat.uliftFunctor.{1, 0} ℤ) _ L n)

private theorem sw339_32_bounded_limit {C : Type*} [Category* C] [HasLimitsOfShape C IntCx]
    [HasLimitsOfShape C (ModuleCat.{0} ℤ)] (F : C ⥤ IntCx) (m : ℤ)
    (h : ∀ n < m, ∀ U, IsZero ((F.obj U).X n)) : (limit F).IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  exact (isLimitOfPreserves (HomologicalComplex.eval _ _ n) (limit.isLimit F)).isZero_pt
    (Functor.isZero _ (h n hn))

private theorem sw339_32_reflect {X : IntD} {K : IntCx} (f : X ⟶ Q.obj K)
    (hf : IsIso (lift.map f)) : IsIso f := by
  let e := Q.objObjPreimageIso X
  have h : IsIso (lift.map (e.hom ≫ f)) := by rw [Functor.map_comp]; infer_instance
  apply (isIso_comp_left_iff e.hom f).mp
  obtain ⟨L, s, _, g, hg⟩ := DerivedCategory.right_fac (e.hom ≫ f)
  rw [hg, Functor.map_comp, isIso_comp_left_iff] at h
  rw [hg, isIso_comp_left_iff, isIso_Q_map_iff_quasiIso]
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology g
    (ModuleCat.uliftFunctor.{1, 0} ℤ)).mp
  exact (isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff liftModules.mapDerivedCategoryFactors g).mp h)

private theorem sw339_32_descend {C : Type*} [Category* C] [HasLimitsOfShape Cᵒᵖ IntCx]
    [HasLimitsOfShape Cᵒᵖ (ModuleCat.{0} ℤ)] {J : GrothendieckTopology C}
    {F : Cᵒᵖ ⥤ IntCx} (R : IntegralModel J F) (X : IntD)
    (r : ∀ U : C, X ⟶ Q.obj (F.obj (op U))) (d : lift.obj X ≅ lift.obj R.sections)
    (hd : ∀ U : C, d.hom ≫ lift.map (R.restrict U) =
      lift.map (r U ≫ Q.map (R.unit.app (op U)))) :
    ∃ e : X ≅ R.sections, ∀ U : C,
      e.hom ≫ R.restrict U = r U ≫ Q.map (R.unit.app (op U)) := by
  obtain ⟨m, hm⟩ := R.bounded
  obtain ⟨f, hf⟩ := (sw339_32_lift_bijective X _ m
    (sw339_32_bounded_limit R.val m hm)).surjective d.hom
  have hi := sw339_32_reflect f (by rw [hf]; exact d.isIso_hom)
  refine ⟨@asIso _ _ _ _ f hi, fun U => ?_⟩
  apply (sw339_32_lift_bijective X (R.val.obj (op U)) m
    ((CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => hm n hn _)).injective
  exact (lift.map_comp f (R.restrict U)).trans
    ((congrArg (· ≫ lift.map (R.restrict U)) hf).trans (hd U))

/-- Transfer a restriction formula from the étale model to the Zariski model by
cancelling the étale unit on the common affine open. -/
private theorem sw339_32_transfer {C : Type*} [Category* C] {A B E Z P U V W : C}
    (f : A ≅ B) (s : P ≅ B) (z : P ≅ Z) (p : P ⟶ E) (q : E ⟶ U) (r : A ⟶ U)
    (a : B ⟶ V) (b : Z ⟶ W) (i : U ⟶ V) (j : U ⟶ W) (hi : IsIso i)
    (hf : f.hom ≫ a = r ≫ i) (hs : s.hom ≫ a = p ≫ q ≫ i)
    (hz : z.hom ≫ b = p ≫ q ≫ j) :
    ((f ≪≫ s.symm) ≪≫ z).hom ≫ b = r ≫ j := by
  have h : (f ≪≫ s.symm).hom ≫ p ≫ q = r := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, ← hs, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, hf]
  rw [Iso.trans_hom, Category.assoc, hz, ← Category.assoc p q j, ← Category.assoc, h]

end LiftComparison

/-! ### Independence of the étale model

The functorial comparison applies to the étale model of a `ThreeValues`. To use it
with an arbitrary model we compare the two resolutions in the homotopy category
of sheaves. Forgetting to presheaves and taking limits preserve homotopy
equivalences. The unit equation survives evaluation on every chart. -/

section ModelComparison

open DerivedCategory
open Masullo.ADII.Scholze.RelativeSheafBridge (presheafComplex)
local notation "upZ" => ComplexShape.up ℤ
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "CpxH" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

/-- Two K-injective replacements give isomorphic objects under the original complex
in the homotopy category. -/
private theorem sw339_32_resolutions {C : Type*} [Category* C] [Abelian C]
    {P K L : CochainComplex C ℤ} (u : P ⟶ K) (v : P ⟶ L)
    (hu : IsIso (Q.map u)) (hv : IsIso (Q.map v))
    (hK : K.IsKInjective) (hL : L.IsKInjective) :
    let π := HomotopyCategory.quotient C upZ
    ∃ e : π.obj K ≅ π.obj L, π.map u ≫ e.hom = π.map v := by
  let π := HomotopyCategory.quotient C upZ
  have hu' : IsIso (Qh.map (π.map u)) :=
    (NatIso.isIso_map_iff (quotientCompQhIso C) u).mpr hu
  have hv' : IsIso (Qh.map (π.map v)) :=
    (NatIso.isIso_map_iff (quotientCompQhIso C) v).mpr hv
  let d := (asIso (Qh.map (π.map u))).symm ≪≫ asIso (Qh.map (π.map v))
  obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (π.obj K) L).surjective d.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (π.obj L) K).surjective d.inv
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · apply (CochainComplex.IsKInjective.Qh_map_bijective (π.obj K) K).injective
    rw [Functor.map_comp, hf, hg, Iso.hom_inv_id, Qh.map_id]
  · apply (CochainComplex.IsKInjective.Qh_map_bijective (π.obj L) L).injective
    rw [Functor.map_comp, hg, hf, Iso.inv_hom_id, Qh.map_id]
  · apply (CochainComplex.IsKInjective.Qh_map_bijective (π.obj P) L).injective
    dsimp only
    rw [Functor.map_comp, hf]
    exact IsIso.hom_inv_id_assoc _ _

/-- Transport the comparison across an adjunction whose unit is invertible in
each degree of both resolutions. -/
private theorem sw339_32_underlying {C B : Type*} [Category* C] [Category* B]
    [Abelian C] [Abelian B] {F : C ⥤ B} {G : B ⥤ C} [F.Additive] [G.Additive]
    (a : F ⊣ G) {P K L : CochainComplex C ℤ} (u : P ⟶ K) (v : P ⟶ L)
    (hK : ∀ n, IsIso (a.unit.app (K.X n))) (hL : ∀ n, IsIso (a.unit.app (L.X n)))
    (e : (HomotopyCategory.quotient B upZ).obj ((F.mapHomologicalComplex upZ).obj K) ≅
      (HomotopyCategory.quotient B upZ).obj ((F.mapHomologicalComplex upZ).obj L))
    (he : (HomotopyCategory.quotient B upZ).map ((F.mapHomologicalComplex upZ).map u) ≫ e.hom =
      (HomotopyCategory.quotient B upZ).map ((F.mapHomologicalComplex upZ).map v)) :
    let π := HomotopyCategory.quotient C upZ
    ∃ f : K ⟶ L, IsIso (π.map f) ∧ π.map (u ≫ f) = π.map v := by
  let π := HomotopyCategory.quotient C upZ
  let η := NatTrans.mapHomologicalComplex a.unit upZ
  have hi : IsIso (η.app K) := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    exact hK
  have hj : IsIso (η.app L) := by
    apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
    exact hL
  let d := π.mapIso (asIso (η.app K)) ≪≫ (G.mapHomotopyCategory upZ).mapIso e ≪≫
    (π.mapIso (asIso (η.app L))).symm
  obtain ⟨f, hf⟩ := π.map_surjective d.hom
  refine ⟨f, by rw [hf]; exact d.isIso_hom, ?_⟩
  have h : π.map (u ≫ η.app K) ≫ (G.mapHomotopyCategory upZ).map e.hom =
      π.map (v ≫ η.app L) := by
    have h' := congrArg (G.mapHomotopyCategory upZ).map he
    rw [Functor.map_comp] at h'
    erw [η.naturality u, η.naturality v, Functor.map_comp, Functor.map_comp, Category.assoc]
    exact congrArg (π.map (η.app P) ≫ ·) h'
  rw [Functor.map_comp, hf, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    ← Category.assoc, Iso.symm_hom, Iso.comp_inv_eq]
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem sw339_32_injective {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {P : Cᵒᵖ ⥤ CpxH} (A : HyperModel J P) :
    CochainComplex.IsKInjective (((presheafToSheaf J ModH).mapHomologicalComplex upZ).obj
      ((presheafComplex upZ).obj A.val)) := by
  let K : CochainComplex (Cᵒᵖ ⥤ ModH) ℤ := (presheafComplex upZ).obj A.val
  let S := presheafToSheaf J ModH
  let L : CochainComplex (Sheaf J ModH) ℤ := (S.mapHomologicalComplex upZ).obj K
  obtain ⟨m, hm⟩ := A.bounded
  have (n : ℤ) : Injective (L.X n) :=
    Injective.of_iso (asIso ((sheafificationAdjunction J ModH).counit.app
      ⟨_, A.isSheaf n⟩)).symm (A.injective n)
  have : L.IsStrictlyGE m := (L.isStrictlyGE_iff m).mpr fun n hn =>
    S.map_isZero ((K.X n).isZero (hm n hn))
  exact CochainComplex.isKInjective_of_injective L m

variable {X : SmSch}
local notation "EtJ" => Scheme.AffineEtale.topology X.obj

/-- Reflect the hypersheaf unit back along the equivalence with the affine basis. -/
private theorem sw339_32_unit (A : HyperModel EtJ (chartRule X)) :
    IsIso (Q.map (((presheafToSheaf EtJ ModH).mapHomologicalComplex upZ).map
      ((presheafComplex upZ).map A.unit))) := by
  let E := (Scheme.AffineEtale.sheafEquiv X.obj ModH).functor
  have : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full E
  have : E.Additive := Functor.additive_of_preserves_binary_products _
  rw [isIso_Q_map_iff_quasiIso]
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ E).mp
  exact (isIso_Q_map_iff_quasiIso _ _).mp (isIso_hypersheaf_unit A)

private theorem sw339_32_models (A B : HyperModel EtJ (chartRule X)) :
    let π := HomotopyCategory.quotient (X.obj.AffineEtaleᵒᵖ ⥤ ModH) upZ
    let P := presheafComplex (J := X.obj.AffineEtaleᵒᵖ) (V := ModH) upZ
    ∃ f : A.val ⟶ B.val, IsIso (π.map (P.map f)) ∧
      π.map (P.map (A.unit ≫ f)) = π.map (P.map B.unit) := by
  let P := presheafComplex (J := X.obj.AffineEtaleᵒᵖ) (V := ModH) upZ
  let S := (presheafToSheaf EtJ ModH).mapHomologicalComplex upZ
  obtain ⟨e, he⟩ := sw339_32_resolutions (S.map (P.map A.unit)) (S.map (P.map B.unit))
    (sw339_32_unit A) (sw339_32_unit B) (sw339_32_injective A) (sw339_32_injective B)
  obtain ⟨f, hf, h⟩ := sw339_32_underlying (sheafificationAdjunction EtJ ModH)
    (P.map A.unit) (P.map B.unit) (fun n => isIso_toSheafify _ (A.isSheaf n))
    (fun n => isIso_toSheafify _ (B.isSheaf n)) e he
  exact ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f, hf, h⟩

open HomologicalComplex in
private def sw339_32_limIso {C V : Type*} [Category* C] [Category* V] [Abelian V]
    [HasLimitsOfShape C V] [HasLimitsOfShape C (CochainComplex V ℤ)] :
    (lim : (C ⥤ CochainComplex V ℤ) ⥤ _) ≅ presheafComplex upZ ⋙ lim.mapHomologicalComplex upZ := by
  let e (A : C ⥤ CochainComplex V ℤ) (i : ℤ) := preservesLimitIso (eval V upZ i) A
  refine NatIso.ofComponents (fun A => Hom.isoOfComponents (e A) ?_) ?_
  · intro i j _
    apply limit.hom_ext
    intro n
    erw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc (eval V upZ i) A, Category.assoc,
      preservesLimitIso_hom_π (eval V upZ j) A]
    exact (limit.π A n).comm i j
  · intro A B f
    apply HomologicalComplex.hom_ext
    intro i
    exact (preservesLimitNatIso (J := C) (eval V upZ i)).hom.naturality f

private theorem sw339_32_sections (A B : HyperModel EtJ (chartRule X)) :
    ∃ f : A.val ⟶ B.val, IsIso (sectionsMap f) ∧ ∀ U,
      Q.map (A.unit.app U) ≫ Q.map (f.app U) = Q.map (B.unit.app U) := by
  obtain ⟨f, hf, h⟩ := sw339_32_models A B
  let V := X.obj.AffineEtaleᵒᵖ ⥤ ModH
  let P := presheafComplex (J := X.obj.AffineEtaleᵒᵖ) (V := ModH) upZ
  have : (lim : V ⥤ ModH).Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨f, ?_, fun U => ?_⟩
  · apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight sw339_32_limIso Q) f).mpr
    apply (NatIso.isIso_map_iff (quotientCompQhIso ModH)
      ((lim.mapHomologicalComplex upZ).map (P.map f))).mp
    exact Qh.map_isIso ((lim.mapHomotopyCategory upZ).map
      ((HomotopyCategory.quotient V upZ).map (P.map f)))
  · let ev := (evaluation X.obj.AffineEtaleᵒᵖ ModH).obj U
    have he := congrArg (ev.mapHomotopyCategory upZ).map h
    have he' : (HomotopyCategory.quotient ModH upZ).map (A.unit.app U ≫ f.app U) =
        (HomotopyCategory.quotient ModH upZ).map (B.unit.app U) := he
    rw [← Functor.map_comp, ← NatIso.naturality_1 (quotientCompQhIso ModH),
      ← NatIso.naturality_1 (quotientCompQhIso ModH) (B.unit.app U), Functor.comp_map,
      Functor.comp_map, he']

private theorem sw339_32_restrict_aux {C : Type*} [Category* C] {A B K L P Z : C}
    (a : A ⟶ K) (b : B ⟶ L) (u : P ≅ K) (v : P ≅ L) (c : P ⟶ Z)
    (f : A ⟶ B) (g : K ⟶ L) (h : f ≫ b = a ≫ g) (w : u.hom ≫ g = v.hom) :
    f ≫ b ≫ v.inv ≫ c = a ≫ u.inv ≫ c := by
  have hg : g ≫ v.inv = u.inv := by
    rw [← cancel_epi u.hom, ← Category.assoc, w, Iso.hom_inv_id, Iso.hom_inv_id]
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc g, hg]

private theorem sw339_32_restrict (A B : HyperModel EtJ (chartRule X))
    (f : A.val ⟶ B.val) (h : ∀ U, Q.map (A.unit.app U) ≫ Q.map (f.app U) = Q.map (B.unit.app U))
    (U : X.obj.AffineEtale) :
    fibreAtOne.map (sectionsMap f) ≫ restrictToForms B U = restrictToForms A U := by
  let F := DerivedCategory.Q ⋙ fibreAtOne
  refine sw339_32_restrict_aux (F.map (limit.π A.val (op U))) (F.map (limit.π B.val (op U)))
    (@asIso _ _ _ _ _ (isIso_fibre_unit A (op U))) (@asIso _ _ _ _ _ (isIso_fibre_unit B (op U)))
    (chartComparison.hom.app ((Descent.chartRings X).obj (op U))) (F.map (limMap f))
    (F.map (f.app (op U))) ?_ ?_
  · rw [← F.map_comp, ← F.map_comp, limMap_π]
  · exact (fibreAtOne.map_comp _ _).symm.trans (congrArg fibreAtOne.map (h (op U)))

private theorem sw339_32_chart {C B : Type*} [Category* C] [Category* B] (F : C ⥤ B)
    {X Y Z L W : C} {P T : B} (e : X ≅ Y) (k : Z ≅ Y) (d : F.obj Z ≅ P) (s : P ≅ F.obj L)
    (p : P ⟶ T) (b : F.obj W ≅ T) (r : X ⟶ W) (t : Y ⟶ W)
    {V : C} (a : L ⟶ V) (i : W ⟶ V)
    (he : e.hom ≫ t = r) (hd : d.hom ≫ p = F.map (k.hom ≫ t) ≫ b.hom)
    (hs : s.hom ≫ F.map a = p ≫ b.inv ≫ F.map i) :
    (F.mapIso (e ≪≫ k.symm) ≪≫ d ≪≫ s).hom ≫ F.map a = F.map (r ≫ i) := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hs,
    ← Category.assoc d.hom, hd, Category.assoc, Iso.hom_inv_id_assoc, Functor.mapIso_hom,
    ← Category.assoc, ← F.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, he, F.map_comp]

end ModelComparison

/-! ### The comparison for given models -/

section ModelFibres

variable {Y : SmSch} (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))

/-- Paper: Complete Theorem I.3.1.1.1 (proof), pp. 73–74. The same comparison with the étale
hypercohomology of `Ω^•_{X/ℤ}`, compatibly with the restriction to every affine étale chart. -/
theorem etale_deRham_etale
    (R : IntegralModel (Scheme.AffineEtale.topology Y.obj) (etaleForms Y)) :
    ∃ e : fibreAtOne.obj M.sections ≅ R.sections, ∀ U : Y.obj.AffineEtale,
      e.hom ≫ R.restrict U =
        restrictToForms M U ≫ DerivedCategory.Q.map (R.unit.app (op U)) := by
  obtain ⟨N, d, -, hd, -⟩ := etale_deRham_natural
  obtain ⟨T⟩ := exists_threeValues Y
  obtain ⟨f, hf, h⟩ := sw339_32_sections M T.et
  obtain ⟨s, hs⟩ := deRhamCohomology_etale R
  let e : fibreAtOne.obj M.sections ≅ fibreAtOne.obj T.et.sections :=
    fibreAtOne.mapIso (@asIso _ _ _ _ (sectionsMap f) hf)
  let k := fibreAtOne.mapIso (N.k Y T)
  let c := lift.mapIso (e ≪≫ k.symm) ≪≫ d.app (op Y) ≪≫ s
  refine sw339_32_descend R _ (restrictToForms M) c ?_
  intro U
  exact sw339_32_chart lift e k (d.app (op Y)) s (deRhamCohomology.map (chartMap Y U).op)
    (affineDeRham.app ((Descent.chartRings Y).obj (op U))) (restrictToForms M U)
    (restrictToForms T.et U) (R.restrict U) (DerivedCategory.Q.map (R.unit.app (op U)))
    (sw339_32_restrict M T.et f h U) (hd Y T U) (hs U)

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The second equivalence
`C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ ≃ RΓ_dR(X/ℤ)` in `D(ℤ)`, with the Zariski hypercohomology of `Ω^•_{X/ℤ}` on the right.
Its restriction to every affine open `U` is the comparison (I.3.1.1.2) on `U`. -/
theorem etale_deRham (R : IntegralModel (zariski Y) (zariskiForms Y)) :
    ∃ e : fibreAtOne.obj M.sections ≅ R.sections, ∀ U : AffOpens Y,
      e.hom ≫ R.restrict U =
        restrictToForms M ((openChart Y).obj U) ≫ DerivedCategory.Q.map (R.unit.app (op U)) := by
  obtain ⟨S⟩ := exists_etaleForms_model Y
  obtain ⟨e, he⟩ := etale_deRham_etale M S
  obtain ⟨s, hs⟩ := deRhamCohomology_etale S
  obtain ⟨z, hz⟩ := deRhamCohomology_zariski R
  let d := (lift.mapIso e ≪≫ s.symm) ≪≫ z
  refine sw339_32_descend R _ (fun U => restrictToForms M ((openChart Y).obj U)) d ?_
  intro U
  let V := (openChart Y).obj U
  have := isIso_etaleForms_unit S (op V)
  refine Eq.trans ?_ (lift.map_comp (restrictToForms M V)
    (DerivedCategory.Q.map (R.unit.app (op U)))).symm
  exact sw339_32_transfer (lift.mapIso e) s z (deRhamCohomology.map (chartMap Y V).op)
    (affineDeRham.inv.app ((Descent.chartRings Y).obj (op V))) (lift.map (restrictToForms M V))
    (lift.map (S.restrict V)) (lift.map (R.restrict U))
    (lift.map (DerivedCategory.Q.map (S.unit.app (op V))))
    (lift.map (DerivedCategory.Q.map (R.unit.app (op U))))
    (lift.map_isIso (DerivedCategory.Q.map (S.unit.app (op V))))
    ((lift.map_comp e.hom (S.restrict V)).symm.trans ((congrArg lift.map (he V)).trans
      (lift.map_comp (restrictToForms M V) (DerivedCategory.Q.map (S.unit.app (op V))))))
    (hs V) (hz U)

end ModelFibres

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1), and GB Corollary 6.2.4. The third
equivalence `RΓ_dR(X/ℤ) ≃ RΓ((X/ℤ)_cris, 𝒪_cris)` as an isomorphism of functors of the smooth scheme
`X`. Additional compatibility to prove, beyond GB Corollary 6.2.4, which does not state this square:
it is compatible with the maps to `RΓ(X, 𝒪_X)`, by projection to forms of degree zero and by
restriction to trivial thickenings. The same applies to the chosen bar models of the crystalline
side. -/
theorem deRham_crystalline_natural :
    ∃ c : deRhamCohomology ≅ crystallineCohomology,
      c.hom ≫ crystallineToFunctions = deRhamToFunctions := by
  exact crystalline_from_descent (smoothBar_descent deRham) crystallineBar_descent
    (smoothBar_descent (functions ⋙ CochainComplex.single₀ _)) affine_crystalline_square

/-- Paper: Complete Theorem I.3.1.1.1, p. 74, equation (I.3.1.1.2). On smooth algebras
`C_ℋ(A) ⊗ᴸ_ℋ ℤ ≃ Ω^•_{A/ℤ} ≃ RΓ((Spec A/ℤ)_cris, 𝒪_cris)`, naturally in `A` for all
homomorphisms, in particular for substitutions and étale restrictions. The second isomorphism is
compatible with the maps to `A`. -/
theorem chart_crystalline :
    ∃ c : forms ⋙ DerivedCategory.Q ⋙ lift ≅ smoothSpec.rightOp ⋙ crystallineCohomology,
      (∀ A : SmoothZ, c.hom.app A ≫ crystallineToFunctions.app (op (smoothSpec.obj (op A))) =
        affineDeRham.hom.app A ≫ deRhamToFunctions.app (op (smoothSpec.obj (op A)))) ∧
      Nonempty (habiroCohomologyComplex ⋙ DerivedCategory.Q ⋙ fibreAtOne ⋙ lift ≅
        smoothSpec.rightOp ⋙ crystallineCohomology) := by
  obtain ⟨c, hc⟩ := affine_crystalline_realize
  let e : forms ⋙ DerivedCategory.Q ⋙ lift ≅ smoothSpec.rightOp ⋙ crystallineCohomology :=
    affineDeRham ≪≫ c
  refine ⟨e, fun A => ?_, ⟨Functor.isoWhiskerRight chartComparison lift ≪≫ e⟩⟩
  exact (Category.assoc _ _ _).trans
    (congrArg (affineDeRham.hom.app A ≫ ·) (NatTrans.congr_app hc _))

/-- Paper: Complete Theorem I.3.1.1.1, pp. 73–74, equations (I.3.1.1.1) and (I.3.1.1.2). The crystalline
comparison. The three values of (I.2.3.1.3) are functors of the smooth scheme `X` whose natural maps
become isomorphisms after `⊗ᴸ_ℋ ℤ`, and there are isomorphisms of functors with values in `D(ℤ)`

`C_ℋ^ét(X) ⊗ᴸ_ℋ ℤ ≃ RΓ_dR(X/ℤ) ≃ RΓ((X/ℤ)_cris, 𝒪_cris)`.

The first is the comparison (I.3.1.1.2) on affine étale charts and on affine schemes, and the second is
compatible with the maps to `RΓ(X, 𝒪_X)`. -/
theorem crystallineComparison :
    ∃ (N : NaturalValues) (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology)
      (c : deRhamCohomology ≅ crystallineCohomology),
      N.Geometric ∧ IsIso (Functor.whiskerRight N.u fibreAtOne) ∧
      IsIso (Functor.whiskerRight N.v fibreAtOne) ∧
      N.ChartCompatible d ∧ N.AffineCompatible d ∧
      c.hom ≫ crystallineToFunctions = deRhamToFunctions := by
  obtain ⟨N, d, hg, hd, ha⟩ := etale_deRham_natural
  obtain ⟨c, hc⟩ := deRham_crystalline_natural
  exact ⟨N, d, c, hg, N.isIso_fibre_u, N.isIso_fibre_v, hd, ha, hc⟩

/-- Paper: Complete Theorem I.3.1.1.1, p. 73, equation (I.3.1.1.1). The theorem for one smooth scheme
and given models of its terms, in `D(ℤ)`: the cohomology of the `q`-crystalline site and the étale
value after `⊗ᴸ_ℋ ℤ`, the Zariski hypercohomology of `Ω^•_{X/ℤ}`, and the cohomology of `𝒪_cris` on the
crystalline site of `X` over `(ℤ, 0)`. The last term lives in the next universe. -/
theorem crystallineComparison_values {X : SmSch} (T : ThreeValues X)
    (R : IntegralModel (zariski X) (zariskiForms X)) :
    Nonempty (fibreAtOne.obj T.site.sections ≅ fibreAtOne.obj T.et.sections) ∧
    Nonempty (fibreAtOne.obj T.et.sections ≅ R.sections) ∧
    Nonempty (lift.obj R.sections ≅ DerivedCategory.Plus.ι.obj (crystallineModules X.obj)) := by
  obtain ⟨e, -⟩ := etale_deRham T.et R
  obtain ⟨d, -⟩ := deRhamCohomology_zariski R
  obtain ⟨c, -⟩ := deRham_crystalline_natural
  obtain ⟨s⟩ := crystallineCohomology_site X
  exact ⟨⟨fibreSiteEtale T⟩, ⟨e⟩, ⟨d.symm ≪≫ c.app (op X) ≪≫ s⟩⟩

/-! ### Witnesses -/

/-- The integral point `Spec ℤ`. -/
@[expose] def integralPoint : SmSch := smoothSpec.obj (op ⟨CommRingCat.of ℤ, smooth_int⟩)

private theorem i3111_not_isZero {V : Type*} [Category* V] [Abelian V] [HasDerivedCategory V]
    (K : CochainComplex V ℕ) (hK : ¬ K.ExactAt 0) :
    ¬ IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := fun hz => hK <| by
  have h1 : (K.extend ComplexShape.embeddingUpNat).ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((DerivedCategory.homologyFunctor V 0).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctorFactors V 0).app _).symm
  exact (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := 0) (j' := 0)
    rfl).mp h1

private theorem i3111_not_exactAt {R : Type*} [Ring R] (K : CochainComplex (ModuleCat R) ℕ)
    (x : K.X 0) (hx : K.d 0 1 x = 0) (h0 : x ≠ 0) : ¬ K.ExactAt 0 := fun h => by
  have hex := (HomologicalComplex.exactAt_iff' K 0 0 1 (by simp) (by simp)).mp h
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex x hx
  refine h0 (hy.symm.trans ?_)
  change (K.d 0 0) y = 0
  rw [K.shape 0 0 (by simp)]
  rfl

private theorem i3111_int_cocycle : ∃ x : (deRham.obj ⟨CommRingCat.of ℤ, smooth_int⟩).X 0,
    (deRham.obj ⟨CommRingCat.of ℤ, smooth_int⟩).d 0 1 x = 0 ∧ x ≠ 0 := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
  refine ⟨(exteriorPower.zeroEquiv A.obj (KaehlerDifferential ℤ A.obj)).symm 1, ?_, ?_⟩
  · have hs : Function.Surjective (algebraMap ℤ A.obj) := fun n => ⟨n, eq_intCast (algebraMap ℤ A.obj) n⟩
    have h₁ : Subsingleton (KaehlerDifferential ℤ A.obj) :=
      KaehlerDifferential.subsingleton_of_surjective ℤ A.obj hs
    have h₂ : Subsingleton (⋀[A.obj]^1 (KaehlerDifferential ℤ A.obj)) :=
      (exteriorPower.oneEquiv A.obj (KaehlerDifferential ℤ A.obj)).toEquiv.subsingleton
    exact h₂.elim _ _
  · intro h
    have h' := (LinearEquiv.map_eq_zero_iff _).mp h
    exact one_ne_zero (α := ℤ) h'

/-- Joint witness for Theorem I.3.1.1.1. On `Spec ℤ` all the models of the theorem exist together with the
natural comparisons, and each of its terms is nonzero. -/
theorem point_witness :
    ∃ (N : NaturalValues) (d : N.C ⋙ fibreAtOne ⋙ lift ≅ deRhamCohomology)
      (c : deRhamCohomology ≅ crystallineCohomology) (T : ThreeValues integralPoint)
      (R : IntegralModel (zariski integralPoint) (zariskiForms integralPoint)),
      N.Geometric ∧ N.ChartCompatible d ∧ N.AffineCompatible d ∧
      c.hom ≫ crystallineToFunctions = deRhamToFunctions ∧
      ¬ IsZero (fibreAtOne.obj T.site.sections) ∧
      ¬ IsZero (fibreAtOne.obj T.et.sections) ∧ ¬ IsZero R.sections ∧
      ¬ IsZero (crystallineCohomology.obj (op integralPoint)) ∧
      ¬ IsZero (DerivedCategory.Plus.ι.obj (crystallineModules integralPoint.obj)) := by
  let A : SmoothZ := ⟨CommRingCat.of ℤ, smooth_int⟩
  obtain ⟨x, hx, h0⟩ := i3111_int_cocycle
  obtain ⟨N, d, c, hg, -, -, hd, ha, hc⟩ := crystallineComparison
  obtain ⟨T⟩ := exists_threeValues integralPoint
  obtain ⟨R⟩ := exists_zariskiForms_model integralPoint
  obtain ⟨e, -⟩ := etale_deRham T.et R
  obtain ⟨s⟩ := crystallineCohomology_site integralPoint
  have h₁ : ¬ IsZero (DerivedCategory.Q.obj (forms.obj A)) :=
    i3111_not_isZero (deRham.obj A) (i3111_not_exactAt _ x hx h0)
  have h₂ : ¬ IsZero (lift.obj (DerivedCategory.Q.obj (forms.obj A))) := fun hz =>
    i3111_not_isZero ((liftModules.mapHomologicalComplex (.up ℕ)).obj (deRham.obj A))
      (i3111_not_exactAt _ (ULift.up x) (congrArg ULift.up hx)
        fun h => h0 (congrArg ULift.down h)) (hz.of_iso (liftIso.app (deRham.obj A)).symm)
  let α : fibreAtOne.obj T.site.sections ≅ DerivedCategory.Q.obj (forms.obj A) :=
    fibreAtOne.mapIso ((N.i integralPoint T).symm ≪≫ N.a integralPoint A (Iso.refl _)) ≪≫
      chartComparison.app A
  have h₃ : ¬ IsZero (deRhamCohomology.obj (op integralPoint)) := fun hz =>
    h₂ (hz.of_iso (affineDeRham.app A))
  have h₄ : ¬ IsZero (fibreAtOne.obj T.site.sections) := fun hz => h₁ (hz.of_iso α.symm)
  have h₅ : ¬ IsZero (fibreAtOne.obj T.et.sections) := fun hz =>
    h₄ (hz.of_iso (fibreSiteEtale T))
  have h₆ : ¬ IsZero (crystallineCohomology.obj (op integralPoint)) := fun hz =>
    h₃ (hz.of_iso (c.app (op integralPoint)))
  exact ⟨N, d, c, T, R, hg, hd, ha, hc, h₄, h₅, fun hz => h₅ (hz.of_iso e), h₆, fun hz => h₆ (hz.of_iso s)⟩

section LineWitnessHelpers

open KaehlerDifferential

/-- `x dx` is a cocycle of `Ω^•_{ℤ[x]/ℤ}` that is not a coboundary. -/
private theorem ucSwp_not_exactAt_one :
    ¬ (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ)).ExactAt 1 := fun h => by
  have hex := (HomologicalComplex.exactAt_iff' (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ))
    0 1 2 (by simp) (by simp)).mp h
  rw [ShortComplex.moduleCat_exact_iff] at hex
  let ω : (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ)).X 1 :=
    (Polynomial.X : (Polynomial ℤ)) • exteriorPower.ιMulti (Polynomial ℤ) 1 (fun _ => KaehlerDifferential.D ℤ (Polynomial ℤ) Polynomial.X)
  have hω : (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ)).d 1 2 ω = 0 := by
    have hx := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := ℤ) (B := (Polynomial ℤ)) 1
      (fun _ => Polynomial.X)
    refine hx.trans ?_
    exact (exteriorPower.ιMulti (Polynomial ℤ) 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  obtain ⟨z, hz⟩ := hex ω hω
  let e₀ := exteriorPower.zeroEquiv (Polynomial ℤ) (Ω[Polynomial ℤ⁄ℤ])
  have hz0 : z = e₀ z • exteriorPower.ιMulti (Polynomial ℤ) 0 (fun j : Fin 0 => KaehlerDifferential.D ℤ (Polynomial ℤ) (0 : (Polynomial ℤ))) := by
    apply e₀.injective
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  have hd : (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ)).d 0 1 z =
      exteriorPower.ιMulti (Polynomial ℤ) 1 (fun _ : Fin 1 => KaehlerDifferential.D ℤ (Polynomial ℤ) (e₀ z)) := by
    conv_lhs => rw [hz0]
    exact KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := ℤ) (B := (Polynomial ℤ)) 0 (fun _ => e₀ z)
  have hz' : (KaehlerDifferential.deRhamComplex ℤ (Polynomial ℤ)).d 0 1 z = ω := hz
  rw [hd] at hz'
  have h1 := congrArg (fun t => KaehlerDifferential.polynomialEquiv ℤ
    (exteriorPower.oneEquiv (Polynomial ℤ) (Ω[(Polynomial ℤ)⁄ℤ]) t)) hz'
  simp only [exteriorPower.oneEquiv_ιMulti, map_smul, KaehlerDifferential.polynomialEquiv_D,
    Polynomial.derivative_X, smul_eq_mul, mul_one, ω] at h1
  have h2 := congrArg (fun p => p.coeff 1) h1
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_X_one] at h2
  omega

/-- A complex non-exact at `n` has nonzero homology at `n` in the derived category. -/
private theorem ucSwp_not_isZero_homology {V : Type*} [Category* V] [Abelian V] [HasDerivedCategory V]
    (K : CochainComplex V ℕ) (n : ℕ) (hK : ¬ K.ExactAt n) :
    ¬ IsZero ((DerivedCategory.homologyFunctor V (n : ℤ)).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) := fun hz => hK <| by
  have h1 : (K.extend ComplexShape.embeddingUpNat).ExactAt (n : ℤ) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hz.of_iso ((DerivedCategory.homologyFunctorFactors V (n : ℤ)).app _).symm
  exact (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := n)
    (j' := (n : ℤ)) rfl).mp h1

end LineWitnessHelpers

/-- The comparison is not concentrated in degree zero and is integral: for `A = ℤ[x]` the first cohomology
of `C_ℋ(A) ⊗ᴸ_ℋ ℤ` is nonzero, since the form `x dx` is not exact. -/
theorem line_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ),
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (fibreAtOne.obj (DerivedCategory.Q.obj (habiroCohomologyComplex.obj A)))) := by
  let hS : Algebra.Smooth ℤ (Polynomial ℤ) := ⟨inferInstance, inferInstance⟩
  let A : smoothRings.FullSubcategory := ⟨CommRingCat.of (Polynomial ℤ), hS⟩
  refine ⟨A, RingEquiv.refl _, fun hz => ?_⟩
  have hz' := hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (chartComparison.app A).symm)
  exact ucSwp_not_isZero_homology (deRham.obj A) 1 ucSwp_not_exactAt_one hz'


end Masullo.Complete.UncompletedCrystalline
