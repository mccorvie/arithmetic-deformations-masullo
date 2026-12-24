module

public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Precision
public import Masullo.PartI.Chapter2.CrystallineSite.Cohomology
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SmallCharts
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Detection
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models_Imports

/-!
# Pullback along pairs of charts (Complete I.2.1.2.1, p. 56)

Totalize the simplicial replacement over all maps from smooth affines.
The resulting functor admits strict restriction maps even when the composite of
an étale chart with a scheme morphism is no longer étale.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher
  Masullo.ADII.Site.ChartLabels Masullo.Foundations Masullo.Complete.Crystals
  Masullo.Complete.Globalisation
attribute [local instance] HasDerivedCategory.standard
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex ModH ℤ)
local notation "D" => DerivedCategory ModH
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Wq" => RelativeAlgebra.weakEquivalences Habiro
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Aq" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro)
local notation "Sp" => Functor.rightOp (smoothRings.ι.op ⋙ Scheme.Spec)

open IAlgebra IAlgebra.Precision Descent.SmallCharts

section
local notation "F₀" => (equiv.leftOp.functor ⋙ Aq)
local notation "S₀" => Nonempty.some (resolution_exists Habiro)

/-- Contravariant algebra functor obtained by totalizing over smooth affines. -/
@[expose] def globalAlgebra : Scheme.{0}ᵒᵖ ⥤ CA :=
  Bar.bar Descent.SmallCharts.U F₀ ⋙ (S₀).S

private def augment : F₀ ⟶ Descent.SmallCharts.U.op ⋙ globalAlgebra :=
  Functor.whiskerLeft F₀ (S₀).η ≫ Functor.whiskerRight (Bar.augmentation Descent.SmallCharts.U F₀) (S₀).S

private theorem augment_weak (i : Cᵒᵖ) : (Wq) (augment.app i) := by
  change QuasiIso ((Ev).map ((S₀).η.app _ ≫ (S₀).S.map _))
  rw [(Ev).map_comp]
  exact quasiIso_comp _ _ (hφ := (S₀).weak_unit _)
    (hφ' := ((S₀).detect _).mpr (quasiIso_prefix Descent.SmallCharts.U F₀ i.unop Ev))

private def transport : equiv.leftOp.inverse ⋙ Descent.SmallCharts.U.op ⟶ Sp where
  app A := (specIso A).inv.op
  naturality _ _ f := by
    erw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (specIso_inv_naturality f).symm

/-- The comparison from the presentation algebra at a smooth affine. -/
def affineMap : Aq ⟶ Sp ⋙ globalAlgebra :=
  (Functor.isoWhiskerRight equiv.leftOp.counitIso.symm Aq).hom ≫
    Functor.whiskerLeft equiv.leftOp.inverse augment ≫
    Functor.whiskerRight transport globalAlgebra

/-- The affine comparison is a weak equivalence by the extra codegeneracy. -/
theorem affineMap_weak (A : SmoothZ) : (Wq) (affineMap.app A) := by
  change QuasiIso ((Ev).map ((Aq).map (equiv.leftOp.counitIso.inv.app A) ≫
    augment.app (equiv.leftOp.inverse.obj A) ≫ globalAlgebra.map (specIso A).inv.op))
  rw [(Ev).map_comp, (Ev).map_comp]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := augment_weak _))

end

section

/-- Restriction from a scheme to the spectra of all its affine étale charts. -/
@[expose] def restrict {C : Type*} [Category* C] (P : Scheme.{0}ᵒᵖ ⥤ C) (X : SmSch) :
    (Functor.const X.obj.AffineEtaleᵒᵖ).obj (P.obj (op X.obj)) ⟶
      Descent.chartRings X ⋙ Sp ⋙ P where
  app i := P.map i.unop.hom.op
  naturality i j f := by
    erw [Functor.const_obj_map, Category.id_comp, ← P.map_comp, ← op_comp]
    exact congrArg (fun g => P.map g.op) f.unop.w.symm

variable (P : Scheme.{0}ᵒᵖ ⥤ CA) (X : SmSch) (α : Aq ⟶ Sp ⋙ P)

/-- The projection to an affine algebra uses only the inverse of its own
comparison map in the localization. -/
@[expose] def projection (hα : ∀ A, (Wq) (α.app A)) (U : X.obj.AffineEtale) :
    (Wq).Q.obj (P.obj (op X.obj)) ⟶
      (Wq).Q.obj ((Aq).obj ((Descent.chartRings X).obj (op U))) :=
  (Wq).Q.map (P.map U.hom.op) ≫
    (@asIso _ _ _ _ _ ((Wq).Q_inverts _ (hα ((Descent.chartRings X).obj (op U))))).inv

/-- Projection onto a whole chart is invertible. -/
theorem projection_iso (hα : ∀ A, (Wq) (α.app A))
    (U : X.obj.AffineEtale) (h : IsIso U.hom) :
    IsIso (projection P X α hα U) := by
  have := (Wq).Q_inverts _ (hα ((Descent.chartRings X).obj (op U)))
  unfold projection
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ ((Wq).Q.map_isIso (P.map U.hom.op)) (Iso.isIso_inv _)

private theorem projection_comp (hα : ∀ A, (Wq) (α.app A)) (U : X.obj.AffineEtale) :
    projection P X α hα U ≫ (Wq).Q.map (α.app ((Descent.chartRings X).obj (op U))) =
      (Wq).Q.map (P.map U.hom.op) := by
  unfold projection
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete I.2.1.2.1, p. 56. Substitution for a pair of charts. -/
theorem projection_pair (hα : ∀ A, (Wq) (α.app A))
    (Y : SmSch) (g : Y ⟶ X) (U : X.obj.AffineEtale)
    (V : Y.obj.AffineEtale)
    (f : (Descent.chartRings X).obj (op U) ⟶ (Descent.chartRings Y).obj (op V))
    (hf : Spec.map f.hom ≫ U.hom = V.hom ≫ g.hom) :
    (Wq).Q.map (P.map g.hom.op) ≫ projection P Y α hα V =
      projection P X α hα U ≫ (Wq).Q.map ((Aq).map f) := by
  have := (Wq).Q_inverts _ (hα ((Descent.chartRings X).obj (op U)))
  have := (Wq).Q_inverts _ (hα ((Descent.chartRings Y).obj (op V)))
  apply (cancel_mono ((Wq).Q.map (α.app ((Descent.chartRings Y).obj (op V))))).mp
  erw [Category.assoc, projection_comp, Category.assoc, ← (Wq).Q.map_comp ((Aq).map f),
    α.naturality, (Wq).Q.map_comp (α.app _), ← Category.assoc, projection_comp,
    ← (Wq).Q.map_comp, ← (Wq).Q.map_comp]
  change (Wq).Q.map (P.map _ ≫ P.map _) =
    (Wq).Q.map (P.map _ ≫ P.map (Spec.map f.hom).op)
  erw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, hf]
  rfl

end
/-! ## Evaluation of the localized cone -/

section
open CategoryTheory Masullo.ADII.Higher IAlgebra Localization.Construction

variable {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)
local notation "B" => diagramEquivalences W J
local notation "d" => derivedConst W J

private theorem evaluate {P : C} {F G : J ⥤ C}
    (b : (Functor.const J).obj P ⟶ G) (a : F ⟶ G) (ha : (B) a)
    (c : (B).Q.obj ((Functor.const J).obj P) ⟶ (B).Q.obj F)
    (hc : c ≫ (B).Q.map a = (B).Q.map b) (u : J) :
    ∃ (E : (B).Localization ⥤ W.Localization)
      (h : (B).Q ⋙ E ≅ (evaluation J C).obj u ⋙ W.Q),
      W.Q.map (b.app u) ≫ (have := W.Q_inverts _ (ha u)
        inv (W.Q.map (a.app u))) =
        h.inv.app ((Functor.const J).obj P) ≫ E.map c ≫ h.hom.app F := by
  let R := (evaluation J C).obj u ⋙ W.Q
  let hr : (B).IsInvertedBy R := fun _ _ f hf => W.Q_inverts _ (hf u)
  let E := lift _ hr
  let h : (B).Q ⋙ E ≅ R := eqToIso (fac _ hr)
  have : IsIso (R.map a) := hr _ ha
  refine ⟨E, h, ?_⟩
  apply (cancel_mono (R.map a)).mp
  change (R.map b ≫ inv (R.map a)) ≫ R.map a = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc,
    ← h.hom.naturality, Functor.comp_map _ E, ← Category.assoc (E.map c), ← E.map_comp, hc]
  exact ((congrArg (h.inv.app _ ≫ ·) (h.hom.naturality b)).trans
    (Iso.inv_hom_id_app_assoc h _ _)).symm

/-- Transport a specified homotopy limit to a weakly equivalent diagram. -/
theorem transportCone {P : C} {F G : J ⥤ C}
    (b : (Functor.const J).obj P ⟶ G) (hb : IsHomotopyLimitCone W b)
    (a : F ⟶ G) (ha : (B) a) :
    IsHomotopyLimit W F P ∧
    ∃ c : (B).Q.obj ((Functor.const J).obj P) ⟶ (B).Q.obj F,
      (∀ T : C, Function.Bijective (fun f : W.Q.obj T ⟶ W.Q.obj P =>
        (d).map f ≫ eqToHom (Functor.congr_obj (fac _ (const_inverts W J)) P) ≫ c)) ∧
      ∀ u : J, ∃ (E : (B).Localization ⥤ W.Localization)
        (h : (B).Q ⋙ E ≅ (evaluation J C).obj u ⋙ W.Q),
        W.Q.map (b.app u) ≫ (have := W.Q_inverts _ (ha u)
          inv (W.Q.map (a.app u))) =
          h.inv.app ((Functor.const J).obj P) ≫ E.map c ≫ h.hom.app F := by
  have := (B).Q_inverts _ ha
  let c := (B).Q.map b ≫ inv ((B).Q.map a)
  have h (T : C) : Function.Bijective (fun f : W.Q.obj T ⟶ W.Q.obj P =>
      (d).map f ≫ eqToHom (Functor.congr_obj (fac _ (const_inverts W J)) P) ≫ c) := by
    simpa only [c, Function.comp_def, Iso.homToEquiv_apply, Iso.symm_hom,
      asIso_inv, Category.assoc] using!
      ((asIso ((B).Q.map a)).symm.homToEquiv.bijective.comp (hb T))
  exact ⟨⟨_, h⟩, c, h, evaluate W b a ha c (by unfold c; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩

end

/-! ## Injective models of the affine rule

Factor the comparison in complexes of presheaves, so that the same
factorization works at every chart. -/

section
variable {C : Type*} [Category.{0} C] [EssentiallySmall.{0} C]

private theorem unit_quasiIso {F : Cᵒᵖ ⥤ Cx} (M : HyperModel ⊥ F) (U : Cᵒᵖ) :
    QuasiIso (M.unit.app U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

open Replacement (asComplex)

private theorem kInjective {F : Cᵒᵖ ⥤ Cx}
    (M : HyperModel ⊥ F) : (asComplex.obj M.val).IsKInjective := by
  obtain ⟨b, hb⟩ := M.bounded
  exact Replacement.kInjective M.val b hb fun n =>
    (sheafBotEquivalence (C := C) ModH).functor.injective_obj_of_injective (M.injective n)

private theorem factor_model {F G H : Cᵒᵖ ⥤ Cx} (M : HyperModel ⊥ F)
    (a : G ⟶ H) (τ : G ⟶ M.val) (ha : ∀ i, QuasiIso (a.app i)) (hτ : ∀ i, QuasiIso (τ.app i)) :
    ∃ z : H ⟶ M.val, (∀ i, QuasiIso (z.app i)) ∧ ∀ i,
      DerivedCategory.Q.map (a.app i) ≫ DerivedCategory.Q.map (z.app i) =
        DerivedCategory.Q.map (τ.app i) := by
  have := kInjective M
  have : QuasiIso (asComplex.map a) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr ha
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (asComplex.map a) (asComplex.map τ)).1
  let z : H ⟶ M.val := HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f
  have he (i : Cᵒᵖ) : DerivedCategory.Q.map (a.app i) ≫ DerivedCategory.Q.map (z.app i) =
      DerivedCategory.Q.map (τ.app i) := by
    have e := DerivedCategory.Q_map_eq_of_homotopy ModH (((evaluation Cᵒᵖ ModH).obj i).mapHomotopy h)
    rw [Functor.map_comp, DerivedCategory.Q.map_comp] at e
    exact e
  refine ⟨z, ?_, he⟩
  intro i
  have := ha i
  rw [← quasiIso_iff_comp_left (a.app i), ← DerivedCategory.isIso_Q_map_iff_quasiIso,
    DerivedCategory.Q.map_comp, he]
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hτ i)
end

section

open Descent.SmallCharts Weighted IAlgebra.Precision
attribute [local instance] Replacement.complexProducts
local notation "S₀" => Nonempty.some (resolution_exists Habiro)
local notation "F₀" => (equiv.leftOp.functor ⋙ Aq)
local notation "U₀" => Descent.SmallCharts.U
local notation "Tot" => total (simplexChains Habiro)

/-- The additive replacement over all maps from smooth affines, evaluated
using the completed affine rule of (I.2.3.1.1). -/
@[expose] def allAffine : Scheme.{0}ᵒᵖ ⥤ Cx :=
  Descent.AffineBar.bar U₀ (equiv.leftOp.functor ⋙ habiroCohomologyComplex) ⋙ Tot

private def toAffine : (Aq) ⋙ Ev ⟶ habiroCohomologyComplex :=
  Functor.whiskerLeft (Hab.commonFunctor habiroData) (RelativeAlgebra.toAlternating Habiro) ≫
    habiroCohomologyComplexUnit

private theorem affine_weak (A : SmoothZ) : QuasiIso (toAffine.app A) :=
  quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro _)
    (hφ' := actual_unit A)

private def coefficients : F₀ ⋙ Ev ⟶ equiv.leftOp.functor ⋙ habiroCohomologyComplex :=
  Functor.whiskerLeft equiv.leftOp.functor toAffine

/-- Underlying additive comparison on every scheme, before any restriction
to the affine étale charts. -/
private def compare : globalAlgebra ⋙ Ev ⟶ allAffine where
  app Y := (S₀).compare.app ((Bar.bar U₀ F₀).obj Y) ≫
    (Tot).map (Replacement.changeCoeff U₀ coefficients Y.unop)
  naturality Y Z f := by
    have h := (S₀).compare.naturality ((Bar.bar U₀ F₀).map f)
    erw [← Category.assoc, h, Category.assoc, ← (Tot).map_comp,
      Replacement.changeCoeff_natural U₀ coefficients f.unop, (Tot).map_comp, Category.assoc]
    rfl

private theorem compare_weak (Y : Scheme.{0}ᵒᵖ) : QuasiIso (compare.app Y) :=
  quasiIso_comp _ _ (hφ := (S₀).weak_compare ((Bar.bar U₀ F₀).obj Y))
    (hφ' := Replacement.changeCoeff_weak U₀ coefficients (fun _ => affine_weak _) Y.unop)

end

/-! ## Zariski localization of the affine bar -/

section
local notation "U₀" => Descent.SmallCharts.U

private theorem exists_empty_chart : ∃ c : C, IsEmpty ((U₀).obj c) := by
  let Y : Scheme.{0} := ∅
  have he : IsEmpty Y := by infer_instance
  have h : IsOpenImmersion (specZIsTerminal.from Y) := isOpenImmersion_of_isEmpty _
  have hs : Smooth (specZIsTerminal.from Y) := inferInstance
  obtain ⟨c, ⟨e⟩⟩ := essImage_U_iff.mpr ⟨inferInstance, hs⟩
  exact ⟨c, ⟨fun x => he.false (e.hom x)⟩⟩

private theorem chartRightOre : GrothendieckTopology.RightOreCondition C := by
  intro X Y Z f g
  obtain ⟨c, hc⟩ := exists_empty_chart
  let t := isInitialOfIsEmpty (X := (U₀).obj c)
  refine ⟨c, (U₀).preimage (t.to ((U₀).obj Y)), (U₀).preimage (t.to ((U₀).obj Z)), ?_⟩
  apply (U₀).map_injective
  exact t.hom_ext _ _

private theorem open_refinement {A B T : C} (f : B ⟶ A) (g : T ⟶ A)
    (hg : IsOpenImmersion ((U₀).map g)) (x : (U₀).obj B) (y : (U₀).obj T)
    (hxy : (U₀).map f x = (U₀).map g y) :
    ∃ (E : C) (a : E ⟶ B) (b : E ⟶ T), a ≫ f = b ≫ g ∧
      IsOpenImmersion ((U₀).map a) ∧ x ∈ Set.range ((U₀).map a) := by
  obtain ⟨w, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  let p := pullback.fst ((U₀).map f) ((U₀).map g)
  have hp : IsOpenImmersion p := inferInstance
  have hs : Smooth (specZIsTerminal.from (pullback ((U₀).map f) ((U₀).map g))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (pullback ((U₀).map f) ((U₀).map g)))
      (p ≫ specZIsTerminal.from ((U₀).obj B))]
    infer_instance
  obtain ⟨E, j, hj, ⟨z, hz⟩⟩ := exists_openImmersion_chart hs w
  let a := (U₀).preimage (j ≫ p)
  let b := (U₀).preimage (j ≫ pullback.snd ((U₀).map f) ((U₀).map g))
  have ha : (U₀).map a = j ≫ p := (U₀).map_preimage _
  have hb : (U₀).map b = j ≫ pullback.snd ((U₀).map f) ((U₀).map g) := (U₀).map_preimage _
  refine ⟨E, a, b, ?_, ?_, z, ?_⟩
  · apply (U₀).map_injective
    rw [(U₀).map_comp, (U₀).map_comp, ha, hb, Category.assoc, Category.assoc, pullback.condition]
  · rw [ha]
    infer_instance
  · rw [ha, Scheme.Hom.comp_apply, hz]
    exact hx

/-- Paper: Complete I.2.3.2.1, p. 64. The variant of Zariski descent used for
the crystalline-site limit keeps the empty affine and requires a nonempty
covering family. -/
@[expose] def nonemptyZariski : GrothendieckTopology C where
  sieves A := {S | (∃ (B : C) (f : B ⟶ A), S f) ∧
    ∀ x : (U₀).obj A, ∃ (B : C) (f : B ⟶ A),
      S f ∧ IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f)}
  top_mem' A := by
    refine ⟨⟨A, 𝟙 A, trivial⟩, ?_⟩
    intro x
    refine ⟨A, 𝟙 A, trivial, ?_⟩
    rw [(U₀).map_id]
    exact ⟨inferInstance, x, rfl⟩
  pullback_stable' A B S f hS := by
    obtain ⟨T, g, hg⟩ := hS.1
    obtain ⟨E, a, b, h⟩ := chartRightOre f g
    refine ⟨⟨E, a, ?_⟩, ?_⟩
    · rw [Sieve.pullback_apply, h]
      exact S.downward_closed hg _
    · intro x
      obtain ⟨T, g, hg, hgo, y, hy⟩ := hS.2 ((U₀).map f x)
      obtain ⟨E, a, b, e, ha, hx⟩ := open_refinement f g hgo x y hy.symm
      exact ⟨E, a, by rw [Sieve.pullback_apply, e]; exact S.downward_closed hg _, ha, hx⟩
  transitive' A S hS R hR := by
    obtain ⟨B, f, hf⟩ := hS.1
    obtain ⟨E, g, hg⟩ := (hR hf).1
    refine ⟨⟨E, g ≫ f, hg⟩, ?_⟩
    intro x
    obtain ⟨B, f, hf, hfo, y, hy⟩ := hS.2 x
    obtain ⟨T, g, hg, hgo, z, hz⟩ := (hR hf).2 y
    refine ⟨T, g ≫ f, hg, ?_⟩
    rw [(U₀).map_comp]
    exact ⟨inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩

/-- A sieve covers if it contains an arrow and its open immersions cover the points. -/
theorem mem_nonemptyZariski {A : C} (S : Sieve A) :
    S ∈ nonemptyZariski A ↔
      (∃ (B : C) (f : B ⟶ A), S f) ∧
      (∀ x : (U₀).obj A, ∃ (B : C) (f : B ⟶ A),
        S f ∧ IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f)) := Iff.rfl

end

section
local notation "U₀" => Descent.SmallCharts.U

variable {J : Type*} [Category.{0} J] {Y : Scheme.{0}}
  {V : J ⥤ Scheme.{0}} (p : V ⟶ (Functor.const J).obj Y)
  {A : C} (f : (U₀).obj A ⟶ Y)
  {K : Type} [SmallCategory K] (d : K ⥤ J)
  (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V)

/-- The sieve of maps along which a diagram of factorizations admits a common refinement. -/
@[expose] def localConeSieve : Sieve A where
  arrows B b := ∃ (c : Cone d) (r : (U₀).obj B ⟶ V.obj c.pt),
    r ≫ p.app c.pt = (U₀).map b ≫ f ∧
    ∀ k, r ≫ V.map (c.π.app k) = (U₀).map b ≫ l.app k
  downward_closed := by
    intro B T b hb a
    obtain ⟨c, r, hr, hc⟩ := hb
    refine ⟨c, (U₀).map a ≫ r, ?_, fun k => ?_⟩
    · rw [Category.assoc, hr, (U₀).map_comp, Category.assoc]
    · rw [Category.assoc, hc, (U₀).map_comp, Category.assoc]
end

section
local notation "U₀" => Descent.SmallCharts.U

variable {J : Type*} [Category.{0} J] {Y : Scheme.{0}}
  {V : J ⥤ Scheme.{0}} (p : V ⟶ (Functor.const J).obj Y)

/-- Locally every finite diagram of lifts of a map from an affine chart
has a cone, including the empty diagram. -/
@[expose] def HasLocalCones : Prop :=
  ∀ (A : C) (f : (U₀).obj A ⟶ Y) (K : Type) [SmallCategory K] [FinCategory K]
    (d : K ⥤ J) (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V),
    (∀ k, l.app k ≫ p.app (d.obj k) = f) →
      localConeSieve p f d l ∈ nonemptyZariski A
end

section
local notation "U₀" => Descent.SmallCharts.U

variable (X : SmSch)
local notation "V[" X "]" => Functor.unop (Descent.chartRings X ⋙ Sp)
local notation "E[" X "]" => Scheme.AffineEtale.Spec (ObjectProperty.FullSubcategory.obj X)
local notation "F[" X "]" => Scheme.Etale.forget (ObjectProperty.FullSubcategory.obj X)

private def etaleAugmentation : V[X] ⟶ (Functor.const X.obj.AffineEtale).obj X.obj where
  app c := c.hom
  naturality _ _ g := by
    change Spec.map g.left.unop ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact ChartSite.EtaleChart.affineEtale_w g

variable {K : Type} [SmallCategory K] [FinCategory K] (d : K ⥤ X.obj.AffineEtale)
local notation "W[" X "," d "]" => limit (d ⋙ E[X])

private def coneLeg {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] (k : K) :
    (Scheme.AffineEtale.mk (j ≫ (W[X,d]).hom)) ⟶ d.obj k :=
  MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage (j ≫ (limit.π (d ⋙ E[X]) k).left)).op trivial (by
      refine (congrArg (· ≫ (d.obj k).hom) (Spec.map_preimage _)).trans ?_
      exact (Category.assoc _ _ _).trans
        (congrArg (j ≫ ·) (Over.w ((F[X]).map (limit.π (d ⋙ E[X]) k)))))

private def chartCone {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] : Cone d where
  pt := Scheme.AffineEtale.mk (j ≫ (W[X,d]).hom)
  π := {
    app := coneLeg X d j
    naturality := by
      intro i k a
      erw [Functor.const_obj_map, Category.id_comp]
      symm
      apply MorphismProperty.CostructuredArrow.Hom.ext
      apply Quiver.Hom.unop_inj
      apply Spec.map_injective
      have he : (coneLeg X d j i ≫ d.map a).left.unop =
          (d.map a).left.unop ≫ (coneLeg X d j i).left.unop := rfl
      erw [he, Spec.map_comp]
      dsimp only [coneLeg]
      erw [Spec.map_preimage, Spec.map_preimage, Category.assoc]
      exact congrArg (j ≫ ·) (congrArg (fun h => h.left) (limit.w (d ⋙ E[X]) a)) }

private theorem chartCone_map {R : CommRingCat.{0}} (j : Spec R ⟶ (W[X,d]).left) [Etale j] (k : K) :
    (V[X]).map ((chartCone X d j).π.app k) = j ≫ (limit.π (d ⋙ E[X]) k).left :=
  Spec.map_preimage _

variable {A : C} (f : (U₀).obj A ⟶ X.obj)
  (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V[X])

private def sourceCone
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) : Cone (d ⋙ E[X] ⋙ F[X]) where
  pt := Over.mk f
  π := {
    app k := Over.homMk (l.app k) (hl k)
    naturality := by
      intro i k a
      apply Over.OverMorphism.ext
      exact l.naturality a }

private def toLimit
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) : Over.mk f ⟶ (F[X]).obj (W[X,d]) :=
  (isLimitOfPreserves F[X] (limit.isLimit (d ⋙ E[X]))).lift (sourceCone X d f l hl)

private theorem toLimit_fac
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) (k : K) :
    (toLimit X d f l hl).left ≫ (limit.π (d ⋙ E[X]) k).left = l.app k :=
  congrArg Over.Hom.left ((isLimitOfPreserves F[X] (limit.isLimit (d ⋙ E[X]))).fac
    (sourceCone X d f l hl) k)

/-- A finite diagram of affine étale factorizations has a limit in the
étale category. Cover that limit by affine opens and pull back to the source
chart, retaining the empty affine to obtain a nonempty sieve. -/
private theorem covers_localCones (f : (U₀).obj A ⟶ X.obj)
    (l : (Functor.const K).obj ((U₀).obj A) ⟶ d ⋙ V[X])
    (hl : ∀ k, l.app k ≫ (etaleAugmentation X).app (d.obj k) = f) :
    localConeSieve (etaleAugmentation X) f d l ∈ nonemptyZariski A := by
  rw [mem_nonemptyZariski]
  let g : (U₀).obj A ⟶ (W[X,d]).left := (toLimit X d f l hl).left
  have hg : g ≫ (W[X,d]).hom = f := Over.w (toLimit X d f l hl)
  constructor
  · obtain ⟨B, hB⟩ := exists_empty_chart
    let t := isInitialOfIsEmpty (X := (U₀).obj B)
    let b := (U₀).preimage (t.to ((U₀).obj A))
    let j := (specPUnitIsInitial : IsInitial (Spec (.of PUnit))).to (W[X,d]).left
    have : IsOpenImmersion j := isOpenImmersion_of_isEmpty _
    refine ⟨B, b, chartCone X d j, t.to _, t.hom_ext _ _, fun k => t.hom_ext _ _⟩
  · intro x
    obtain ⟨R, j, hj, y, hy⟩ := (W[X,d]).left.exists_Spec_apply_eq (g x)
    let pull := pullback.fst g j
    have hp : IsOpenImmersion pull := inferInstance
    have hs : Smooth (specZIsTerminal.from (pullback g j)) := by
      rw [specZIsTerminal.hom_ext (specZIsTerminal.from (pullback g j))
        (pull ≫ specZIsTerminal.from ((U₀).obj A))]
      infer_instance
    obtain ⟨w, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    obtain ⟨B, k, hk, ⟨z, hz⟩⟩ := exists_openImmersion_chart hs w
    let b := (U₀).preimage (k ≫ pull)
    let r := k ≫ pullback.snd g j
    have hb : (U₀).map b = k ≫ pull := (U₀).map_preimage _
    have hrg : r ≫ j = (U₀).map b ≫ g := by
      erw [hb, Category.assoc, Category.assoc]
      exact congrArg (k ≫ ·) (pullback.condition (f := g) (g := j)).symm
    refine ⟨B, b, ⟨chartCone X d j, r, ?_, fun i => ?_⟩, ?_, z, ?_⟩
    · change r ≫ j ≫ (W[X,d]).hom = _
      erw [← Category.assoc, hrg, Category.assoc, hg]
    · erw [chartCone_map, ← Category.assoc, hrg, Category.assoc, toLimit_fac]
    · rw [hb]
      infer_instance
    · erw [hb, Scheme.Hom.comp_apply, hz]
      exact hx

/-- The local cone criterion holds for the affine étale chart diagram. -/
private theorem etale_hasLocalCones : HasLocalCones (etaleAugmentation X) :=
  fun _ f _ _ _ d l hl => covers_localCones X d f l hl

end

section
open Descent.AffineBar Weighted
attribute [local instance] Replacement.complexProducts
local notation "Δ" => SimplexCategory

variable {R : Type} [CommRing R]
variable {J : Type} [SmallCategory J] {Base : Type 1} [Category.{0} Base] (V : J ⥤ Base)
variable {F G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (τ : F ⟶ G)

/-- Objectwise quasi-isomorphisms of coefficients induce quasi-isomorphisms on the bar. -/
private theorem barMap_weak (hτ : ∀ j, QuasiIso (τ.app j)) (Y : Baseᵒᵖ) :
    QuasiIso ((total (simplexChains R)).map ((Descent.BarLinear.barMap V τ).app Y)) := by
  apply Weighted.quasiIso_total_map
  intro a
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} R) (I := Index V Y.unop a)
  exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ _)
    (Discrete.natTrans (F := Discrete.functor (coeff F))
      (G := Discrete.functor (coeff G)) (fun s => τ.app (op (s.as.chain.obj 0))))
    (fun _ => hτ _)

/-- Replicating a cone on chains is invariant under quasi-isomorphisms of both cones. -/
private theorem replicate_transfer {B B' : CochainComplex (ModuleCat.{0} R) ℤ}
    (g : (Functor.const Jᵒᵖ).obj B ⟶ F) (g' : (Functor.const Jᵒᵖ).obj B' ⟶ G)
    (f : B ⟶ B') (hf : QuasiIso f) (hτ : ∀ j, QuasiIso (τ.app j))
    (he : ∀ j, g.app j ≫ τ.app j = f ≫ g'.app j) (Y : Base) :
    QuasiIso ((total (simplexChains R)).map (Replacement.replicate V Y g)) ↔
      QuasiIso ((total (simplexChains R)).map (Replacement.replicate V Y g')) := by
  have h : Replacement.replicate V Y g ≫ (Descent.BarLinear.barMap V τ).app (op Y) =
      (Functor.const Δ).map f ≫ Replacement.replicate V Y g' := by
    refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
    erw [NatTrans.comp_app, Category.assoc, Descent.BarLinear.barMap_π]
    erw [NatTrans.comp_app, Category.assoc]
    dsimp only [Replacement.replicate, Descent.AffineBar.π, Functor.const_map_app]
    erw [Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    exact he _
  have hb := barMap_weak V τ hτ (op Y)
  have hc := Weighted.quasiIso_total_map (simplexChains R) ((Functor.const Δ).map f) (fun _ => hf)
  erw [← quasiIso_iff_comp_right _ _ (hφ' := hb), ← Functor.map_comp, h, Functor.map_comp,
    quasiIso_iff_comp_left _ _ (hφ := hc)]

end

section

/-- Transfer the chart restriction test along a pointwise quasi-isomorphism. -/
private theorem test_transfer (X : SmSch) {P Q : Scheme.{0}ᵒᵖ ⥤ Cx}
    (τ : P ⟶ Q) (hτ : ∀ Y, QuasiIso (τ.app Y)) :
    QuasiIso (Replacement.test (equivSmallModel.{0} X.obj.AffineEtale).symm.op (restrict P X)) ↔
      QuasiIso (Replacement.test (equivSmallModel.{0} X.obj.AffineEtale).symm.op (restrict Q X)) := by
  let e := (equivSmallModel.{0} X.obj.AffineEtale).symm.op
  exact replicate_transfer yoneda
    (Functor.whiskerLeft (e.functor ⋙ Descent.chartRings X ⋙ Sp) τ)
    (Functor.whiskerLeft e.functor (restrict P X))
    (Functor.whiskerLeft e.functor (restrict Q X)) (τ.app (op X.obj))
    (hτ _) (fun _ => hτ _) (fun i => τ.naturality ((e.functor.obj i).unop.hom.op)) _

end

/-! ### Restriction to the affine opens of each smooth chart -/

section OpenCharts
local notation "U₀" => Descent.SmallCharts.U
variable {Y : SmSch}

private def openSource (Y : SmSch) : AffOpens Y ⥤ C :=
  ((openChart Y).op ⋙ Descent.chartRings Y ⋙ equiv.leftOp.inverse).unop

private def openInclusion (A : AffOpens Y) :
    (U₀).obj ((openSource Y).obj A) ⟶ Y.obj :=
  (specIso ((Descent.chartRings Y).obj (op (openChartObj A)))).hom ≫ A.2.fromSpec

private theorem openInclusion_info (A : AffOpens Y) :
    IsOpenImmersion (openInclusion A) ∧ Set.range (openInclusion A) = (A.1 : Set Y.obj) := by
  have h {Z : Scheme.{0}} (e : Z ≅ Spec Γ(Y.obj, A.1)) :
      IsOpenImmersion (e.hom ≫ A.2.fromSpec) ∧
      Set.range (e.hom ≫ A.2.fromSpec) = (A.1 : Set Y.obj) := by
    have := A.2.isOpenImmersion_fromSpec
    exact ⟨inferInstance, congrArg (fun W : Y.obj.Opens => (W : Set Y.obj))
      ((Scheme.Hom.opensRange_comp_of_isIso e.hom A.2.fromSpec).trans A.2.opensRange_fromSpec)⟩
  exact h (specIso ((Descent.chartRings Y).obj (op (openChartObj A))))

private instance openInclusion_open (A : AffOpens Y) : IsOpenImmersion (openInclusion A) :=
  (openInclusion_info A).1

private theorem openInclusion_range (A : AffOpens Y) :
    Set.range (openInclusion A) = (A.1 : Set Y.obj) := (openInclusion_info A).2

private theorem openInclusion_comm {A B : AffOpens Y} (i : A ⟶ B) :
    (U₀).map ((openSource Y).map i) ≫ openInclusion B = openInclusion A := by
  unfold openInclusion
  erw [← Category.assoc, specIso_hom_naturality ((Descent.chartRings Y).map ((openChart Y).op.map i.op)),
    Category.assoc, openRes_fromSpec i]
  rfl

private instance openSource_open {A B : AffOpens Y} (i : A ⟶ B) :
    IsOpenImmersion ((U₀).map ((openSource Y).map i)) := by
  have : IsOpenImmersion ((U₀).map ((openSource Y).map i) ≫ openInclusion B) := by
    rw [openInclusion_comm]; infer_instance
  exact IsOpenImmersion.of_comp _ (openInclusion B)

private instance openSource_mono {A B : AffOpens Y} (i : A ⟶ B) : Mono ((openSource Y).map i) :=
  (U₀).mono_of_mono_map (f := (openSource Y).map i) inferInstance

private theorem openSource_ext {A : AffOpens Y} {T : C} {i j : T ⟶ (openSource Y).obj A}
    (h : (U₀).map i ≫ openInclusion A = (U₀).map j ≫ openInclusion A) : i = j :=
  (U₀).map_injective ((cancel_mono (openInclusion A)).mp h)

private theorem openLeg {A B : AffOpens Y} {T : C} (i : T ⟶ (openSource Y).obj A)
    (j : A ⟶ B) :
    (U₀).map (i ≫ (openSource Y).map j) ≫ openInclusion B = (U₀).map i ≫ openInclusion A := by
  rw [Functor.map_comp, Category.assoc, openInclusion_comm]

private theorem range_leg {A : AffOpens Y} {T : C} (i : T ⟶ (openSource Y).obj A) :
    Set.range ((U₀).map i ≫ openInclusion A) ⊆ (A.1 : Set Y.obj) := by
  rw [← openInclusion_range]
  rintro y ⟨x, rfl⟩
  exact ⟨(U₀).map i x, rfl⟩

private theorem openSource_pullback (s : Square (AffOpens Y))
    (hs : s.X₁.1 = s.X₂.1 ⊓ s.X₃.1) : (s.map (openSource Y)).IsPullback := by
  refine IsPullback.mk' (s.map (openSource Y)).fac (fun _ _ _ h _ => ?_) ?_
  · exact (cancel_mono ((openSource Y).map s.f₁₂)).mp h
  intro T i j h
  change T ⟶ (openSource Y).obj s.X₂ at i
  change T ⟶ (openSource Y).obj s.X₃ at j
  change i ≫ (openSource Y).map s.f₂₄ = j ≫ (openSource Y).map s.f₃₄ at h
  have he : (U₀).map i ≫ openInclusion s.X₂ = (U₀).map j ≫ openInclusion s.X₃ := by
    rw [← openLeg i s.f₂₄, ← openLeg j s.f₃₄, h]
  have hr : Set.range ((U₀).map i ≫ openInclusion s.X₂) ⊆ Set.range (openInclusion s.X₁) := by
    rw [openInclusion_range, hs]
    exact Set.subset_inter (range_leg i) (by rw [he]; exact range_leg j)
  let k := (U₀).preimage (IsOpenImmersion.lift _ _ hr)
  have hk : (U₀).map k ≫ openInclusion s.X₁ = (U₀).map i ≫ openInclusion s.X₂ :=
    (congrArg (· ≫ openInclusion s.X₁) ((U₀).map_preimage _)).trans
      (IsOpenImmersion.lift_fac _ _ hr)
  exact ⟨k, openSource_ext ((openLeg k s.f₁₂).trans hk),
    openSource_ext ((openLeg k s.f₁₃).trans (hk.trans he))⟩

private theorem in_openSource {A B : AffOpens Y} (i : A ⟶ B)
    (x : (U₀).obj ((openSource Y).obj B)) (h : openInclusion B x ∈ A.1) :
    x ∈ Set.range ((U₀).map ((openSource Y).map i)) := by
  obtain ⟨y, hy⟩ := (show openInclusion B x ∈ Set.range (openInclusion A) by
    rw [openInclusion_range]; exact h)
  refine ⟨y, (openInclusion B).isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, openInclusion_comm, hy]

private theorem openSource_cover (s : Square (AffOpens Y))
    (h : s.X₄.1 ≤ s.X₂.1 ⊔ s.X₃.1) :
    Sieve.ofTwoArrows ((openSource Y).map s.f₂₄) ((openSource Y).map s.f₃₄) ∈
      nonemptyZariski ((openSource Y).obj s.X₄) := by
  rw [mem_nonemptyZariski]
  refine ⟨⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left⟩, fun x => ?_⟩
  have hx : openInclusion s.X₄ x ∈ s.X₄.1 := by
    rw [← SetLike.mem_coe, ← openInclusion_range]; exact Set.mem_range_self _
  rcases (show openInclusion s.X₄ x ∈ s.X₂.1 ∨ openInclusion s.X₄ x ∈ s.X₃.1 from h hx) with l | r
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.left, openSource_open s.f₂₄, in_openSource s.f₂₄ x l⟩
  · exact ⟨_, _, Sieve.ofArrows_mk _ _ WalkingPair.right, openSource_open s.f₃₄, in_openSource s.f₃₄ x r⟩

private theorem openSource_lift {A : AffOpens Y} {S : Sieve ((openSource Y).obj A)}
    {T : C} (f : T ⟶ (openSource Y).obj A) (hf : S f)
    (ho : IsOpenImmersion ((U₀).map f)) :
    ∃ (B : AffOpens Y) (i : B ⟶ A), S ((openSource Y).map i) ∧
      (B.1 : Set Y.obj) = Set.range ((U₀).map f ≫ openInclusion A) := by
  let g := (U₀).map f ≫ openInclusion A
  let B : AffOpens Y := ⟨g.opensRange, isAffineOpen_opensRange g⟩
  let i : B ⟶ A := homOfLE (show B.1 ≤ A.1 from range_leg f)
  have eq : Set.range (openInclusion B) = Set.range g := openInclusion_range B
  let j := (U₀).preimage (IsOpenImmersion.lift g (openInclusion B) eq.subset)
  have hj : j ≫ f = (openSource Y).map i := by
    apply openSource_ext
    rw [openInclusion_comm, Functor.map_comp, Category.assoc]
    exact (congrArg (· ≫ g) ((U₀).map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨B, i, hj ▸ S.downward_closed hf j, rfl⟩

private instance openSource_cocontinuous (Y : SmSch) :
    (openSource Y).IsCocontinuous (OpenDescent.topology Y) nonemptyZariski where
  cover_lift := by
    intro A S hS
    rw [OpenDescent.mem_topology]
    obtain ⟨⟨T, f, hf⟩, h⟩ := (mem_nonemptyZariski _).mp hS
    constructor
    · let B : AffOpens Y := ⟨⊥, isAffineOpen_bot _⟩
      let i : B ⟶ A := homOfLE (show B.1 ≤ A.1 from bot_le)
      have he : IsEmpty ((U₀).obj ((openSource Y).obj B)) := by
        constructor
        intro x
        have hx : openInclusion B x ∈ (B.1 : Set Y.obj) := by
          rw [← openInclusion_range]; exact Set.mem_range_self x
        exact hx
      let t := isInitialOfIsEmpty (X := (U₀).obj ((openSource Y).obj B))
      let j := (U₀).preimage (t.to ((U₀).obj T))
      have e : (openSource Y).map i = j ≫ f := (U₀).map_injective (t.hom_ext _ _)
      refine ⟨B, i, ?_⟩
      change S ((openSource Y).map i)
      rw [e]
      exact S.downward_closed hf j
    · intro x hx
      obtain ⟨z, rfl⟩ := (show x ∈ Set.range (openInclusion A) by
        rw [openInclusion_range]; exact hx)
      obtain ⟨V, g, hg, ho, y, hy⟩ := h z
      obtain ⟨B, i, hi, hr⟩ := openSource_lift g hg ho
      refine ⟨B, i, hi, ?_⟩
      rw [← SetLike.mem_coe, hr]
      exact ⟨y, by rw [Scheme.Hom.comp_apply, hy]⟩

local notation "F₁" => (equiv.leftOp.functor ⋙ habiroCohomologyComplex)

private def openRuleIso (Y : SmSch) : openRule Y ≅ (openSource Y).op ⋙ F₁ :=
  Functor.isoWhiskerLeft ((openChart Y).op ⋙ Descent.chartRings Y)
    (Functor.isoWhiskerRight equiv.leftOp.counitIso.symm habiroCohomologyComplex)

private theorem openUnit_local (M : HyperModel nonemptyZariski F₁) (Y : SmSch) :
    IsLocalQuasiIso (OpenDescent.topology Y) ((openRuleIso Y).hom ≫
      Functor.whiskerLeft (openSource Y).op M.unit) := by
  intro n
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let a := Functor.whiskerRight M.unit H
  let J := OpenDescent.topology Y
  let u := openSource Y
  let : Presheaf.IsLocallyInjective nonemptyZariski a := (M.isLocal n).isLocallyInjective
  let : Presheaf.IsLocallySurjective nonemptyZariski a := (M.isLocal n).isLocallySurjective
  have h : J.W (Functor.whiskerLeft u.op a) := (J.W_iff_isLocallyBijective _).mpr
    ⟨Presheaf.isLocallyInjective_whisker J nonemptyZariski u a,
      Presheaf.isLocallySurjective_whisker J nonemptyZariski u a⟩
  rw [Functor.whiskerRight_comp]
  exact J.W.comp_mem _ _ (J.W.of_isIso (Functor.whiskerRight (openRuleIso Y).hom H)) h

private theorem openUnit (M : HyperModel nonemptyZariski F₁) (Y : SmSch) (W : AffOpens Y) :
    QuasiIso (M.unit.app (op ((openSource Y).obj W))) := by
  let G := (openSource Y).op ⋙ M.val
  have he (n : ℤ) ⦃A B : AffOpens Y⦄ (i : B ⟶ A) : Epi ((termPresheaf G n).map i.op) := by
    have hinj : Injective (termPresheaf M.val n) :=
      (sheafificationAdjunction nonemptyZariski ModH).map_injective _ (M.injective n)
    exact OpenDescent.injective_epi ((openSource Y).map i) _ hinj
  have hs (s : Square (AffOpens Y)) (h : OpenDescent.Pair s) (n : ℤ) :
      (s.op.map (termPresheaf G n)).IsPullback := by
    have : Mono (s.map (openSource Y)).f₂₄ := openSource_mono s.f₂₄
    have : Mono (s.map (openSource Y)).f₃₄ := openSource_mono s.f₃₄
    let d := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback
      (s.map (openSource Y)) (openSource_pullback s h.1) (openSource_cover s h.2)
    exact d.sheafCondition_of_sheaf ⟨termPresheaf M.val n, M.isSheaf n⟩
  obtain ⟨b, hb⟩ := M.bounded
  have h := OpenDescent.of_local (G := G) _ (openUnit_local M Y) he hs
    ⟨b, fun n hn A => hb n hn ((openSource Y).op.obj A)⟩ (op W)
  rw [NatTrans.comp_app, quasiIso_iff_comp_left] at h
  exact h

private theorem chartUnit (M : HyperModel nonemptyZariski F₁) (c : Cᵒᵖ) :
    QuasiIso (M.unit.app c) := by
  let Y : SmSch := ⟨(U₀).obj c.unop, smooth_U _⟩
  let W : AffOpens Y := ⟨⊤, isAffineOpen_top ((U₀).obj c.unop)⟩
  let e : (U₀).obj ((openSource Y).obj W) ⟶ (U₀).obj c.unop := openInclusion W
  have ho : IsOpenImmersion e := openInclusion_open W
  have : IsIso e := isIso_of_isOpenImmersion_of_opensRange_eq_top e
    (TopologicalSpace.Opens.ext (openInclusion_range W))
  let f := (U₀).preimageIso (asIso e)
  have h := openUnit M Y W
  rw [← quasiIso_iff_comp_right _ (M.val.map f.hom.op), ← M.unit.naturality]
  exact quasiIso_comp _ _ (hφ' := h)

end OpenCharts

section Neighbourhoods
local notation "U₀" => Descent.SmallCharts.U

/-- The usual neighbourhood filters detect open covers. On the empty
chart the identity still has to lift locally, detecting nonemptiness. -/
private theorem enoughPoints :
    (⊤ : ObjectProperty (GrothendieckTopology.Point.{0}
      nonemptyZariski)).IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro A S hs
  have h (x : (U₀).obj A) : ∃ (B : C) (f : B ⟶ A),
      S f ∧ IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f) := by
    refine Presentation.neighbourhood hs
      (fun _ f => IsOpenImmersion ((U₀).map f) ∧ x ∈ Set.range ((U₀).map f)) ?_ ?_ ?_ ?_
    · rw [(U₀).map_id]
      exact ⟨inferInstance, x, rfl⟩
    · rintro B f ⟨hf, _⟩
      exact (U₀).mono_of_mono_map (f := f) inferInstance
    · rintro B T f g ⟨hf, y, hy⟩ ⟨hg, z, hz⟩
      obtain ⟨E, a, b, e, ha, w, hw⟩ := open_refinement f g hg y z (hy.trans hz.symm)
      refine ⟨E, a, b, e, ?_⟩
      rw [(U₀).map_comp]
      exact ⟨inferInstance, w, by rw [Scheme.Hom.comp_apply, hw, hy]⟩
    · rintro B f ⟨hf, y, hy⟩ R hR
      obtain ⟨T, a, ha, ho, z, hz⟩ := ((mem_nonemptyZariski R).mp hR).2 y
      refine ⟨T, a, ha, ?_⟩
      rw [(U₀).map_comp]
      exact ⟨inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩
  refine (mem_nonemptyZariski S).mpr ⟨?_, h⟩
  cases isEmpty_or_nonempty ((U₀).obj A) with
  | inr he =>
    obtain ⟨B, f, hf, _⟩ := h he.some
    exact ⟨B, f, hf⟩
  | inl he =>
    have hm {B : C} (f : B ⟶ A) (_ : True) : Mono f := by
      have : IsEmpty ((U₀).obj B) := ⟨fun x => he.false ((U₀).map f x)⟩
      have : IsOpenImmersion ((U₀).map f) := isOpenImmersion_of_isEmpty _
      exact (U₀).mono_of_mono_map (f := f) inferInstance
    obtain ⟨B, f, hf, _⟩ := Presentation.neighbourhood hs (fun _ _ => True) trivial hm
      (fun f g _ _ => by
        obtain ⟨E, a, b, e⟩ := chartRightOre f g
        exact ⟨E, a, b, e, trivial⟩)
      (fun _ _ R hR => by
        obtain ⟨T, a, ha⟩ := ((mem_nonemptyZariski R).mp hR).1
        exact ⟨T, a, ha, trivial⟩)
    exact ⟨B, f, hf⟩

end Neighbourhoods

section Presentations
local notation "U₀" => Descent.SmallCharts.U
variable {I : Type} [SmallCategory I] {J : Type*} [Category.{0} J]
  {Y : Scheme.{0}} {q : I ⥤ C} {V : J ⥤ Scheme.{0}}

/-- Reindexing the presentation by an equivalent small category and
choosing representatives for its charts preserve the local cone property. -/
private theorem reindexLocal {F : I ⥤ Scheme.{0}} (e : I ≌ J) (i : F ≅ e.functor ⋙ V)
    (p : V ⟶ (Functor.const J).obj Y) (hp : HasLocalCones p) :
    HasLocalCones (V := F) (Y := Y) (i.hom ≫ Functor.whiskerLeft e.functor p) := by
  intro A f K _ _ d l hl
  let l' : (Functor.const K).obj ((U₀).obj A) ⟶ (d ⋙ e.functor) ⋙ V :=
    l ≫ Functor.whiskerLeft d i.hom
  have hl' (k : K) : l'.app k ≫ p.app ((d ⋙ e.functor).obj k) = f := by
    exact (Category.assoc _ _ _).trans (hl k)
  refine nonemptyZariski.superset_covering ?_ (hp A f K (d ⋙ e.functor) l' hl')
  intro B b hb
  obtain ⟨c, r, hr, hr'⟩ := hb
  let j := e.functor.objPreimage c.pt
  let w : e.functor.obj j ≅ c.pt := e.functor.objObjPreimageIso c.pt
  let t (k : K) : j ⟶ d.obj k := e.functor.preimage (w.hom ≫ c.π.app k)
  have ht (k : K) : e.functor.map (t k) = w.hom ≫ c.π.app k := e.functor.map_preimage _
  let c' : Cone d := {
    pt := j
    π := {
      app := t
      naturality := by
        intro k m u
        erw [Functor.const_obj_map, Category.id_comp]
        apply e.functor.map_injective
        rw [Functor.map_comp, ht, ht, Category.assoc]
        exact congrArg (w.hom ≫ ·) (c.w u).symm } }
  refine ⟨c', r ≫ V.map w.inv ≫ i.inv.app j, ?_, ?_⟩
  · have h : V.map w.inv ≫ p.app (e.functor.obj j) = p.app c.pt :=
      (p.naturality w.inv).trans (Category.comp_id _)
    change (r ≫ V.map w.inv ≫ i.inv.app j) ≫ i.hom.app j ≫ p.app (e.functor.obj j) = _
    rw [Category.assoc, Category.assoc, ← Category.assoc (i.inv.app j), i.inv_hom_id_app,
      Category.id_comp, h, hr]
  · intro k
    have h : i.inv.app j ≫ F.map (t k) =
        V.map (e.functor.map (t k)) ≫ i.inv.app (d.obj k) := (i.inv.naturality (t k)).symm
    have h' : V.map w.inv ≫ V.map (e.functor.map (t k)) = V.map (c.π.app k) := by
      rw [← V.map_comp, ht, w.inv_hom_id_assoc]
    have he : l'.app k ≫ i.inv.app (d.obj k) = l.app k := by
      change (l.app k ≫ i.hom.app (d.obj k)) ≫ i.inv.app (d.obj k) = _
      erw [Category.assoc, i.hom_inv_id_app, Category.comp_id]
    change (r ≫ V.map w.inv ≫ i.inv.app j) ≫ F.map (t k) = _
    rw [Category.assoc, Category.assoc, h, ← Category.assoc (V.map w.inv), h',
      ← Category.assoc, hr', Category.assoc, he]

/-- Use the three finite indexing shapes needed to glue sections and
to refine cospans and equalize parallel arrows in the fibres. -/
private theorem localShapes (p : q ⋙ U₀ ⟶ (Functor.const I).obj Y)
    (hp : HasLocalCones p) : Presentation.Local nonemptyZariski U₀ q p where
  cover {A} f := by
    let d : Discrete (Fin 0) ⥤ I := Discrete.functor (fun k => Fin.elim0 k)
    let l : (Functor.const _).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      Discrete.natTrans (fun k => Fin.elim0 k.as)
    refine ⟨_, hp A f _ d l (fun k => Fin.elim0 k.as), ?_⟩
    rintro B b ⟨c, r, hr, _⟩
    exact ⟨c.pt, (U₀).preimage r, by rw [(U₀).map_preimage]; exact hr⟩
  pair {A i j} f g h := by
    let d : Discrete Bool ⥤ I := Discrete.functor (fun x => if x then i else j)
    let l : (Functor.const _).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      Discrete.natTrans (by rintro ⟨_ | _⟩; exacts [(U₀).map g, (U₀).map f])
    have hl (k) : l.app k ≫ p.app (d.obj k) = (U₀).map f ≫ p.app i := by
      rcases k with ⟨_ | _⟩
      · exact h.symm
      · rfl
    refine ⟨_, hp A _ _ d l hl, ?_⟩
    rintro B b ⟨c, r, _, hc⟩
    refine ⟨c.pt, c.π.app ⟨true⟩, c.π.app ⟨false⟩, (U₀).preimage r, ?_, ?_⟩
    · apply (U₀).map_injective
      rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
      exact hc ⟨true⟩
    · apply (U₀).map_injective
      rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
      exact hc ⟨false⟩
  parallel {A i j} u v f h := by
    let d := parallelPair u v
    let l : (Functor.const WalkingParallelPair).obj ((U₀).obj A) ⟶ d ⋙ q ⋙ U₀ :=
      parallelPairHomMk ((U₀).map f) ((U₀).map (f ≫ q.map u))
        (by erw [Functor.const_obj_map, Category.id_comp, (U₀).map_comp]; rfl)
        (by erw [Functor.const_obj_map, Category.id_comp, h, (U₀).map_comp]; rfl)
    have hl (k) : l.app k ≫ p.app (d.obj k) = (U₀).map f ≫ p.app i := by
      cases k
      · rfl
      · change (U₀).map (f ≫ q.map u) ≫ p.app j = _
        have hu : (U₀).map (q.map u) ≫ p.app j = p.app i :=
          (p.naturality u).trans (Category.comp_id _)
        rw [(U₀).map_comp, Category.assoc, hu]
    refine ⟨_, hp A _ _ d l hl, ?_⟩
    rintro B b ⟨c, r, _, hc⟩
    refine ⟨c.pt, c.π.app .zero, (U₀).preimage r,
      (c.w WalkingParallelPairHom.left).trans (c.w WalkingParallelPairHom.right).symm, ?_⟩
    apply (U₀).map_injective
    rw [(U₀).map_comp, (U₀).map_comp, (U₀).map_preimage]
    exact hc .zero

end Presentations

section
open Weighted
attribute [local instance] Replacement.complexProducts
local notation "Tot" => total (simplexChains Habiro)
local notation "U₀" => Descent.SmallCharts.U
local notation "F" => (equiv.leftOp.functor ⋙ habiroCohomologyComplex)

/-- Paper: Complete I.2.3.2.1, p. 64, equation (I.2.3.2.2).
Reconstruction: the affine rule is local for nonempty Zariski covers on
all smooth affines. The principal-cover calculation is extended to
disconnected affines by retaining every intersection and the empty affine. -/
theorem affine_rule_nonemptyZariski (M : HyperModel nonemptyZariski F) (c : Cᵒᵖ) :
    QuasiIso (M.unit.app c) := by
  exact chartUnit M c

/-- Pullback along the structure maps of a diagram of smooth affines. -/
@[expose] def restrictCone {J : Type*} [Category.{0} J]
    {Y : Scheme.{0}} {V : Jᵒᵖ ⥤ Scheme.{0}ᵒᵖ}
    (p : V.unop ⟶ (Functor.const J).obj Y) (P : Scheme.{0}ᵒᵖ ⥤ Cx) :
    (Functor.const Jᵒᵖ).obj (P.obj (op Y)) ⟶ V ⋙ P where
  app j := P.map (p.app j.unop).op
  naturality i j f := by
    erw [Functor.const_obj_map, Category.id_comp, ← P.map_comp, ← op_comp]
    have h := p.naturality f.unop
    erw [Functor.const_obj_map, Category.comp_id] at h
    exact congrArg (fun q => P.map q.op) h.symm

/-- Paper: Complete I.2.1.2.1, p. 56, and I.2.3.1, p. 63.
Reconstruction: the restriction comparison for an injective sheaf complex
follows from the local existence of cones over finite diagrams of affine
factorizations. At each point the opposite category of lifts has exact
colimits, so restriction preserves injectives. Gluing identifies the
ordinary limit and the bar comparison computes its derived version. -/
theorem bar_descent_of_local_cones {J : Type*} [Category.{0} J] [EssentiallySmall.{0} J]
    {Y : Scheme.{0}} {V : Jᵒᵖ ⥤ Scheme.{0}ᵒᵖ}
    (p : V.unop ⟶ (Functor.const J).obj Y)
    (hV : ∀ j, (U₀).essImage (V.obj (op j)).unop)
    (hlocal : HasLocalCones p) (G : Cᵒᵖ ⥤ Cx)
    (hG : ∀ n, Presheaf.IsSheaf nonemptyZariski (termPresheaf G n))
    (hi : ∀ n, Injective (⟨termPresheaf G n, hG n⟩ : Sheaf nonemptyZariski ModH))
    (hb : ∃ b : ℤ, ∀ n < b, ∀ c, IsZero ((G.obj c).X n)) :
    QuasiIso (Replacement.test (equivSmallModel.{0} J).symm.op
      (restrictCone p (Descent.AffineBar.bar U₀ G ⋙ Tot))) := by
  let e := (equivSmallModel.{0} J).symm
  let W := e.functor ⋙ V.unop
  have hW (k) : (U₀).essImage (W.obj k) := hV _
  let q := Functor.essImage.liftFunctor W U₀ hW
  let i : q ⋙ U₀ ≅ W := Functor.essImage.liftFunctorCompIso W U₀ hW
  let p' : q ⋙ U₀ ⟶ (Functor.const _).obj Y := i.hom ≫ Functor.whiskerLeft e.functor p
  have hp' : HasLocalCones p' := reindexLocal e i p hlocal
  obtain ⟨s, a, d, hs, ha, hd, he⟩ := Presentation.comparison U₀
    (localShapes p' hp') enoughPoints G hG hi hb
  let P := Descent.AffineBar.bar U₀ G ⋙ Tot
  let t : q.op ⋙ (U₀).op ⋙ P ≅ e.op.functor ⋙ V ⋙ P :=
    Functor.isoWhiskerRight (NatIso.op i).symm P
  let τ : q.op ⋙ G ⟶ e.op.functor ⋙ V ⋙ P := Functor.whiskerLeft q.op a ≫ t.hom
  let g := Functor.whiskerLeft e.op.functor (restrictCone p P)
  have hτ (k) : QuasiIso (τ.app k) :=
    quasiIso_comp _ (t.hom.app k) (hφ := ha (q.op.obj k))
  refine (replicate_transfer yoneda τ s.π g d hd hτ ?_ _).mp hs
  intro k
  change s.π.app k ≫ a.app (q.op.obj k) ≫ P.map (i.inv.app k.unop).op =
    d ≫ P.map (p.app (e.functor.obj k.unop)).op
  rw [← Category.assoc, he, Category.assoc]
  change d ≫ P.map (p'.app k.unop).op ≫ P.map (i.inv.app k.unop).op = _
  erw [← P.map_comp, ← op_comp, NatTrans.comp_app, i.inv_hom_id_app_assoc]
  rfl

/-- Paper: Complete I.2.1.2.1, p. 56, and I.2.3.1, p. 63.
For a bounded-below diagram of injective nonempty-Zariski sheaves the
extension by the affine bar computes the limit over the affine étale charts.
This is the geometric comparison, independent of the completed coefficient
complex and its principal-cover calculation. -/
theorem bar_descent_of_injective_sheaves (X : SmSch) (G : Cᵒᵖ ⥤ Cx)
    (hG : ∀ n, Presheaf.IsSheaf nonemptyZariski (termPresheaf G n))
    (hi : ∀ n, Injective (⟨termPresheaf G n, hG n⟩ : Sheaf nonemptyZariski ModH))
    (hb : ∃ b : ℤ, ∀ n < b, ∀ c, IsZero ((G.obj c).X n)) :
    QuasiIso (Replacement.test (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (restrict (Descent.AffineBar.bar U₀ G ⋙ Tot) X)) := by
  have hV (j : X.obj.AffineEtale) : (U₀).essImage ((Descent.chartRings X ⋙ Sp).obj (op j)).unop := by
    let A := (Descent.chartRings X).obj (op j)
    exact ⟨equiv.inverse.obj (op A), ⟨specIso A⟩⟩
  exact bar_descent_of_local_cones (etaleAugmentation X) hV (etale_hasLocalCones X) G hG hi hb

private theorem affine_rule_bounded :
    ∃ b : ℤ, ∀ n < b, ∀ c : Cᵒᵖ, IsZero (((F).obj c).X n) := by
  refine ⟨-1, fun n hn c => ?_⟩
  let A := equiv.leftOp.functor.obj c
  have h : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) := by
    simp only [habiroCohomologyComplex, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
    simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
      (((totalComplexFunctor habiroData).obj A).extend ComplexShape.embeddingUpNat) 0
  exact (habiroCohomologyComplex.obj A).isZero_of_isStrictlyGE (-1) n hn

end

section

variable (X : SmSch)

/-- The projection to each chart is replicated along every string in a
small model of the chart category. Take the map of simplex totals. -/
@[expose] def restrictionMap :=
  Replacement.test (equivSmallModel.{0} X.obj.AffineEtale).symm.op (restrict allAffine X)

/-- Paper: Complete I.2.1.2.1, p. 56, pullbacks by pairs of charts.
For a non-affine base the additive replacement over smooth affine sources
maps quasi-isomorphically to the replacement over affine étale charts.
The latter uses the same functor on each source, and both constructions
retain the empty affine. See also the principal-cover calculation on p. 64. -/
theorem nonaffine_descent (hX : ¬ IsAffine X.obj) :
    QuasiIso (restrictionMap X) := by
  let F := equiv.leftOp.functor ⋙ habiroCohomologyComplex
  obtain ⟨M⟩ := exists_hyperModel nonemptyZariski F affine_rule_bounded
  have := Replacement.complexProducts (R := Habiro)
  let τ := Functor.whiskerRight (Descent.BarLinear.barMap Descent.SmallCharts.U M.unit)
    (Weighted.total (Weighted.simplexChains Habiro))
  have hτ (Y : Scheme.{0}ᵒᵖ) : QuasiIso (τ.app Y) :=
    barMap_weak Descent.SmallCharts.U M.unit (affine_rule_nonemptyZariski M) Y
  exact (test_transfer X τ hτ).mpr
    (bar_descent_of_injective_sheaves X M.val M.isSheaf M.injective M.bounded)

private theorem test_iff :
    QuasiIso (Replacement.algebraTest (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (restrict globalAlgebra X)) ↔ QuasiIso (restrictionMap X) :=
  Replacement.test_iff _ _ (restrict allAffine X) (compare.app (op X.obj)) (compare_weak _)
    (Functor.whiskerLeft (Descent.chartRings X ⋙ Sp) compare) (fun _ => compare_weak _)
    (fun i => compare.naturality i.unop.hom.op)

private theorem terminal_ext {T : Scheme.{0}} {V U : T.AffineEtale} (hU : IsIso U.hom)
    (m m' : V ⟶ U) : m = m' := by
  have h : Spec.map m.left.unop = Spec.map m'.left.unop :=
    (cancel_mono U.hom).1 ((ChartSite.EtaleChart.affineEtale_w m).trans
      (ChartSite.EtaleChart.affineEtale_w m').symm)
  exact MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj (Spec.map_injective h))

/-- An affine étale `T`-scheme isomorphic to `T` is final. -/
private theorem terminal_of_iso {T : Scheme.{0}} (U : T.AffineEtale) (hU : IsIso U.hom) :
    Nonempty (IsTerminal U) := by
  have h (V : T.AffineEtale) : Nonempty (V ⟶ U) := by
    refine ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage (V.hom ≫ inv U.hom)).op
      trivial ?_⟩
    refine (congrArg (· ≫ U.hom) (Spec.map_preimage (V.hom ≫ inv U.hom))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (V.hom ≫ ·) (IsIso.inv_hom_id U.hom)).trans
      (Category.comp_id _))
  exact ⟨IsTerminal.ofUniqueHom (fun V => (h V).some)
    (fun V m => terminal_ext hU m _)⟩

end

section
variable (P : Scheme.{0}ᵒᵖ ⥤ CA) (X : SmSch)
local notation "G" => (Descent.chartRings X ⋙ Sp ⋙ P)

/-- The map on underlying complexes from the algebra cone to a model of sections. -/
private def toSections (M : HyperModel ⊥ (chartRule X)) (z : (G) ⋙ Ev ⟶ M.val) :
    (Ev).obj (P.obj (op X.obj)) ⟶ limit M.val :=
  limit.lift M.val ⟨_, Functor.whiskerRight (restrict P X) Ev ≫ z⟩

private theorem toSections_π (M : HyperModel ⊥ (chartRule X)) (z : (G) ⋙ Ev ⟶ M.val)
    (U : X.obj.AffineEtale) :
    toSections P X M z ≫ limit.π M.val (op U) =
      (Ev).map (P.map U.hom.op) ≫ z.app (op U) :=
  limit.lift_π _ _

private theorem sections_iff (M : HyperModel ⊥ (chartRule X)) (z : (G) ⋙ Ev ⟶ M.val)
    (hz : ∀ i, QuasiIso (z.app i)) :
    QuasiIso (Replacement.algebraTest (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (restrict P X)) ↔ QuasiIso (toSections P X M z) := by
  obtain ⟨b, hb⟩ := M.bounded
  exact Replacement.injective_iff (equivSmallModel.{0} X.obj.AffineEtale).symm.op
    (restrict P X) z hz b hb
    (fun n => (sheafBotEquivalence (C := X.obj.AffineEtale) ModH).functor.injective_obj_of_injective
      (M.injective n))
    _ (limit.isLimit M.val) _ (fun i => toSections_π P X M z i.unop)

variable (α : Aq ⟶ Sp ⋙ P)

/-- Paper: Complete I.2.1.2.1, p. 56. Lift the pointwise comparison with
the completed affine rule across the global affine augmentation. -/
private theorem model_map (hα : ∀ A, (Wq) (α.app A))
    (M : HyperModel ⊥ (chartRule X)) :
    ∃ z : (G) ⋙ Ev ⟶ M.val, (∀ i, QuasiIso (z.app i)) ∧ ∀ i, let A := (Descent.chartRings X).obj i
      DerivedCategory.Q.map ((Ev).map (α.app A)) ≫ DerivedCategory.Q.map (z.app i) =
        DerivedCategory.Q.map ((RelativeAlgebra.toAlternating Habiro).app
          ((Hab.commonFunctor habiroData).obj A)) ≫
        DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A) ≫
        DerivedCategory.Q.map (M.unit.app i) := by
  let a := Functor.whiskerRight (Functor.whiskerLeft (Descent.chartRings X) α) Ev
  let τ : (Descent.chartRings X ⋙ Aq) ⋙ Ev ⟶ M.val :=
    Functor.whiskerLeft (Descent.chartRings X) toAffine ≫ M.unit
  have hτ i : QuasiIso (τ.app i) :=
    quasiIso_comp _ _ (hφ := affine_weak _) (hφ' := unit_quasiIso M i)
  have ha i : QuasiIso (a.app i) := hα _
  obtain ⟨z, hz, he⟩ := factor_model M a τ ha hτ
  refine ⟨z, hz, fun i => (he i).trans ?_⟩
  erw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, Category.assoc]
  rfl

/-- Evaluation on relative chain algebras descends to the localization. -/
theorem forgetful :
    ∃ L : (Wq).Localization ⥤ D, Nonempty ((Wq).Q ⋙ L ≅ Ev ⋙ DerivedCategory.Q) := by
  let h : (Wq).IsInvertedBy (Ev ⋙ DerivedCategory.Q) := fun _ _ f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ ((Ev).map f)).mpr hf
  exact ⟨Localization.Construction.lift _ h,
    ⟨eqToIso (Localization.Construction.fac _ h)⟩⟩

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Compatibility at all charts follows
from the quasi-isomorphism on the limit, using the same factorization at each chart. -/
theorem sections_iso (hα : ∀ A, (Wq) (α.app A))
    {L : (Wq).Localization ⥤ D} (hL : (Wq).Q ⋙ L ≅ Ev ⋙ DerivedCategory.Q)
    (M : HyperModel ⊥ (chartRule X))
    (hd : QuasiIso (Replacement.algebraTest (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (restrict P X))) :
    ∃ e : L.obj ((Wq).Q.obj (P.obj (op X.obj))) ≅ M.sections,
      ∀ U : X.obj.AffineEtale, let A := (Descent.chartRings X).obj (op U)
        L.map (projection P X α hα U) ≫ hL.hom.app ((Aq).obj A) ≫
          DerivedCategory.Q.map ((RelativeAlgebra.toAlternating Habiro).app
            ((Hab.commonFunctor habiroData).obj A)) ≫
          DerivedCategory.Q.map (habiroCohomologyComplexUnit.app A) ≫
          DerivedCategory.Q.map (M.unit.app (op U)) =
        e.hom ≫ DerivedCategory.Q.map (limit.π M.val (op U)) := by
  obtain ⟨z, hz, he⟩ := model_map P X α hα M
  have ht := (sections_iff P X M z hz).mp hd
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ht
  refine ⟨hL.app _ ≪≫ @asIso _ _ _ _ _ hi, ?_⟩
  intro U
  let A := (Descent.chartRings X).obj (op U)
  have hn (B B' : CA) (f : B ⟶ B') :
      L.map ((Wq).Q.map f) ≫ hL.hom.app B' =
        hL.hom.app B ≫ DerivedCategory.Q.map ((Ev).map f) := hL.hom.naturality f
  have hp := projection_comp P X α hα U
  dsimp only [Iso.trans_hom, Iso.app_hom, asIso_hom]
  erw [← he (op U), ← Category.assoc (hL.hom.app _), ← hn _ _ (α.app A),
    ← Category.assoc, ← Category.assoc, ← L.map_comp, hp, hn, Category.assoc,
    Category.assoc, ← DerivedCategory.Q.map_comp (toSections P X M z), toSections_π,
    DerivedCategory.Q.map_comp]
  rfl

end
section
variable (X : SmSch)

/-- Paper: Complete I.2.1.2.1, p. 56. On an affine base, evaluation at the
identity chart proves the additive restriction statement. -/
theorem affine_descent [IsAffine X.obj] : QuasiIso (restrictionMap X) := by
  let U : X.obj.AffineEtale := .mk X.obj.isoSpec.inv
  have h : IsIso U.hom := Iso.isIso_inv X.obj.isoSpec
  obtain ⟨hU⟩ := terminal_of_iso U h
  exact Replacement.test_of_initial (equivSmallModel.{0} X.obj.AffineEtale).symm.op
    (restrict allAffine X) (initialOpOfTerminal hU) (allAffine.map_isIso U.hom.op)

/-- The additive restriction comparison gives the algebra test. -/
theorem chart_descent :
    QuasiIso (Replacement.algebraTest (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (restrict globalAlgebra X)) := by
  apply (test_iff X).mpr
  by_cases h : IsAffine X.obj
  · exact affine_descent X
  · exact nonaffine_descent X h

/-- The restrictions form a representing cone in the localization of diagrams. -/
theorem chart_limit : IAlgebra.IsHomotopyLimitCone (Wq) (restrict globalAlgebra X) :=
  Replacement.of_test _ _ (chart_descent X)

end

end Masullo.Complete.CrystallineSite.Comparison
