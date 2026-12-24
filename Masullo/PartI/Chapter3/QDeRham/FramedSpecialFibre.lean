module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.FlatSlots
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldColumn
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Vertical
public import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange
public import Masullo.PartI.Chapter3.QDeRham.TranslationExamples
import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre_Imports

/-!
# The framed comparison and its reduction at q = 1

Complete, Corollary I.3.2.4.2, p. 89. For an étale framing `g : S[t₁,…,t_d] → R` we
attach to `g` alone the comparison `e_g` between the h-completed Aomoto–Jackson complex
`q-Ω_{R,g}` and the common Taylor complex of the special fibre, and deduce the
equivalence with the derived Taylor completion of `C_ℋ(R₀)`. We then state the cocycle
identity and compute the fibre at `q = 1`.

* `Affine.frameEquiv` is `e_g`, characterized by every framed presentation of `g`.
* `Affine.habiroFrameEquiv` is (I.3.2.4.2) in `D(ℋ)`.
* `Affine.frameTransition` compares two framings. `frameTransition_comp` is the cocycle identity.
* `Affine.classicalComparison` is the comparison of Proposition I.1.7.2.1 built from its two
  printed arrows.
* `Affine.frameEquiv_reduction` computes `e_g` followed at `h = 0` by that comparison.

The equivalences are isomorphisms in ordinary derived categories. No multiplicative
structure is asserted.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits
open Masullo.ADII.Hab (habiroCohomology taylorCompletionFunctor taylorCompletionUnit
  IsTaylorCompletion taylor)
open Masullo.ADII.Hab.TaylorNatural (completedComparison)
open Masullo.ADII.Hab.TaylorBaseChange (restrictionIso toTaylor)
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Qz" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℤ) ⋙ DerivedCategory.Q
local notation "resD" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "baseChange" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars completedBaseAug) (ComplexShape.up ℕ)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

section Frame

variable {d d' d'' : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. An algebra with an étale framing is smooth
over `S`. The smoothness hypothesis of the corollary therefore follows from the framing. -/
theorem smooth_of_frame (E : EtaleFrame d R) : Algebra.Smooth S R := by
  have hp : (algebraMap S P[d]).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  have hg : E.g.toRingHom.Smooth := by
    let _ : Algebra P[d] R := E.g.toRingHom.toAlgebra
    have _ : Algebra.Etale P[d] R := E.etale
    exact RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth P[d] R)
  have hc := RingHom.Smooth.comp hp hg
  rw [← RingHom.smooth_algebraMap]
  have he : algebraMap S R = E.g.toRingHom.comp (algebraMap S P[d]) :=
    RingHom.ext fun s => (E.g.commutes s).symm
  rw [he]
  exact hc

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparison with the common Taylor
complex depends only on the framing: there is exactly one isomorphism inducing the
comparison of Theorem I.3.2.4.1 for every framed presentation extending `E`. Here
`φ` identifies the special fibre of `R` with the smooth ring `A`. -/
theorem exists_frameEquiv (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃! e : (Qh).obj ((H).obj E.L) ≅ (Qh).obj (cochains.obj A),
      ∀ (k : ℕ) (F : FramedPresentation d k R) (hF : F.toEtaleFrame = E),
        (framedEquiv F A φ).hom =
          eqToHom (congrArg (fun G : EtaleFrame d R => (Qh).obj ((H).obj G.L)) hF) ≫ e.hom := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  refine ⟨framedEquiv F A φ, fun k' G hG => framedEquiv_independent G F hG A φ, ?_⟩
  intro e he
  apply Iso.ext
  have := he k F rfl
  rw [eqToHom_refl, Category.id_comp] at this
  exact this.symm

private theorem cancel_unit {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y : C}
    (e : X ≅ Y) {U V W : D} (t : U ⟶ V) (a : V ⟶ W) (b : W ⟶ F.obj Y) (c : F.obj Y ⟶ W)
    (hbc : b ≫ c = 𝟙 W) :
    t ≫ (a ≫ b ≫ F.map e.inv) ≫ F.map e.hom ≫ c = t ≫ a := by
  rw [Category.assoc, Category.assoc, ← F.map_comp_assoc, e.inv_hom_id, F.map_id,
    Category.id_comp, hbc, Category.comp_id]

private theorem cancel_transition {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X X' Y : C} (e : X ≅ Y) (e' : X' ≅ Y) {V W : D} (a : V ⟶ W) (b : W ⟶ F.obj Y) :
    (a ≫ b ≫ F.map e.inv) ≫ F.map (e.hom ≫ e'.inv) = a ≫ b ≫ F.map e'.inv := by
  rw [Category.assoc, Category.assoc, ← F.map_comp, e.inv_hom_id_assoc]

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparison `e_g` of the framed
Aomoto–Jackson complex with the common Taylor complex. -/
def frameEquiv (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (Qh).obj ((H).obj E.L) ≅ (Qh).obj (cochains.obj A) :=
  (exists_frameEquiv E A φ).exists.choose

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparison `e_g` is the composite of
the zigzag (I.3.2.4.1) for any presentation extending the framing. -/
theorem frameEquiv_presentation {k : ℕ} (F : FramedPresentation d k R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) : (framedEquiv F A φ).hom = (frameEquiv F.toEtaleFrame A φ).hom := by
  have he := (exists_frameEquiv F.toEtaleFrame A φ).exists.choose_spec k F rfl
  rw [eqToHom_refl, Category.id_comp] at he
  exact he

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, (I.3.2.4.2). The equivalence between the
derived Taylor completion of `C_ℋ(A)` and the framed complex `q-Ω_{R,g}`.

Deviation: the printed equivalence is stated here for underlying complexes of ℋ-modules.
The framed complex is restricted along the Taylor map `ℋ → Ŝ`. -/
def habiroFrameEquiv (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (habiroCohomology ⋙ taylorCompletionFunctor).obj A ≅
      (resD).obj ((Qh).obj ((H).obj E.L)) :=
  completedComparison.app A ≪≫ restrictionIso.symm.app A ≪≫ (resD).mapIso (frameEquiv E A φ).symm

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The three factors of the equivalence. The
last one is the inverse of `e_g` with scalars restricted to ℋ. -/
theorem habiroFrameEquiv_hom (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (habiroFrameEquiv E A φ).hom =
      completedComparison.hom.app A ≫ restrictionIso.inv.app A ≫
        (resD).map (frameEquiv E A φ).inv := by rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. On `C_ℋ(A)` itself the equivalence is the
Taylor comparison of Proposition I.3.2.1.3 followed by the inverse of `e_g`. -/
theorem habiroFrameEquiv_unit (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    taylorCompletionUnit.app (habiroCohomology.obj A) ≫ (habiroFrameEquiv E A φ).hom ≫
        (resD).map (frameEquiv E A φ).hom ≫ restrictionIso.hom.app A =
      toTaylor.app A :=
  cancel_unit (resD) (frameEquiv E A φ) _ _ _ _ (restrictionIso.inv_hom_id_app A)

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, (I.3.2.4.2). The framed complex is the
derived limit of the tower `C_ℋ(A) ⊗ᴸ_ℋ ℋ/hˢ`.

Deviation: the tower is written with `ℋ/hˢ`, which is `S/hˢS` by Theorem I.1.4.2.1. -/
theorem frame_isTaylorCompletion (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    IsTaylorCompletion (habiroCohomology.obj A) ((resD).obj ((Qh).obj ((H).obj E.L))) := by
  exact Pretriangulated.IsDerivedLimit.of_isoObj (habiroFrameEquiv E A φ)
    (Masullo.ADII.Hab.isTaylorCompletion_obj (habiroCohomology.obj A))

section Transition

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparison between two framings with
the same special fibre, through the common Taylor complex. The two lifts may differ. -/
def frameTransition (E : EtaleFrame d R) (E' : EtaleFrame d' R') (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) :
    (Qh).obj ((H).obj E.L) ≅ (Qh).obj ((H).obj E'.L) :=
  frameEquiv E A φ ≪≫ (frameEquiv E' A φ').symm

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The transition is `e_g` followed by the
inverse of `e_{g'}`. -/
theorem frameTransition_def (E : EtaleFrame d R) (E' : EtaleFrame d' R') (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) :
    frameTransition E E' A φ φ' = frameEquiv E A φ ≪≫ (frameEquiv E' A φ').symm := by rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparison of a framing with itself is
the identity. -/
theorem frameTransition_self (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    frameTransition E E A φ φ = Iso.refl _ := by
  rw [frameTransition_def, Iso.self_symm_id]

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparisons between three framings
satisfy the cocycle identity. -/
theorem frameTransition_comp (E : EtaleFrame d R) (E' : EtaleFrame d' R')
    (E'' : EtaleFrame d'' R'') (A : SmoothZ) (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj)
    (φ'' : red(R'') ≃+* A.obj) :
    frameTransition E E' A φ φ' ≪≫ frameTransition E' E'' A φ' φ'' =
      frameTransition E E'' A φ φ'' := by
  apply Iso.ext
  simp only [frameTransition_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The comparisons between framings resulting
from (I.3.2.4.2) are the transitions with scalars restricted to ℋ. -/
theorem habiroFrameEquiv_transition (E : EtaleFrame d R) (E' : EtaleFrame d' R') (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) :
    (habiroFrameEquiv E A φ).inv ≫ (habiroFrameEquiv E' A φ').hom =
      (resD).map (frameTransition E E' A φ φ').hom :=
  (Iso.inv_comp_eq _).mpr (cancel_transition (resD) (frameEquiv E A φ) (frameEquiv E' A φ') _ _).symm

end Transition

end Frame

section ClassicalComparison

open ClassicalCech HomologicalComplex₂
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The total
complex of the double complex `W(A)` of (I.1.7.2.3). -/
@[expose] def classicalTotal : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  flatSlotConnections.vertical.bicomplex ⋙ totalFunctor (ModuleCat ℤ) upN upN upN

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The
evaluation (I.1.7.2.2) followed by the inclusion of `NV(A)` into the total complex. -/
def classicalFromCech : reduced ⟶ classicalTotal :=
  ClassicalCech.comparison ≫ fromRow (flatSlotConnections.oldInclude slotConnection_oldSlot)

/-- The first arrow of the classical comparison is the composite of the two natural maps
constructed in the proof of Proposition I.1.7.2.1. -/
theorem classicalFromCech_def : classicalFromCech =
    ClassicalCech.comparison ≫
      fromRow (flatSlotConnections.oldInclude slotConnection_oldSlot) := by rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The
augmentation (I.1.7.2.4) from the de Rham complex into the same total complex. -/
def classicalFromForms : deRham ⟶ classicalTotal :=
  fromColumn (D := flatSlotConnections.vertical.bicomplex) flatSlotConnections.vertical.augmentation

/-- The second arrow of the classical comparison is the augmentation by constant forms. -/
theorem classicalFromForms_def : classicalFromForms =
    fromColumn (D := flatSlotConnections.vertical.bicomplex)
      flatSlotConnections.vertical.augmentation := by rfl

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The arrow
from the reduced cochains is a quasi-isomorphism. -/
theorem quasiIso_classicalFromCech (A : SmoothZ) : QuasiIso (classicalFromCech.app A) := by
  obtain ⟨V, hι, hV⟩ := stage_comparisons A
  have hstage := quasiIso_reducedStage A V hι
  rw [← comparison_stage A V] at hV
  have hcomp : QuasiIso (ClassicalCech.comparison.app A) := (quasiIso_iff_comp_left
    ((baseChange).map (normalizeMap (colimit.ι (stages A) V)))
    (ClassicalCech.comparison.app A)).mp hV
  have hrow := fromRow_quasiIso (flatSlotConnections.oldInclude slotConnection_oldSlot)
    (fun B p => flatSlotConnections.oldInclude_quasiIso slotConnection_oldSlot B p
      (Column.fullInclude_quasiIso B p)) A
  exact quasiIso_comp (ClassicalCech.comparison.app A)
    ((fromRow (flatSlotConnections.oldInclude slotConnection_oldSlot)).app A)

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The arrow
from the de Rham complex is a quasi-isomorphism. -/
theorem quasiIso_classicalFromForms (A : SmoothZ) : QuasiIso (classicalFromForms.app A) := by
  exact flatSlotConnections.vertical.quasiIso
    (fun q B => rowAugmentation_quasiIso B (Vertical.forms B q)) A

/-- A quasi-isomorphism of nonnegative integral complexes is inverted in `D(ℤ)`. -/
theorem isIso_integral_map {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) : IsIso ((Qz).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff f _).mpr hf)

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, using Proposition I.1.7.2.1, p. 50. The
classical comparison in `D(ℤ)` between the reduction modulo `h` of the common Taylor complex
and the de Rham complex, from its two specified arrows. -/
def classicalComparison (A : SmoothZ) : (Qz).obj (reduced.obj A) ≅ (Qz).obj (deRham.obj A) :=
  have := isIso_integral_map _ (quasiIso_classicalFromCech A)
  have := isIso_integral_map _ (quasiIso_classicalFromForms A)
  asIso ((Qz).map (classicalFromCech.app A)) ≪≫ (asIso ((Qz).map (classicalFromForms.app A))).symm

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The classical comparison is determined by its
equality with the two arrows into the total complex. -/
theorem classicalComparison_fac (A : SmoothZ) :
    (classicalComparison A).hom ≫ (Qz).map (classicalFromForms.app A) =
      (Qz).map (classicalFromCech.app A) := by
  have := isIso_integral_map _ (quasiIso_classicalFromForms A)
  simp only [classicalComparison, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end ClassicalComparison

section Reduction

open CochainComplex.DerivedExtensionScalars

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Derived reduction modulo `h`, that is derived
extension of scalars along `Ŝ → ℤ`, `q ↦ 1`. -/
@[expose] def derivedAtOne :
    DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{0} ℤ) :=
  (totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The natural map from the derived fibre at
`q = 1` of a complex over `Ŝ` to its termwise reduction. -/
def derivedFibre : (Qh) ⋙ derivedAtOne ⟶ baseChange ⋙ Qz :=
  let e := ComplexShape.embeddingUpNat
  let E := ModuleCat.extendScalars completedBaseAug
  let α := Functor.whiskerLeft (e.extendFunctor (ModuleCat.{0} Sh))
    (totalDerivedExtensionScalars.{0,0,0} completedBaseAug).comparison
  let β : e.extendFunctor (ModuleCat.{0} Sh) ⋙ E.mapHomologicalComplex (.up ℤ) ⟶
      E.mapHomologicalComplex (.up ℕ) ⋙ e.extendFunctor (ModuleCat.{0} ℤ) :=
    { app := fun K => (HomologicalComplex.mapHomologicalComplexExtendIso E K e).inv
      naturality := fun _ _ f =>
        HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E _ f e }
  α ≫ Functor.whiskerRight β DerivedCategory.Q

/-- The map from the derived fibre is the comparison of derived with termwise extension of
scalars, followed by the interchange of termwise extension with extension by zero. -/
theorem derivedFibre_app (K : CochainComplex (ModuleCat.{0} Sh) ℕ) :
    derivedFibre.app K =
      (totalDerivedExtensionScalars.{0,0,0} completedBaseAug).comparison.app
          (K.extend ComplexShape.embeddingUpNat) ≫
        DerivedCategory.Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
          (ModuleCat.extendScalars completedBaseAug) K ComplexShape.embeddingUpNat).inv := by rfl

section ScalarReduction

open HomologicalComplex CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Pointwise

variable {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) (t : A)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj f)
local notation "extF" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation "resF" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)

/-- For a principal quotient, the adjunction unit is the cokernel of multiplication
by the generator. This also works with a specified target ring of the quotient. -/
private theorem unit_exact (hs : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    (M : ModuleCat.{0} A) :
    Function.Exact (fun x : M => t • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  let B := (ModuleCat.restrictScalars f).obj (ModuleCat.of T T)
  let a := (RingHom.quotientKerEquivOfSurjective hs).symm
  let b : B ≃ₗ[A] A ⧸ RingHom.ker f :=
    { a.toAddEquiv with
      map_smul' := fun r x => by
        let y : T := x
        change a (f r * y) = r • a y
        rw [map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, Algebra.smul_def]
        rfl }
  let q := TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker f)
  let e : ((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).obj M) ≃ₗ[A]
      M ⧸ (RingHom.ker f • (⊤ : Submodule A M)) :=
    (TensorProduct.congr b (LinearEquiv.refl A M)).trans q
  have he (x : M) : e ((η).app M x) = Submodule.Quotient.mk x := by
    let u : B := (1 : T)
    have hu : b u = 1 := map_one a
    change q (TensorProduct.congr b (LinearEquiv.refl A M) (u ⊗ₜ[A] x)) = _
    rw [TensorProduct.congr_tmul, hu, LinearEquiv.refl_apply]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker f) x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hk,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

/-- The quotient unit on complexes, after restricting scalars. -/
private def reductionUnit (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    K ⟶ (resF).obj ((extF).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem reduction_shortExact (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t}) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) t) :
    ∃ w : (t • 𝟙 K) ≫ reductionUnit f K = 0,
      (ShortComplex.mk (t • 𝟙 K) (reductionUnit f K) w).ShortExact := by
  have w : (t • 𝟙 K) ≫ reductionUnit f K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((unit_exact f t hs hk (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hsur⟩ := unit_exact f t hs hk (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hsur

/-- Compare the multiplication triangles of the two complexes over the source ring.
Restriction of scalars detects quasi-isomorphisms. -/
private theorem reduction_quasiIso (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t})
    {P K : CochainComplex (ModuleCat.{0} A) ℤ} (q : P ⟶ K) [QuasiIso q]
    (hP : ∀ i, IsSMulRegular (P.X i) t) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    QuasiIso ((extF).map q) := by
  obtain ⟨wP, sP⟩ := reduction_shortExact f t hs hk P hP
  obtain ⟨wK, sK⟩ := reduction_shortExact f t hs hk K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := q
      τ₂ := q
      τ₃ := (resF).map ((extF).map q)
      comm₁₂ := by
        change q ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ q
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (q.f i)).symm }
  have hq : IsIso (DerivedCategory.Q.map q) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hq hq)

/-- The canonical comparison with ordinary extension is invertible for a
surjection with a regular principal kernel acting regularly in each degree.
We adapt the resolution argument of §7.2 to the specified target ring. -/
private theorem comparison_of_regular (hs : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {t}) (ht : IsRegular t)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) t) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} f).comparison.app K) := by
  let D := totalDerivedExtensionScalars.{0,0,0} f
  obtain ⟨P, q, hP, hflat, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  have hreg (i : ℤ) : IsSMulRegular (P.X i) t :=
    let := hflat i
    Module.Flat.isSMulRegular_of_isRegular ht
  have hred := reduction_quasiIso f t hs hk q hreg hK
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral f).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hred
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    D.functor.map_isIso (DerivedCategory.Q.map q)
  have : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ D.comparison.app K) := by
    rw [D.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

end ScalarReduction

section FibreRegular

private theorem fsf_fiber :
    Function.Surjective completedBaseAug ∧
      RingHom.ker completedBaseAug = Ideal.span {algebraMap S Sh h} := by
  let I : Ideal S := Ideal.span {h}
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker : RingHom.ker ev = I := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact Polynomial.dvd_iff_isRoot.symm
  let L : (S ⧸ I) →+* ℤ := Ideal.Quotient.lift I ev
    (fun p hp => RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hL : Function.Injective L := by
    apply (RingHom.injective_iff_ker_eq_bot L).2
    ext u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    show ev p = 0 ↔ p ∈ I
    exact Iff.of_eq (congrArg (fun J : Ideal S => p ∈ J) hker)
  have haug : completedBaseAug = L.comp (AdicCompletion.evalOneₐ I).toRingHom := rfl
  rw [haug]
  constructor
  · refine fun z => ⟨algebraMap S Sh (Polynomial.C z), ?_⟩
    exact ((congrArg L ((AdicCompletion.evalOneₐ I).commutes (Polynomial.C z))).trans
      (Polynomial.eval_C (x := (1 : ℤ))))
  · rw [RingHom.ker_comp_of_injective _ hL,
      AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton h),
      Ideal.map_span, Set.image_singleton]
    rfl

private theorem fsf_param_regular : IsRegular (algebraMap S Sh h) := by
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  let : Module.Flat S Sh := AdicCompletion.flat_of_isNoetherian _
  have hm : IsSMulRegular Sh h := Module.Flat.isSMulRegular_of_isRegular hh
  have hm' : Function.Injective (algebraMap S Sh h * ·) := by
    simpa only [IsSMulRegular, Algebra.smul_def] using hm
  exact ⟨hm', fun x y hxy => hm' ((mul_comm _ x).trans (hxy.trans (mul_comm y _)))⟩

private theorem fsf_extend_regular {A : Type} [CommRing A] {t : A}
    (K : CochainComplex (ModuleCat.{0} A) ℕ) (hK : ∀ n, IsSMulRegular (K.X n) t) (n : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X n) t := by
  by_cases hn : ∃ i, ComplexShape.embeddingUpNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    let e := (K.extendXIso ComplexShape.embeddingUpNat hi).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK i)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ComplexShape.embeddingUpNat n (fun i h => hn ⟨i, h⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem fsf_isIso_derivedFibre (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hK : ∀ n, IsSMulRegular (K.X n) (algebraMap S Sh h)) : IsIso (derivedFibre.app K) := by
  have h1 : IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).comparison.app
      (K.extend ComplexShape.embeddingUpNat)) :=
    comparison_of_regular completedBaseAug (algebraMap S Sh h) fsf_fiber.1 fsf_fiber.2
      fsf_param_regular _ (fsf_extend_regular K hK)
  rw [derivedFibre_app]
  have h2 : IsIso (DerivedCategory.Q.map
      (HomologicalComplex.mapHomologicalComplexExtendIso
        (ModuleCat.extendScalars completedBaseAug) K ComplexShape.embeddingUpNat).inv) :=
    inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end FibreRegular

variable {d d' : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

section FrameTerms

private theorem fsf_frame_regular (E : EtaleFrame d R) (n : ℕ) :
    IsSMulRegular (((H).obj E.L).X n) (algebraMap S Sh h) := by
  classical
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  have : Algebra.Smooth S R := smooth_of_frame F.toEtaleFrame
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing S R
  have : Module.Flat S hat(R) := Module.Flat.trans S R _
  have : Module.Flat S ((Fin n ↪o Fin d) → hat(R)) := Module.Flat.trans S hat(R) _
  have hh : IsRegular (h : S) := (Polynomial.monic_X_sub_C 1).isRegular
  have hp : IsSMulRegular ((Fin n ↪o Fin d) → hat(R)) (h : S) :=
    Module.Flat.isSMulRegular_of_isRegular hh
  let e := LinearEquiv.ofBijective (AdicCompletion.of Ih ((Fin n ↪o Fin d) → hat(R)))
    (F.etale_terms_complete n)
  have key : IsSMulRegular (AdicCompletion Ih ((Fin n ↪o Fin d) → hat(R)))
      (algebraMap S Sh h) :=
    (isSMulRegular_algebraMap_iff Sh).mpr ((e.isSMulRegular_congr _).mp hp)
  exact key

end FrameTerms

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Termwise reduction of the common Taylor
complex computes its derived fibre, since `h` is regular on its terms. -/
theorem isIso_derivedFibre_cochains (A : SmoothZ) : IsIso (derivedFibre.app (cochains.obj A)) :=
  fsf_isIso_derivedFibre _ fun n _ _ hxy =>
    Subtype.ext (common_h_regular A n (congrArg Subtype.val hxy))

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Termwise reduction of the framed complex
computes its derived fibre, since `h` is regular on its terms. -/
theorem isIso_derivedFibre_frame (E : EtaleFrame d R) :
    IsIso (derivedFibre.app ((H).obj E.L)) :=
  fsf_isIso_derivedFibre _ (fsf_frame_regular E)

section FramedReductionConstruction

open KaehlerDifferential HomologicalComplex
open scoped TensorProduct
open Masullo.ADII.Scholze

local notation "E₀" => ModuleCat.extendScalars completedBaseAug
local notation "η₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj completedBaseAug)
local notation "I(" T ")" => Ideal.span {algebraMap S T h}
local notation "π" => AdicCompletion.evalOneₐ (I(R))

private theorem sw341_07_etale_quotient {B T : Type} [CommRing B] [CommRing T]
    (f : B →+* T) (hf : f.Etale) (I : Ideal B) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Etale := by
  let : Algebra B T := f.toAlgebra
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).symm
  have he : e.toRingHom.comp (algebraMap (B ⧸ I) ((B ⧸ I) ⊗[B] T)) =
      Ideal.quotientMap (I.map f) f Ideal.le_comap_map := by
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change e (Ideal.Quotient.mk I a ⊗ₜ[B] 1) = Ideal.Quotient.mk _ (f a)
    rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    change _ = 1 ⊗ₜ[B] algebraMap B T a
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq]
  rw [← he]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.isStableUnderBaseChange.tensorProduct (B ⧸ I) hf) (.of_bijective e.bijective)

private theorem sw341_07_chart (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ L : RelFrame 0 d ℤ A.obj, ∀ i, L.y (MvPolynomial.X i) = φ (π (E.t i)) := by
  let I : Ideal S := Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)}
  let J := I.map (MvPolynomial.C : S →+* P[d])
  let K := J.map E.g.toRingHom
  have hK : K = I(R) := by
    simp only [K, J, I, Ideal.map_span, Set.image_singleton, h, map_one]
    congr 2
    exact E.g.commutes _
  let e := (MvPolynomial.mapEquiv (Fin d)
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).symm.toRingEquiv).trans
      (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin d) I).toRingEquiv
  let q := Ideal.quotientMap K E.g.toRingHom (Ideal.le_comap_map : J ≤ _)
  let b := (Ideal.quotEquivOfEq hK).trans φ
  let u := b.toRingHom.comp (q.comp e.toRingHom)
  have hu : u.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective)
      (sw341_07_etale_quotient _ E.etale J)) (.of_bijective b.bijective)
  let e₀ := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)
  refine ⟨⟨⟨e₀.toAlgHom, .of_bijective e₀.bijective⟩, u.toIntAlgHom, hu⟩, fun i => ?_⟩
  have he : e (MvPolynomial.X i) = Ideal.Quotient.mk J (MvPolynomial.X i) := by
    change MvPolynomial.quotientEquivQuotientMvPolynomial I
      (MvPolynomial.map _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  change φ (Ideal.quotEquivOfEq hK (q (e (MvPolynomial.X i)))) = _
  rw [he, Ideal.quotientMap_mk, Ideal.quotEquivOfEq_mk]
  exact congrArg φ (AdicCompletion.evalOneₐ_of _ _).symm

private theorem sw341_07_coord (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (L : RelFrame 0 d ℤ A.obj) (ht : ∀ i, L.y (MvPolynomial.X i) = φ (π (E.t i)))
    (i : Fin d) (x : hat(R)) :
    L.differentialBasis.coord i (D ℤ A.obj (φ (π x))) = φ (π (E.partialOp i x)) := by
  obtain ⟨δ, hδ, hδt⟩ := E.reduced_partial i
  let f := φ.toAddMonoidHom.comp (δ.toLinearMap.toAddMonoidHom.comp φ.symm.toAddMonoidHom)
  let deriv : Derivation ℤ A.obj A.obj := Derivation.mk' f.toIntLinearMap (by
    intro a b
    change φ (δ (φ.symm (a * b))) = a * φ (δ (φ.symm b)) + b * φ (δ (φ.symm a))
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])
  have hc : L.differentialBasis.coord i = deriv.liftKaehlerDifferential := by
    apply L.differentialBasis.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, L.differentialBasis_apply,
      ht, Derivation.liftKaehlerDifferential_comp_D]
    change _ = φ (δ (φ.symm (φ (π (E.t j)))))
    rw [RingEquiv.symm_apply_apply, hδt]
    split_ifs <;> simp only [map_zero, map_one]
  rw [hc, Derivation.liftKaehlerDifferential_comp_D]
  change φ (δ (φ.symm (φ (π x)))) = _
  rw [RingEquiv.symm_apply_apply, hδ]

/-- Reduction generators, first inserted into the completed term and then extended to ℤ. -/
private def sw341_07_generator (E : EtaleFrame d R) (n : ℕ) :
    ((Fin n ↪o Fin d) → hat(R)) →ₗ[ℤ] ((baseChange).obj ((H).obj E.L)).X n :=
  (((η₀).app (((H).obj E.L).X n)).hom.toAddMonoidHom.comp
    (AdicCompletion.of Ih (E.L.X n)).toAddMonoidHom).toIntLinearMap

private theorem sw341_07_complete (E : EtaleFrame d R) (n : ℕ) :
    Function.Bijective (AdicCompletion.of Ih (E.L.X n)) := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  exact F.etale_terms_complete n

private theorem sw341_07_generator_surjective (E : EtaleFrame d R) (n : ℕ) :
    Function.Surjective (sw341_07_generator E n) :=
  (unit_exact _ _ fsf_fiber.1 fsf_fiber.2 (((H).obj E.L).X n)).2.comp
    (sw341_07_complete E n).surjective

private theorem sw341_07_coefficients (E : EtaleFrame d R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (n : ℕ) :
    ∃ e : ((baseChange).obj ((H).obj E.L)).X n ≃ₗ[ℤ] ((Fin n ↪o Fin d) → A.obj),
      ∀ x, e (sw341_07_generator E n x) = fun I => φ (π (x I)) := by
  classical
  let u := sw341_07_generator E n
  let v : ((Fin n ↪o Fin d) → hat(R)) →ₗ[ℤ] ((Fin n ↪o Fin d) → A.obj) :=
    LinearMap.pi fun I =>
      ((φ.toRingHom.comp (π).toRingHom).toIntAlgHom.toLinearMap).comp (LinearMap.proj I)
  have hv : Function.Surjective v := Function.Surjective.piMap fun _ =>
    φ.surjective.comp (AdicCompletion.evalOneₐ_surjective _)
  have hπ : RingHom.ker (π).toRingHom = I(hat(R)) := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
  have hvker (x : (Fin n ↪o Fin d) → hat(R)) : v x = 0 ↔ ∃ y : E.L.X n, h • y = x := by
    constructor
    · intro hx
      have hdiv (I : Fin n ↪o Fin d) : x I ∈ I(hat(R)) := by
        rw [← hπ, RingHom.mem_ker]
        exact φ.injective ((congrFun hx I).trans (map_zero φ).symm)
      choose y hy using fun I => Ideal.mem_span_singleton.mp (hdiv I)
      exact ⟨y, funext fun I => (Algebra.smul_def h (y I)).trans (hy I).symm⟩
    · rintro ⟨y, rfl⟩
      funext I
      change φ (π (h • y I)) = 0
      have hm : h • y I ∈ I(hat(R)) := by
        rw [Algebra.smul_def]
        exact Ideal.mem_span_singleton.mpr ⟨y I, rfl⟩
      rw [← hπ, RingHom.mem_ker] at hm
      exact (congrArg φ hm).trans (map_zero φ)
  have huker (x : (Fin n ↪o Fin d) → hat(R)) : u x = 0 ↔ ∃ y : E.L.X n, h • y = x := by
    let M := ((H).obj E.L).X n
    let a := AdicCompletion.of Ih (E.L.X n)
    have hsmul (y : E.L.X n) : (algebraMap S Sh h) • (a y : M) = a (h • y) := by
      rw [IsScalarTower.algebraMap_smul, map_smul]
    refine ((unit_exact _ _ fsf_fiber.1 fsf_fiber.2 M).1 (a (x : E.L.X n))).trans ?_
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := (sw341_07_complete E n).surjective z
      exact ⟨y, (sw341_07_complete E n).injective ((hsmul y).symm.trans hz)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨a y, hsmul y⟩
  have hker : LinearMap.ker u = LinearMap.ker v :=
    Submodule.ext fun x => (huker x).trans (hvker x).symm
  have hs : Function.Surjective u := sw341_07_generator_surjective E n
  let e := (u.quotKerEquivOfSurjective hs).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (v.quotKerEquivOfSurjective hv))
  refine ⟨e, fun x => ?_⟩
  change e (u x) = v x
  simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem sw341_07_generator_d (E : EtaleFrame d R) (n : ℕ)
    (x : (Fin n ↪o Fin d) → hat(R)) :
    ((baseChange).obj ((H).obj E.L)).d n (n+1) (sw341_07_generator E n x) =
      sw341_07_generator E (n+1) (jacksonDifferential E.partialOp n x) := by
  have hL : E.L.d n (n+1) = ModuleCat.ofHom (jacksonDifferential E.partialOp n) :=
    CochainComplex.of_d (fun p => ModuleCat.of S ((Fin p ↪o Fin d) → hat(R)))
      (fun p => ModuleCat.ofHom (jacksonDifferential E.partialOp p)) n
  let f := ((H).obj E.L).d n (n+1)
  have hf : f (AdicCompletion.of Ih (E.L.X n) x) =
      AdicCompletion.of Ih (E.L.X (n+1)) (jacksonDifferential E.partialOp n x) := by
    have hx : (E.L.d n (n+1)) x = jacksonDifferential E.partialOp n x :=
      congrArg (fun f : E.L.X n ⟶ E.L.X (n+1) => f x) hL
    exact (AdicCompletion.map_of Ih (E.L.d n (n+1)).hom (x : E.L.X n)).trans
      (congrArg (AdicCompletion.of Ih (E.L.X (n+1))) hx)
  exact (ConcreteCategory.congr_hom ((η₀).naturality f).symm
    (AdicCompletion.of Ih (E.L.X n) x)).trans (congrArg ((η₀).app _) hf)

private theorem sw341_07_reductionIso (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ r : (baseChange).obj ((H).obj E.L) ≅ deRham.obj A,
      ∀ (n : ℕ) (x : (Fin n ↪o Fin d) → hat(R)),
        (r.hom.f n (sw341_07_generator E n x) : ⋀[A.obj]^n (Ω[A.obj⁄ℤ])) =
          ∑ I : Fin n ↪o Fin d, φ (π (x I)) •
            exteriorPower.ιMulti A.obj n (fun i => D ℤ A.obj (φ (π (E.t (I i))))) := by
  classical
  obtain ⟨L, ht⟩ := sw341_07_chart E A φ
  choose e he using sw341_07_coefficients E A φ
  let b (n : ℕ) := (L.formsBasis n).equivFun
  let iso (n : ℕ) := ((e n).trans ((b n).symm.restrictScalars ℤ)).toModuleIso
  have eval (n : ℕ) (x : (Fin n ↪o Fin d) → hat(R)) :
      (iso n).hom (sw341_07_generator E n x) = (b n).symm (fun I => φ (π (x I))) :=
    congrArg (b n).symm (he n x)
  refine ⟨HomologicalComplex.Hom.isoOfComponents iso ?_, ?_⟩
  · intro n j hj
    obtain rfl : n + 1 = j := hj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := sw341_07_generator_surjective E n y
    change (deRhamComplex ℤ A.obj).d n (n+1) ((iso n).hom (sw341_07_generator E n x)) =
      (iso (n+1)).hom (((baseChange).obj ((H).obj E.L)).d n (n+1) (sw341_07_generator E n x))
    rw [sw341_07_generator_d, eval, eval, deRhamComplex_d]
    change deRhamDifferential n ((b n).symm _) = (b (n+1)).symm _
    rw [LinearEquiv.eq_symm_apply]
    funext J
    refine (L.deRhamDifferential_coord n J _).trans ?_
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    change _ • L.differentialBasis.coord (J j) (D ℤ A.obj (b n ((b n).symm _) _)) = _
    rw [LinearEquiv.apply_symm_apply, sw341_07_coord E A φ L ht]
  · intro n x
    change (iso n).hom (sw341_07_generator E n x) = _
    rw [eval, Module.Basis.equivFun_symm_apply]
    simp only [L.formsBasis_apply, ht]

end FramedReductionConstruction

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. At `q = 1` the framed complex maps to the de
Rham complex of the special fibre. The map sends the coefficient of `dt_I` to its value
modulo `h`, and `dt_i` to the differential of the value of `g(t_i)`. These formulas
determine it. -/
theorem exists_frameReduction (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃! r : (baseChange).obj ((H).obj E.L) ⟶ deRham.obj A,
      ∀ (n : ℕ) (x : (Fin n ↪o Fin d) → hat(R)),
        (r.f n ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app
            (((H).obj E.L).X n) (AdicCompletion.of Ih (E.L.X n) x)) :
              ⋀[A.obj]^n (KaehlerDifferential ℤ A.obj)) =
          ∑ I : Fin n ↪o Fin d, φ (AdicCompletion.evalOneₐ _ (x I)) •
            exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D ℤ A.obj
              (φ (AdicCompletion.evalOneₐ _ (E.t (I i))))) := by
  obtain ⟨r, hr⟩ := sw341_07_reductionIso E A φ
  refine ⟨r.hom, hr, fun f hf => ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := sw341_07_generator_surjective E n y
  exact (hf n x).trans (hr n x).symm

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The reduction at `q = 1` of the framed
complex onto the de Rham complex of the special fibre. -/
def frameReduction (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (baseChange).obj ((H).obj E.L) ⟶ deRham.obj A :=
  (exists_frameReduction E A φ).exists.choose

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The formula `dT_i ↦ dḡ(t_i)` with
coefficients evaluated in the special fibre. -/
theorem frameReduction_apply (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (n : ℕ) (x : (Fin n ↪o Fin d) → hat(R)) :
    ((frameReduction E A φ).f n ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app
        (((H).obj E.L).X n) (AdicCompletion.of Ih (E.L.X n) x)) :
          ⋀[A.obj]^n (KaehlerDifferential ℤ A.obj)) =
      ∑ I : Fin n ↪o Fin d, φ (AdicCompletion.evalOneₐ _ (x I)) •
        exteriorPower.ιMulti A.obj n (fun i => KaehlerDifferential.D ℤ A.obj
          (φ (AdicCompletion.evalOneₐ _ (E.t (I i))))) :=
  (exists_frameReduction E A φ).exists.choose_spec n x

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Étale coordinates identify the framed
complex at `q = 1` with the whole de Rham complex, not only up to homotopy. -/
theorem isIso_frameReduction (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    IsIso (frameReduction E A φ) := by
  obtain ⟨r, hr⟩ := sw341_07_reductionIso E A φ
  have he := (exists_frameReduction E A φ).unique (frameReduction_apply E A φ) hr
  rw [he]
  infer_instance

section DerivedComparison

-- The comparison into the classical total complex can be checked on the
-- two incoming maps. Invert the Čech arrow only after passing to the derived category.
private theorem fibre_compare {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ D) (G : D ⥤ E) (T : C ⥤ E) (β : L ⋙ G ⟶ T)
    {X Y Z U : C} (f : X ⟶ Y) (i : Z ⟶ Y) [IsIso (L.map i)] (l : Z ⟶ U)
    (m : L.obj Y ⟶ L.obj U) (hm : L.map i ≫ m = L.map l)
    {V W : E} (c : T.obj U ⟶ V) (r : T.obj X ⟶ W)
    (v : T.obj Y ⟶ V) (j : W ⟶ V) [Mono j]
    (e : T.obj U ⟶ W) (he : e ≫ j = c)
    (hi : T.map i ≫ v = T.map l ≫ c) (hf : T.map f ≫ v = r ≫ j) :
    G.map (L.map f ≫ m) ≫ β.app U ≫ e = β.app X ≫ r := by
  have hY : β.app Y ≫ v = G.map m ≫ β.app U ≫ c := by
    apply (cancel_epi (G.map (L.map i))).mp
    calc
      G.map (L.map i) ≫ β.app Y ≫ v =
          β.app Z ≫ T.map i ≫ v := (β.naturality_assoc i v)
      _ = β.app Z ≫ T.map l ≫ c := by rw [hi]
      _ = G.map (L.map l) ≫ β.app U ≫ c := (β.naturality_assoc l c).symm
      _ = G.map (L.map i) ≫ G.map m ≫ β.app U ≫ c := by
        rw [← G.map_comp_assoc, hm]
  apply (cancel_mono j).mp
  rw [Category.assoc, Category.assoc, he, G.map_comp, Category.assoc, ← hY, Category.assoc]
  exact (β.naturality_assoc f v).trans (congrArg (β.app X ≫ ·) hf)

variable {k : ℕ}

private theorem fibre_frame_of_evaluation (F : FramedPresentation d k R) (A : SmoothZ)
    (φ : red(R) ≃+* A.obj)
    (v : (baseChange).obj ((H).obj F.presentation.affineTotal) ⟶ classicalTotal.obj A)
    (hi : (baseChange).map ((H).map F.presentation.iota) ≫ v =
      (baseChange).map (lastArrow F.presentation A φ) ≫ classicalFromCech.app A)
    (hf : (baseChange).map ((H).map (F.comparison ≫ F.presentation.eta)) ≫ v =
      frameReduction F.toEtaleFrame A φ ≫ classicalFromForms.app A) :
    derivedAtOne.map (frameEquiv F.toEtaleFrame A φ).hom ≫ derivedFibre.app (cochains.obj A) ≫
        (classicalComparison A).hom =
      derivedFibre.app ((H).obj F.toEtaleFrame.L) ≫ (Qz).map (frameReduction F.toEtaleFrame A φ) := by
  let i := (H).map F.presentation.iota
  let f := (H).map (F.comparison ≫ F.presentation.eta)
  let l := lastArrow F.presentation A φ
  let c := classicalFromCech.app A
  let j := classicalFromForms.app A
  let r := frameReduction F.toEtaleFrame A φ
  obtain ⟨m, hm, he⟩ := framedEquiv_spec F A φ
  have iIso : IsIso ((Qh).map i) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff i _).mpr F.presentation.quasiIso_iota_completedBase)
  have jIso : IsIso ((Qz).map j) := isIso_integral_map _ (quasiIso_classicalFromForms A)
  have he' : (frameEquiv F.toEtaleFrame A φ).hom = (Qh).map f ≫ m := by
    rw [← frameEquiv_presentation, he, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rw [he']
  let T := (baseChange) ⋙ (Qz)
  have hi' : T.map i ≫ (Qz).map v = T.map l ≫ (Qz).map c :=
    ((Qz).map_comp ((baseChange).map i) v).symm.trans
      ((congrArg ((Qz).map) hi).trans ((Qz).map_comp ((baseChange).map l) c))
  have hf' : T.map f ≫ (Qz).map v = (Qz).map r ≫ (Qz).map j :=
    ((Qz).map_comp ((baseChange).map f) v).symm.trans
      ((congrArg ((Qz).map) hf).trans ((Qz).map_comp r j))
  exact fibre_compare (Qh) derivedAtOne T derivedFibre f i l m hm
    ((Qz).map c) ((Qz).map r) ((Qz).map v) ((Qz).map j)
    (classicalComparison A).hom (classicalComparison_fac A) hi' hf'

end DerivedComparison

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. The framed comparison agrees with the
classical comparison on reduction modulo `h`. On derived fibres `e_g` followed by the
comparison of Proposition I.1.7.2.1 is the reduction of the framed complex to
`Ω^•_{A/ℤ}`, so it is the identity of `Ω^•_{A/ℤ}` after that identification. -/
theorem frameEquiv_reduction (E : EtaleFrame d R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    derivedAtOne.map (frameEquiv E A φ).hom ≫ derivedFibre.app (cochains.obj A) ≫
        (classicalComparison A).hom =
      derivedFibre.app ((H).obj E.L) ≫ (Qz).map (frameReduction E A φ) := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  obtain ⟨v, hi, hf⟩ := exists_framedEvaluation F A φ (unit_exact _ _ fsf_fiber.1 fsf_fiber.2)
    (frameReduction F.toEtaleFrame A φ) (frameReduction_apply F.toEtaleFrame A φ)
  exact fibre_frame_of_evaluation F A φ v hi hf

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Modulo `h` the comparison between two
framings is the identity of `Ω^•_{A/ℤ}`, under the reductions of the two framed
complexes. -/
theorem frameTransition_reduction (E : EtaleFrame d R) (E' : EtaleFrame d' R') (A : SmoothZ)
    (φ : red(R) ≃+* A.obj) (φ' : red(R') ≃+* A.obj) :
    derivedAtOne.map (frameTransition E E' A φ φ').hom ≫ derivedFibre.app ((H).obj E'.L) ≫
        (Qz).map (frameReduction E' A φ') =
      derivedFibre.app ((H).obj E.L) ≫ (Qz).map (frameReduction E A φ) := by
  rw [← frameEquiv_reduction, ← frameEquiv_reduction, ← Category.assoc, ← Functor.map_comp,
    frameTransition_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem fsf_notZero_of_homology (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hK : ¬ IsZero (K.homology 0)) : ¬ IsZero ((Qh).obj K) := by
  intro hz
  have h3 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).obj
      (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat))) := Functor.map_isZero _ hz
  have h4 := h3.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _).symm
  exact hK (h4.of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat
    (j := (0 : ℕ)) (j' := (0 : ℤ)) rfl).symm)

private theorem fsf_notZero_of_baseChange (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    [IsIso (derivedFibre.app K)]
    (hK : ¬ IsZero (((baseChange).obj K).homology 0)) : ¬ IsZero ((Qh).obj K) := by
  intro hz
  have : derivedAtOne.Additive := (totalDerivedExtensionScalars.{0,0,0} completedBaseAug).additive
  have h1 : IsZero (derivedAtOne.obj ((Qh).obj K)) := Functor.map_isZero _ hz
  have h2 : IsZero ((Qz).obj ((baseChange).obj K)) :=
    h1.of_iso (asIso (derivedFibre.app K)).symm
  have h3 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (DerivedCategory.Q.obj (((baseChange).obj K).extend ComplexShape.embeddingUpNat))) :=
    Functor.map_isZero _ h2
  have h4 := h3.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) 0).app _).symm
  exact hK (h4.of_iso (((baseChange).obj K).extendHomologyIso ComplexShape.embeddingUpNat
    (j := (0 : ℕ)) (j' := (0 : ℤ)) rfl).symm)

private theorem fsf_homology_nonzero_of_cycle (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (x : K.X 0) (hx : x ≠ 0) (hcycle : K.d 0 1 x = 0) : ¬ IsZero (K.homology 0) := by
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton Sh (K.X 0) x)
  have ha : a ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa only [a, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hcycle
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  let z := K.liftCycles a 1 hnext ha
  intro hz
  have hz' : IsZero (K.cycles 0) := hz.of_iso (asIso (K.homologyπ 0))
  have hza : z ≫ K.iCycles 0 = a := K.liftCycles_i a 1 hnext ha
  have h0 : z = 0 := hz'.eq_of_tgt _ _
  rw [h0, zero_comp] at hza
  have ha₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hza.symm) (1 : Sh)
  exact hx (by
    simpa only [a, ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.toSpanSingleton_apply_one,
      LinearMap.zero_apply] using ha₁)


private theorem fsf_partial_one (E : EtaleFrame d R) (i : Fin d) : E.partialOp i 1 = 0 := by
  have h1 := E.partial_difference i 1
  have hs : E.shift i 1 = 1 := map_one _
  rw [hs, sub_self] at h1
  exact E.ht_regular i (h1.trans (mul_zero _).symm)

private theorem fsf_partial_t (E : EtaleFrame d R) (i : Fin d) : E.partialOp i (E.t i) = 1 := by
  have h1 := E.partial_difference i (E.t i)
  simp only [E.shift_t, ite_true] at h1
  apply E.ht_regular i
  beta_reduce
  have hh : algebraMap S hat(R) h = algebraMap S hat(R) Polynomial.X - 1 := by
    refine (congrArg (algebraMap S hat(R)) (show (h : S) = Polynomial.X - 1 from rfl)).trans ?_
    rw [map_sub, map_one]
  rw [h1, mul_one, hh]
  ring

private theorem fsf_frame_notZero (E : EtaleFrame d R) [Nontrivial hat(R)] :
    ¬ IsZero ((Qh).obj ((H).obj E.L)) := by
  obtain ⟨k, F, rfl⟩ := exists_framedPresentation (smooth_of_frame E) E
  apply fsf_notZero_of_homology
  let I0 : Fin 0 ↪o Fin d := OrderEmbedding.ofStrictMono (fun i => i.elim0) (fun a => a.elim0)
  let x₀ : (Fin 0 ↪o Fin d) → hat(R) := fun _ => 1
  have hx : x₀ ≠ 0 := fun hc => one_ne_zero (congrFun hc I0)
  have hL : F.L.d 0 1 = ModuleCat.ofHom (jacksonDifferential F.partialOp 0) :=
    CochainComplex.of_d (fun n => ModuleCat.of S ((Fin n ↪o Fin d) → hat(R)))
      (fun n => ModuleCat.ofHom (jacksonDifferential F.partialOp n)) 0
  have hjd : jacksonDifferential F.partialOp 0 x₀ = 0 := by
    funext J
    simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    change _ • F.partialOp (J j) 1 = 0
    rw [fsf_partial_one, smul_zero]
  refine fsf_homology_nonzero_of_cycle _ (AdicCompletion.of Ih (F.L.X 0) x₀) ?_ ?_
  · intro hz
    exact hx ((F.etale_terms_complete 0).1 (hz.trans (map_zero _).symm))
  · have hd : ((H).obj F.L).d 0 1 (AdicCompletion.of Ih (F.L.X 0) x₀) =
        AdicCompletion.of Ih (F.L.X 1) (F.L.d 0 1 x₀) := by
      simp only [Functor.mapHomologicalComplex_obj_d]
      exact AdicCompletion.map_of _ _ _
    rw [hd]
    change AdicCompletion.of Ih (F.L.X 1) ((F.L.d 0 1).hom x₀) = 0
    rw [hL]
    change AdicCompletion.of Ih (F.L.X 1) (jacksonDifferential F.partialOp 0 x₀) = 0
    rw [hjd]
    exact LinearMap.map_zero _


end Reduction

section Concrete

/-- coefficient evaluation `q ↦ 1` -/
private noncomputable def fsf_psi : P[1] →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom (1 : ℤ))) (fun _ => Polynomial.X)

private theorem fsf_psi_h : fsf_psi (algebraMap S P[1] h) = 0 := by
  have : (h : S) = Polynomial.X - 1 := rfl
  rw [MvPolynomial.algebraMap_eq, fsf_psi, MvPolynomial.eval₂Hom_C, this]
  simp

private theorem fsf_psi_X : fsf_psi (MvPolynomial.X 0) = Polynomial.X := by
  simp [fsf_psi]

private theorem fsf_X_not_mem : (MvPolynomial.X 0 : P[1]) ∉ Ideal.span {algebraMap S P[1] h} := by
  intro hm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
  have := congrArg fsf_psi hc
  rw [map_mul, fsf_psi_h, mul_zero, fsf_psi_X] at this
  exact Polynomial.X_ne_zero this.symm

private noncomputable def fsf_g1 : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 0 + 1 : P[1]))

private noncomputable def fsf_g1inv : P[1] →ₐ[S] P[1] :=
  MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 0 - 1 : P[1]))

private theorem fsf_g1_bijective : Function.Bijective fsf_g1 := by
  have h1 : fsf_g1inv.comp fsf_g1 = AlgHom.id S P[1] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [fsf_g1, fsf_g1inv, Subsingleton.elim i 0]
  have h2 : fsf_g1.comp fsf_g1inv = AlgHom.id S P[1] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [fsf_g1, fsf_g1inv, Subsingleton.elim i 0]
  have hl : Function.LeftInverse fsf_g1inv fsf_g1 := fun a => AlgHom.congr_fun h1 a
  exact ⟨hl.injective,
    fun b => ⟨fsf_g1inv b, AlgHom.congr_fun h2 b⟩⟩


private noncomputable def fsf_phi0 : red(P[1]) ≃+* Polynomial ℤ :=
  let hEq : Ideal.span {algebraMap S P[1] h} =
      Ideal.map (MvPolynomial.C : S →+* P[1]) (Ideal.span {h}) := by
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_eq]
  let hSp : Ideal.span ({h} : Set S) = Ideal.span ({Polynomial.X - Polynomial.C (1 : ℤ)} : Set S) := by
    have : (h : S) = Polynomial.X - Polynomial.C 1 := by simp only [h, map_one]
    rw [this]
  let eS : (S ⧸ Ideal.span {h}) ≃+* ℤ :=
    (Ideal.quotEquivOfEq hSp).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  ((Ideal.quotEquivOfEq hEq).trans
      (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 1) (Ideal.span {h})).symm.toRingEquiv).trans
    ((MvPolynomial.mapEquiv (Fin 1) eS).trans
      ((MvPolynomial.finSuccEquiv ℤ 0).toRingEquiv.trans
        (Polynomial.mapEquiv (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toRingEquiv)))

end Concrete

/-- Paper: Complete Corollary I.3.2.4.2, p. 89. Joint witness. The affine line over `S` has
the two different framings `t ↦ t` and `t ↦ t + 1`. Its common Taylor complex is nonzero,
the Jackson derivative of the first coordinate is nonzero, and the reduction at `q = 1`
sends the coordinate to a nonzero function on the special fibre. -/
theorem framedSpecialFibre_witness :
    ∃ (E E' : EtaleFrame 1 P[1]) (A : SmoothZ) (φ : red(P[1]) ≃+* A.obj),
      E.g (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      E'.g (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧ E.g ≠ E'.g ∧
      E.partialOp 0 (E.t 0) ≠ 0 ∧ φ (AdicCompletion.evalOneₐ _ (E.t 0)) ≠ 0 ∧
      ¬ IsZero ((Qh).obj (cochains.obj A)) ∧ ¬ IsZero ((Qh).obj ((H).obj E.L)) := by
  obtain ⟨A, e, -, -, -, hA⟩ := reduction_line_witness
  let E : EtaleFrame 1 P[1] :=
    ⟨AlgHom.id S P[1], RingHom.Etale.of_bijective (f := (AlgHom.id S P[1]).toRingHom)
      Function.bijective_id⟩
  let E' : EtaleFrame 1 P[1] :=
    ⟨fsf_g1, RingHom.Etale.of_bijective (f := fsf_g1.toRingHom) fsf_g1_bijective⟩
  let φ : red(P[1]) ≃+* A.obj := fsf_phi0.trans e.symm
  have : Nontrivial red(P[1]) := fsf_phi0.toEquiv.nontrivial
  have hnt : Nontrivial hat(P[1]) :=
    RingHom.domain_nontrivial (AdicCompletion.evalOneₐ (Ideal.span {algebraMap S P[1] h})).toRingHom
  refine ⟨E, E', A, φ, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (MvPolynomial.aeval_X _ _)
  · intro hEq
    have := congrArg (fun g : P[1] →ₐ[S] P[1] => g (MvPolynomial.X 0)) hEq
    have h3 : fsf_g1 (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := MvPolynomial.aeval_X _ _
    exact one_ne_zero (left_eq_add.mp (this.trans h3))
  · rw [fsf_partial_t]
    exact one_ne_zero
  · intro hz
    have h1 := φ.injective (hz.trans (map_zero φ).symm)
    have h2 : (AdicCompletion.evalOneₐ (Ideal.span {algebraMap S P[1] h})) (E.t 0) =
        Ideal.Quotient.mk _ (MvPolynomial.X 0) :=
      (AdicCompletion.evalOneₐ _).commutes (E.g (MvPolynomial.X 0))
    rw [h2] at h1
    exact fsf_X_not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp h1)
  · have := isIso_derivedFibre_cochains A
    exact fsf_notZero_of_baseChange (cochains.obj A) hA
  · exact fsf_frame_notZero E



section NaturalDeRham

open CochainComplex.DerivedExtensionScalars AlgebraicTopology
open scoped Simplicial
open Masullo.ADII.Hab (Habiro habiroData totalComplexFunctor derivedTotalFunctor
  habiroCohomologyUnit)
open Masullo.ADII.Hab.TaylorBaseChange (taylorCochains baseChangeMap baseChangeIso)
open Masullo.ADII.Hab.TaylorNatural (taylorNerve taylorNerve_reduction alternatingComparison)

local notation "hH" => algebraMap S Habiro h
local notation "baseChangeH" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (completedBaseAug.comp taylor)) (ComplexShape.up ℕ)
local notation "AltSh" => alternatingCofaceMapComplex (ModuleCat Sh)

/-! ### The equivalence of functors -/

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. Derived extension of scalars
`K ↦ K ⊗ᴸ_ℋ ℤ` along `q ↦ 1`. The ring map is the Taylor homomorphism `ℋ → Ŝ` followed by
the value at `q = 1`. -/
@[expose] def habiroAtOne :
    DerivedCategory (ModuleCat.{0} Habiro) ⥤ DerivedCategory (ModuleCat.{0} ℤ) :=
  (totalDerivedExtensionScalars.{0,0,0} (completedBaseAug.comp taylor)).functor

private theorem p28i1721_aug_polynomial (s : S) :
    (completedBaseAug.comp taylor) (algebraMap S Habiro s) = s.eval 1 := by
  rw [RingHom.comp_apply, Hab.taylor_algebraMap, completedBaseAug, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    (AdicCompletion.evalOneₐ (Ideal.span (Set.singleton h))).commutes s]
  rfl

private theorem p28i1721_aug_h : (completedBaseAug.comp taylor) hH = 0 := by
  rw [p28i1721_aug_polynomial, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self]

private theorem p28i1721_aug_quotient :
    Function.Surjective (completedBaseAug.comp taylor) ∧
      RingHom.ker (completedBaseAug.comp taylor) = Ideal.span {hH} := by
  refine ⟨fun z => ⟨algebraMap S Habiro (Polynomial.C z),
    (p28i1721_aug_polynomial _).trans Polynomial.eval_C⟩, le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr p28i1721_aug_h)))⟩
  intro x hx
  obtain ⟨y, hy⟩ := (Hab.quotient_bijective Hab.isTaylorOrCyclotomic_h (le_refl 1)).2
    (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk] at hy
  obtain ⟨z, he⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy.symm)
  rw [pow_one] at he
  have hs : h ∣ s := by
    rw [h, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
      ← p28i1721_aug_polynomial]
    have hh := congrArg (completedBaseAug.comp taylor) he
    rw [map_sub, RingHom.mem_ker.mp hx, map_mul, p28i1721_aug_h, zero_mul, zero_sub,
      neg_eq_zero] at hh
    exact hh
  exact Ideal.mem_span_singleton.mpr ((sub_eq_iff_eq_add'.mp he) ▸
    dvd_add (map_dvd (algebraMap S Habiro) hs) (dvd_mul_right hH z))

private theorem p28i1721_param_nilpotent : IsNilpotent (completedBaseAug (algebraMap S Sh h)) := by
  refine ⟨1, ?_⟩
  rw [pow_one, ← Hab.taylor_algebraMap]
  exact p28i1721_aug_h

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The derived fibre at `q = 1` of the common
Taylor complex is its termwise reduction, naturally in the smooth algebra. -/
def taylorFibreNatIso : taylorCochains ⋙ derivedAtOne ≅ reduced ⋙ Qz :=
  let u : taylorCochains ⋙ derivedAtOne ⟶ reduced ⋙ Qz :=
    Functor.whiskerLeft cochains derivedFibre
  have (A : SmoothZ) : IsIso (u.app A) := isIso_derivedFibre_cochains A
  have := NatIso.isIso_of_isIso_app u
  asIso u

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The isomorphism of functors is given by the
map `derivedFibre`. -/
theorem taylorFibreNatIso_hom_app (A : SmoothZ) :
    taylorFibreNatIso.hom.app A = derivedFibre.app (cochains.obj A) := by rfl

private theorem p28i1721_isIso_whisker {F G : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : F ⟶ G) (hf : ∀ A, QuasiIso (f.app A)) : IsIso (Functor.whiskerRight f (Qz)) := by
  have (A : SmoothZ) : IsIso ((Functor.whiskerRight f (Qz)).app A) :=
    isIso_integral_map (f.app A) (hf A)
  exact NatIso.isIso_of_isIso_app _

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The two maps of (I.1.7.2.4), preceded by the
evaluation (I.1.7.2.2), give an isomorphism of functors from the reduced Taylor complex to the
de Rham complex. -/
def classicalNatIso : reduced ⋙ Qz ≅ deRham ⋙ Qz :=
  have := p28i1721_isIso_whisker classicalFromCech quasiIso_classicalFromCech
  have := p28i1721_isIso_whisker classicalFromForms quasiIso_classicalFromForms
  asIso (Functor.whiskerRight classicalFromCech (Qz)) ≪≫
    (asIso (Functor.whiskerRight classicalFromForms (Qz))).symm

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The isomorphism of functors is determined by
its two arrows into the total complex. -/
theorem classicalNatIso_fac :
    classicalNatIso.hom ≫ Functor.whiskerRight classicalFromForms (Qz) =
      Functor.whiskerRight classicalFromCech (Qz) := by
  have := p28i1721_isIso_whisker classicalFromForms quasiIso_classicalFromForms
  simp only [classicalNatIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. On each algebra this is the comparison
constructed from the two printed arrows. -/
theorem classicalNatIso_app (A : SmoothZ) : classicalNatIso.app A = classicalComparison A := by
  have := isIso_integral_map _ (quasiIso_classicalFromForms A)
  apply Iso.ext
  apply (cancel_mono ((Qz).map (classicalFromForms.app A))).mp
  exact (NatTrans.congr_app classicalNatIso_fac A).trans (classicalComparison_fac A).symm

/-- Paper: Complete Proposition I.1.7.2.1, p. 50, (I.1.7.2.1). The natural equivalence
`C_ℋ(A) ⊗ᴸ_ℋ ℤ ≃ Ω^•_{A/ℤ}` of functors on smooth `ℤ`-algebras. It is the base change of the
Taylor comparison along `Ŝ → ℤ`, followed by termwise reduction and by the two maps of the
proof into the total complex of `W(A)`.

Deviation: the two sides are functors to the ordinary derived category `D(ℤ)`. The zigzag of
functors to complexes is stated separately below. -/
def habiroDeRhamNatIso : habiroCohomology ⋙ habiroAtOne ≅ deRham ⋙ Qz :=
  baseChangeIso completedBaseAug p28i1721_param_nilpotent ≪≫ taylorFibreNatIso ≪≫ classicalNatIso

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The equivalence is the named composite. -/
theorem habiroDeRhamNatIso_hom :
    habiroDeRhamNatIso.hom =
      baseChangeMap completedBaseAug ≫ taylorFibreNatIso.hom ≫ classicalNatIso.hom :=
  congrArg (· ≫ taylorFibreNatIso.hom ≫ classicalNatIso.hom)
    (Hab.TaylorBaseChange.baseChangeIso_hom completedBaseAug p28i1721_param_nilpotent)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. On every smooth algebra the equivalence
followed by the augmentation from forms is the Taylor comparison, the termwise reduction and
the evaluation map (I.1.7.2.2) into the same total complex. -/
theorem habiroDeRhamNatIso_fac (A : SmoothZ) :
    habiroDeRhamNatIso.hom.app A ≫ (Qz).map (classicalFromForms.app A) =
      (baseChangeMap completedBaseAug).app A ≫ derivedFibre.app (cochains.obj A) ≫
        (Qz).map (classicalFromCech.app A) := by
  rw [habiroDeRhamNatIso_hom]
  refine (Category.assoc _ _ _).trans (congrArg ((baseChangeMap completedBaseAug).app A ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (derivedFibre.app (cochains.obj A) ≫ ·)
    (NatTrans.congr_app classicalNatIso_fac A))

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The equation of `habiroDeRhamNatIso_fac`
determines the equivalence. -/
theorem habiroDeRhamNatIso_unique
    (e : habiroCohomology ⋙ habiroAtOne ⟶ deRham ⋙ Qz)
    (he : ∀ A : SmoothZ, e.app A ≫ (Qz).map (classicalFromForms.app A) =
      (baseChangeMap completedBaseAug).app A ≫ derivedFibre.app (cochains.obj A) ≫
        (Qz).map (classicalFromCech.app A)) : e = habiroDeRhamNatIso.hom := by
  apply NatTrans.ext
  funext A
  have := isIso_integral_map _ (quasiIso_classicalFromForms A)
  exact (cancel_mono ((Qz).map (classicalFromForms.app A))).mp
    ((he A).trans (habiroDeRhamNatIso_fac A).symm)

/-! ### The zigzag of complexes -/

local notation "resT" => ModuleCat.restrictScalars taylor
local notation "extA" => ModuleCat.extendScalars completedBaseAug
local notation "extH" => ModuleCat.extendScalars (completedBaseAug.comp taylor)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The complex `E(A)/h` as a functor of the
smooth algebra `A` to complexes of abelian groups: the alternating complex of the common nerve
over `ℋ`, before localization and before completion, reduced termwise along `q ↦ 1`. -/
@[expose] def habiroReduced : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  totalComplexFunctor habiroData ⋙ baseChangeH

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. First intermediate term of the strict zigzag:
the alternating cochains of the common Taylor nerve, regarded over `ℋ` by restriction along the
Taylor map and reduced termwise along `q ↦ 1`. -/
@[expose] def restrictedAlternatingReduced : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  Hab.TaylorNatural.restrictedNerve ⋙ Alt ⋙ baseChangeH

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. First arrow of the strict zigzag: the Taylor
map of the alternating nerves, reduced termwise along `q ↦ 1`. It is a strict natural
transformation of functors on `SmoothZ`. -/
def habiroToRestricted : habiroReduced ⟶ restrictedAlternatingReduced :=
  Functor.whiskerRight Hab.TaylorNatural.alternatingComparison baseChangeH


section Strict

private def p28i1721_cls {A T : Type} [CommRing A] [CommRing T] (f : A →+* T)
    (M : ModuleCat.{0} A) (x : M) : (ModuleCat.extendScalars f).obj M :=
  (ModuleCat.extendRestrictScalarsAdj f).unit.app M x

private theorem p28i1721_cls_map {A T : Type} [CommRing A] [CommRing T] (f : A →+* T)
    {M N : ModuleCat.{0} A} (g : M ⟶ N) (x : M) :
    (ModuleCat.extendScalars f).map g (p28i1721_cls f M x) = p28i1721_cls f N (g x) :=
  (ConcreteCategory.congr_hom ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality g) x).symm

private theorem p28i1721_cls_sub {A T : Type} [CommRing A] [CommRing T] (f : A →+* T)
    {M : ModuleCat.{0} A} (x y : M) :
    p28i1721_cls f M (x - y) = p28i1721_cls f M x - p28i1721_cls f M y :=
  map_sub ((ModuleCat.extendRestrictScalarsAdj f).unit.app M).hom x y

private theorem p28i1721_hom_ext {A T : Type} [CommRing A] [CommRing T] (f : A →+* T)
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} T}
    {u v : (ModuleCat.extendScalars f).obj M ⟶ N}
    (he : ∀ x : M, u (p28i1721_cls f M x) = v (p28i1721_cls f M x)) : u = v := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact he

/-- The component of the comparison from termwise reduction along `ℋ → ℤ` of a restricted
`Ŝ`-module to termwise reduction along `Ŝ → ℤ`. -/
private def p28i1721_gammaApp (M : ModuleCat.{0} Sh) :
    (extH).obj ((resT).obj M) ⟶ (extA).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj (completedBaseAug.comp taylor)).homEquiv _ _).symm
    ((resT).map ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app M))

private theorem p28i1721_gammaApp_unit (M : ModuleCat.{0} Sh) :
    (ModuleCat.extendRestrictScalarsAdj (completedBaseAug.comp taylor)).unit.app ((resT).obj M) ≫
        (ModuleCat.restrictScalars (completedBaseAug.comp taylor)).map (p28i1721_gammaApp M) =
      (resT).map ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app M) := by
  have := ((ModuleCat.extendRestrictScalarsAdj (completedBaseAug.comp taylor)).homEquiv
    ((resT).obj M) ((extA).obj M)).apply_symm_apply
    ((resT).map ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app M))
  rw [Adjunction.homEquiv_unit] at this
  exact this

private theorem p28i1721_gammaApp_cls (M : ModuleCat.{0} Sh) (x : M) :
    (p28i1721_gammaApp M) (p28i1721_cls (completedBaseAug.comp taylor) ((resT).obj M) x) =
      p28i1721_cls completedBaseAug M x :=
  ConcreteCategory.congr_hom (p28i1721_gammaApp_unit M) x

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The comparison from termwise reduction along
`ℋ → ℤ` of a restricted `Ŝ`-module to termwise reduction along `Ŝ → ℤ`, natural in the module.
It sends the class of `x` to the class of `x`. -/
def termwiseReductionComparison : resT ⋙ extH ⟶ extA where
  app M := p28i1721_gammaApp M
  naturality M N g := by
    apply p28i1721_hom_ext
    intro x
    change p28i1721_gammaApp N ((extH).map ((resT).map g) (p28i1721_cls _ _ x)) =
      (extA).map g (p28i1721_gammaApp M (p28i1721_cls _ _ x))
    rw [p28i1721_cls_map]
    exact (p28i1721_gammaApp_cls N (g x)).trans
      ((p28i1721_cls_map completedBaseAug g x).symm.trans
        (congrArg ((extA).map g) (p28i1721_gammaApp_cls M x).symm))

private theorem p28i1721_isIso_gammaApp (M : ModuleCat.{0} Sh) :
    IsIso (p28i1721_gammaApp M) := by
  obtain ⟨hexH, hsH⟩ := unit_exact (completedBaseAug.comp taylor) (algebraMap S Habiro h)
    p28i1721_aug_quotient.1 p28i1721_aug_quotient.2 ((resT).obj M)
  obtain ⟨hexA, hsA⟩ := unit_exact completedBaseAug (algebraMap S Sh h)
    fsf_fiber.1 fsf_fiber.2 M
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero (p28i1721_gammaApp M).hom]
    intro z hz
    obtain ⟨x, rfl⟩ := hsH z
    have h1 : p28i1721_cls completedBaseAug M x = 0 :=
      (p28i1721_gammaApp_cls M x).symm.trans hz
    obtain ⟨y, hy⟩ := (hexA x).mp h1
    let y' : ↑((resT).obj M) := y
    have e : (algebraMap S Habiro h) • y' = x := by
      refine Eq.trans ?_ hy
      change taylor (algebraMap S Habiro h) • y = _
      rw [Hab.taylor_algebraMap]
    have h2 := (hexH ((algebraMap S Habiro h) • y')).mpr ⟨y', rfl⟩
    change p28i1721_cls (completedBaseAug.comp taylor) ((resT).obj M) x = 0
    rw [← e]
    exact h2
  · intro w
    obtain ⟨x, rfl⟩ := hsA w
    exact ⟨p28i1721_cls (completedBaseAug.comp taylor) ((resT).obj M) x,
      p28i1721_gammaApp_cls M x⟩

private theorem p28i1721_isIso_ext {M N : ModuleCat.{0} Habiro} {f : M ⟶ N}
    (hf : Hab.Reduction (algebraMap S Habiro h) f) : IsIso ((extH).map f) := by
  obtain ⟨hexM, hsM⟩ := unit_exact (completedBaseAug.comp taylor) (algebraMap S Habiro h)
    p28i1721_aug_quotient.1 p28i1721_aug_quotient.2 M
  obtain ⟨hexN, hsN⟩ := unit_exact (completedBaseAug.comp taylor) (algebraMap S Habiro h)
    p28i1721_aug_quotient.1 p28i1721_aug_quotient.2 N
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero ((extH).map f).hom]
    intro z hz
    obtain ⟨x, rfl⟩ := hsM z
    have h1 : p28i1721_cls (completedBaseAug.comp taylor) N (f x) = 0 :=
      (p28i1721_cls_map (completedBaseAug.comp taylor) f x).symm.trans hz
    obtain ⟨y, hy⟩ := (hexN (f x)).mp h1
    obtain ⟨w, hw⟩ := hf.kernel x y hy.symm
    change p28i1721_cls (completedBaseAug.comp taylor) M x = 0
    rw [hw]
    exact (hexM _).mpr ⟨w, rfl⟩
  · intro z
    obtain ⟨y', rfl⟩ := hsN z
    let y : ↑N := y'
    obtain ⟨x, t, ht⟩ := hf.lift y
    refine ⟨p28i1721_cls (completedBaseAug.comp taylor) M x, ?_⟩
    change (extH).map f (p28i1721_cls _ M x) = p28i1721_cls _ N y
    rw [p28i1721_cls_map]
    have h0 : p28i1721_cls (completedBaseAug.comp taylor) N (y - f x) = 0 := by
      rw [ht]; exact (hexN _).mpr ⟨t, rfl⟩
    rw [p28i1721_cls_sub] at h0
    exact (sub_eq_zero.mp h0).symm

open HomologicalComplex in
private theorem p28i1721_quasiIso_ext {P K : CochainComplex (ModuleCat.{0} Habiro) ℕ} (q : P ⟶ K)
    [QuasiIso q] (hP : ∀ n, IsSMulRegular (P.X n) (algebraMap S Habiro h))
    (hK : ∀ n, IsSMulRegular (K.X n) (algebraMap S Habiro h)) :
    QuasiIso ((baseChangeH).map q) := by
  let e := ComplexShape.embeddingUpNat
  have h1 : QuasiIso (extendMap q e) := (quasiIso_extendMap_iff q e).mpr inferInstance
  have h2 := reduction_quasiIso (completedBaseAug.comp taylor) (algebraMap S Habiro h)
    p28i1721_aug_quotient.1 p28i1721_aug_quotient.2 (extendMap q e)
    (fsf_extend_regular P hP) (fsf_extend_regular K hK)
  have nat := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (extH) P q e
  have h3 : extendMap ((baseChangeH).map q) e =
      (HomologicalComplex.mapHomologicalComplexExtendIso (extH) P e).hom ≫
        ((extH).mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap q e) ≫
          (HomologicalComplex.mapHomologicalComplexExtendIso (extH) K e).inv := by
    rw [nat, Iso.hom_inv_id_assoc]
  have h4 : QuasiIso (extendMap ((baseChangeH).map q) e) := by
    rw [h3]
    infer_instance
  exact (quasiIso_extendMap_iff _ e).mp h4

private theorem p28i1721_regular_res {M : ModuleCat.{0} Sh}
    (hM : IsSMulRegular M (algebraMap S Sh h)) :
    IsSMulRegular ((resT).obj M) (algebraMap S Habiro h) := by
  intro x y hxy
  apply hM
  have e (z : ↑((resT).obj M)) :
      (algebraMap S Habiro h) • z = (algebraMap S Sh h) • (id z : ↑M) := by
    change taylor (algebraMap S Habiro h) • (id z : ↑M) = _
    rw [Hab.taylor_algebraMap]
  have := (e x).symm.trans (hxy.trans (e y))
  exact this

end Strict

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The first arrow of the strict zigzag is an
isomorphism of complexes: modulo `h` the Taylor map is bijective on each term, and `h` is regular
on both sides. -/
theorem isIso_habiroToRestricted (A : SmoothZ) : IsIso (habiroToRestricted.app A) := by
  have h (n : ℕ) : IsIso ((habiroToRestricted.app A).f n) :=
    p28i1721_isIso_ext (Hab.TaylorNatural.taylorNerve_reduction A ⦋n⦌)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. Second intermediate term of the strict zigzag:
the normalized common Taylor cochains, restricted to `ℋ` and reduced termwise along `q ↦ 1`. -/
@[expose] def restrictedNormalizedReduced : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  cochains ⋙ Functor.mapHomologicalComplex (ModuleCat.restrictScalars taylor) (ComplexShape.up ℕ) ⋙
    baseChangeH

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. Second arrow of the strict zigzag: the
inclusion of normalized cochains into alternating cochains, reduced termwise along `q ↦ 1`. -/
def normalizedToRestricted : restrictedNormalizedReduced ⟶ restrictedAlternatingReduced :=
  Functor.whiskerRight (Functor.whiskerLeft commonFunctor Hab.TaylorNatural.normalizedInclusion)
    baseChangeH

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. Third arrow of the strict zigzag: for an
`Ŝ`-module, termwise reduction along `ℋ → ℤ` of its restriction to `ℋ` is compared with
reduction along `Ŝ → ℤ`. It sends the class of `x` to the class of `x`. -/
def normalizedToReduced : restrictedNormalizedReduced ⟶ reduced :=
  Functor.whiskerLeft cochains
    (NatTrans.mapHomologicalComplex termwiseReductionComparison (ComplexShape.up ℕ))

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The second arrow of the strict zigzag is a
quasi-isomorphism on every smooth algebra: normalized cochains include into alternating cochains
by a quasi-isomorphism, and `h` is regular on both sides, so termwise reduction along `q ↦ 1`
preserves it. -/
theorem quasiIso_normalizedToRestricted (A : SmoothZ) :
    QuasiIso (normalizedToRestricted.app A) := by
  have : QuasiIso ((Functor.whiskerLeft commonFunctor
      Hab.TaylorNatural.normalizedInclusion).app A) :=
    Hab.TaylorNatural.quasiIso_normalizedInclusion (commonFunctor.obj A)
  exact p28i1721_quasiIso_ext _
    (fun n => p28i1721_regular_res
      (fun x y hxy => Subtype.ext (common_h_regular A n (congrArg Subtype.val hxy))))
    (fun n => (Hab.TaylorNatural.taylorNerve_reduction A ⦋n⦌).right)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The third arrow of the strict zigzag is an
isomorphism of complexes: both reductions are the quotient by `h`. -/
theorem isIso_normalizedToReduced (A : SmoothZ) : IsIso (normalizedToReduced.app A) := by
  have h (n : ℕ) : IsIso ((normalizedToReduced.app A).f n) :=
    p28i1721_isIso_gammaApp _
  exact HomologicalComplex.Hom.isIso_of_components _




/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The strict natural zigzag of cochain-complex
functors on `SmoothZ`
`E(A)/h → Alt(common Taylor nerve)/h ← N(common Taylor nerve)/h → reduced(A) → W(A) ← Ω^•_{A/ℤ}`
consists of strict natural transformations, each of whose components is a quasi-isomorphism. It
therefore applies functorially to any diagram of smooth algebras, in particular to hypercovers.

Deviation: the source is the uncompleted complex `E(A)/h` of the common nerve over `ℋ`; the
completion `C_ℋ(A)` enters only through `habiroDeRhamNatIso` in the derived category. -/
theorem habiroZigzag_quasiIso (A : SmoothZ) :
    QuasiIso (habiroToRestricted.app A) ∧ QuasiIso (normalizedToRestricted.app A) ∧
      QuasiIso (normalizedToReduced.app A) ∧ QuasiIso (classicalFromCech.app A) ∧
      QuasiIso (classicalFromForms.app A) :=
  ⟨have := isIso_habiroToRestricted A; inferInstance, quasiIso_normalizedToRestricted A,
    have := isIso_normalizedToReduced A; inferInstance, quasiIso_classicalFromCech A,
    quasiIso_classicalFromForms A⟩

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The zigzag of `habiroZigzag_quasiIso` inverts
to a natural isomorphism in `D(ℤ)` between `E(A)/h` and the de Rham complex. -/
def habiroReducedNatIso : habiroReduced ⋙ Qz ≅ deRham ⋙ Qz :=
  have := p28i1721_isIso_whisker habiroToRestricted
    (fun A => (habiroZigzag_quasiIso A).1)
  have := p28i1721_isIso_whisker normalizedToRestricted
    (fun A => (habiroZigzag_quasiIso A).2.1)
  have := p28i1721_isIso_whisker normalizedToReduced
    (fun A => (habiroZigzag_quasiIso A).2.2.1)
  asIso (Functor.whiskerRight habiroToRestricted (Qz)) ≪≫
    (asIso (Functor.whiskerRight normalizedToRestricted (Qz))).symm ≪≫
    asIso (Functor.whiskerRight normalizedToReduced (Qz)) ≪≫ classicalNatIso

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The second arrow of the strict zigzag is
inverted in `D(ℤ)`. -/
theorem isIso_localized_normalizedToRestricted (A : SmoothZ) :
    IsIso ((Qz).map (normalizedToRestricted.app A)) :=
  isIso_integral_map _ (quasiIso_normalizedToRestricted A)

attribute [local instance] isIso_localized_normalizedToRestricted

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The isomorphism `habiroReducedNatIso` is the
composite of the localized arrows of the strict zigzag, followed by `classicalNatIso`. -/
theorem habiroReducedNatIso_hom_app (A : SmoothZ) :
    habiroReducedNatIso.hom.app A =
      (Qz).map (habiroToRestricted.app A) ≫ inv ((Qz).map (normalizedToRestricted.app A)) ≫
        (Qz).map (normalizedToReduced.app A) ≫ classicalNatIso.hom.app A := by
  have := p28i1721_isIso_whisker normalizedToRestricted
    (fun A => (habiroZigzag_quasiIso A).2.1)
  simp only [habiroReducedNatIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    NatTrans.comp_app, Functor.whiskerRight_app, NatIso.isIso_inv_app]

/-! ### The strict zigzag from the completed complex (Priority 28, `I.1.7.2.1`, third row)

The printed diagram starts at the *completed* complex `K ⊗_ℋ ℤ`, `K = habiroCohomologyComplex`.
Below, everything is in integer degrees: the five arrows of `habiroZigzag_quasiIso` are extended
by zero, and the backwards arrow `E_alt^ext ⊗_ℋ ℤ → K ⊗_ℋ ℤ` is the termwise extension of the
completion unit. -/

section CompletedZigzag

local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℤ)
local notation "redZ" => Functor.mapHomologicalComplex extH (ComplexShape.up ℤ)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The uncompleted complex `E(A)/h`, extended by
zero to integer degrees. -/
@[expose] def habiroReducedExtended : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  habiroReduced ⋙ extZ

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The completed complex `K ⊗_ℋ ℤ`: the strict
model `habiroCohomologyComplex` of `C_ℋ(A)`, reduced termwise along `q ↦ 1`. -/
@[expose] def habiroCompletedReduced : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  Hab.habiroCohomologyComplex ⋙ redZ

private def p28c3u_extendIso :
    totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor
        (ModuleCat.{0} Habiro) ⋙ redZ ≅ habiroReducedExtended :=
  NatIso.ofComponents (fun A => (HomologicalComplex.mapHomologicalComplexExtendIso
    (extH) ((totalComplexFunctor habiroData).obj A) ComplexShape.embeddingUpNat).symm)
    (fun f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality (extH) _
      ((totalComplexFunctor habiroData).map f) ComplexShape.embeddingUpNat)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The backwards arrow of the completed strict
zigzag, `E_alt^ext ⊗_ℋ ℤ ⟶ K ⊗_ℋ ℤ`: the termwise extension of scalars along `ℋ → ℤ` of the
completion unit `habiroCohomologyComplexUnit`. It is a strict natural transformation of functors
`SmoothZ ⥤ CochainComplex (ModuleCat ℤ) ℤ`. -/
def habiroReducedToCompleted : habiroReducedExtended ⟶ habiroCompletedReduced :=
  p28c3u_extendIso.inv ≫ Functor.whiskerRight Hab.habiroCohomologyComplexUnit redZ

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. On `A` the backwards arrow is the termwise
extension of the completion unit, precomposed with the interchange of termwise reduction and
extension by zero. -/
theorem habiroReducedToCompleted_app (A : SmoothZ) :
    habiroReducedToCompleted.app A =
      (HomologicalComplex.mapHomologicalComplexExtendIso (extH)
          ((totalComplexFunctor habiroData).obj A) ComplexShape.embeddingUpNat).hom ≫
        (redZ).map (Hab.habiroCohomologyComplexUnit.app A) := by rfl

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The strict completed model `K = habiroCohomologyComplex`
has termwise `h`-regular terms. The uncompleted source `E_alt^ext` is termwise `h`-regular by
`taylorNerve_reduction`, and regularity passes to its strict completion by
`cyclotomicCompletionComplex_regular`. -/
theorem habiroCohomologyComplex_h_regular (A : SmoothZ) (n : ℤ) :
    IsSMulRegular ((Hab.habiroCohomologyComplex.obj A).X n) hH :=
  Hab.cyclotomicCompletionComplex_regular _ hH
    (fsf_extend_regular _ (fun n => (Hab.TaylorNatural.taylorNerve_reduction A ⦋n⦌).left)) n

/-- Termwise extension along a surjection with principal regular kernel turns a map of complexes
with regular terms into a quasi-isomorphism once the derived extension of its localization is
invertible. The two comparisons with derived extension are isomorphisms by
`comparison_of_regular`. -/
private theorem p28c3u_quasiIso_of_derived_iso {B T : Type} [CommRing B] [CommRing T]
    (f : B →+* T) (t : B) (hs : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    (ht : IsRegular t) {P K : CochainComplex (ModuleCat.{0} B) ℤ} (u : P ⟶ K)
    (hP : ∀ i, IsSMulRegular (P.X i) t) (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0} f).functor.map
      (DerivedCategory.Q.map u))) :
    QuasiIso ((Functor.mapHomologicalComplex (ModuleCat.extendScalars f)
      (ComplexShape.up ℤ)).map u) := by
  let D := totalDerivedExtensionScalars.{0,0,0} f
  have h1 := comparison_of_regular f t hs hk ht P hP
  have h2 := comparison_of_regular f t hs hk ht K hK
  have nat := D.comparison.naturality u
  have h3 : IsIso (D.comparison.app P ≫ (extensionOfScalarsComplexGeneral f).map u) := by
    have : IsIso ((DerivedCategory.Q ⋙ D.functor).map u) := hu
    rw [← nat]
    infer_instance
  have h4 : IsIso ((extensionOfScalarsComplexGeneral f).map u) :=
    IsIso.of_isIso_comp_left (D.comparison.app P) _
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp h4

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. Conditional on termwise `h`-regularity of the
completed model `K = habiroCohomologyComplex.obj A`, the termwise extension of the completion unit
is a quasi-isomorphism. Termwise regularity of the uncompleted source is
`taylorNerve_reduction`, and invertibility of the localized unit modulo `h` is
`isIso_habiroCohomologyComplexUnit_reduction` transferred along `ℋ → ℤ` by
`isIso_extend_of_reduction`. -/
theorem quasiIso_habiroCompletionUnit_reduced (A : SmoothZ) :
    QuasiIso ((redZ).map (Hab.habiroCohomologyComplexUnit.app A)) := by
  have hE : ∀ n : ℤ, IsSMulRegular
      (((totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor
        (ModuleCat.{0} Habiro)).obj A).X n) hH :=
    fsf_extend_regular _ (fun n => (Hab.TaylorNatural.taylorNerve_reduction A ⦋n⦌).left)
  have hreg : IsRegular hH := Hab.isRegular_of_isTaylorOrCyclotomic Hab.isTaylorOrCyclotomic_h
  have hr : IsLeftRegular (algebraMap S Habiro (h ^ 1)) := by
    rw [pow_one]
    exact hreg.left
  have hf : (completedBaseAug.comp taylor) (algebraMap S Habiro (h ^ 1)) = 0 := by
    rw [pow_one]
    exact p28i1721_aug_h
  have hu : IsIso ((Hab.derivedReduction (algebraMap S Habiro (h ^ 1))).map
      (DerivedCategory.Q.map (Hab.habiroCohomologyComplexUnit.app A))) :=
    let _ := Hab.isIso_habiroCohomologyComplexUnit_reduction Hab.isTaylorOrCyclotomic_h
      (le_refl 1)
    NatIso.isIso_app_of_isIso (Functor.whiskerRight (Functor.whiskerRight
      Hab.habiroCohomologyComplexUnit DerivedCategory.Q)
      (Hab.derivedReduction (algebraMap S Habiro (h ^ 1)))) A
  exact p28c3u_quasiIso_of_derived_iso (completedBaseAug.comp taylor) hH
    p28i1721_aug_quotient.1 p28i1721_aug_quotient.2 hreg _ hE
    (habiroCohomologyComplex_h_regular A)
    (Hab.TaylorBaseChange.isIso_extend_of_reduction (completedBaseAug.comp taylor) _ hr hf _ hu)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The completed strict zigzag. Every arrow of
`E_alt^ext ⊗_ℋ ℤ → Alt/h ← N/h → reduced → W(A) ← Ω^•_{A/ℤ}`, all extended by zero to integer
degrees, together with the backwards arrow `E_alt^ext ⊗_ℋ ℤ → K ⊗_ℋ ℤ` out of the completed
complex, is a strict natural transformation and an objectwise quasi-isomorphism.

Termwise `h`-regularity of the strict completed model, needed for the backwards arrow, is
`habiroCohomologyComplex_h_regular`; no extra hypothesis is required. -/
theorem habiroCompletedZigzag_quasiIso (A : SmoothZ) :
    QuasiIso (habiroReducedToCompleted.app A) ∧
      QuasiIso ((Functor.whiskerRight habiroToRestricted extZ).app A) ∧
      QuasiIso ((Functor.whiskerRight normalizedToRestricted extZ).app A) ∧
      QuasiIso ((Functor.whiskerRight normalizedToReduced extZ).app A) ∧
      QuasiIso ((Functor.whiskerRight classicalFromCech extZ).app A) ∧
      QuasiIso ((Functor.whiskerRight classicalFromForms extZ).app A) := by
  have hz := habiroZigzag_quasiIso A
  have hu := quasiIso_habiroCompletionUnit_reduced A
  refine ⟨?_, (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hz.1,
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hz.2.1,
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hz.2.2.1,
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hz.2.2.2.1,
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hz.2.2.2.2⟩
  rw [habiroReducedToCompleted_app]
  have hi : IsIso (HomologicalComplex.mapHomologicalComplexExtendIso (extH)
      ((totalComplexFunctor habiroData).obj A) ComplexShape.embeddingUpNat).hom := inferInstance
  have hH1 : ∀ i, ((habiroReducedExtended).obj A).HasHomology i := inferInstance
  have hH2 : ∀ i, ((redZ).obj ((ComplexShape.embeddingUpNat.extendFunctor
      (ModuleCat.{0} Habiro)).obj ((totalComplexFunctor habiroData).obj A))).HasHomology i :=
    inferInstance
  have hq : QuasiIso (HomologicalComplex.mapHomologicalComplexExtendIso (extH)
      ((totalComplexFunctor habiroData).obj A) ComplexShape.embeddingUpNat).hom :=
    ⟨fun i => inferInstance⟩
  exact quasiIso_comp (hφ := hq) (hφ' := hu) _ _

/-- The derived-to-termwise comparison at the completed model of `A`, as an isomorphism
`K(A) ⊗ᴸ_ℋ ℤ ≅ K(A) ⊗_ℋ ℤ` in `D(ℤ)`, from termwise `h`-regularity of `K(A)`. -/
private def p28c3u_comparisonIso (A : SmoothZ) :
    habiroAtOne.obj ((Hab.habiroCohomologyComplex ⋙ DerivedCategory.Q).obj A) ≅
      (habiroCompletedReduced ⋙ DerivedCategory.Q).obj A :=
  have hreg : IsRegular hH := Hab.isRegular_of_isTaylorOrCyclotomic Hab.isTaylorOrCyclotomic_h
  have h := comparison_of_regular (completedBaseAug.comp taylor) hH p28i1721_aug_quotient.1
    p28i1721_aug_quotient.2 hreg _ (habiroCohomologyComplex_h_regular A)
  @asIso _ _ _ _
    ((totalDerivedExtensionScalars.{0,0,0} (completedBaseAug.comp taylor)).comparison.app
      (Hab.habiroCohomologyComplex.obj A)) h

private theorem p28c3u_comparisonIso_hom (A : SmoothZ) :
    (p28c3u_comparisonIso A).hom =
      (totalDerivedExtensionScalars.{0,0,0} (completedBaseAug.comp taylor)).comparison.app
        (Hab.habiroCohomologyComplex.obj A) := by
  rfl

private theorem p28c3u_comparisonIso_naturality {A B : SmoothZ} (f : A ⟶ B) :
    habiroAtOne.map ((Hab.habiroCohomologyComplex ⋙ DerivedCategory.Q).map f) ≫
        (p28c3u_comparisonIso B).hom =
      (p28c3u_comparisonIso A).hom ≫ (habiroCompletedReduced ⋙ DerivedCategory.Q).map f := by
  rw [p28c3u_comparisonIso_hom, p28c3u_comparisonIso_hom]
  exact (totalDerivedExtensionScalars.{0,0,0} (completedBaseAug.comp taylor)).comparison.naturality
    (Hab.habiroCohomologyComplex.map f)

/-- Paper: Complete Proposition I.1.7.2.1, p. 50. The strict complex `K ⊗_ℋ ℤ` is naturally
isomorphic in `D(ℤ)` to `C_ℋ ⊗ᴸ_ℋ ℤ`. The component at `A` is the derived-to-termwise comparison
`comparison_of_regular` at `K(A)`, after the comparison of the two affine models. -/
def habiroCompletedReducedIso :
    habiroCohomology ⋙ habiroAtOne ≅ habiroCompletedReduced ⋙ DerivedCategory.Q :=
  let e := Hab.habiroCohomologyComplex_comparison.exists.choose
  NatIso.ofComponents
    (fun A => habiroAtOne.mapIso (e.app A) ≪≫ p28c3u_comparisonIso A)
    (fun {A B} f => by
      have h1 := e.hom.naturality f
      have h2 := p28c3u_comparisonIso_naturality f
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map]
      rw [← Category.assoc, ← Functor.map_comp, h1, Functor.map_comp, Category.assoc,
        Category.assoc]
      exact congrArg (habiroAtOne.map (e.hom.app A) ≫ ·) h2)

end CompletedZigzag

/-- In each degree the comparison is adjoint to the restricted unit over the Taylor ring. -/
theorem normalizedToReduced_f (A : SmoothZ) (n : ℕ) :
    (normalizedToReduced.app A).f n =
      ((ModuleCat.extendRestrictScalarsAdj (completedBaseAug.comp taylor)).homEquiv _ _).symm
        ((ModuleCat.restrictScalars taylor).map ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app
          ((cochains.obj A).X n))) := by rfl

end NaturalDeRham

end Masullo.ADII.Affine
