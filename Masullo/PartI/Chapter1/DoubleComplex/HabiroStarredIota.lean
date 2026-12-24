module

public import Masullo.PartI.Chapter1.DoubleComplex.LocalizedColumn
public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Coefficients
import Masullo.PartI.Chapter1.DoubleComplex.HabiroStarredIota_Imports

/-! Complete, Theorem I.1.7.1.1, pp. 46–48.

Compare the raw starred columns over the Habiro ring with the Taylor columns
at q = 1. The old-block maps agree on this fibre, so the divided-power
contraction applies. Normalization is a retract and the total complex is
first quadrant. Finally multiplication by h on the cone is invertible,
which gives the derived comparison at each finite Taylor precision.
-/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory SimplexCategory Hab Scholze.RelativeNerve Scholze.RelativeTotal
open HomologicalComplex AlgebraicTopology
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h
local notation "upN" => ComplexShape.up ℕ
local notation "U₀" => Taylor.underlying
local notation "ev" => Polynomial.evalRingHom (1 : ℤ)
attribute [local instance] affineTensorSigns HasDerivedCategory.standard

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. Termwise reduction of Habiro
modules at the integral Taylor point. -/
@[expose] def redHab :=
  (ModuleCat.extendScalars.{0,0,0} TaylorNerve.aug).mapHomologicalComplex upN

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. Termwise reduction of the
Taylor model by polynomial evaluation at one. -/
@[expose] def redS :=
  (ModuleCat.extendScalars.{0,0,0} ev).mapHomologicalComplex upN

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
local notation "I[" n "]" => Fin n ↪o Fin e

section Columns

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)

/-- Paper: Complete (I.1.7.1.1), p. 47. The column before normalization,
with the Jackson differential in the last block only. -/
@[expose] def rawHabiroColumn (a : ℕ) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  ((Framed.exterior (fun i => (Alt).map (U.habiroStarDerivative i))
    (fun i j a => envelopePartial_commute (U.blocks (a+1))
      (finProdFinEquiv (Fin.last (a+1), i)) (finProdFinEquiv (Fin.last (a+1), j)))).flip).X a

private theorem rawHabiroColumn_d (a n : ℕ) :
    (rawHabiroColumn U a).d n (n+1) =
      Framed.wedge (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n := by
  exact (congrArg (fun g => HomologicalComplex.Hom.f g a)
    (Framed.exterior_d (fun i => (Alt).map (U.habiroStarDerivative i))
      (fun i j a => envelopePartial_commute (U.blocks (a+1))
      (finProdFinEquiv (Fin.last (a+1), i)) (finProdFinEquiv (Fin.last (a+1), j))) n)).trans
      (Framed.exteriorStep_f _ n a)

private def rawOldZeroForm (a : ℕ) :
    (Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌ ⟶ (rawHabiroColumn U a).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ : I[0] =>
    ((Functor.whiskerRight U.includeOldHabiro (U₀)).app ⦋a⦌).hom)

private theorem rawOldZeroForm_closed (a : ℕ) :
    rawOldZeroForm U a ≫ (rawHabiroColumn U a).d 0 1 = 0 := by
  rw [rawHabiroColumn_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  refine (Framed.wedge_apply (fun i => (U.habiroStarDerivative i).app ⦋a⦌)
    0 (rawOldZeroForm U a x) I).trans (Finset.sum_eq_zero fun j _ => ?_)
  have hz : (U.habiroStarDerivative (I j)).app ⦋a⦌ (rawOldZeroForm U a x
      (j.succAboveOrderEmb.trans I)) = 0 := U.habiroStarPartial_old a (I j) x
  rw [hz, smul_zero]

/-- Paper: Complete (I.1.7.1.2), p. 47. The map into the unnormalized
column in degree zero induced by including all old labels. -/
def rawHabiroAug (a : ℕ) :
    (CochainComplex.single₀ (ModuleCat Habiro)).obj
      ((Hab.cech habiroData U ⋙ (U₀)).obj ⦋a⦌) ⟶ rawHabiroColumn U a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨rawOldZeroForm U a, rawOldZeroForm_closed U a⟩

private theorem rawHabiroAug_f (a : ℕ) :
    (rawHabiroAug U a).f 0 = rawOldZeroForm U a :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- Paper: Complete (I.1.7.1.2), p. 47. The degree-zero coefficient
is the old-block inclusion on the Habiro envelope. -/
theorem rawHabiroAug_apply (a : ℕ) (x : (U.blocks a).habiroEnvelope) (I : I[0]) :
    (U.rawHabiroAug a).f 0 x I = U.includeOldHabiro.app ⦋a⦌ x := by
  rw [rawHabiroAug_f]
  rfl

private theorem old_closed (a : ℕ) (i : Fin e) (x : (U.blocks a).coeff) :
    U.starPartial a i (U.blockMap Fin.castSucc x) = 0 := by
  refine Framed.rename_partial_zero (U.blocks a) (U.blocks (a+1)) (blockIndex Fin.castSucc)
    (finProdFinEquiv (Fin.last (a+1), i)) ?_ (U.blockIndex_eval Fin.castSucc) x
  intro j he
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst (finProdFinEquiv.injective he))

private theorem rawColumn_d (a n : ℕ) : (U.rawColumn a).d n (n+1) =
    ModuleCat.ofHom (jacksonDifferential (U.starPartial a) n) := by
  simp only [rawColumn, jacksonComplex, CochainComplex.of_d]

private def oldForm (a : ℕ) : ModuleCat.of S (U.blocks a).coeff ⟶ (U.rawColumn a).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ : I[0] => (U.blockMap Fin.castSucc).toLinearMap)

private theorem oldForm_closed (a : ℕ) :
    oldForm U a ≫ (U.rawColumn a).d 0 1 = 0 := by
  rw [rawColumn_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  change jacksonDifferential (U.starPartial a) 0 (fun _ => U.blockMap Fin.castSucc x) I = 0
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, old_closed, smul_zero, Finset.sum_const_zero]

/-- Paper: Complete Theorem I.1.7.1.1, pp. 47–48. The old-block inclusion
for the Taylor coefficients, concentrated in exterior degree zero. -/
def oldAug (a : ℕ) :
    (CochainComplex.single₀ (ModuleCat S)).obj (ModuleCat.of S (U.blocks a).coeff) ⟶
      U.rawColumn a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨oldForm U a, oldForm_closed U a⟩

/-- Paper: Complete (I.1.7.1.2), p. 47. The old Taylor coefficients
give constant zero-forms, with the last block omitted. -/
theorem oldAug_apply (a : ℕ) (x : (U.blocks a).coeff) (I : I[0]) :
    (U.oldAug a).f 0 x I = U.blockMap Fin.castSucc x := by
  rw [show (U.oldAug a).f 0 = oldForm U a from
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _]
  rfl

end Columns

section Residues

open TaylorNerve
open scoped Pointwise

private theorem residue_exact {A : Type} [CommRing A] (φ : A →+* ℤ) (t : A)
    (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {t}) (M : ModuleCat.{0} A) :
    Function.Surjective (residue φ M) ∧
      ∀ x, residue φ M x = 0 ↔ ∃ y : M, x = t • y := by
  obtain ⟨v, hv⟩ := Scholze.Projectivity.scalar_quotient φ hφ.1 M
  constructor
  · intro x
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (v x)
    exact ⟨y, v.injective ((hv y).trans hy)⟩
  · intro x
    change (ModuleCat.extendRestrictScalarsAdj φ).unit.app M x = 0 ↔ _
    rw [← v.injective.eq_iff, hv, map_zero, Submodule.Quotient.mk_eq_zero,
      hφ.2, Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy.symm⟩⟩

private theorem eval_quotient : Function.Surjective ev ∧ RingHom.ker ev = Ideal.span {h} := by
  exact ⟨Polynomial.eval_surjective _, by rw [Polynomial.ker_evalRingHom, map_one]; rfl⟩

-- A common set of representatives compares the two scalar extensions.
private theorem residue_iso {M : ModuleCat.{0} Habiro} {N : ModuleCat.{0} S}
    (g : M →+ N)
    (hd : ∀ y : N, ∃ (x : M) (z : N), y = g x + h • z)
    (hk : ∀ x : M, (∃ z : N, g x = h • z) ↔ ∃ y : M, x = H • y) :
    ∃ E : (ModuleCat.extendScalars aug).obj M ≅ (ModuleCat.extendScalars ev).obj N,
      ∀ x, E.hom (residue aug M x) = residue ev N (g x) := by
  obtain ⟨hs, hp⟩ := residue_exact aug H aug_quotient M
  obtain ⟨ht, hq⟩ := residue_exact ev h eval_quotient N
  let p := residue aug M
  let q := (residue ev N).comp g.toIntLinearMap
  have he (x : M) : p x = 0 ↔ q x = 0 := (hp x).trans ((hq (g x)).trans (hk x)).symm
  have hker : LinearMap.ker p ≤ LinearMap.ker q := fun x hx => (he x).mp hx
  let f := p.liftOfSurjective hs ⟨q, hker⟩
  have hf (x : M) : f (p x) = q x := LinearMap.equivOfSurjective_apply hs hker
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := hs y
    exact (he x).mpr ((hf x).symm.trans hy)
  have hu : Function.Surjective f := by
    intro y
    obtain ⟨w, rfl⟩ := ht y
    obtain ⟨x, z, rfl⟩ := hd w
    refine ⟨p x, (hf x).trans ?_⟩
    rw [map_add, (hq _).mpr ⟨z, rfl⟩, add_zero]
    rfl
  exact ⟨(LinearEquiv.ofBijective f ⟨hi, hu⟩).toModuleIso, hf⟩

private def expandForms (a n : ℕ) :
    (U.rawHabiroColumn a).X n →+ (U.rawColumn a).X n where
  toFun x I := ringTaylor (U.blocks (a+1)) (x I)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

private theorem forms_iso (a n : ℕ) :
    ∃ E : (redHab.obj (U.rawHabiroColumn a)).X n ≅ (redS.obj (U.rawColumn a)).X n,
      ∀ x, E.hom (residue aug _ x) = residue ev _ (expandForms U a n x) := by
  refine residue_iso (M := (U.rawHabiroColumn a).X n) (N := (U.rawColumn a).X n)
    (expandForms U a n) ?_ ?_
  · intro y
    choose x z hz using fun I => Framed.ringTaylor_dense (U.blocks (a+1)) (y I)
    exact ⟨x, z, funext hz⟩
  · intro x
    constructor
    · rintro ⟨z, hz⟩
      choose y hy using fun I => (Framed.ringTaylor_div (U.blocks (a+1)) (x I)).mp
        ⟨z I, congrFun hz I⟩
      exact ⟨y, funext hy⟩
    · rintro ⟨y, hy⟩
      choose z hz using fun I => (Framed.ringTaylor_div (U.blocks (a+1)) (x I)).mpr
        ⟨y I, congrFun hy I⟩
      exact ⟨z, funext hz⟩

private theorem expandForms_d (a n : ℕ) (x : (U.rawHabiroColumn a).X n) :
    (U.rawColumn a).d n (n+1) (expandForms U a n x) =
      expandForms U a (n+1) ((U.rawHabiroColumn a).d n (n+1) x) := by
  rw [rawColumn_d, rawHabiroColumn_d]
  funext I
  let V := U.blocks (a+1)
  let t : V.habiroEnvelope →+ V.coeff := (ringTaylor V).toAddMonoidHom
  let D : Fin e → (ModuleCat.of S V.coeff ⟶ ModuleCat.of S V.coeff) :=
    fun i => ModuleCat.ofHom (U.starPartial a i)
  refine (Framed.wedge_apply D n (expandForms U a n x) I).trans ?_
  refine Eq.trans ?_ (congrArg t (Framed.wedge_apply
    (fun i => (U.habiroStarDerivative i).app ⦋a⦌) n x I)).symm
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul]
  exact congrArg (((-1 : ℤ)^j.val) • ·)
    (Framed.ringTaylor_partial V (finProdFinEquiv (Fin.last (a+1), I j))
      (x (j.succAboveOrderEmb.trans I))).symm

end Residues

section ColumnComparison

open TaylorNerve

private theorem forms_iso_comm (a n : ℕ) :
    (forms_iso U a n).choose.hom ≫ (redS.obj (U.rawColumn a)).d n (n+1) =
      (redHab.obj (U.rawHabiroColumn a)).d n (n+1) ≫ (forms_iso U a (n+1)).choose.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (residue_exact aug H aug_quotient ((U.rawHabiroColumn a).X n)).1 y
  change (ModuleCat.extendScalars ev).map ((U.rawColumn a).d n (n+1))
    ((forms_iso U a n).choose.hom (residue aug _ x)) =
    (forms_iso U a (n+1)).choose.hom
      ((ModuleCat.extendScalars aug).map ((U.rawHabiroColumn a).d n (n+1)) (residue aug _ x))
  rw [(forms_iso U a n).choose_spec, residue_map, residue_map,
    (forms_iso U a (n+1)).choose_spec, expandForms_d]

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. Taylor expansion identifies
the raw starred columns modulo h, including their vertical differentials. -/
def modHColumn (a : ℕ) :
    redHab.obj (U.rawHabiroColumn a) ≅ redS.obj (U.rawColumn a) :=
  Hom.isoOfComponents (fun n => (forms_iso U a n).choose)
    (by rintro n _ rfl; exact forms_iso_comm U a n)

local notation "B[" a "]" => CategoryTheory.Functor.obj (Hab.cech habiroData U ⋙ (U₀)) ⦋a⦌
local notation "C[" a "]" => ModuleCat.of S (coeff (blocks U a))

private theorem coeff_iso (a : ℕ) :
    ∃ E : (ModuleCat.extendScalars aug).obj B[a] ≅ (ModuleCat.extendScalars ev).obj C[a],
      ∀ x : (B[a] : ModuleCat Habiro),
        E.hom (residue aug _ x) = residue ev C[a] (ringTaylor (U.blocks a) x) :=
  residue_iso (M := B[a]) (N := C[a]) (ringTaylor (U.blocks a)).toAddMonoidHom
    (Framed.ringTaylor_dense (U.blocks a)) (Framed.ringTaylor_div (U.blocks a))

-- Interchange between extension of scalars and the single in degree zero.
private def singleRed {A : Type} [CommRing A] (φ : A →+* ℤ) (M : ModuleCat.{0} A) :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex upN).obj
      ((CochainComplex.single₀ (ModuleCat A)).obj M) ≅
    (CochainComplex.single₀ (ModuleCat ℤ)).obj ((ModuleCat.extendScalars φ).obj M) :=
  (singleMapHomologicalComplex (ModuleCat.extendScalars φ) upN 0).app M

private theorem singleRed_inv {A : Type} [CommRing A] (φ : A →+* ℤ) (M : ModuleCat.{0} A) :
    (singleRed φ M).inv.f 0 = 𝟙 ((ModuleCat.extendScalars φ).obj M) := by
  exact (singleMapHomologicalComplex_inv_app_self (ModuleCat.extendScalars φ) upN 0 M).trans
    (by rw [show (singleObjXSelf upN 0 ((ModuleCat.extendScalars φ).obj M)).hom = 𝟙 _ from rfl,
      show (singleObjXSelf upN 0 M).inv = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, Category.id_comp])

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. The Taylor identification
on the old blocks in exterior degree zero after reduction modulo h. -/
def modHOld (a : ℕ) :
    redHab.obj ((CochainComplex.single₀ (ModuleCat Habiro)).obj B[a]) ≅
      redS.obj ((CochainComplex.single₀ (ModuleCat S)).obj C[a]) :=
  singleRed aug B[a] ≪≫ (CochainComplex.single₀ (ModuleCat ℤ)).mapIso
    (coeff_iso U a).choose ≪≫ (singleRed ev C[a]).symm

private theorem expand_old (a : ℕ) (x : (B[a] : ModuleCat Habiro)) :
    expandForms U a 0 ((U.rawHabiroAug a).f 0 x) =
      (U.oldAug a).f 0 (ringTaylor (U.blocks a) x) := by
  funext I
  refine Eq.trans ?_ (U.oldAug_apply a (ringTaylor (U.blocks a) x) I).symm
  let f := (Fin.castSucc : Fin (a+1) → Fin (a+2))
  have he : Hab.blockPresentationMap U f =
      (exists_rename (U := U.blocks a) (U.blocks (a+1)) (blockIndex f)
        (U.blockIndex_eval f)).choose :=
    Framed.presentationMap_eq _ _ ((Hab.blockPresentationMap_toRingHom U f).trans
      (exists_rename (U := U.blocks a) (U.blocks (a+1)) (blockIndex f)
        (U.blockIndex_eval f)).choose_spec.symm)
  refine (congrArg (ringTaylor (U.blocks (a+1))) (U.rawHabiroAug_apply a x I)).trans ?_
  erw [U.includeOldHabiro_app]
  have hn := ringTaylor_natural (U.blocks a) (U.blocks (a+1)) (Hab.blockPresentationMap U f) x
  refine hn.trans ?_
  rw [he]
  rfl

/-- Paper: Complete Theorem I.1.7.1.1, p. 48. The column comparison carries
the actual reduced Habiro inclusion to the Taylor old-block inclusion. -/
theorem modH_old (a : ℕ) :
    redHab.map (U.rawHabiroAug a) ≫ (U.modHColumn a).hom =
      (U.modHOld a).hom ≫ redS.map (U.oldAug a) := by
  unfold modHOld redHab redS
  apply (cancel_epi (singleRed aug B[a]).inv).mp
  rw [Iso.trans_hom, Category.assoc (singleRed aug B[a]).hom, Iso.inv_hom_id_assoc,
    Iso.trans_hom, Iso.symm_hom]
  apply from_single_hom_ext
  erw [comp_f, comp_f, comp_f, comp_f, singleRed_inv, singleRed_inv,
    Category.id_comp, Category.comp_id]
  change (ModuleCat.extendScalars aug).map ((U.rawHabiroAug a).f 0) ≫
      (forms_iso U a 0).choose.hom =
    ((CochainComplex.single₀ (ModuleCat ℤ)).map (coeff_iso U a).choose.hom).f 0 ≫
      (ModuleCat.extendScalars ev).map ((U.oldAug a).f 0)
  rw [CochainComplex.single₀_map_f_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (residue_exact aug H aug_quotient B[a]).1 y
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, residue_map,
    (forms_iso U a 0).choose_spec, (coeff_iso U a).choose_spec, residue_map, expand_old]

private theorem rawAug_reduced (a : ℕ) : QuasiIso (redHab.map (U.rawHabiroAug a)) := by
  obtain ⟨p, hp, ⟨ht⟩⟩ := U.column_reduced_contraction a (U.oldAug a) (U.oldAug_apply a)
  let E : HomotopyEquiv _ _ := ⟨redS.map (U.oldAug a), p, Homotopy.ofEq hp, ht⟩
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (U.modHOld a) (U.modHColumn a) (U.modH_old a).symm)).mpr E.quasiIso_hom

end ColumnComparison

section Normalization

-- The projection to the joint kernel commutes with both the old-block
-- map and all the starred derivatives.
private def normalizationInclusion {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    ((normalization A).obj X).X a ⟶ X.obj ⦋a⦌ :=
  ModuleCat.ofHom (term X a).subtype

private def normalizationRetraction {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    X.obj ⦋a⦌ ⟶ ((normalization A).obj X).X a :=
  ModuleCat.ofHom (Framed.normProj X a)

private theorem normalizationInclusion_natural {A : Type} [CommRing A]
    {X Y : CosimplicialObject (ModuleCat.{0} A)} (f : X ⟶ Y) (a : ℕ) :
    ((normalization A).map f).f a ≫ normalizationInclusion Y a =
      normalizationInclusion X a ≫ f.app ⦋a⦌ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => normalization_map_val f a x)

private theorem normalizationRetraction_split {A : Type} [CommRing A]
    (X : CosimplicialObject (ModuleCat.{0} A)) (a : ℕ) :
    normalizationInclusion X a ≫ normalizationRetraction X a = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Framed.normProj_fixed X a x)

private theorem normalizationRetraction_natural {A : Type} [CommRing A]
    {X Y : CosimplicialObject (ModuleCat.{0} A)} (f : X ⟶ Y) (a : ℕ) :
    f.app ⦋a⦌ ≫ normalizationRetraction Y a =
      normalizationRetraction X a ≫ ((normalization A).map f).f a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (Framed.normProj_natural X Y a (f.app ⦋a⦌).hom.toAddMonoidHom
    (fun φ z => ConcreteCategory.congr_hom (f.naturality φ) z) x).trans
      (normalization_map_val f a (Framed.normProj X a x)).symm

private def normalizedHabiroAug (a : ℕ) :
    (CochainComplex.single₀ (ModuleCat Habiro)).obj (U.habiroCochains.X a) ⟶
      U.habiroBicomplex.X a :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨U.oldZeroForm a, U.oldZeroForm_vertical a⟩

private theorem normalizedHabiroAug_f (a : ℕ) :
    (normalizedHabiroAug U a).f 0 = U.oldZeroForm a :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def columnInclusion (a : ℕ) :
    U.habiroBicomplex.X a ⟶ rawHabiroColumn U a :=
  CochainComplex.ofHom
    (fun n => Framed.copies I[n] (normalizationInclusion (U.habiroStarred ⋙ (U₀)) a))
    (fun n => by
      rw [U.habiroBicomplex_vertical, rawHabiroColumn_d]
      exact Framed.wedge_natural _ _ _ (fun i =>
        normalizationInclusion_natural (U.habiroStarDerivative i) a) n)

private def columnRetraction (a : ℕ) :
    rawHabiroColumn U a ⟶ U.habiroBicomplex.X a :=
  CochainComplex.ofHom
    (fun n => Framed.copies I[n] (normalizationRetraction (U.habiroStarred ⋙ (U₀)) a))
    (fun n => by
      rw [rawHabiroColumn_d, U.habiroBicomplex_vertical]
      exact Framed.wedge_natural _ _ _ (fun i =>
        normalizationRetraction_natural (U.habiroStarDerivative i) a) n)

private theorem columnRetraction_split (a : ℕ) :
    columnInclusion U a ≫ columnRetraction U a = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  exact ConcreteCategory.congr_hom (normalizationRetraction_split
    (U.habiroStarred ⋙ (U₀)) a) (x I)

private def normalizedAug_retract (a : ℕ) :
    RetractArrow (normalizedHabiroAug U a) (rawHabiroAug U a) := by
  let X := Hab.cech habiroData U ⋙ (U₀)
  let single := CochainComplex.single₀ (ModuleCat Habiro)
  let inc := normalizationInclusion X a
  let pr := normalizationRetraction X a
  have hi : single.map inc ≫ rawHabiroAug U a =
      normalizedHabiroAug U a ≫ columnInclusion U a := by
    apply from_single_hom_ext
    change (single.map inc).f 0 ≫ (rawHabiroAug U a).f 0 =
      (normalizedHabiroAug U a).f 0 ≫ (columnInclusion U a).f 0
    rw [CochainComplex.single₀_map_f_zero, rawHabiroAug_f, normalizedHabiroAug_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact (U.oldCochains_val a x).symm
  have hp : single.map pr ≫ normalizedHabiroAug U a =
      rawHabiroAug U a ≫ columnRetraction U a := by
    apply from_single_hom_ext
    change (single.map pr).f 0 ≫ (normalizedHabiroAug U a).f 0 =
      (rawHabiroAug U a).f 0 ≫ (columnRetraction U a).f 0
    rw [CochainComplex.single₀_map_f_zero, rawHabiroAug_f, normalizedHabiroAug_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext I
    exact ConcreteCategory.congr_hom
      (normalizationRetraction_natural (Functor.whiskerRight U.includeOldHabiro (U₀)) a).symm x
  refine ⟨Arrow.homMk (single.map inc) (columnInclusion U a) hi,
    Arrow.homMk (single.map pr) (columnRetraction U a) hp, ?_⟩
  apply Arrow.hom_ext
  · change single.map inc ≫ single.map pr = 𝟙 _
    rw [← single.map_comp, normalizationRetraction_split, single.map_id]
  · exact columnRetraction_split U a

private theorem normalizedAug_reduced (a : ℕ) :
    let F := ModuleCat.extendScalars.{0,0,0} TaylorNerve.aug
    ∃ f : (CochainComplex.single₀ (ModuleCat ℤ)).obj (F.obj (U.habiroCochains.X a)) ⟶
        redHab.obj (U.habiroBicomplex.X a),
      f.f 0 = F.map (U.oldZeroForm a) ∧ QuasiIso f := by
  intro F
  have := rawAug_reduced U a
  have hq : QuasiIso (redHab.map (normalizedHabiroAug U a)) :=
    quasiIso_of_retractArrow ((normalizedAug_retract U a).map redHab)
  let E := singleRed TaylorNerve.aug (U.habiroCochains.X a)
  unfold redHab at hq ⊢
  refine ⟨E.inv ≫ (F.mapHomologicalComplex upN).map (normalizedHabiroAug U a), ?_, quasiIso_comp _ _⟩
  erw [comp_f, singleRed_inv, Category.id_comp]
  exact congrArg F.map (normalizedHabiroAug_f U a)

end Normalization

section Total

open HomologicalComplex₂.TotalMap

private theorem quasiIso_of_columns {T : Type} [CommRing T]
    (C : CochainComplex (ModuleCat.{0} T) ℕ) (B : HomologicalComplex₂ (ModuleCat.{0} T) upN upN)
    (i : ∀ a, C.X a ⟶ (B.X a).X 0)
    (hc : ∀ a, i a ≫ (B.d a (a+1)).f 0 = C.d a (a+1) ≫ i (a+1))
    (hcol : ∀ a, ∃ f : (CochainComplex.single₀ (ModuleCat T)).obj (C.X a) ⟶ B.X a,
      f.f 0 = i a ∧ QuasiIso f)
    (v : C ⟶ B.total upN)
    (hv : ∀ a, v.f a = i a ≫ B.ιTotal upN a 0 a rfl) : QuasiIso v := by
  choose f hf hq using hcol
  let u : ((CochainComplex.single₀ (ModuleCat T)).mapHomologicalComplex upN).obj C ⟶ B :=
    { f := f
      comm' := by
        rintro a _ rfl
        apply HomologicalComplex.from_single_hom_ext
        change (f a ≫ B.d a (a+1)).f 0 =
          ((CochainComplex.single₀ _).map (C.d a (a+1)) ≫ f (a+1)).f 0
        rw [comp_f, comp_f, hf, hf, CochainComplex.single₀_map_f_zero, hc] }
  exact AffineCris.quasiIso_of_rowEdge C u hq v
    (fun a => (hv a).trans (congrArg (· ≫ B.ιTotal upN a 0 a rfl) (hf a).symm))

-- Under the total complex comparison, the image of the old coefficient
-- inclusion is supported on precisely the summand of vertical degree zero.
private theorem iota_reduced : QuasiIso (redHab.map U.habiroIota) := by
  let F := ModuleCat.extendScalars.{0,0,0} TaylorNerve.aug
  have : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} TaylorNerve.aug).left_adjoint_additive
  unfold redHab
  let E := totalIso (c₁₂ := upN) F U.habiroBicomplex
  refine (quasiIso_iff_comp_right _ E.inv).mp ?_
  refine quasiIso_of_columns ((F.mapHomologicalComplex upN).obj U.habiroCochains)
    (mapBicomplex F U.habiroBicomplex) (fun a => F.map (U.oldZeroForm a)) ?_
    (normalizedAug_reduced U) _ ?_
  · intro a
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (U.oldZeroForm_horizontal a)).trans (F.map_comp _ _))
  · intro a
    erw [comp_f]
    apply (HomologicalComplex.Hom.isoApp E a).comp_inv_eq.mpr
    exact (F.map_comp (U.oldZeroForm a) (U.habiroBicomplex.ιTotal upN a 0 a rfl)).trans
      ((congrArg (F.map (U.oldZeroForm a) ≫ ·)
        (ι_totalMapf (c₁₂ := upN) F U.habiroBicomplex a a 0 rfl).symm).trans
          (Category.assoc _ _ _).symm)

end Total

section Regularity

open Limits

-- Each total degree is a finite coproduct of the regular bidegrees.
private theorem regular_coproduct {ι : Type} [Finite ι] (F : ι → ModuleCat.{0} Habiro)
    {r : Habiro} (hr : ∀ i, IsSMulRegular (F i) r) :
    IsSMulRegular ((∐ F) : ModuleCat.{0} Habiro) r := by
  let e := ((biproduct.isoCoproduct F).symm ≪≫ ModuleCat.biproductIsoPi F).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective (IsSMulRegular.pi hr)

private theorem regular_total (B : HomologicalComplex₂ (ModuleCat.{0} Habiro) (.up ℕ) (.up ℕ))
    {r : Habiro} (hr : ∀ a b, IsSMulRegular ((B.X a).X b) r) (n : ℕ) :
    IsSMulRegular ((B.total (.up ℕ)).X n) r := by
  let π := ComplexShape.π (.up ℕ) (.up ℕ) (.up ℕ)
  let ι := π ⁻¹' ({n} : Set ℕ)
  have hsum (i : ι) : i.val.1 + i.val.2 = n := i.property
  let fst : ι → Fin (n+1) := fun i => ⟨i.val.1, by have := hsum i; omega⟩
  have : Finite ι := Finite.of_injective fst (by
    intro i j hij
    have he : i.val.1 = j.val.1 := congrArg Fin.val hij
    exact Subtype.ext (Prod.ext he (by have := hsum i; have := hsum j; omega)))
  let F : ι → ModuleCat.{0} Habiro := B.toGradedObject.mapObjFun π n
  exact regular_coproduct F (fun i => hr i.val.1 i.val.2)

private theorem regular_extend (K : CochainComplex (ModuleCat.{0} Habiro) ℕ) (t : Habiro)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (i : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) t := by
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    let e := (K.extendXIso ComplexShape.embeddingUpNat hn).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective (hK n)
  · have := ModuleCat.subsingleton_of_isZero
      (K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem cochains_regular (a : ℕ) : IsSMulRegular (U.habiroCochains.X a) H :=
  IsSMulRegular.of_injective (term (Hab.cech habiroData U ⋙ (U₀)) a).subtype
    Subtype.val_injective (habiro_regular (U.blocks a))

private theorem total_regular (n : ℕ) : IsSMulRegular (U.habiroTotal.X n) H := by
  refine regular_total U.habiroBicomplex (fun a j => ?_) n
  have hr : IsSMulRegular (term (U.habiroStarred ⋙ (U₀)) a) H :=
    IsSMulRegular.of_injective (term (U.habiroStarred ⋙ (U₀)) a).subtype Subtype.val_injective
      (habiro_regular (U.blocks (a+1)))
  exact IsSMulRegular.pi (fun _ : Fin j ↪o Fin e => hr)

end Regularity

section Cone

open Limits Pretriangulated TaylorNerve
local notation "reduceH" => ModuleCat.extendScalars aug ⋙ ModuleCat.restrictScalars aug
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat

private theorem reduced_cone_zero {C B : CochainComplex (ModuleCat.{0} Habiro) ℕ} (g : C ⟶ B)
    (hg : QuasiIso (redHab.map g)) :
    IsZero (DerivedCategory.Q.obj (((reduceH).mapHomologicalComplex upZ).obj
      (CochainComplex.mappingCone (extendMap g extN)))) := by
  unfold redHab at hg
  let E := ModuleCat.extendScalars.{0,0,0} aug
  let F := ModuleCat.restrictScalars.{0,0,0} aug
  have : E.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} aug).left_adjoint_additive
  let f := extendMap g extN
  let G := (E ⋙ F).mapHomologicalComplex upZ
  have hq : QuasiIso (G.map f) := by
    apply (quasiIso_mapHomologicalComplex_map_extendMap_iff (E ⋙ F) extN g).mpr
    let e := Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ F)) upN
    have h' : QuasiIso (((E.mapHomologicalComplex upN) ⋙ F.mapHomologicalComplex upN).map g) :=
      quasiIso_map_of_preservesHomology ((E.mapHomologicalComplex upN).map g) F
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app C) (e.app B)
      (e.hom.naturality g).symm)).mp h'
  exact (Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (G.map f))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq)).of_iso
      (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f (E ⋙ F)))

private theorem cone_regular {C B : CochainComplex (ModuleCat.{0} Habiro) ℕ} (g : C ⟶ B)
    (hc : ∀ n, IsSMulRegular (C.X n) H) (hb : ∀ n, IsSMulRegular (B.X n) H) (n : ℤ) :
    IsSMulRegular ((CochainComplex.mappingCone (extendMap g extN)).X n) H := by
  let e := (homotopyCofiber.XIsoBiprod (extendMap g extN) n (n+1) rfl ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  apply IsSMulRegular.of_injective e e.injective
  exact fun _ _ he => Prod.ext (regular_extend C H hc _ (congrArg Prod.fst he))
    (regular_extend B H hb _ (congrArg Prod.snd he))

-- On a termwise regular complex K, the ordinary quotient is the third
-- term of the multiplication triangle K → K → K/h. Use this on the cone.
private theorem scalar_invertible (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hK : ∀ i, IsSMulRegular (K.X i) H)
    (hz : IsZero (DerivedCategory.Q.obj (((reduceH).mapHomologicalComplex upZ).obj K))) :
    IsIso (H • 𝟙 (DerivedCategory.Q.obj K)) := by
  let η := (ModuleCat.extendRestrictScalarsAdj.{0} aug).unit
  let π : K ⟶ ((reduceH).mapHomologicalComplex upZ).obj K := {
    f := fun n => η.app (K.X n)
    comm' := fun i j _ => (η.naturality (K.d i j)).symm }
  have hπ (i : ℤ) : Function.Exact (fun x : K.X i => H • x) (π.f i) :=
    fun x => ((residue_exact aug H aug_quotient (K.X i)).2 x).trans
      (exists_congr fun _ => eq_comm)
  have w : (H • 𝟙 K) ≫ π = 0 := by
    apply HomologicalComplex.hom_ext
    exact fun i => ModuleCat.hom_ext (LinearMap.ext fun x => (hπ i _).mpr ⟨x, rfl⟩)
  have hs : (ShortComplex.mk _ _ w).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i =>
      ModuleCat.shortComplex_shortExact _ (hπ i) (hK i)
        (residue_exact aug H aug_quotient (K.X i)).1
  have hi : IsIso (DerivedCategory.Q.map (H • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hs)).mp hz
  rwa [CategoryTheory.Functor.map_smul, DerivedCategory.Q.map_id] at hi

private theorem iota_cone_invertible : IsIso (H • 𝟙 (DerivedCategory.Q.obj
    (CochainComplex.mappingCone (extendMap U.habiroIota extN)))) :=
  scalar_invertible _ (cone_regular U.habiroIota (cochains_regular U) (total_regular U))
    (reduced_cone_zero U.habiroIota (iota_reduced U))

private theorem iota_reduction_power (s : ℕ) :
    IsIso ((derivedReduction (algebraMap S Habiro (h ^ s))).map
      (DerivedCategory.Q.map (extendMap U.habiroIota extN))) := by
  let f := extendMap U.habiroIota extN
  let W := DerivedCategory.Q.obj (CochainComplex.mappingCone f)
  have hi : IsUnit (H • (1 : CategoryTheory.End W)) :=
    (CategoryTheory.isUnit_iff_isIso _).mpr (iota_cone_invertible U)
  rw [map_pow]
  apply (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished f)
    (IsLeftRegular.pow s (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left)).mpr
  rw [← smul_id_pow]
  exact (CategoryTheory.isUnit_iff_isIso _).mp (hi.pow s)

end Cone

/-- Paper: Complete Theorem I.1.7.1.1, pp. 47–48. For every positive precision
s, the inclusion of the old blocks in (I.1.7.1.2) is an isomorphism after
derived extension from ℋ along the Taylor map to S/(hˢ). -/
theorem isIso_derivedIota_h (s : ℕ) (hs : 1 ≤ s) :
    IsIso (U.derivedIota (Hab.taylorLevel s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  let E := habiroTaylorEquiv (m+1)
  have he : E.toRingHom.comp (Ideal.Quotient.mk _) = taylorLevel (m+1) :=
    RingHom.ext (habiroTaylorEquiv_mk _)
  rw [U.derivedIota_def, ← he]
  exact isIso_baseChange_of_quotient _ E.toRingHom (RingHom.Flat.of_bijective E.bijective)
    _ (iota_reduction_power U (m+1))

end Masullo.ADII.ToricPresentation
