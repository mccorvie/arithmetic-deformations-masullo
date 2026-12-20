module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.AffineCharts
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ExactRestriction
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothSite_Imports

/-! # Smooth schemes and the small étale sites

Use the restriction of the big étale topology to smooth schemes over
the integers. The forgetful functor from each small site is continuous
and cocontinuous, with pseudofiltered categories for left Kan extension
on presheaves.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.SmoothSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ι" => Descent.smoothSchemes.ι
local notation "Et" => Scheme.etaleTopology
local notation "J" => (Functor.restrictedTopology ι Et)

/-- An étale scheme over a smooth scheme is smooth. -/
public theorem smooth_source (Y : SmSch) {X : Scheme} (f : X ⟶ Y.obj) (hf : Etale f) :
    Descent.smoothSchemes X := by
  have hY : Smooth (specZIsTerminal.from Y.obj) := Y.property
  change Smooth (specZIsTerminal.from X)
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from X) (f ≫ specZIsTerminal.from Y.obj)]
  infer_instance

private theorem locallyDense : (ι).LocallyCoverDense Et := by
  constructor
  intro Z T
  obtain ⟨U, hU⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp T.property
  refine (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨U, ?_⟩
  rintro _ _ ⟨j⟩
  let g : (⟨U.X j, smooth_source Z (U.f j) (U.map_prop j)⟩ : SmSch) ⟶ Z :=
    ObjectProperty.homMk (U.f j)
  exact Sieve.image_mem_functorPushforward ι _ (f := g) (hU _ _ ⟨j⟩)

attribute [local instance] locallyDense

/-- The affine open cover gives density of the smooth affine basis. -/
public theorem dense : smoothSpec.IsCoverDense J := by
  constructor
  intro Z
  rw [Functor.mem_restrictedTopology_iff]
  apply Scheme.zariskiTopology_le_etaleTopology
  refine Scheme.zariskiTopology.superset_covering ?_ Z.obj.affineCover.mem_grothendieckTopology
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (Z.obj.affineCover.f j) := Z.obj.affineCover.map_prop j
  have he : Etale (Z.obj.affineCover.f j) := inferInstance
  let U : Z.obj.AffineEtale := @Scheme.AffineEtale.mk _ _ (Z.obj.affineCover.f j) he
  let A := (Descent.chartRings Z).obj (op U)
  let g : smoothSpec.obj (op A) ⟶ Z := ObjectProperty.homMk U.hom
  exact Sieve.image_mem_functorPushforward ι (Sieve.coverByImage smoothSpec Z)
    (f := g) (Presieve.in_coverByImage smoothSpec g)

variable (Y : SmSch)

/-- Forget the map to the base of the small étale site. -/
@[expose] public def forget : Y.obj.Etale ⥤ SmSch where
  obj U := ⟨U.left, smooth_source Y U.hom U.prop⟩
  map f := ObjectProperty.homMk f.left

private theorem loc :
    (Scheme.Etale.forget Y.obj).LocallyCoverDense ((Et).over Y.obj) := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{0}) := inferInstance
  exact @Scheme.locallyCoverDense_of_le (@Etale) (@Etale) Y.obj
    h.toIsStableUnderComposition inferInstance h le_rfl

attribute [local instance] loc

private theorem cover : CoverPreserving Y.obj.smallEtaleTopology J (forget Y) := by
  constructor
  intro U S h
  rw [Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
  exact ((Scheme.Etale.forget Y.obj).coverPreserving_restrictedTopology
    ((Et).over Y.obj) |>.comp _ _ ((Et).over_forget_coverPreserving Y.obj)).cover_preserve h

/-- Any covering lifts to a covering of the small site. -/
public theorem cocontinuous : (forget Y).IsCocontinuous Y.obj.smallEtaleTopology J := by
  have : (forget Y ⋙ ι).IsCocontinuous Y.obj.smallEtaleTopology Et :=
    isCocontinuous_comp (Scheme.Etale.forget Y.obj) (Over.forget Y.obj)
      ((Scheme.Etale.forget Y.obj).restrictedTopology ((Et).over Y.obj)) ((Et).over Y.obj)
  constructor
  intro U S h
  have h' := (forget Y ⋙ ι).cover_lift Y.obj.smallEtaleTopology Et (U := U)
    (S := S.functorPushforward ι) (Functor.mem_restrictedTopology_iff.mp h)
  rw [Sieve.functorPullback_comp, (Sieve.fullyFaithfulFunctorGaloisCoinsertion ι _).u_l_eq] at h'
  exact h'

private theorem square {A B C : Y.obj.Etale} (a : A ⟶ C) (b : B ⟶ C) {X : SmSch}
    (f : X ⟶ (forget Y).obj A) (g : X ⟶ (forget Y).obj B)
    (h : f ≫ (forget Y).map a = g ≫ (forget Y).map b) :
    ∃ (T : Y.obj.Etale) (p : T ⟶ A) (q : T ⟶ B) (r : X ⟶ (forget Y).obj T),
      p ≫ a = q ≫ b ∧ r ≫ (forget Y).map p = f ∧ r ≫ (forget Y).map q = g := by
  have hb : Etale b.left := MorphismProperty.of_postcomp (@Etale) b.left C.hom C.prop
    (b.w.symm ▸ B.prop)
  have ha : Etale A.hom := A.prop
  let T : Y.obj.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst a.left b.left ≫ A.hom)
    (inferInstanceAs (Etale _))
  let p : T ⟶ A := MorphismProperty.Over.homMk (pullback.fst a.left b.left) rfl
  let q : T ⟶ B := MorphismProperty.Over.homMk (pullback.snd a.left b.left) (by
    change _ = pullback.fst a.left b.left ≫ A.hom
    rw [← MorphismProperty.Over.w b, ← MorphismProperty.Over.w a]
    exact (Category.assoc _ b.left C.hom).symm.trans
      ((congrArg (fun t => t ≫ C.hom) (pullback.condition (f := a.left) (g := b.left)).symm).trans
        (Category.assoc _ a.left C.hom)))
  have h' : f.hom ≫ a.left = g.hom ≫ b.left := congrArg (fun m => m.hom) h
  let r : X ⟶ (forget Y).obj T := ObjectProperty.homMk (pullback.lift f.hom g.hom h')
  refine ⟨T, p, q, r, ?_,ObjectProperty.hom_ext _ (pullback.lift_fst _ _ _),
    ObjectProperty.hom_ext _ (pullback.lift_snd _ _ _)⟩
  apply MorphismProperty.Over.Hom.ext
  exact pullback.condition (f := a.left) (g := b.left)

private theorem compatible : CompatiblePreserving.{1} J (forget Y) := by
  constructor
  intro F Z S x hx A B X f g a b ha hb h
  obtain ⟨T, p, q, r, e,hp,hq⟩ := square Y a b f g h
  rw [← hp, ← hq, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp,
    types_comp_apply, types_comp_apply]
  exact congrArg (F.obj.map r.op) (hx p q ha hb e)

/-- Restriction to the small étale site takes sheaves to sheaves. -/
public theorem continuous : (forget Y).IsContinuous Y.obj.smallEtaleTopology J :=
  Functor.isContinuous_of_coverPreserving (compatible Y) (cover Y)

private theorem parallel {A B : Y.obj.Etale} (a b : A ⟶ B) {X : SmSch}
    (f : X ⟶ (forget Y).obj A)
    (h : f ≫ (forget Y).map a = f ≫ (forget Y).map b) :
    ∃ (T : Y.obj.Etale) (p : T ⟶ A) (r : X ⟶ (forget Y).obj T),
      p ≫ a = p ≫ b ∧ r ≫ (forget Y).map p = f := by
  let Z : Y.obj.Etale := Scheme.Etale.mk (pullback.fst B.hom B.hom ≫ B.hom)
  have e : a.left ≫ B.hom = b.left ≫ B.hom :=
    (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm
  let m : A ⟶ Z := MorphismProperty.Over.homMk (pullback.lift a.left b.left e)
    ((pullback.lift_fst_assoc _ _ _ _).trans (MorphismProperty.Over.w a))
  let d : B ⟶ Z := MorphismProperty.Over.homMk (pullback.diagonal B.hom)
    (pullback.diagonal_fst_assoc _ _)
  have hm : f ≫ (forget Y).map m = (f ≫ (forget Y).map a) ≫ (forget Y).map d := by
    apply ObjectProperty.hom_ext
    change f.hom ≫ pullback.lift _ _ _ = (f.hom ≫ a.left) ≫ pullback.diagonal B.hom
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact congrArg (fun t => f.hom ≫ t) (pullback.lift_fst a.left b.left e)
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact (congrArg (fun t => f.hom ≫ t) (pullback.lift_snd a.left b.left e)).trans
        (congrArg (fun g => g.hom) h.symm)
  obtain ⟨T, p, q, r, eq,hp,_⟩ := square Y m d f _ hm
  refine ⟨T, p, r, MorphismProperty.Over.Hom.ext ?_,hp⟩
  have ee : p.left ≫ pullback.lift a.left b.left e = q.left ≫ pullback.diagonal B.hom :=
    congrArg (fun t => t.left) eq
  have he := congrArg (fun t => t ≫ pullback.fst B.hom B.hom) ee
  have he' := congrArg (fun t => t ≫ pullback.snd B.hom B.hom) ee
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd, Category.comp_id] at he he'
  exact he.trans he'.symm

/-- Pullbacks provide cocones on spans. Pullback along the diagonal
provides cocones on parallel pairs. -/
public theorem exactIndex (X : SmSchᵒᵖ) :
    AffineRestriction.ExactIndex (CostructuredArrow (forget Y).op X) := by
  constructor
  · intro x y z a b
    have h : y.hom.unop ≫ (forget Y).map a.left.unop =
        z.hom.unop ≫ (forget Y).map b.left.unop :=
      congrArg Quiver.Hom.unop ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
    obtain ⟨T, p, q, r, e,hp,hq⟩ := square Y a.left.unop b.left.unop y.hom.unop z.hom.unop h
    refine ⟨CostructuredArrow.mk (Y := op T) r.op,
      CostructuredArrow.homMk p.op (congrArg Quiver.Hom.op hp),
      CostructuredArrow.homMk q.op (congrArg Quiver.Hom.op hq), ?_⟩
    exact CostructuredArrow.hom_ext _ _ (congrArg Quiver.Hom.op e)
  · intro x y a b
    have h : y.hom.unop ≫ (forget Y).map a.left.unop =
        y.hom.unop ≫ (forget Y).map b.left.unop :=
      congrArg Quiver.Hom.unop ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
    obtain ⟨T, p, r, e,hp⟩ := parallel Y a.left.unop b.left.unop y.hom.unop h
    refine ⟨CostructuredArrow.mk (Y := op T) r.op,
      CostructuredArrow.homMk p.op (congrArg Quiver.Hom.op hp), ?_⟩
    exact CostructuredArrow.hom_ext _ _ (congrArg Quiver.Hom.op e)

end Masullo.Complete.UncompletedCrystalline.SmoothSite
