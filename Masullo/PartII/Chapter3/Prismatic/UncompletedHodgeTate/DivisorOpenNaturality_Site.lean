module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Charts
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ExactRestriction
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.Algebra.Category.CommAlgCat.FiniteType

/-! # The étale site of all smooth schemes over the base

Complete, Part II, §II.3.1.3, p. 176. To compare the spectral sequences of different smooth
`A₀`-schemes along arbitrary `A₀`-maps, all of them are computed on one site: the smooth
`A₀`-schemes with the étale topology. The small étale site of every smooth `X` maps to it by a
continuous and cocontinuous functor, and the smooth affine schemes form a dense basis.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.Complete.UncompletedCrystalline

variable (k : Type) [CommRing k]

/-- Paper: Complete §II.3.1.3, p. 176. The smooth schemes over `Spec k`, with all `k`-maps. -/
@[expose] def smoothOver : ObjectProperty (Over (Spec (CommRingCat.of k))) :=
  fun X => Smooth X.hom

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)
local notation "ι" => ObjectProperty.ι (smoothOver k)
local notation "EtS" => GrothendieckTopology.over Scheme.etaleTopology (Spec (CommRingCat.of k))

/-- Paper: Complete §II.3.1.3, p. 176. The étale topology on all smooth `k`-schemes. -/
@[expose] def smoothTopology : GrothendieckTopology Sm := (ι).restrictedTopology EtS

/-- Paper: Complete §II.3.1.3, p. 176. The spectrum of a smooth `k`-algebra, as a smooth
`k`-scheme. -/
@[expose] def smoothSpec : (smoothAlgebras k).FullSubcategoryᵒᵖ ⥤ Sm where
  obj R := ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R.unop.obj))), by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R.unop.obj)))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact R.unop.property⟩
  map {R T} f := ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) f.unop.hom.hom.comp_algebraMap))
  map_id R := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Spec.map_comp (CommRingCat.ofHom g.unop.hom.hom.toRingHom)
      (CommRingCat.ofHom f.unop.hom.hom.toRingHom)

variable {k}

/-- Paper: Complete §II.3.1.3, p. 176. An étale scheme over a smooth `k`-scheme is smooth. -/
theorem smooth_source (Y : Sm) {X : Scheme} (f : X ⟶ Y.obj.left) (hf : Etale f) :
    smoothOver k (Over.mk (f ≫ Y.obj.hom)) := by
  have hY : Smooth Y.obj.hom := Y.property
  change Smooth (f ≫ Y.obj.hom)
  infer_instance

variable (k) in
private theorem over_cover {Z : Over (Spec (CommRingCat.of k))} (S : Sieve Z) :
    S ∈ (EtS) Z ↔ Sieve.functorPushforward (Over.forget _) S ∈ Scheme.etaleTopology Z.left :=
  Iff.rfl

variable (k) in
private theorem locallyDense : (ι).LocallyCoverDense EtS := by
  constructor
  intro Z T
  have hT := (over_cover k _).mp T.property
  obtain ⟨U, hU⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp hT
  refine (over_cover k _).mpr ((Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr ⟨U, ?_⟩)
  rintro _ _ ⟨j⟩
  let g : (⟨Over.mk (U.f j ≫ Z.obj.hom), smooth_source Z (U.f j) (U.map_prop j)⟩ : Sm) ⟶ Z :=
    ObjectProperty.homMk (Over.homMk (U.f j))
  have h : T.1 g.hom := (Sieve.overEquiv_iff T.1 (U.f j)).mp (hU _ _ ⟨j⟩)
  exact Sieve.image_mem_functorPushforward (Over.forget _) _ (f := g.hom)
    (Sieve.image_mem_functorPushforward ι _ (f := g) h)

attribute [local instance] locallyDense

private theorem mem_iff {Z : Sm} (S : Sieve Z) :
    S ∈ smoothTopology k Z ↔
      Sieve.functorPushforward (ι ⋙ Over.forget _) S ∈ Scheme.etaleTopology Z.obj.left := by
  rw [smoothTopology, Functor.mem_restrictedTopology_iff, over_cover,
    Sieve.functorPushforward_comp]
  rfl

private theorem affine_mem (Z : Sm) (A : CommRingCat) (f : Spec A ⟶ Z.obj.left) (hf : Etale f) :
    Sieve.functorPushforward (ι ⋙ Over.forget _) (Sieve.coverByImage (smoothSpec k) Z) f := by
  let p := f ≫ Z.obj.hom
  have hs : Smooth p := smooth_source Z f hf
  let q := Spec.preimage p
  have hq : Spec.map q = p := Spec.map_preimage p
  let := q.hom.toAlgebra
  have hq' : Smooth (Spec.map q) := hq ▸ hs
  let R : (smoothAlgebras k).FullSubcategory :=
    ⟨CommAlgCat.of k A, (HasRingHomProperty.Spec_iff.mp hq').toAlgebra⟩
  let g : (smoothSpec k).obj (op R) ⟶ Z := ObjectProperty.homMk (Over.homMk f hq.symm)
  exact Sieve.image_mem_functorPushforward (ι ⋙ Over.forget _) (Sieve.coverByImage _ Z)
    (f := g) (Presieve.in_coverByImage _ g)

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. The smooth affine schemes are dense among all smooth
schemes. -/
theorem smoothSpec_dense : (smoothSpec k).IsCoverDense (smoothTopology k) := by
  constructor
  intro Z
  rw [mem_iff]
  apply Scheme.zariskiTopology_le_etaleTopology
  refine Scheme.zariskiTopology.superset_covering ?_
    Z.obj.left.affineCover.mem_grothendieckTopology
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨j⟩
  have : IsOpenImmersion (Z.obj.left.affineCover.f j) := Z.obj.left.affineCover.map_prop j
  have he : Etale (Z.obj.left.affineCover.f j) := inferInstance
  exact affine_mem Z _ (Z.obj.left.affineCover.f j) he

variable (Y : (smoothOver k).FullSubcategory)

/-- Paper: Complete §II.3.1.3, p. 176. Forget the map to the base of the small étale site. -/
@[expose] def forget : Y.obj.left.Etale ⥤ Sm where
  obj U := ⟨Over.mk (U.hom ≫ Y.obj.hom), smooth_source Y U.hom U.prop⟩
  map {U V} f := ObjectProperty.homMk (Over.homMk f.left (by
    change f.left ≫ V.hom ≫ Y.obj.hom = U.hom ≫ Y.obj.hom
    rw [← Category.assoc, MorphismProperty.Over.w f]))

private theorem loc :
    (Scheme.Etale.forget Y.obj.left).LocallyCoverDense (Scheme.etaleTopology.over Y.obj.left) := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{0}) := inferInstance
  exact @Scheme.locallyCoverDense_of_le (@Etale) (@Etale) Y.obj.left
    h.toIsStableUnderComposition inferInstance h le_rfl

attribute [local instance] loc

private theorem cover :
    CoverPreserving Y.obj.left.smallEtaleTopology (smoothTopology k) (forget Y) := by
  constructor
  intro U S h
  rw [mem_iff, ← Sieve.functorPushforward_comp]
  exact ((Scheme.Etale.forget Y.obj.left).coverPreserving_restrictedTopology
    (Scheme.etaleTopology.over Y.obj.left) |>.comp _ _
      (Scheme.etaleTopology.over_forget_coverPreserving Y.obj.left)).cover_preserve h

/-- Paper: Complete §II.3.1.3, p. 176. Any covering of an étale `Y`-scheme lifts to a covering of
the small étale site. -/
theorem forget_cocontinuous :
    (forget Y).IsCocontinuous Y.obj.left.smallEtaleTopology (smoothTopology k) := by
  have : (forget Y ⋙ ι ⋙ Over.forget _).IsCocontinuous Y.obj.left.smallEtaleTopology
      Scheme.etaleTopology :=
    isCocontinuous_comp (Scheme.Etale.forget Y.obj.left) (Over.forget Y.obj.left)
      ((Scheme.Etale.forget Y.obj.left).restrictedTopology
        (Scheme.etaleTopology.over Y.obj.left)) (Scheme.etaleTopology.over Y.obj.left)
  constructor
  intro U S h
  have h' := (forget Y ⋙ ι ⋙ Over.forget _).cover_lift Y.obj.left.smallEtaleTopology
    Scheme.etaleTopology (U := U)
    (S := S.functorPushforward (ι ⋙ Over.forget _)) ((mem_iff S).mp h)
  have e : Sieve.functorPullback (ι ⋙ Over.forget _)
      (S.functorPushforward (ι ⋙ Over.forget _)) = S := by
    rw [Sieve.functorPullback_comp, Sieve.functorPushforward_comp]
    exact (congrArg (Sieve.functorPullback ι) ((Sieve.overEquiv _).symm_apply_apply _)).trans
      ((Sieve.fullyFaithfulFunctorGaloisCoinsertion ι _).u_l_eq _)
  rw [Sieve.functorPullback_comp, e] at h'
  exact h'

private theorem square {A B C : Y.obj.left.Etale} (a : A ⟶ C) (b : B ⟶ C) {X : Sm}
    (f : X ⟶ (forget Y).obj A) (g : X ⟶ (forget Y).obj B)
    (h : f ≫ (forget Y).map a = g ≫ (forget Y).map b) :
    ∃ (T : Y.obj.left.Etale) (p : T ⟶ A) (q : T ⟶ B) (r : X ⟶ (forget Y).obj T),
      p ≫ a = q ≫ b ∧ r ≫ (forget Y).map p = f ∧ r ≫ (forget Y).map q = g := by
  have hb : Etale b.left := MorphismProperty.of_postcomp (@Etale) b.left C.hom C.prop
    (b.w.symm ▸ B.prop)
  have ha : Etale A.hom := A.prop
  let T : Y.obj.left.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst a.left b.left ≫ A.hom)
    (inferInstanceAs (Etale _))
  let p : T ⟶ A := MorphismProperty.Over.homMk (pullback.fst a.left b.left) rfl
  let q : T ⟶ B := MorphismProperty.Over.homMk (pullback.snd a.left b.left) (by
    change _ = pullback.fst a.left b.left ≫ A.hom
    rw [← MorphismProperty.Over.w b, ← MorphismProperty.Over.w a]
    exact (Category.assoc _ b.left C.hom).symm.trans
      ((congrArg (fun t => t ≫ C.hom) (pullback.condition (f := a.left) (g := b.left)).symm).trans
        (Category.assoc _ a.left C.hom)))
  have h' : f.hom.left ≫ a.left = g.hom.left ≫ b.left := congrArg (fun m => m.hom.left) h
  let r : X ⟶ (forget Y).obj T := ObjectProperty.homMk (Over.homMk
    (pullback.lift f.hom.left g.hom.left h')
    (by
      change pullback.lift _ _ _ ≫ (pullback.fst a.left b.left ≫ A.hom) ≫ Y.obj.hom = _
      exact ((congrArg (fun t => pullback.lift _ _ h' ≫ t) (Category.assoc _ _ _)).trans
        (pullback.lift_fst_assoc _ _ h' _)).trans (Over.w f.hom)))
  refine ⟨T, p, q, r, ?_, ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _)),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))⟩
  apply MorphismProperty.Over.Hom.ext
  exact pullback.condition (f := a.left) (g := b.left)

private theorem compatible : CompatiblePreserving.{1} (smoothTopology k) (forget Y) := by
  constructor
  intro F Z S x hx A B X f g a b ha hb h
  obtain ⟨T, p, q, r, e, hp, hq⟩ := square Y a b f g h
  rw [← hp, ← hq, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp,
    types_comp_apply, types_comp_apply]
  exact congrArg (F.obj.map r.op) (hx p q ha hb e)

/-- Paper: Complete §II.3.1.3, p. 176. Restriction to the small étale site takes sheaves to
sheaves. -/
theorem forget_continuous :
    (forget Y).IsContinuous Y.obj.left.smallEtaleTopology (smoothTopology k) :=
  Functor.isContinuous_of_coverPreserving (compatible Y) (cover Y)

private theorem parallel {A B : Y.obj.left.Etale} (a b : A ⟶ B) {X : Sm}
    (f : X ⟶ (forget Y).obj A)
    (h : f ≫ (forget Y).map a = f ≫ (forget Y).map b) :
    ∃ (T : Y.obj.left.Etale) (p : T ⟶ A) (r : X ⟶ (forget Y).obj T),
      p ≫ a = p ≫ b ∧ r ≫ (forget Y).map p = f := by
  let Z : Y.obj.left.Etale := Scheme.Etale.mk (pullback.fst B.hom B.hom ≫ B.hom)
  have e : a.left ≫ B.hom = b.left ≫ B.hom :=
    (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm
  let m : A ⟶ Z := MorphismProperty.Over.homMk (pullback.lift a.left b.left e)
    ((pullback.lift_fst_assoc _ _ _ _).trans (MorphismProperty.Over.w a))
  let d : B ⟶ Z := MorphismProperty.Over.homMk (pullback.diagonal B.hom)
    (pullback.diagonal_fst_assoc _ _)
  have hm : f ≫ (forget Y).map m = (f ≫ (forget Y).map a) ≫ (forget Y).map d := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    change f.hom.left ≫ pullback.lift _ _ _ = (f.hom.left ≫ a.left) ≫ pullback.diagonal B.hom
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact congrArg (fun t => f.hom.left ≫ t) (pullback.lift_fst a.left b.left e)
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact (congrArg (fun t => f.hom.left ≫ t) (pullback.lift_snd a.left b.left e)).trans
        (congrArg (fun g => g.hom.left) h.symm)
  obtain ⟨T, p, q, r, eq, hp, _⟩ := square Y m d f _ hm
  refine ⟨T, p, r, MorphismProperty.Over.Hom.ext ?_, hp⟩
  have ee : p.left ≫ pullback.lift a.left b.left e = q.left ≫ pullback.diagonal B.hom :=
    congrArg (fun t => t.left) eq
  have he := congrArg (fun t => t ≫ pullback.fst B.hom B.hom) ee
  have he' := congrArg (fun t => t ≫ pullback.snd B.hom B.hom) ee
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
    pullback.diagonal_snd, Category.comp_id] at he he'
  exact he.trans he'.symm

/-- Paper: Complete §II.3.1.3, p. 176. Pullbacks give cocones on spans, and pullback along the
diagonal gives cocones on parallel pairs. -/
theorem forget_exactIndex (X : (Sm)ᵒᵖ) :
    AffineRestriction.ExactIndex (CostructuredArrow (forget Y).op X) := by
  constructor
  · intro x y z a b
    have h : y.hom.unop ≫ (forget Y).map a.left.unop =
        z.hom.unop ≫ (forget Y).map b.left.unop :=
      congrArg Quiver.Hom.unop ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
    obtain ⟨T, p, q, r, e, hp, hq⟩ := square Y a.left.unop b.left.unop y.hom.unop z.hom.unop h
    refine ⟨CostructuredArrow.mk (Y := op T) r.op,
      CostructuredArrow.homMk p.op (congrArg Quiver.Hom.op hp),
      CostructuredArrow.homMk q.op (congrArg Quiver.Hom.op hq), ?_⟩
    exact CostructuredArrow.hom_ext _ _ (congrArg Quiver.Hom.op e)
  · intro x y a b
    have h : y.hom.unop ≫ (forget Y).map a.left.unop =
        y.hom.unop ≫ (forget Y).map b.left.unop :=
      congrArg Quiver.Hom.unop ((CostructuredArrow.w a).trans (CostructuredArrow.w b).symm)
    obtain ⟨T, p, r, e, hp⟩ := parallel Y a.left.unop b.left.unop y.hom.unop h
    refine ⟨CostructuredArrow.mk (Y := op T) r.op,
      CostructuredArrow.homMk p.op (congrArg Quiver.Hom.op hp), ?_⟩
    exact CostructuredArrow.hom_ext _ _ (congrArg Quiver.Hom.op e)

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. Maps between smooth affine schemes are the algebra maps. -/
@[expose] def smoothSpec_fullyFaithful : (smoothSpec k).FullyFaithful where
  preimage {R T} g := Quiver.Hom.op (ObjectProperty.homMk (CommAlgCat.ofHom
    { toRingHom := (Spec.preimage g.hom.left).hom
      commutes' := fun r => by
        have h : Spec.map (Spec.preimage g.hom.left) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k T.unop.obj)) =
            Spec.map (CommRingCat.ofHom (algebraMap k R.unop.obj)) :=
          (congrArg (fun t => t ≫ Spec.map (CommRingCat.ofHom (algebraMap k T.unop.obj)))
            (Spec.map_preimage g.hom.left)).trans (Over.w g.hom)
        rw [← Spec.map_comp] at h
        exact congrArg (fun a => a.hom r) (Spec.map_injective h) }))
  map_preimage g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Spec.map_preimage _
  preimage_map f := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact congrArg (fun a => a.hom x) (Spec.preimage_map (CommRingCat.ofHom f.unop.hom.hom.toRingHom))

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. There is a set of smooth algebras up to isomorphism. -/
theorem smoothAlgebras_essentiallySmall :
    EssentiallySmall.{0} (smoothAlgebras k).FullSubcategory := by
  have h : smoothAlgebras k ≤ fun R : CommAlgCat.{0} k => Algebra.FiniteType k R := fun R hR => by
    have : Algebra.Smooth k R := hR
    infer_instance
  let F : (smoothAlgebras k).FullSubcategory ⥤ FGAlgCat k := ObjectProperty.ιOfLE h
  have : F.Full := (ObjectProperty.fullyFaithfulιOfLE h).full
  have : F.Faithful := (ObjectProperty.fullyFaithfulιOfLE h).faithful
  exact essentiallySmall_of_fully_faithful F

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
