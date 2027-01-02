module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueResult
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedTopology
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Restriction along formal arrows on perfect marked tests

Complete, Theorem II.3.8.4.1, p. 211. Transporting a marking along a map
of test rings gives unique lifts for the change of formal target. This
identifies covering sieves and computes the left Kan extension by direct
sums. Consequently restriction on abelian sheaves is exact and takes
injective resolutions to injective resolutions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Coherent Reflection

universe u

section DiscreteFibres

variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)

private def liftsUniquely : Prop :=
  ∀ X : C, Function.Bijective (fun a : Σ Y : C, X ⟶ Y =>
    (⟨F.obj a.1, F.map a.2⟩ : Σ Y : D, F.obj X ⟶ Y))

private theorem liftPair (h : liftsUniquely F) {X Y Z : C} {W : D}
    (a : Z ⟶ X) (b : Z ⟶ Y) (f : F.obj X ⟶ W) (k : F.obj Y ⟶ W)
    (e : F.map a ≫ f = F.map b ≫ k) :
    ∃ (T : C) (r : X ⟶ T) (s : Y ⟶ T) (i : F.obj T ≅ W),
      a ≫ r = b ≫ s ∧ f = F.map r ≫ i.hom ∧ k = F.map s ≫ i.hom := by
  obtain ⟨⟨T, r⟩, hr⟩ := (h X).2 ⟨W, f⟩
  obtain ⟨⟨V, s⟩, hs⟩ := (h Y).2 ⟨W, k⟩
  have eq : (⟨T, a ≫ r⟩ : Σ U : C, Z ⟶ U) = ⟨V, b ≫ s⟩ := by
    apply (h Z).1
    dsimp only
    rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (fun q : Σ U : D, F.obj X ⟶ U =>
      (⟨q.1, F.map a ≫ q.2⟩ : Σ U : D, F.obj Z ⟶ U)) hr).trans
      ((congrArg (Sigma.mk W) e).trans
        (congrArg (fun q : Σ U : D, F.obj Y ⟶ U =>
          (⟨q.1, F.map b ≫ q.2⟩ : Σ U : D, F.obj Z ⟶ U)) hs).symm)
  obtain ⟨rfl, he⟩ := Sigma.mk.inj eq
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj hr
  refine ⟨T, r, s, Iso.refl _, eq_of_heq he, ?_, ?_⟩
  · exact (eq_of_heq hf).symm.trans (comp_id _).symm
  · exact (eq_of_heq (Sigma.mk.inj hs).2).symm.trans (comp_id _).symm

private theorem compatible (h : liftsUniquely F) (K : GrothendieckTopology Dᵒᵖ) :
    CompatiblePreserving.{u+1} K F.op where
  compatible := by
    intro G _ _ _ hx _ _ _ f k a b ha hb e
    obtain ⟨T, r, s, i, he, hf, hk⟩ := liftPair F h a.unop b.unop f.unop k.unop
      (congrArg Quiver.Hom.unop e)
    rw [← Quiver.Hom.op_unop f, ← Quiver.Hom.op_unop k, hf, hk]
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg (G.obj.map i.hom.op.op) (hx r.op s.op ha hb (congrArg Quiver.Hom.op he))

/-- A marking over Y determines the identity arrow in the indexing
category for the pointwise left Kan extension. -/
private def fibre (Y : D) :
    Discrete {X : C // F.obj X = Y} ⥤ CostructuredArrow F Y :=
  Discrete.functor (fun X => CostructuredArrow.mk (eqToHom X.property))

private theorem fibre_nonempty (h : liftsUniquely F) (Y : D) (A : CostructuredArrow F Y) :
    Nonempty (StructuredArrow A (fibre F Y)) := by
  obtain ⟨X, f, rfl⟩ := CostructuredArrow.mk_surjective A
  obtain ⟨⟨T, r⟩, hr⟩ := (h X).2 ⟨Y, f⟩
  obtain ⟨rfl, he⟩ := Sigma.mk.inj hr
  let Z : Discrete {V : C // F.obj V = F.obj T} := ⟨⟨T, rfl⟩⟩
  exact ⟨StructuredArrow.mk (Y := Z) (CostructuredArrow.homMk r
    ((comp_id _).trans (eq_of_heq he)))⟩

private theorem fibre_eq {Y : D} {A : CostructuredArrow F Y}
    {T : C} {e : F.obj T = Y} (f : A ⟶ (fibre F Y).obj ⟨⟨T, e⟩⟩) :
    (⟨F.obj T, F.map f.left⟩ : Σ V : D, F.obj A.left ⟶ V) = ⟨Y, A.hom⟩ := by
  subst Y
  exact congrArg (Sigma.mk _) ((comp_id _).symm.trans (CostructuredArrow.w f))

/-- Each arrow into Y has precisely one lift into this discrete fibre.
Thus the colimit reduces to a coproduct indexed in universe u+1. -/
private theorem fibre_final (h : liftsUniquely F) (Y : D) : (fibre F Y).Final := by
  constructor
  intro A
  have : Nonempty (StructuredArrow A (fibre F Y)) := fibre_nonempty F h Y A
  suffices Subsingleton (StructuredArrow A (fibre F Y)) by infer_instance
  constructor
  intro B E
  obtain ⟨⟨⟨T, e⟩⟩, f, rfl⟩ := StructuredArrow.mk_surjective B
  obtain ⟨⟨⟨V, k⟩⟩, g, rfl⟩ := StructuredArrow.mk_surjective E
  have eq : (⟨T, f.left⟩ : Σ U : C, A.left ⟶ U) = ⟨V, g.left⟩ :=
    (h A.left).1 ((fibre_eq F f).trans (fibre_eq F g).symm)
  obtain ⟨rfl, he⟩ := Sigma.mk.inj eq
  rw [CostructuredArrow.hom_ext f g (eq_of_heq he)]

private theorem doubleOp (h : liftsUniquely F) : liftsUniquely F.op.op := by
  intro X
  constructor
  · rintro ⟨Y, f⟩ ⟨Z, g⟩ he
    have eq : (⟨Y.unop.unop, f.unop.unop⟩ : Σ U : C, X.unop.unop ⟶ U) =
        ⟨Z.unop.unop, g.unop.unop⟩ :=
      (h X.unop.unop).1 (congrArg (fun a : Σ U : Dᵒᵖᵒᵖ, F.op.op.obj X ⟶ U =>
        (⟨a.1.unop.unop, a.2.unop.unop⟩ : Σ U : D, F.obj X.unop.unop ⟶ U)) he)
    exact congrArg (fun a : Σ U : C, X.unop.unop ⟶ U =>
      (⟨op (op a.1), a.2.op.op⟩ : Σ U : Cᵒᵖᵒᵖ, X ⟶ U)) eq
  · rintro ⟨Y, f⟩
    obtain ⟨⟨Z, g⟩, he⟩ := (h X.unop.unop).2 ⟨Y.unop.unop, f.unop.unop⟩
    exact ⟨⟨op (op Z), g.op.op⟩, congrArg (fun a : Σ U : D, F.obj X.unop.unop ⟶ U =>
      (⟨op (op a.1), a.2.op.op⟩ : Σ U : Dᵒᵖᵒᵖ, F.op.op.obj X ⟶ U)) he⟩

private def lanIso (M : C ⥤ AddCommGrpCat.{u+1}) (Y : D) :
    (F.lan.obj M).obj Y ≅ colim.obj (CostructuredArrow.proj F Y ⋙ M) :=
  F.leftKanExtensionObjIsoColimit M Y

private theorem lan_natural {M N : C ⥤ AddCommGrpCat.{u+1}} (f : M ⟶ N) (Y : D) :
    (lanIso F M Y).inv ≫ (F.lan.map f).app Y =
      colim.map (Functor.whiskerLeft (CostructuredArrow.proj F Y) f) ≫
        (lanIso F N Y).inv := by
  unfold lanIso
  apply colimit.hom_ext
  intro A
  erw [Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc, colimit.ι_map_assoc,
    Functor.ι_leftKanExtensionObjIsoColimit_inv]
  have hn := congr_app (F.lanUnit.naturality f) A.left
  change f.app A.left ≫ (F.leftKanExtensionUnit N).app A.left =
    (F.leftKanExtensionUnit M).app A.left ≫ (F.lan.map f).app (F.obj A.left) at hn
  change _ ≫ (F.lan.obj M).map A.hom ≫ _ = f.app A.left ≫ _ ≫ (F.lan.obj N).map A.hom
  erw [NatTrans.naturality, ← assoc, ← hn, assoc]

/-- Exactness of coproducts transfers along the final functor. -/
private theorem lan_mono (h : liftsUniquely F) :
    (F.lan (H := AddCommGrpCat.{u+1})).PreservesMonomorphisms where
  preserves {M N} f _ := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro Y
    have := fibre_final F h Y
    have := hasExactColimitsOfShape_of_final AddCommGrpCat.{u+1} (fibre F Y)
    have : Mono ((lanIso F M Y).inv ≫ (F.lan.map f).app Y) := by
      have : Mono (Functor.whiskerLeft (CostructuredArrow.proj F Y) f) := by
        apply (NatTrans.mono_iff_mono_app _).mpr
        intro A
        exact inferInstanceAs (Mono (f.app A.left))
      have : (colim (J := CostructuredArrow F Y) (C := AddCommGrpCat.{u+1})).PreservesMonomorphisms :=
        inferInstance
      rw [lan_natural]
      infer_instance
    exact (mono_comp_iff_of_isIso _ _).mp this

private theorem restriction_injective (h : liftsUniquely F)
    (J : GrothendieckTopology Cᵒᵖ) (K : GrothendieckTopology Dᵒᵖ)
    [F.op.IsContinuous J K] :
    (F.op.sheafPushforwardContinuous AddCommGrpCat.{u+1} J K).PreservesInjectiveObjects := by
  have : (sheafToPresheaf J AddCommGrpCat.{u+1}).PreservesMonomorphisms := by infer_instance
  have : (presheafToSheaf K AddCommGrpCat.{u+1}).PreservesMonomorphisms := by infer_instance
  have := lan_mono F.op.op (doubleOp F h)
  have : (Functor.sheafPullbackConstruction.sheafPullback F.op
      AddCommGrpCat.{u+1} J K).PreservesMonomorphisms := by
    change (sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ F.op.op.lan ⋙
      presheafToSheaf K _).PreservesMonomorphisms
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F.op AddCommGrpCat.{u+1} J K)

end DiscreteFibres

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R)

local notation:max "𝒯" A:arg => ObjectProperty.FullSubcategory (tests p A)

section Lifts

private def liftArrow (X : 𝒯 S) (Y : 𝒯 R) (f : (pullPerfect g).obj X ⟶ Y) :
    Σ Z : 𝒯 S, X ⟶ Z :=
  let q := ((Generic.perfectResidue p R).map f).hom
  let m : RelativeMark p S Y.obj.ring :=
    { Y.obj.point with
      mark := q.comp X.obj.point.mark
      over_base := fun t => by
        refine (congrArg q (X.obj.point.over_base t)).trans ?_
        exact congrArg (Ideal.Quotient.mk _) (f.hom.val.hom.commutes t) }
  ⟨⟨⟨Y.obj.ring, m⟩, Y.property⟩, ObjectProperty.homMk
    ⟨f.hom.val, f.hom.property.1, fun s x hx => congrArg q hx⟩⟩

private theorem sameArrow {X Y : 𝒯 R} (f : X ⟶ Y)
    (a : R →+* (Y.obj.ring ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier Y.obj.ring)))
    (ha : ∀ t, a (algebraMap _ R (Ideal.Quotient.mk P.obj.prism.ideal t)) =
      Ideal.Quotient.mk _ (algebraMap P.obj.carrier Y.obj.ring t))
    (h : ∀ r x, X.obj.point.mark r = Ideal.Quotient.mk _ x →
      a r = Ideal.Quotient.mk _ (f.hom.val.hom x)) :
    (⟨⟨⟨Y.obj.ring, { Y.obj.point with mark := a, over_base := ha }⟩, Y.property⟩,
      ObjectProperty.homMk ⟨f.hom.val, f.hom.property.1, h⟩⟩ : Σ Z : 𝒯 R, X ⟶ Z) =
      ⟨Y, f⟩ := by
  have e : a = Y.obj.point.mark := by
    refine RingHom.ext fun r => ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.obj.point.mark r)
    exact (h r x hx.symm).trans (f.hom.property.2 r x hx.symm).symm
  subst a
  rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A map out of the restricted
test determines both the new marking and the lifted map uniquely. -/
theorem pullPerfect_bijective (X : 𝒯 S) :
    Function.Bijective (fun a : Σ Y : 𝒯 S, X ⟶ Y =>
      (⟨(pullPerfect g).obj a.1, (pullPerfect g).map a.2⟩ :
        Σ Y : 𝒯 R, (pullPerfect g).obj X ⟶ Y)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun a => liftArrow g X a.1 a.2, ?_, ?_⟩
  · rintro ⟨Y, f⟩
    let a := liftArrow g X _ ((pullPerfect g).map f)
    exact sameArrow (P := P) (R := S) f a.1.obj.point.mark a.1.obj.point.over_base
      a.2.hom.property.2
  · rintro ⟨Y, f⟩
    let a := liftArrow g X Y f
    exact sameArrow (P := P) (R := R) f (pullMark g a.1.obj.point).mark
      (pullMark g a.1.obj.point).over_base (pullMark_compatible g a.2.hom)

end Lifts

section Sites

private theorem covers (hp : DeltaRing.IsPerfect p.val P.obj.carrier) :
    CoverPreserving (LiftConstants.testTopology p S) (LiftConstants.testTopology p R)
      (pullPerfect g).op where
  cover_preserve {X W} h := by
    obtain ⟨Y, f, hf, ha⟩ := (MarkedCover.mem_iff P.obj.prism hp.bijective W).mp h
    exact (MarkedCover.mem_iff P.obj.prism hp.bijective _).mpr
      ⟨_, _, Sieve.image_mem_functorPushforward _ _ hf, ha⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A covering arrow lifts
with the identical residue map, so covering sieves pull back to covers. -/
theorem pullPerfect_isCocontinuous (hp : DeltaRing.IsPerfect p.val P.obj.carrier) :
    (pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
      (LiftConstants.testTopology p R) where
  cover_lift {X W} h := by
    obtain ⟨Y, f, hf, ha⟩ := (MarkedCover.mem_iff P.obj.prism hp.bijective W).mp h
    apply (MarkedCover.mem_iff P.obj.prism hp.bijective _).mpr
    suffices ∀ (Z : 𝒯 R) (a : (pullPerfect g).obj X.unop ⟶ Z), W a.op →
        IsArcAt p.val ((Generic.perfectResidue p R).map a).hom →
        ∃ (T : (𝒯 S)ᵒᵖ) (b : T ⟶ X), W ((pullPerfect g).op.map b) ∧
          IsArcAt p.val ((Generic.perfectResidue p S).map b.unop).hom from
      this Y.unop f.unop hf ha
    intro Z a
    obtain ⟨⟨T, b⟩, e⟩ := (pullPerfect_bijective g X.unop).2 ⟨Z, a⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj e
    cases he
    exact fun hb hc => ⟨op T, b.op, hb, hc⟩

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Compatible families stay
compatible by unique lifting, and arc covers retain their residue maps. -/
theorem pullPerfect_isContinuous (hp : DeltaRing.IsPerfect p.val P.obj.carrier) :
    (pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
      (LiftConstants.testTopology p R) :=
  Functor.isContinuous_of_coverPreserving
    (compatible (pullPerfect g) (pullPerfect_bijective g) _) (covers g hp)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The test topologies agree
on every sieve at a restricted object. -/
theorem pullPerfect_cover_iff (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    {X : (𝒯 S)ᵒᵖ} (W : Sieve ((pullPerfect g).op.obj X)) :
    W.functorPullback (pullPerfect g).op ∈ LiftConstants.testTopology p S X ↔
      W ∈ LiftConstants.testTopology p R ((pullPerfect g).op.obj X) := by
  constructor
  · exact fun h => (LiftConstants.testTopology p R).superset_covering
      (Sieve.functorPullback_pushforward_le _ W) ((covers g hp).cover_preserve h)
  · exact (pullPerfect_isCocontinuous g hp).cover_lift

end Sites

section Restriction

local notation "JS" => LiftConstants.testTopology p S
local notation "JR" => LiftConstants.testTopology p R

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)] in

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The left adjoint takes
a direct sum over the fibre of markings followed by sheafification.
Both operations preserve monomorphisms. -/
instance pullPerfect_preservesInjectives :
    ((pullPerfect g).op.sheafPushforwardContinuous
      AddCommGrpCat.{u+1} JS JR).PreservesInjectiveObjects := by
  exact restriction_injective (pullPerfect g) (pullPerfect_bijective g) JS JR

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Restriction is exact on
abelian sheaves since it has adjoints on both sides. -/
theorem pullPerfect_exact (hp : DeltaRing.IsPerfect p.val P.obj.carrier) :
    letI := pullPerfect_isContinuous g hp
    let L := (pullPerfect g).op.sheafPushforwardContinuous AddCommGrpCat.{u+1} JS JR
    L.Additive ∧ PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  have := pullPerfect_isContinuous g hp
  have := pullPerfect_isCocontinuous g hp
  have := ((pullPerfect g).op.sheafAdjunctionCocontinuous AddCommGrpCat.{u+1} JS JR).isLeftAdjoint
  exact ⟨Functor.additive_of_preserves_binary_products _, inferInstance, inferInstance⟩

end Restriction

end Masullo.Foundations.PrismaticSite.NearbyAssembly
