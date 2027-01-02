module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Covers
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Completion

/-!
# The site of affine tests over a formal model

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

The objects of `AffineTests X` are algebras `T` over the base with a map from the formal model of
`T` to `X`. No completeness is required. There are two functors,

* `testModel X` to the large site of formal models over `X`, and
* `testRing X` to affine schemes, which forgets everything but the ring.

The functor to formal models is a dense subsite for `nearbyArc X`. It is fully faithful only
locally, because the formal model of `T` depends only on the completion of `T`. The induced
topology has the same description as `familyTopology p` (`mem_testTopology_iff`). This gives both
comparisons of covers: `testModel X` and `testRing X` each preserve covers and lift covers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Maps from formal models of algebras to `X`. -/
@[expose] def testPoints : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal) ⥤ Type u :=
  (models P).rightOp ⋙ yoneda.obj X

/-- Affine tests over `X`, with arrows opposite to algebra maps. -/
@[expose] def AffineTests := (testPoints X).Elementsᵒᵖ

instance instCategoryAffineTests : Category.{u} (AffineTests X) :=
  inferInstanceAs (Category (testPoints X).Elementsᵒᵖ)

/-- The formal model of a test, over `X`. -/
@[expose] def testModel : AffineTests X ⥤ AsSmall.{u+1} (Over X) :=
  modelOver (models P) X ⋙ AsSmall.up

/-- The ring of a test. -/
@[expose] def testRing : AffineTests X ⥤ CommRingCat.{u}ᵒᵖ :=
  (Functor.Elements.π (testPoints X) ⋙ forget₂ _ CommRingCat).op

variable {X}

/-- The algebra of a test. -/
@[expose] def AffineTests.alg (U : AffineTests X) :
    CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal) := U.unop.obj

/-- The test on an algebra obtained by restricting along an algebra map. -/
@[expose] def AffineTests.restrict (U : AffineTests X)
    {T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (g : U.alg ⟶ T) : AffineTests X :=
  op ((testPoints X).elementsMk T ((testPoints X).map g U.unop.val))

/-- The arrow of tests given by an algebra map. -/
@[expose] def AffineTests.arrow (U : AffineTests X)
    {T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (g : U.alg ⟶ T) :
    U.restrict g ⟶ U :=
  Quiver.Hom.op (show U.unop ⟶ (U.restrict g).unop from Functor.Elements.homMk g rfl)

/-- The algebra map underlying an arrow of tests. -/
@[expose] def AffineTests.mapAlg {U V : AffineTests X} (f : V ⟶ U) : U.alg ⟶ V.alg := f.unop.hom

theorem AffineTests.hom_ext {U V : AffineTests X} {f g : V ⟶ U} (h : mapAlg f = mapAlg g) :
    f = g := Quiver.Hom.unop_inj (Functor.Elements.hom_ext h)

/-- A sieve contains the arrow of an algebra map as soon as the map factors through a member. -/
theorem AffineTests.arrow_mem {U V : AffineTests X} {S : Sieve U} {f : V ⟶ U} (hf : S f)
    {T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (g : U.alg ⟶ T) (k : V.alg ⟶ T)
    (e : mapAlg f ≫ k = g) : S (U.arrow g) := by
  subst e
  have hk : (testPoints X).map k V.unop.val =
      (testPoints X).map (mapAlg f ≫ k) U.unop.val := by
    rw [Functor.map_comp]
    exact congrArg ((testPoints X).map k) f.unop.map_val.symm
  let q : U.restrict (mapAlg f ≫ k) ⟶ V :=
    Quiver.Hom.op (show V.unop ⟶ (U.restrict (mapAlg f ≫ k)).unop from
      Functor.Elements.homMk k hk)
  have e : U.arrow (mapAlg f ≫ k) = q ≫ f := rfl
  rw [e]
  exact S.downward_closed hf q

/-- The member of a sieve given by an arrow of tests, in terms of its algebra map. -/
theorem AffineTests.mem_iff_arrow {U V : AffineTests X} (S : Sieve U) (f : V ⟶ U) :
    S f ↔ S (U.arrow (mapAlg f)) := by
  refine ⟨fun h ↦ arrow_mem h _ (𝟙 _) (Category.comp_id _), fun h ↦ ?_⟩
  let q : V ⟶ U.restrict (mapAlg f) :=
    Quiver.Hom.op (show (U.restrict (mapAlg f)).unop ⟶ V.unop from
      Functor.Elements.homMk (𝟙 _) (by
        erw [(testPoints X).map_id]
        exact f.unop.map_val))
  have e : f = q ≫ U.arrow (mapAlg f) := hom_ext (Category.comp_id (mapAlg f)).symm
  rw [e]
  exact S.downward_closed h q

variable (X)

/-- Arrows from complete tests detect covering of the image of a sieve. -/
private theorem pushforward_mem {U : AffineTests X} (S : Sieve U)
    (h : ∀ (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)),
      IsAdicComplete (Ideal.span {(p : T)}) T → ∀ s : U.alg ⟶ T,
      ∃ (ι : Type) (_ : Finite ι)
        (T' : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (_ : ∀ i, IsAdicComplete (Ideal.span {(p : T' i)}) (T' i)) (g : ∀ i, T ⟶ T' i),
        (∀ i, S (U.arrow (s ≫ g i))) ∧ JointlyLifts g) :
    S.functorPushforward (testModel X) ∈ nearbyArc X ((testModel X).obj U) := by
  refine (mem_nearbyArc_iff X _).mpr fun T hT t ↦ ?_
  obtain ⟨s, rfl⟩ := models_map_surjective hT t
  obtain ⟨ι, hι, T', hT', g, hg, hl⟩ := h T hT s
  refine ⟨ι, hι, T', hT', g, fun i ↦ ?_, hl⟩
  refine overArrow_mem (f := (testModel X).map (U.arrow (s ≫ g i)))
    (Sieve.image_mem_functorPushforward (testModel X) S (hg i)) _ (𝟙 _) ?_
  refine (Category.id_comp _).trans ?_
  exact (models P).map_comp (g i).op s.op

/-- Variant without refinement: all complete tests already lie in the sieve. -/
private theorem pushforward_mem_of_complete {U : AffineTests X} (S : Sieve U)
    (h : ∀ (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)),
      IsAdicComplete (Ideal.span {(p : T)}) T → ∀ s : U.alg ⟶ T, S (U.arrow s)) :
    S.functorPushforward (testModel X) ∈ nearbyArc X ((testModel X).obj U) := by
  refine pushforward_mem X S fun T hT s ↦ ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ hT,
    fun _ ↦ 𝟙 T, fun _ ↦ ?_, (jointlyLifts_single_iff _).mpr
      (IsArcAt.equiv p (RingEquiv.refl T))⟩
  rw [Category.comp_id]
  exact h T hT s

/-- Every formal model over `X` is covered by its affine tests. -/
theorem testModel_isCoverDense : (testModel X).IsCoverDense (nearbyArc X) := by
  refine ⟨fun U ↦ (mem_nearbyArc_iff X _).mpr fun T hT t ↦ ?_⟩
  refine ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ hT, fun _ ↦ 𝟙 T, fun _ ↦ ?_,
    (jointlyLifts_single_iff _).mpr (IsArcAt.equiv p (RingEquiv.refl T))⟩
  let V : AffineTests X := op ((testPoints X).elementsMk T (t ≫ (ULift.down U).hom))
  have h : Sieve.coverByImage (testModel X) U (overArrow X t) :=
    ⟨⟨V, 𝟙 _, overArrow X t, Category.id_comp _⟩⟩
  exact overArrow_mem h _ ((models P).map (𝟙 T).op) rfl

theorem testModel_isLocallyFull : (testModel X).IsLocallyFull (nearbyArc X) := by
  refine ⟨fun {U V} f ↦ pushforward_mem_of_complete X _ fun T hT s ↦ ?_⟩
  obtain ⟨l, hl⟩ := models_map_surjective (S := V.alg) hT ((models P).map s.op ≫ f.down.left)
  have hw : (testPoints X).map l V.unop.val = (U.restrict s).unop.val := by
    change (models P).map l.op ≫ V.unop.val = (models P).map s.op ≫ U.unop.val
    refine (congrArg (· ≫ V.unop.val) hl).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg ((models P).map s.op ≫ ·) (Over.w f.down)
  refine ⟨Quiver.Hom.op (show V.unop ⟶ (U.restrict s).unop from Functor.Elements.homMk l hw), ?_⟩
  exact ULift.ext (Over.OverMorphism.ext hl)

theorem testModel_isLocallyFaithful : (testModel X).IsLocallyFaithful (nearbyArc X) := by
  refine ⟨fun {U V} f g h ↦ pushforward_mem_of_complete X _ fun T hT s ↦ ?_⟩
  refine AffineTests.hom_ext (models_map_injective hT.toIsHausdorff ?_)
  have e : (models P).map (AffineTests.mapAlg f).op = (models P).map (AffineTests.mapAlg g).op :=
    congrArg (fun k ↦ k.down.left) h
  change (models P).map (s.op ≫ (AffineTests.mapAlg f).op) =
    (models P).map (s.op ≫ (AffineTests.mapAlg g).op)
  rw [Functor.map_comp, Functor.map_comp, e]

/-- The topology on affine tests for which their formal models form a dense subsite. -/
@[expose] def testTopology : GrothendieckTopology (AffineTests X) :=
  (testModel X).inducedTopology (nearbyArc X)

/-- Affine tests are a dense subsite of the punctured arc site of formal models over `X`. -/
theorem testModel_isDenseSubsite :
    (testModel X).IsDenseSubsite (testTopology X) (nearbyArc X) := by
  have := testModel_isCoverDense X
  have := testModel_isLocallyFull X
  have := testModel_isLocallyFaithful X
  unfold testTopology
  infer_instance

/-- A covering sieve of affine tests is one that contains a finite family of algebra maps which is
a joint cover at `p`. Neither the tests nor the members of the family need to be complete. -/
theorem mem_testTopology_iff {U : AffineTests X} (S : Sieve U) :
    S ∈ testTopology X U ↔ ∃ (ι : Type) (_ : Finite ι)
      (T' : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (g : ∀ i, U.alg ⟶ T' i),
      (∀ i, S (U.arrow (g i))) ∧ JointArc p fun i ↦ (g i).hom.toRingHom := by
  have := testModel_isCoverDense X
  have := testModel_isLocallyFull X
  have := testModel_isLocallyFaithful X
  refine ((testModel X).mem_inducedTopology_iff_of_isCoverDense (nearbyArc X) S).trans ?_
  constructor
  · intro hS
    let W := AdicCompletion (Ideal.span {(p : U.alg)}) U.alg
    obtain ⟨T, hT, c, hc⟩ : ∃ (T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
        (_ : IsAdicComplete (Ideal.span {(p : T)}) T) (c : U.alg ⟶ T),
        IsArcAt p c.hom.toRingHom := by
      let : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) W :=
        ((algebraMap U.alg W).comp (algebraMap _ U.alg)).toAlgebra
      exact ⟨CommAlgCat.of _ W, LiftConstants.complete p U.alg,
        CommAlgCat.ofHom { algebraMap U.alg W with commutes' := fun _ ↦ rfl },
        completion_isArcAt p U.alg⟩
    obtain ⟨ι, hι, T', hT', g, hg, hl⟩ := (mem_nearbyArc_iff X _).mp hS T hT ((models P).map c.op)
    refine ⟨ι, hι, T', fun i ↦ c ≫ g i, fun i ↦ ?_, ?_⟩
    · obtain ⟨Z, f, h, hf, e⟩ := hg i
      obtain ⟨k, hk⟩ := models_map_surjective (S := Z.alg) (hT' i) h.down.left
      refine AffineTests.arrow_mem hf _ k (models_map_injective (hT' i).toIsHausdorff ?_)
      have e' : (models P).map (g i).op ≫ (models P).map c.op =
          h.down.left ≫ (models P).map (AffineTests.mapAlg f).op :=
        congrArg (fun q ↦ q.down.left) e
      change (models P).map (k.op ≫ (AffineTests.mapAlg f).op) =
        (models P).map ((g i).op ≫ c.op)
      rw [Functor.map_comp, Functor.map_comp, hk]
      exact e'.symm
    · refine (((jointArc_single _).mpr hc).bind (κ := fun _ ↦ ι) (g := fun _ i ↦ (g i).hom.toRingHom)
        fun _ ↦ (jointlyLifts_iff _).mp hl).of_factor fun x ↦ ⟨x.2, RingHom.id _, rfl⟩
  · rintro ⟨ι, hι, T', g, hg, hl⟩
    refine pushforward_mem X S fun T hT s ↦ ?_
    let b (i : ι) := CommRingCat.ofHom (g i).hom.toRingHom
    let a : CommRingCat.of U.alg ⟶ CommRingCat.of T := CommRingCat.ofHom s.hom.toRingHom
    have hl' := (jointArc_pushout p a b hl).complete
    let B (i : ι) := AdicCompletion (Ideal.span {(p : (pushout a (b i) : CommRingCat.{u}))})
      (pushout a (b i) : CommRingCat.{u})
    let q (i : ι) : T →+* B i := (algebraMap _ (B i)).comp (pushout.inl a (b i)).hom
    let r (i : ι) : T' i →+* B i := (algebraMap _ (B i)).comp (pushout.inr a (b i)).hom
    have hqr (i : ι) (x : U.alg) : q i (s.hom x) = r i ((g i).hom x) :=
      congrArg (algebraMap _ (B i)) (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (pushout.condition (f := a) (g := b i))) x)
    let (i : ι) : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) (B i) :=
      ((q i).comp (algebraMap _ T)).toAlgebra
    let q' (i : ι) : T ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) (B i) :=
      CommAlgCat.ofHom { q i with commutes' := fun _ ↦ rfl }
    let r' (i : ι) : T' i ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) (B i) :=
      CommAlgCat.ofHom
        { r i with
          commutes' := fun x ↦ by
            change r i (algebraMap _ (T' i) x) = q i (algebraMap _ T x)
            rw [← (g i).hom.commutes x, ← hqr, s.hom.commutes] }
    refine ⟨ι, hι, fun i ↦ CommAlgCat.of _ (B i), fun i ↦ LiftConstants.complete p _, q',
      fun i ↦ ?_, (jointlyLifts_iff _).mpr hl'⟩
    exact AffineTests.arrow_mem (hg i) _ (r' i)
      (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ (hqr i x).symm))

/-- A ring map out of the ring of a test is the image of an arrow of tests. -/
theorem exists_arrow (U : AffineTests X) (Y : CommRingCat.{u}ᵒᵖ) (f : Y ⟶ (testRing X).obj U) :
    ∃ (V : AffineTests X) (e : Y = (testRing X).obj V) (g : V ⟶ U),
      f = eqToHom e ≫ (testRing X).map g := by
  let : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) Y.unop :=
    (f.unop.hom.comp (algebraMap _ U.alg)).toAlgebra
  let g : U.alg ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) Y.unop :=
    CommAlgCat.ofHom { f.unop.hom with commutes' := fun _ ↦ rfl }
  exact ⟨U.restrict g, rfl, U.arrow g, (Category.id_comp _).symm⟩

/-- Two arrows of tests whose ring maps become equal after a further ring map have a common
refinement given by that map. -/
theorem exists_square {U V₁ V₂ : AffineTests X} (g₁ : V₁ ⟶ U) (g₂ : V₂ ⟶ U)
    {Y : CommRingCat.{u}ᵒᵖ} (f₁ : Y ⟶ (testRing X).obj V₁) (f₂ : Y ⟶ (testRing X).obj V₂)
    (h : f₁ ≫ (testRing X).map g₁ = f₂ ≫ (testRing X).map g₂) :
    ∃ (W : AffineTests X) (e : Y = (testRing X).obj W) (k₁ : W ⟶ V₁) (k₂ : W ⟶ V₂),
      f₁ = eqToHom e ≫ (testRing X).map k₁ ∧ f₂ = eqToHom e ≫ (testRing X).map k₂ ∧
        k₁ ≫ g₁ = k₂ ≫ g₂ := by
  have hx (x : U.alg) : f₁.unop.hom ((AffineTests.mapAlg g₁).hom x) =
      f₂.unop.hom ((AffineTests.mapAlg g₂).hom x) :=
    DFunLike.congr_fun (congrArg (fun q ↦ q.unop.hom) h) x
  let : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) Y.unop :=
    (f₁.unop.hom.comp (algebraMap _ V₁.alg)).toAlgebra
  let a₁ : V₁.alg ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) Y.unop :=
    CommAlgCat.ofHom { f₁.unop.hom with commutes' := fun _ ↦ rfl }
  let a₂ : V₂.alg ⟶ CommAlgCat.of (P.obj.carrier ⧸ P.obj.prism.ideal) Y.unop :=
    CommAlgCat.ofHom
      { f₂.unop.hom with
        commutes' := fun r ↦ by
          change f₂.unop.hom (algebraMap _ V₂.alg r) = f₁.unop.hom (algebraMap _ V₁.alg r)
          rw [← (AffineTests.mapAlg g₂).hom.commutes, ← hx, (AffineTests.mapAlg g₁).hom.commutes] }
  have hq : AffineTests.mapAlg g₁ ≫ a₁ = AffineTests.mapAlg g₂ ≫ a₂ :=
    CommAlgCat.hom_ext (AlgHom.ext hx)
  have hv : (testPoints X).map a₂ V₂.unop.val = (testPoints X).map a₁ V₁.unop.val := by
    have h₁ : (testPoints X).map (AffineTests.mapAlg g₁) U.unop.val = V₁.unop.val :=
      g₁.unop.map_val
    have h₂ : (testPoints X).map (AffineTests.mapAlg g₂) U.unop.val = V₂.unop.val :=
      g₂.unop.map_val
    refine (congrArg ((testPoints X).map a₂) h₂.symm).trans ?_
    refine Eq.trans ?_ (congrArg ((testPoints X).map a₁) h₁)
    refine ((testPoints X).map_comp_apply _ _ _).symm.trans ?_
    refine Eq.trans ?_ ((testPoints X).map_comp_apply _ _ _)
    exact congrArg (fun q ↦ (testPoints X).map q U.unop.val) hq.symm
  exact ⟨V₁.restrict a₁, rfl, V₁.arrow a₁,
    Quiver.Hom.op (show V₂.unop ⟶ (V₁.restrict a₁).unop from Functor.Elements.homMk a₂ hv),
    (Category.id_comp _).symm, (Category.id_comp _).symm, AffineTests.hom_ext hq⟩

/-- Forgetting the map to `X` lifts covers: a finite cover of the ring of a test is a cover of the
test. -/
theorem testRing_isCocontinuous :
    (testRing X).IsCocontinuous (testTopology X) (familyTopology p) := by
  refine ⟨fun {U S} hS ↦ (mem_testTopology_iff X _).mpr ?_⟩
  obtain ⟨ι, hι, Y, f, hf, hl⟩ := hS
  let (i : ι) : Algebra (P.obj.carrier ⧸ P.obj.prism.ideal) (Y i) :=
    ((f i).hom.comp (algebraMap _ U.alg)).toAlgebra
  exact ⟨ι, hι, fun i ↦ CommAlgCat.of _ (Y i),
    fun i ↦ CommAlgCat.ofHom { (f i).hom with commutes' := fun _ ↦ rfl }, hf, hl⟩

/-- Forgetting the map to `X` preserves covers. -/
theorem testRing_coverPreserving :
    CoverPreserving (testTopology X) (familyTopology p) (testRing X) := by
  refine ⟨fun {U S} hS ↦ ?_⟩
  obtain ⟨ι, hι, T', g, hg, hl⟩ := (mem_testTopology_iff X S).mp hS
  exact ⟨ι, hι, fun i ↦ CommRingCat.of (T' i), fun i ↦ CommRingCat.ofHom (g i).hom.toRingHom,
    fun i ↦ Sieve.image_mem_functorPushforward (testRing X) S (hg i), hl⟩

/-- Sheaves for finite punctured arc covers of rings restrict to sheaves on affine tests. -/
theorem testRing_isContinuous :
    (testRing X).IsContinuous (testTopology X) (familyTopology p) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ (testRing_coverPreserving X)
  intro F U T x hx V₁ V₂ Y f₁ f₂ g₁ g₂ hg₁ hg₂ h
  obtain ⟨W, rfl, k₁, k₂, rfl, rfl, hk⟩ := exists_square X g₁ g₂ f₁ f₂ h
  rw [eqToHom_refl, Category.id_comp, Category.id_comp]
  exact hx k₁ k₂ hg₁ hg₂ hk

/-- The empty sieve covers an affine formal model exactly when its ring has no rank-one tests. -/
theorem bot_mem_testTopology_iff (U : AffineTests X) :
    (⊥ : Sieve U) ∈ testTopology X U ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
        (p : V) ≠ 0 → ¬ IsUnit (p : V) → IsEmpty (U.alg →+* V) := by
  rw [mem_testTopology_iff]
  constructor
  · rintro ⟨ι, hι, T', g, hg, hl⟩
    have : IsEmpty ι := ⟨fun i ↦ hg i⟩
    exact jointArc_empty_iff.mp hl
  · intro h
    exact ⟨PEmpty, inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      jointArc_empty_iff.mpr h⟩

/-- The same test for the empty sieve on the formal model over `X`. -/
theorem bot_mem_nearbyArc_iff (U : AffineTests X) :
    (⊥ : Sieve ((testModel X).obj U)) ∈ nearbyArc X ((testModel X).obj U) ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V],
        (p : V) ≠ 0 → ¬ IsUnit (p : V) → IsEmpty (U.alg →+* V) := by
  have := testModel_isDenseSubsite X
  rw [← bot_mem_testTopology_iff, ← (testModel X).functorPushforward_mem_iff (testTopology X)
    (nearbyArc X), Sieve.functorPushforward_bot]

/-- A single algebra map generates a cover of a test exactly when it is a cover at `p`. -/
theorem arrow_mem_testTopology_iff (U : AffineTests X)
    {T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (g : U.alg ⟶ T) :
    Sieve.generate (Presieve.singleton (U.arrow g)) ∈ testTopology X U ↔
      IsArcAt p g.hom.toRingHom := by
  rw [mem_testTopology_iff]
  constructor
  · rintro ⟨ι, hι, T', f, hf, hl⟩
    refine (jointArc_single _).mp (hl.of_factor fun i ↦ ?_)
    obtain ⟨V, a, b, hb, e⟩ := hf i
    cases hb
    exact ⟨(), (AffineTests.mapAlg a).hom.toRingHom,
      RingHom.ext fun x ↦ DFunLike.congr_fun (congrArg (fun q ↦ (AffineTests.mapAlg q).hom) e) x⟩
  · intro h
    exact ⟨Unit, inferInstance, fun _ ↦ T, fun _ ↦ g,
      fun _ ↦ ⟨_, 𝟙 _, U.arrow g, Presieve.singleton_self _, Category.id_comp _⟩, (jointArc_single _).mpr h⟩

end Masullo.Foundations.PrismaticSite.ArcTopology
