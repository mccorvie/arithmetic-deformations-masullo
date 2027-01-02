module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeIncidence

/-!
# Marked affine opens in an arbitrary cartesian integral model

Paper: Complete I.3.5.3.2, pp. 103–104. The model maps of the affine
charts are fixed by the two projections. This also determines their
compatibility under a refinement over any given map of integral models.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open Analytification GlobalComparison IntegralQPeriod.Principal
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {R T : Sm}

/-- A smooth affine open with an explicit coordinate ring. -/
structure Chart (Y : SmSch) (R : Sm) where
  j : Spec R.obj ⟶ Y.obj
  immersion : IsOpenImmersion j

namespace Chart

attribute [local instance] immersion

/-- The actual chart from a finite intersection. -/
@[expose] def intersection (Y : SmSch) (U : FiniteAffines Y.obj) (i : U.intersections) :
    Chart Y ((rings Y U).obj i) :=
  ⟨((charts Y U).obj i).unop.hom, (U.affine_meet i).isOpenImmersion_fromSpec⟩

theorem intersection_range (Y : SmSch) (U : FiniteAffines Y.obj) (i : U.intersections) :
    Set.range (intersection Y U i).j = (U.meet i : Set Y.obj) :=
  (U.affine_meet i).range_fromSpec

theorem intersection_map (Y : SmSch) (U : FiniteAffines Y.obj)
    {i j : U.intersections} (f : i ⟶ j) :
    Spec.map ((rings Y U).map f).hom ≫ (intersection Y U i).j = (intersection Y U j).j :=
  ((charts Y U).map f).unop.w

/-- The principal open of any marked piece, including a zero localization. -/
@[expose] def principal (A : Chart Y R) (Z : Piece R) : Chart Y Z.ring where
  j := Spec.map Z.base.hom ≫ A.j
  immersion := by
    have : IsOpenImmersion (Spec.map Z.base.hom) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway Z.a
    infer_instance

/-- The square of principal opens induced by a marked map. -/
theorem principal_map {u : R ⟶ T} {f : X.obj ⟶ Y.obj} {A : Chart Y R} {B : Chart X T}
    (h : Spec.map u.hom ≫ A.j = B.j ≫ f) {Z : Piece R} {W : Piece T}
    (w : Piece.Over u Z W) :
    Spec.map w.map.hom ≫ (A.principal Z).j = (B.principal W).j ≫ f := by
  have e : Z.base.hom ≫ w.map.hom = u.hom ≫ W.base.hom :=
    congrArg (fun g => g.hom) w.square
  change Spec.map w.map.hom ≫ Spec.map Z.base.hom ≫ A.j = (Spec.map W.base.hom ≫ B.j) ≫ f
  rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc, h, Category.assoc]

local notation "O" => 𝒪[Cyclo.C c]
local notation "Raw" R:max => O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (R : Sm))
local notation "a" R:max => Analytification.sp (algebraMap O (Raw R))

variable (A : Chart Y R) (D : QIntegralModel c Y)

/-- The lift into the specified model, by its cartesian square. -/
@[expose] def model : Spec (CommRingCat.of (Raw R)) ⟶ D.Z :=
  D.square.lift (affineIntegralProjection c R ≫ A.j) (a R) (specZIsTerminal.hom_ext _ _)

theorem model_over : A.model D ≫ D.a = a R :=
  D.square.lift_snd _ _ _

theorem model_projection : A.model D ≫ D.π = affineIntegralProjection c R ≫ A.j :=
  D.square.lift_fst _ _ _

theorem model_pullback : IsPullback (affineIntegralProjection c R) (A.model D) A.j D.π := by
  refine IsPullback.of_bot ?_ (A.model_projection D).symm D.square
  erw [model_over, specZIsTerminal.hom_ext (A.j ≫ _) (specZIsTerminal.from (Spec R.obj))]
  exact affineIntegralPullback c R

section

private theorem open_snd {W Z H K : Scheme.{0}} {g : W ⟶ Z} {l : W ⟶ H}
    {u : Z ⟶ K} {v : H ⟶ K} (sq : IsPullback g l u v) [IsOpenImmersion u] :
    IsOpenImmersion l := by
  rw [← sq.isoPullback_hom_snd]
  infer_instance

end

theorem model_open : IsOpenImmersion (A.model D) :=
  open_snd (u := A.j) (A.model_pullback D)

theorem model_range : Set.range (A.model D) = D.π ⁻¹' Set.range A.j := by
  rw [← (A.model_pullback D).isoPullback_hom_snd]
  exact ((A.model_pullback D).isoPullback.hom.surjective.range_comp (pullback.snd A.j D.π)).trans
    (IsOpenImmersion.range_pullbackSnd A.j D.π)

theorem model_map (B : Chart X T) (E : QIntegralModel c X)
    (u : R ⟶ T) (f : X.obj ⟶ Y.obj) (v : E.Z ⟶ D.Z)
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (h : Spec.map u.hom ≫ A.j = B.j ≫ f) :
    smoothModelMap c u ≫ A.model D = B.model E ≫ v := by
  apply D.square.hom_ext
  · erw [Category.assoc, model_projection, ← Category.assoc, smoothModelMap_projection,
      Category.assoc, h, Category.assoc (B.model E), hπ, ← Category.assoc (B.model E),
      model_projection, Category.assoc]
    rfl
  · erw [Category.assoc, model_over, smoothModelMap_over, Category.assoc, ha, model_over]

/-- Open in the single ambient special fibre. -/
@[expose] def support : FormalOpens (formalSpace D.a) :=
  ⟨⟨Subtype.val ⁻¹' (D.π ⁻¹' Set.range A.j),
    ((IsOpenImmersion.isOpen_range A.j).preimage D.π.continuous).preimage
      continuous_subtypeVal⟩⟩

theorem mem_support (z : formalSpace D.a) : z ∈ (A.support D).down ↔ D.π z.val ∈ Set.range A.j :=
  Iff.rfl

/-- The support is exactly the image of the special fibre of the affine model. -/
theorem support_range :
    Set.range (specialMapOf (A.model D) (A.model_over D)) =
      ((A.support D).down : Set (formalSpace D.a)) := by
  ext z
  rw [SetLike.mem_coe, mem_support]
  change _ ↔ z.val ∈ D.π ⁻¹' Set.range A.j
  rw [← A.model_range D]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · obtain ⟨z, hz⟩ := z
    rintro ⟨x, rfl⟩
    have hx : ∀ b : O, IsTopologicallyNilpotent (b : c.C) → b ∈ ((a R) x).asIdeal := by
      rw [← model_over A D]
      exact hz
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The map of closed fibres is an open embedding onto this support. -/
theorem support_embedding :
    Topology.IsOpenEmbedding (specialMapOf (A.model D) (A.model_over D)) := by
  have := A.model_open D
  refine ⟨Topology.IsEmbedding.of_comp (specialMapOf (A.model D) (A.model_over D)).continuous
    continuous_subtypeVal ((A.model D).isOpenEmbedding.toIsEmbedding.comp
      Topology.IsEmbedding.subtypeVal), ?_⟩
  rw [A.support_range D]
  exact (A.support D).down.isOpen

theorem intersection_support (U : FiniteAffines Y.obj) (i : U.intersections) :
    (intersection Y U i).support D = formalCoverOpen c Y U D i := by
  apply ULift.ext
  apply Opens.ext
  ext z
  erw [SetLike.mem_coe, mem_support, intersection_range]
  exact (mem_formalCoverOpen c Y U D i z).symm

theorem support_le (B : Chart X T) (E : QIntegralModel c X)
    (u : R ⟶ T) (f : X.obj ⟶ Y.obj) (v : E.Z ⟶ D.Z)
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (h : Spec.map u.hom ≫ A.j = B.j ≫ f) :
    (B.support E).down ≤ ((formalOpenMap v ha).obj (A.support D)).down := by
  intro z hz
  obtain ⟨x, hx⟩ := (B.mem_support E z).mp hz
  refine ⟨Spec.map u.hom x, ?_⟩
  change A.j (Spec.map u.hom x) = D.π (v z.val)
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hx,
    ← Scheme.Hom.comp_apply v, hπ, Scheme.Hom.comp_apply]

end Chart

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
