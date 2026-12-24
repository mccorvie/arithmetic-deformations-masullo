module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Spaces
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Points
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.Basic

/-!
# Site properties from the geometry of the analytified arrows

Paper: Complete Theorem I.3.5.3.2, p. 103. This isolates the local geometric
requirements for analytification. In particular the covering condition only
involves individual points, and preservation of pullbacks follows from chart gluing.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Stacks.EtaleCohomology
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s)

/-- Analytification respects isomorphisms even with unrelated choices of affine covers. -/
theorem map_isIso {Y : Scheme.{0}} {t : Y ⟶ Spec (CommRingCat.of K)} (E : SchemeCover t)
    (f : X ⟶ Y) [IsIso f] (hf : f ≫ t = s) : IsIso (D.map E f hf) := by
  have hi : inv f ≫ s = t := by rw [← hf, IsIso.inv_hom_id_assoc]
  refine ⟨E.map D (inv f) hi, ?_, ?_⟩
  · rw [SchemeCover.map_comp, ← D.map_id]
    congr 1
    exact IsIso.hom_inv_id f
  · rw [SchemeCover.map_comp, ← E.map_id]
    congr 1
    exact IsIso.inv_hom_id f

/-- Pullbacks in the étale site give pullbacks of the analytified spaces. -/
theorem anMap_pullback {T U V W : X.Etale} {a : T ⟶ U} {b : T ⟶ V} {f : U ⟶ W} {g : V ⟶ W}
    (sq : IsPullback a b f g) :
    IsPullback (anMap D a) (anMap D b) (anMap D f) (anMap D g) := by
  have h : IsPullback a.left b.left f.left g.left :=
    sq.map (Scheme.Etale.forget X ⋙ Over.forget X)
  exact map_isPullback (etaleCover D U) (etaleCover D V) (etaleCover D W) (etaleCover D T)
    (by rw [← Category.assoc, MorphismProperty.Over.w a])
    (by rw [← Category.assoc, MorphismProperty.Over.w b])
    (by rw [← Category.assoc, MorphismProperty.Over.w f])
    (by rw [← Category.assoc, MorphismProperty.Over.w g]) h

/-- Local structure of the analytified projections. In mixed characteristic
this is supplied by the standard equation argument in the geometry module. -/
class Geometry : Prop where
  etale (U : X.Etale) : AdicSpace.IsEtaleLocalDescription (anProjection D U)

/-- The small site functor with the actual analytified maps as its arrows. -/
@[expose] def anEtale [h : Geometry D] : X.Etale ⥤ AnalyticEtale D.space where
  obj U := AnalyticEtale.mk (anProjection D U) (h.etale U)
  map f := AnalyticEtale.homMk (anMap D f) (anMap_projection D f)
  map_id U := (AnalyticEtale.toAdic D.space).map_injective (by
    rw [CategoryTheory.Functor.map_id]
    exact anMap_id D U)
  map_comp f g := (AnalyticEtale.toAdic D.space).map_injective (by
    rw [CategoryTheory.Functor.map_comp]
    exact anMap_comp D f g)

theorem anEtale_terminal [h : Geometry D] :
    PreservesLimit (Functor.empty.{0} X.Etale) (anEtale D) := by
  have : IsIso (Scheme.Etale.mk (𝟙 X)).hom := inferInstanceAs (IsIso (𝟙 X))
  apply preservesLimit_of_preserves_limit_cone (isTerminalOfIsIsoHom (Scheme.Etale.mk (𝟙 X)))
  refine (isLimitMapConeEmptyConeEquiv _ _).symm ?_
  let V := (anEtale D).obj (Scheme.Etale.mk (𝟙 X))
  have : IsIso V.π :=
    map_isIso (etaleCover D (Scheme.Etale.mk (𝟙 X))) D (Scheme.Etale.mk (𝟙 X)).hom rfl
  change IsTerminal V
  refine IsTerminal.ofUniqueHom (fun U => AnalyticEtale.homMk (U.π ≫ inv V.π)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])) fun U a => ?_
  apply (AnalyticEtale.toAdic D.space).map_injective
  rw [AnalyticEtale.map_homMk, ← AnalyticEtale.w a, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

instance anEtale_limits [h : Geometry D] : PreservesFiniteLimits (anEtale D) := by
  have := anEtale_terminal D
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (anEtale D)
  let G := AnalyticEtale.toAdic D.space
  have : G.ReflectsIsomorphisms := inferInstanceAs
    (AnalyticEtale.inclusion D.space ⋙ Over.forget D.space).ReflectsIsomorphisms
  have := AnalyticEtale.hasPullbacks (locallyNoetherian D)
  have : PreservesLimitsOfShape WalkingCospan G :=
    AnalyticEtale.toAdic_preservesPullbacks (locallyNoetherian D)
  have : ReflectsLimitsOfShape WalkingCospan G := reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape WalkingCospan (anEtale D ⋙ G) := by
    apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
    intro U V W f g _
    have hp := IsPullback.of_hasPullback f g
    exact ⟨_, _, _, hp, anMap_pullback D hp⟩
  have := preservesLimitsOfShape_of_reflects_of_preserves (anEtale D) G
    (J := WalkingCospan)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- The analytified arrows of a covering sieve are jointly surjective on
points, before any local étale description of the projections is chosen. -/
theorem anMap_covers {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U)
    (x : (etaleCover D U).space.obj) :
    ∃ (V : X.Etale) (f : V ⟶ U), S f ∧ x ∈ Set.range (anMap D f).hom.base := by
  obtain ⟨y, hy⟩ := point_lifting (etaleCover D U) x
  obtain ⟨V, f, hf, hx⟩ := (mem_smallEtaleTopology_iff S).mp hS y
  have he : Etale f.left := by
    have hw : f.left ≫ U.hom = V.hom := MorphismProperty.Over.w f
    have : Etale (f.left ≫ U.hom) := hw.symm ▸ V.prop
    exact Etale.of_comp f.left U.hom
  exact ⟨V, f, hf,
    hy (etaleCover D V) f.left (by rw [← Category.assoc, MorphismProperty.Over.w f]) he hx⟩

theorem anEtale_covers [h : Geometry D] :
    CoverPreserving X.smallEtaleTopology (AnalyticEtale.topology D.space) (anEtale D) where
  cover_preserve {U S} hS := by
    apply (AnalyticEtale.mem_topology (locallyNoetherian D)).mpr
    intro x
    obtain ⟨V, f, hf, hx⟩ := anMap_covers D hS x
    exact ⟨_, (anEtale D).map f, Presieve.image_mem_functorPushforward _ _ hf, hx⟩

instance anEtale_flat [h : Geometry D] : RepresentablyFlat (anEtale D) :=
  flat_of_preservesFiniteLimits _

instance anEtale_continuous [h : Geometry D] :
    (anEtale D).IsContinuous X.smallEtaleTopology (AnalyticEtale.topology D.space) :=
  (Functor.isContinuous_iff_coverPreserving (F := anEtale D)).mpr (anEtale_covers D)

/-- The site comparison needs no local hypotheses when the base is empty. -/
theorem geometry_of_isEmpty [IsEmpty X] : Geometry D where
  etale U := by
    have : IsIso (anProjection D U) := map_isIso (etaleCover D U) D U.hom rfl
    exact .of_isIso _ (locallyNoetherian D).isAnalytic

end Masullo.Complete.BettiLattices.ProperBeta
