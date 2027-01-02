module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralInitial
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Covers
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Criterion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueCover
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedProduct
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal

/-!
# Perfect residue affines for the nearby arc topology

Complete II.3.8.4.1, p. 211. Refine each complete affine test of a
covering sieve by a single perfect residue affine on which the full
closed-fibre Artin–Schreier sequence is exact.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic LiftConstants ArcTopology

variable (o : P.obj.prism.Orientation)

/-- A perfect prism with the prescribed residue affine and surjective
Artin–Schreier map on its Laurent coefficients modulo p. -/
structure SolubleMark (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) where
  ring : CommAlgCat.{u} A
  point : RelativeMark p R ring
  perfect : letI := point.delta; DeltaRing.IsPerfect p.val ring
  bijective : Function.Bijective point.mark
  exact : (residueSequence p (CommRingCat.of (Localization
    (Completed.orbit p o.gen ring)))).ShortExact

/-- Paper: Complete II.3.8.4.1, p. 211. A single punctured arc
refinement by a perfect prism residue with exact Artin–Schreier sequence.
No nonemptiness or smoothness of the original affine is required. -/
theorem solubleMark_refine (hp : DeltaRing.IsPerfect p.val A)
    (T : CommAlgCat.{u} (A ⧸ J)) :
    ∃ (R : CommAlgCat.{u} (A ⧸ J)) (g : T ⟶ R),
      IsAdicComplete (Ideal.span {(p.val : R)}) R ∧
      IsArcAt p.val g.hom.toRingHom ∧ Nonempty (SolubleMark o R) := by
  obtain ⟨Y, g, hg, eg, _⟩ := MarkedCover.refine_ring P.obj.prism hp.bijective (RingHom.id T)
  obtain ⟨Z, f, hf, he⟩ := exact_on_cover P.obj.prism o.ideal_eq hp.bijective Y
  have ha : IsArcAt p.val ((perfectMarking p T).app Y).hom := by
    rw [← eg]
    exact hg
  have hb : IsArcAt p.val ((perfectMarking p T).app Z).hom := by
    rw [← MarkedCover.mark f]
    exact ha.comp hf
  let S := Z.obj.ring ⧸ Ideal.map (algebraMap A Z.obj.ring) J
  let : Algebra (A ⧸ J) S := (Z.obj.point.mark.comp (algebraMap (A ⧸ J) T)).toAlgebra
  let R := CommAlgCat.of (A ⧸ J) S
  let k : T ⟶ R := CommAlgCat.ofHom { Z.obj.point.mark with commutes' := fun _ => rfl }
  let W : RelativeMark p R Z.obj.ring :=
    { Z.obj.point with mark := RingHom.id S, over_base := Z.obj.point.over_base }
  exact ⟨R, k, (Sharp.test o.ideal_eq Z).complete, hb,
    ⟨⟨Z.obj.ring, W, Z.property, Function.bijective_id, he⟩⟩⟩

variable (X : PadicFormalTarget P)

/-- The family of actual models with soluble perfect markings. -/
@[expose] def solubleAffine (U : AsSmall.{u+1} (Over X)) : Prop :=
  ∃ (R : CommAlgCat.{u} (A ⧸ J)) (x : (models P).obj (op R) ⟶ X),
    Nonempty (SolubleMark o R) ∧ AsSmall.up.obj (Over.mk x) = U

/-- Paper: Complete II.3.8.4.1, p. 211. Density of the soluble
perfect residue affines in the punctured arc topology over X. -/
theorem solubleAffine_dense (hp : DeltaRing.IsPerfect p.val A) :
    NearbyCriterion.IsDense (nearbyArc X) (solubleAffine o X) := by
  intro U
  let S : Sieve U := {
    arrows := fun V f => ∃ (W : AsSmall.{u+1} (Over X)) (a : V ⟶ W) (b : W ⟶ U),
      solubleAffine o X W ∧ a ≫ b = f
    downward_closed := by
      rintro V D f ⟨W, a, b, hW, rfl⟩ k
      exact ⟨W, k ≫ a, b, hW, assoc _ _ _⟩ }
  refine ⟨S, (mem_nearbyArc_iff X _).mpr ?_, fun _ _ h => h⟩
  intro T _ t
  obtain ⟨R, g, hR, hg, h⟩ := solubleMark_refine o hp T
  refine ⟨Unit, inferInstance, fun _ => R, fun _ => hR, fun _ => g, fun _ => ?_,
    (jointlyLifts_single_iff g).mpr hg⟩
  exact ⟨_, 𝟙 _, _, ⟨R, _, h, rfl⟩, id_comp _⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly
