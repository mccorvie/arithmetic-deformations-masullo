module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology

/-!
# The punctured spectra of analytic charts

Only maps of the analytic basis are used here. They carry maps of the plus rings.
No choice of algebraization for a map of arbitrary formal targets is needed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open CategoryTheory Opposite AlgebraicGeometry ArcTopology
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

section Localization

variable (p : ℕ) {R S : Type u} [CommRing R] [CommRing S]

/-- The map on rings with p inverted. -/
def invertMap (f : R →+* S) : Localization.Away (p : R) →+* Localization.Away (p : S) :=
  IsLocalization.Away.lift (p : R)
    (g := (algebraMap S (Localization.Away (p : S))).comp f) (by
      rw [RingHom.comp_apply, map_natCast]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem invertMap_apply (f : R →+* S) (a : R) :
    invertMap p f (algebraMap R _ a) = algebraMap S _ (f a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem away_ext {B : CommRingCat.{u}}
    {g h : CommRingCat.of (Localization.Away (p : R)) ⟶ B}
    (e : ∀ a : R, g.hom (algebraMap R (Localization.Away (p : R)) a) =
      h.hom (algebraMap R (Localization.Away (p : R)) a)) : g = h :=
  CommRingCat.hom_ext (IsLocalization.ringHom_ext (S := Localization.Away (p : R))
    (Submonoid.powers (p : R)) (RingHom.ext e))

/-- Localization at the prime, without completion. -/
@[expose] def invert : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj T := CommRingCat.of (Localization.Away (p : T))
  map f := CommRingCat.ofHom (invertMap p f.hom)
  map_id T := away_ext p fun a ↦ invertMap_apply p (RingHom.id T) a
  map_comp {A B C} f g := away_ext p fun a ↦ by
    change invertMap p (g.hom.comp f.hom) (algebraMap A _ a) =
      invertMap p g.hom (invertMap p f.hom (algebraMap A _ a))
    rw [invertMap_apply, invertMap_apply, invertMap_apply]
    rfl

private theorem complete_iso {D : Type*} [Category* D] (H : D ⥤ CommRingCat.{u})
    (hc : ∀ U, IsAdicComplete (Ideal.span {(p : H.obj U)}) (H.obj U)) :
    Nonempty (H ⋙ invert p ≅ H ⋙ Big.punctured p) := by
  choose i hi using fun U ↦ @Big.punctured_complete p (H.obj U) (hc U)
  refine ⟨NatIso.ofComponents (fun U ↦ (i U).toCommRingCatIso) ?_⟩
  intro U V f
  apply away_ext p (R := H.obj U)
  intro a
  change i V (invertMap p (H.map f).hom (algebraMap (H.obj U) _ a)) =
    ((Big.punctured p).map (H.map f)).hom (i U (algebraMap (H.obj U) _ a))
  rw [invertMap_apply, hi, hi]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((Big.toPunctured p).naturality (H.map f))) a

end Localization

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

/-- Analytic charts give affine tests over the target. -/
@[expose] def tests : AdicEt (eta X) ⥤ AffineTests X :=
  AsSmall.down.op ⋙ (eta X).basis.ι.op

/-- The spectrum of T[1/p] for the actual plus ring T of the chart. -/
@[expose] def generic : AdicEt (eta X) ⥤ Scheme.{u} :=
  (tests X ⋙ testRing X) ⋙ (invert p).op ⋙ Scheme.Spec

/-- Completeness from the last rational chart identifies the functors on every arrow. -/
theorem generic_iso :
    Nonempty (generic X ≅ (tests X ⋙ testRing X) ⋙ (Big.punctured p).op ⋙ Scheme.Spec) := by
  obtain ⟨e⟩ := complete_iso p (tests X ⋙ testRing X).leftOp
    (fun U ↦ (chart_plusRing X U.unop).1)
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft (opOp (AdicEt (eta X)))
    (NatIso.op e.symm)) Scheme.Spec⟩

end Masullo.Foundations.PrismaticSite.AdicConstants
