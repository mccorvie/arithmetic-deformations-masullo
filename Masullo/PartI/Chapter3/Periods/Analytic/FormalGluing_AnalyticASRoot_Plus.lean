module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Space
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Union

/-!
# Integral functions on the étale space of a finite étale algebra

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `D` be a strongly noetherian
affinoid with ring `R` and ring of integral elements `R⁺`, and let `S` be a finite étale algebra
over `R`. The integral functions on the étale space of `S` are the elements of `S` which are
integral over `R⁺`. The identification is natural in `S`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.LocalizedTower (chartPlus chartPlus_natural)
open KummerCircle AnalyticCover

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

section Integral
variable (D : Test) (S : Type) [CommRing S] [Algebra D.R S]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The elements of an algebra over the ring of an
affinoid which are integral over its ring of integral elements. -/
@[expose] def integralPart : Subring S := (integralClosure D.pair.plus S).toSubring

theorem mem_integralPart {x : S} : x ∈ integralPart D S ↔ IsIntegral D.pair.plus x := Iff.rfl

variable {D S} {S' : Type} [CommRing S'] [Algebra D.R S']

/-- Maps of algebras preserve the integral elements. -/
theorem map_mem_integralPart (φ : S →ₐ[D.R] S') {x : S} (h : x ∈ integralPart D S) :
    φ x ∈ integralPart D S' :=
  IsIntegral.map (φ.restrictScalars D.pair.plus) h

/-- The map on integral elements given by a map of algebras. -/
@[expose] def integralMap (φ : S →ₐ[D.R] S') : integralPart D S →+* integralPart D S' :=
  φ.toRingHom.restrict _ _ fun _ h ↦ map_mem_integralPart φ h

theorem integralMap_val (φ : S →ₐ[D.R] S') (x : integralPart D S) :
    (integralMap φ x).val = φ x.val := rfl

end Integral

section Functions
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]
  (S : Type) [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S]

private theorem mem_plus_iff (x : S) :
    spaceCoord D S x ∈ (algebraTest D S).pair.plus ↔ x ∈ integralPart D S := by
  have hπ : ρ(algebraProjection D S) = (algebraModel D S).map.toRingHom :=
    congrArg Pair.Hom.toRingHom (Test.pull_map (C := D) (B := algebraTest D S)
      (algebraModel D S).map)
  have h := Pair.Hom.IsFinite.mem_plus_iff (Pair.Hom.IsFiniteEtale.isFinite (algebraModel D S).finite)
    (b := spaceCoord D S x)
  refine h.trans ((integral_image _ _ _).trans ?_)
  have e : (spaceCoord D S).toRingHom.comp ((algebraMap D.R S).comp D.pair.plus.subtype) =
      (algebraModel D S).map.toRingHom.comp D.pair.plus.subtype :=
    RingHom.ext fun r ↦ (spaceCoord_algebraMap (S := S) r.val).trans (DFunLike.congr_fun hπ r.val)
  have e' : ((spaceCoord D S).toRingHom.comp
      ((algebraMap D.R S).comp D.pair.plus.subtype)).IsIntegralElem (spaceCoord D S x) ↔
        x ∈ integralPart D S :=
    ⟨integral_of_map ((algebraMap D.R S).comp D.pair.plus.subtype) (spaceCoord D S).toRingHom
      (spaceCoord D S).injective, integral_map ((algebraMap D.R S).comp D.pair.plus.subtype)
        (spaceCoord D S).toRingHom⟩
  exact Eq.mp (congrArg (fun f ↦ f.IsIntegralElem (spaceCoord D S x) ↔ x ∈ integralPart D S) e) e'

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The integral functions on the étale
space of a finite étale algebra are its integral elements. -/
def plusCoord : (analyticPlus D.space).obj (op (algebraSpace D S)) ≃+* integralPart D S :=
  (chartPlus (algebraModel D S).chart).trans
    ((spaceCoord D S).restrict (integralPart D S) (algebraTest D S).pair.plus
      fun x ↦ (mem_plus_iff D S x).symm).symm

theorem spaceCoord_plusCoord (x : (analyticPlus D.space).obj (op (algebraSpace D S))) :
    spaceCoord D S (plusCoord D S x).val = (chartPlus (algebraModel D S).chart x).val :=
  congrArg Subtype.val (((spaceCoord D S).restrict (integralPart D S)
    (algebraTest D S).pair.plus fun x ↦ (mem_plus_iff D S x).symm).apply_symm_apply
      (chartPlus (algebraModel D S).chart x))

private theorem pull_congr {X Y : AdicSpace.{0}} {a b : X ⟶ Y} (h : a = b)
    (x : adicPlus.obj (op Y)) : adicPlus.map a.op x = adicPlus.map b.op x := by rw [h]

variable {D S} {S' : Type} [CommRing S'] [Algebra D.R S'] [Module.Finite D.R S']
  [Algebra.Etale D.R S']

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The identification of the integral
functions is natural. -/
theorem plusCoord_natural (φ : S →ₐ[D.R] S')
    (x : (analyticPlus D.space).obj (op (algebraSpace D S))) :
    plusCoord D S' ((analyticPlus D.space).map (algebraArrow D φ).op x) =
      integralMap φ (plusCoord D S x) := by
  refine Subtype.ext ((spaceCoord D S').injective ((spaceCoord_plusCoord D S' _).trans ?_))
  have hf : Test.map (Test.pull (arrowTest (algebraArrow D φ))) = arrowTest (algebraArrow D φ) :=
    Test.pull_injective (Test.pull_map _)
  have h := chartPlus_natural (A := (algebraModel D S).chart) (B := (algebraModel D S').chart)
    (Test.pull (arrowTest (algebraArrow D φ))) x
  have h' : (analyticPlus D.space).map (algebraArrow D φ).op x =
      adicPlus.map (Test.map (Test.pull (arrowTest (algebraArrow D φ)))).op x :=
    pull_congr hf.symm x
  refine (congrArg (fun y ↦ (chartPlus (algebraModel D S').chart y).val) h').trans (h.trans ?_)
  rw [← spaceCoord_plusCoord D S x]
  exact algebraArrow_coord φ _

end Functions

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
