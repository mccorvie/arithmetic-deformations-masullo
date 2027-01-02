module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalMod
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralClosed
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedAcyclic
import Mathlib.Algebra.Homology.Functor

/-!
# Derived descent of the orbit localization at finite precision
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

open HomologicalComplex Masullo.ADIV.PrimeComparison FiniteFixed
open FixedResidue

local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

open Masullo.ADIV.Interpolation.NearbyCycles
open Simplicial TauCeti LiftConstants NearbyRoof

section Values

variable {C : Type*} [Category* C] {U W : C ⥤ AddCommGrpCat.{u}}

theorem mod_single (m : ℕ) (f : U ⟶ W)
    (h : ∀ Y, QuasiIso ((modFunctor _ m).map ((CochainComplex.single₀ _).map (f.app Y)))) :
    QuasiIso ((modFunctor _ m).map ((CochainComplex.single₀ _).map f)) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro Y
  let E := (evaluation C AddCommGrpCat.{u}).obj Y
  apply (interchange_iff E m _).mp
  let i := Functor.isoWhiskerRight (singleMapHomologicalComplex E upN 0) (modFunctor _ m)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mpr (h Y)
  exact Arrow.isoMk (i.app U) (i.app W) (i.hom.naturality f).symm

private theorem mod_single_int (m : ℕ) {U W : AddCommGrpCat.{u}} (f : U ⟶ W)
    (h : QuasiIso ((reduction m).map ((single _ upZ 0).map f))) :
    QuasiIso ((modFunctor _ m).map ((CochainComplex.single₀ _).map f)) := by
  let i := Functor.isoWhiskerRight (singleExt AddCommGrpCat.{u}) (reduction m)
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mpr h
  exact Arrow.isoMk (i.app U) (i.app W) (i.hom.naturality f).symm

end Values

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) (R : CommAlgCat.{u} (T ⧸ P.ideal)) {e : T}

attribute [local instance] ResidueFibre.enough
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "J" => LiftConstants.testTopology p R
local notation "L" => presheafToSheaf (J) AddCommGrpCat
local notation "M" => FixedRecovery.coefficients p R e
local notation "D" => laurentDiagram p R e

private theorem local_completed (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsLocalComplex (L) (Q.obj ((modFunctor _ (p.val ^ r)).obj
      ((CochainComplex.single₀ _).obj (M)))) := by
  let I := InjectiveResolution.of ((L).obj (M))
  let a := FixedRecovery.unit (J) (M) I
  have ha : QuasiIso ((modFunctor _ p.val).map a) := by
    apply (quasiIso_iff_evaluation _).mpr
    intro Y
    apply (interchange_iff ((evaluation _ AddCommGrpCat.{u+1}).obj Y) p.val a).mp
    exact FixedResidue.site (J) I ((Functor.const SimplexCategory).obj Y) ⦋0⦌
      (reduce_groups p R e) (TiltSpread.ordinary P he hp) (TiltCochain.marked_acyclic P he hp Y)
  have hb : QuasiIso ((modFunctor _ (p.val ^ r)).map a) :=
    quasiIso_reduction_pow (extendMap a embeddingUpNat) p.val ha r
  have := (isIso_Q_map_iff_quasiIso _ _).mpr hb
  exact local_congr _ (asIso (Q.map ((modFunctor _ (p.val ^ r)).map a))).symm
    (local_mod _ _ _ (local_derived _ (sheafificationAdjunction (J) _)
      I.cocomplex (fun _ => inferInstance)))

/-- Descent of the finite reduction before completing Laurent fractions. -/
theorem local_laurent (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    IsLocalComplex (L) (Q.obj ((modFunctor _ (p.val ^ r)).obj
      ((CochainComplex.single₀ _).obj ((D) ⋙ ClosedFibre.additive)))) := by
  let a := Functor.whiskerLeft (D) (ClosedFibre.complete p)
  have h := mod_single (p.val ^ r) a fun Y => by
    let Z := Y.unop.unop
    let := Z.obj.point.delta
    exact mod_single_int _ _ (ClosedFibre.complete_quasi p ((D).obj Y)
      (Reflection.local_regular (p := p) (Completed.orbit p e Z.obj.ring) Z.property) r)
  have := (isIso_Q_map_iff_quasiIso _ _).mpr h
  exact local_congr _ (asIso (Q.map ((modFunctor _ (p.val ^ r)).map
    ((CochainComplex.single₀ _).map a)))).symm (local_completed P R he hp r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
