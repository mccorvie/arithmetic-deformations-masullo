module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCover_Models
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent_Galois

/-!
# The analytic Kummer tower of a very small frame

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. The tower `frameTower` of étale spaces of a
very small frame is the tower of étale spaces of the algebras `Kₙ` of `frameAlgebras`.

* `coordModel`: the étale space of a finite étale algebra as a model in the sense of the pro-étale site, with the
  coordinate given by the morphism of spectra.
* `coordModel_arrow`: between such models the arrow of a map of algebras is `algebraArrow`.
* `frameSpaces`: the tower `frameTower` with its identifications with the levels of `frameAlgebras`. Its limit is the
  object `frameObject` of the pro-étale site.
* `frameTransition_functions`: on every pair of levels the transition maps of étale spaces and of spectra agree.
* `frameFree_isIso`: on every level the map from the free sheaf of the étale space to the free sheaf of the spectrum is
  an isomorphism over the analytic site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
open AlgebraicGeometry (Scheme Spec Etale)
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.EtaleKummerTower
open Masullo.Foundations.PrismaticSite.EnlargedKummer
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale (sequence_transitions)
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open Masullo.Complete.BettiLattices.ProperBeta KummerCircle AnalyticCircleIso AnalyticCover
open scoped KummerTorus NormedField Valued

section Model
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R]
  {S : Type} [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S]
  {S' : Type} [CommRing S'] [Algebra D.R S'] [Module.Finite D.R S'] [Algebra.Etale D.R S']

/-- The pullback of functions along the structure map of the étale space of an algebra. -/
theorem projection_pull (x : D.R) : (Test.pull (algebraProjection D S)).toRingHom x =
    (algebraModel D S).map.toRingHom x :=
  DFunLike.congr_fun (congrArg Pair.Hom.toRingHom
    (Test.pull_map (C := D) (B := algebraTest D S) (algebraModel D S).map)) x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The étale space of a finite étale algebra over the ring of an affinoid,
as a model in the sense of the pro-étale site. Its ring is identified with the algebra by the morphism of spectra. -/
@[expose] def coordModel (i : D.R →+* S) (hi : algebraMap D.R S = i) : ProEtale.FiniteModel (testChart D) i where
  chart := (algebraModel D S).chart
  map := (algebraModel D S).map
  finite := (algebraModel D S).finite
  coord := (spaceCoord D S).symm
  «over» x := (spaceCoord D S).symm_apply_eq.mpr ((projection_pull x).symm.trans
    ((spaceCoord_algebraMap x).symm.trans (congrArg (spaceCoord D S) (DFunLike.congr_fun hi x))))

theorem coordModel_obj (i : D.R →+* S) (hi : algebraMap D.R S = i) :
    (coordModel i hi).obj = (spaceModel D S).etaleSpace := rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The arrow given by a map of finite étale algebras is the morphism of
étale spaces which is compatible with the morphism of spectra. -/
theorem coordModel_arrow {i : D.R →+* S} (hi : algebraMap D.R S = i) {j : D.R →+* S'} (hj : algebraMap D.R S' = j)
    (φ : S →ₐ[D.R] S') (r : S →+* S') (hr : φ.toRingHom = r) (h : r.comp i = j) :
    (coordModel i hi).arrow (coordModel j hj) r h = algebraArrow D φ := by
  refine (AnalyticEtale.toAdic D.space).map_injective ?_
  refine Test.pull_injective (B := algebraTest D S') (C := algebraTest D S) (Pair.Hom.ext (RingHom.ext fun x ↦ ?_))
  obtain ⟨y, rfl⟩ := (spaceCoord D S).surjective x
  refine Eq.trans ?_ (algebraArrow_coord φ y).symm
  have e : Test.pull (B := algebraTest D S') (C := algebraTest D S)
      ((AnalyticEtale.toAdic D.space).map ((coordModel i hi).arrow (coordModel j hj) r h)) =
        (coordModel i hi).pairMap (coordModel j hj) r h :=
    (congrArg (Test.pull (B := algebraTest D S') (C := algebraTest D S))
      ((coordModel i hi).arrow_map (coordModel j hj) r h)).trans (Test.pull_map _)
  refine (DFunLike.congr_fun (congrArg Pair.Hom.toRingHom e) _).trans ?_
  refine (spaceCoord D S').symm.injective ?_
  refine ((coordModel i hi).pairMap_apply (coordModel j hj) r h _).trans ?_
  refine Eq.trans ?_ ((spaceCoord D S').symm_apply_apply _).symm
  exact (congrArg r ((spaceCoord D S).symm_apply_apply y)).trans (DFunLike.congr_fun hr y).symm

end Model

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E

/-- The étale space of a level of `frameAlgebras`, as a model of the level. -/
@[expose] def levelModel (n : ℕ) : ProEtale.FiniteModel (ProEtale.affineChart c E) (frameMap c F n) :=
  coordModel (D := fibreTest c E) (S := (frameAlgebras c F).level n) (frameMap c F n)
    (frameAlgebras_structureHom c F n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The level `n` of the analytic Kummer tower is the étale space of
the algebra `Kₙ`. -/
@[expose] def frameChart (n : ℕ) :
    (frameTower c F).obj (op n) ≅ ((frameAlgebras c F).model n).etaleSpace :=
  (frameModel c F n).compareIso (levelModel c F n)

/-- Under the identifications of the levels the transition maps of the analytic Kummer tower are the morphisms of étale
spaces of the transition maps of the algebras. -/
theorem frameChart_arrow {m n : ℕ} (h : m ≤ n) :
    (frameTower c F).map (homOfLE h).op ≫ (frameChart c F m).hom =
      (frameChart c F n).hom ≫ algebraArrow (fibreTest c E) ((frameAlgebras c F).levelHom h) := by
  refine ((frameModel c F m).compareIso_arrow (levelModel c F m) (frameModel c F n) (levelModel c F n)
    (transitionK c b U m n h) (frameMap_transition c F h)).trans ?_
  exact congrArg ((frameChart c F n).hom ≫ ·) (coordModel_arrow (D := fibreTest c E)
    (frameAlgebras_structureHom c F m) (frameAlgebras_structureHom c F n) ((frameAlgebras c F).levelHom h)
      (transitionK c b U m n h) rfl (frameMap_transition c F h))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3. **The transition maps on all levels.** The transition maps
of the analytic Kummer tower and those of the spectra of the algebras are compatible. -/
theorem frameTransition_functions {m n : ℕ} (h : m ≤ n) :
    (functionSpace (fibreTest c E)).map ((frameTower c F).map (homOfLE h).op ≫ (frameChart c F m).hom) ≫
        ((frameAlgebras c F).model m).functions =
      (functionSpace (fibreTest c E)).map (frameChart c F n).hom ≫ ((frameAlgebras c F).model n).functions ≫
        (Scheme.Etale.forget _).map (algebraEtaleMap (fibreTest c E) ((frameAlgebras c F).levelHom h)) := by
  refine (congrArg (fun f ↦ (functionSpace (fibreTest c E)).map f ≫ ((frameAlgebras c F).model m).functions)
    (frameChart_arrow c F h)).trans ?_
  refine (congrArg (· ≫ ((frameAlgebras c F).model m).functions)
    ((functionSpace (fibreTest c E)).map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (algebraArrow_functions (fibreTest c E) _))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. The analytic Kummer tower of a very small
frame, as the tower of étale spaces of `frameAlgebras`. -/
@[expose] def frameSpaces : SpaceTower (frameAlgebras c F) where
  space := frameTower c F
  transition := sequence_transitions (ProEtale.analyticData (affineGeneric c E) hn) (frameTower c F) (frameStep c F)
  chart := frameChart c F
  chart_map := frameTransition_functions c F

/-- The limit of the tower is the pro-étale object of the frame. -/
theorem frameSpaces_limitSpace : (frameSpaces c F).limitSpace = frameObject c F := rfl

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **The analytic free sheaf on all levels.** On
every level of the Kummer tower the map from the free sheaf of the étale space to the restriction of the free sheaf of
the spectrum is an isomorphism. -/
theorem frameFree_isIso {ℓ : ℕ} (hℓ : IsPseudoUniformizer (ℓ : (fibreTest c E).R)) (n : ℕ) :
    IsIso (modelFree (affinoidSite (fibreTest c E) hℓ) ((frameAlgebras c F).model n).model) :=
  modelFree_isIso _ _

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedDescent
