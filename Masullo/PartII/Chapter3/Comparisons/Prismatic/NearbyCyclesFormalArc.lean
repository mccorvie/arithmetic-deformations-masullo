module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalPunctured
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPuncture

/-!
# Formal restriction of derived arc sections of constants

Complete II.3.8.4.1, pp. 211–212. Start with affine tests over the
target. A map of formal charts gives an algebra map into the completion
of the source chart. Cancel the comparison for completion on cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

open ArcTopology AlgebraicGeometry EtaleCoefficients
attribute [local instance] sheafify_large resolutions_large Big.enough

open GenericNatural

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {X : PadicFormalTarget P}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- Integral big-site cochains invert maps inducing bijections
on complete tests. -/
theorem complex_isIso_of_completeTests (q : ℕ) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (hf : CompleteTests q f.hom) : IsIso ((Generic.complex q).map f) := by
  obtain ⟨e, he⟩ := hf.equiv
  have := LiftConstants.complete q B
  have h : Completed.adicHom f.hom (map_natCast f.hom q) = e.toRingHom :=
    (completion_tests q).ext (RingHom.ext fun x =>
      (Completed.adicHom_of f.hom (map_natCast f.hom q) x).trans (he x).symm)
  have hi : IsIso ((LiftConstants.completion q).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (show Function.Bijective (Completed.adicHom f.hom (map_natCast f.hom q)) from
        by rw [h]; exact e.bijective)
  obtain ⟨i⟩ := ArcSupport.natural.{u} q
  have hj : IsIso ((Big.punctured q).map f) := by
    rw [← isIso_comp_right_iff _ (i.hom.app B), i.hom.naturality, Functor.comp_map]
    infer_instance
  unfold Generic.complex Generic.cochains
  simp only [Functor.comp_map]
  infer_instance

/-- Passing to the completed algebra preserves the finite étale value. -/
theorem etaleMap_completion_isIso (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (r : ℕ) :
    IsIso (etaleMap P.obj.prism (intoCompletion A) r) := by
  have := complex_isIso_of_completeTests p.val (CommRingCat.ofHom (intoCompletion A).hom.toRingHom)
    (completion_tests p.val)
  let e := asIso ((Generic.complex p.val).map
    (CommRingCat.ofHom (intoCompletion A).hom.toRingHom))
  let i := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of A)
  let j := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of (completedAlgebra A))
  exact (i.symm ≪≫ (FiniteFixed.derivedReduction (p.val ^ r)).mapIso
    (DerivedCategory.Q.mapIso e) ≪≫ j).isIso_hom


local notation "H" => DerivedCategory.homologyFunctor
local notation:max "C" X:arg m:arg => Functor.obj (arcSections X) (modelCoefficients X m)

variable (X) in
/-- The unit-compatible isomorphism of derived arc sections, on
cohomology presheaves over affine tests. -/
@[expose] def arcTestCohomology (m : ℕ) [NeZero m] (n : ℤ) :
    (testModel X).op ⋙ (H _ n).obj (C X m) ≅
      (testRing X).op ⋙ (H _ n).obj (puncturedConstant p.val m) :=
  (((restrictPresheaf (testModel X)).mapDerivedCategoryHomologyIso n).app (C X m)).symm ≪≫
    (H _ n).mapIso (arcSectionsIso X m) ≪≫
    ((restrictPresheaf (testRing X)).mapDerivedCategoryHomologyIso n).app
      (puncturedConstant p.val m)

variable (r : ℕ) (n : ℤ)

local notation "B" => Functor.obj (H _ n) (C X ((Subtype.val p) ^ r))
local notation:max "A" T:arg => CommRingCat.of T

/-- Small étale coordinates on the arc sections of the constants on
an arbitrary affine model. -/
@[expose] def arcAffineCohomology (x : target P R ⟶ X) :
    (B).obj (op (affineModel x)) ≅
      (H _ n).obj (value (fibre p.val (A R)) (p.val ^ r)) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let U : AffineTests X := op ((testPoints X).elementsMk R x)
  exact (arcTestCohomology X (p.val ^ r) n).app (op U) ≪≫ puncturedCohomology R r n

variable {x : target P R ⟶ X} {y : target P S ⟶ X}

private theorem arc_algebra (g : affineModel y ⟶ affineModel x)
    (f : R ⟶ S) (hf : g.down.left = (models P).map f.op) :
    (B).map g.op ≫ (arcAffineCohomology r n y).hom =
      (arcAffineCohomology r n x).hom ≫ (H _ n).map (etaleMap P.obj.prism f r) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let U : AffineTests X := op ((testPoints X).elementsMk R x)
  let V : AffineTests X := op ((testPoints X).elementsMk S y)
  have k : (models P).map f.op ≫ x = y := by
    rw [← hf]
    exact g.down.w
  let a : V ⟶ U := Quiver.Hom.op (show U.unop ⟶ V.unop from Functor.Elements.homMk f k)
  have e : g = (testModel X).map a := by
    apply ULift.ext
    exact Over.OverMorphism.ext hf
  rw [e]
  have h := (arcTestCohomology X (p.val ^ r) n).hom.naturality a.op
  rw [Functor.comp_map, Functor.comp_map] at h
  simp only [arcAffineCohomology]
  erw [reassoc_of% h, puncturedCohomology_change r n f, assoc]

/-- Paper: Complete II.3.8.4.1, p. 211. The arc computation uses the
same pullback as the fixed-point computation for every formal arrow. -/
theorem arcAffineCohomology_change (g : affineModel y ⟶ affineModel x) :
    (B).map g.op ≫ (arcAffineCohomology r n y).hom =
      (arcAffineCohomology r n x).hom ≫ (H _ n).map (formalMap g.down.left r) := by
  let z : target P (completedAlgebra S) ⟶ X := (models P).map (intoCompletion S).op ≫ y
  let i : affineModel z ⟶ affineModel y :=
    ULift.up (Over.homMk ((models P).map (intoCompletion S).op) rfl)
  have h : (i ≫ g).down.left = (models P).map (onRing g.down.left).op :=
    (onRing_spec g.down.left).symm
  have := etaleMap_completion_isIso S r
  apply (cancel_mono ((H _ n).map (etaleMap P.obj.prism (intoCompletion S) r))).mp
  erw [assoc, ← arc_algebra r n i (intoCompletion S) rfl, ← assoc, ← Functor.map_comp,
    ← op_comp, arc_algebra r n (i ≫ g) _ h, assoc _ ((H _ n).map (formalMap g.down.left r)),
    ← (H _ n).map_comp, formalMap_spec]

variable (X) in
/-- The formal chart presheaf of cohomology of derived arc constants. -/
@[expose] def arcChartCohomology (o : P.obj.prism.Orientation) :
    (etaleCharts X o ⋙ formalModel X).op ⋙ (B) ≅ etaleValues X o r ⋙ H _ n :=
  NatIso.ofComponents (fun U => arcAffineCohomology r n U.unop.chart.toTarget)
    (fun a => arcAffineCohomology_change r n ((formalModel X).map ((etaleCharts X o).map a.unop)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly
