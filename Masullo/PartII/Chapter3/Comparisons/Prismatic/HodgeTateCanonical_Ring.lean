module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateCanonical_Unit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Functions

/-!
# The laws of the cup product on the formal étale site

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17385), "multiplicative".

The cup product `adamsCup` of the cohomology sheaves `Hʲ(K̄)` is associative on every formal étale
chart of the Adams pullback. The image of the function `1` under the structure map `structureUnit` is
a unit on both sides. Sections of degree one have square zero and anticommute. Every chart is covered
by charts which map to induced charts, and there the laws are those of the product of cochains.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCanonical

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.HodgeTateBockstein
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u v w

section Density

variable {D D' : Type*} [Category* D] [Category* D'] {R : Type u} [CommRing R]
  {K : GrothendieckTopology D} (T : D' ⥤ D) [T.IsCoverDense K] (S : Sheaf K (ModuleCat.{max u v} R))

include K in
/-- Sections of a sheaf of modules agree if they agree after restriction to every object of a
cover-dense family. -/
theorem dense_section_ext {V : D} {x y : S.obj.obj (op V)}
    (h : ∀ (U : D') (r : T.obj U ⟶ V), S.obj.map r.op x = S.obj.map r.op y) : x = y := by
  let c (z : S.obj.obj (op V)) : ModuleCat.of R (ULift.{max u v} R) ⟶ S.obj.obj (op V) :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton R _ z).comp ULift.moduleEquiv.toLinearMap)
  have hc (z : S.obj.obj (op V)) : c z (ULift.up 1) = z := one_smul R z
  have e : c x = c y := by
    refine Presheaf.IsSheaf.hom_ext S.property ⟨_, T.is_cover_of_isCoverDense K V⟩ _ _ ?_
    rintro ⟨W, g, ⟨⟨U, l, r, rfl⟩⟩⟩
    have e' : c x ≫ S.obj.map r.op = c y ≫ S.obj.map r.op := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (map_smul (S.obj.map r.op).hom a.down x).trans
        ((congrArg (a.down • ·) (h U r)).trans (map_smul (S.obj.map r.op).hom a.down y).symm)
    change c x ≫ S.obj.map (l ≫ r).op = c y ≫ S.obj.map (l ≫ r).op
    rw [op_comp, S.obj.map_comp, ← Category.assoc, e', Category.assoc]
  exact (hc x).symm.trans ((ConcreteCategory.congr_hom e (ULift.up 1)).trans (hc y))

end Density

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Y" => adamsOver p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "SH" j:arg V:arg =>
  ModuleCat.carrier (Functor.obj (ObjectProperty.FullSubcategory.obj (adamsCohomologySheaf p N f j))
    (op V))

attribute [local instance] adamsCharts_coverDense adamsCharts_locallyFull

section Unit

omit [Smooth f] in
/-- The constant function `1` on an induced chart is the constant function of the algebraic chart. -/
theorem omegaHatZero_one (U : X.AffineEtale) :
    omegaHatZero ((Z).obj U) 1 = functionSection p N f U 1 := by
  let := adamsAlgebra p N
  have := chartPoint_isIso f U
  let a := inducedPresentation (completedBP p N) (chartPoint f U)
  apply (omegaHatEval 0 ((Z).obj U) a).injective
  refine Subtype.ext (funext fun n => ?_)
  refine (omegaHatZero_eval ((Z).obj U) a 1 n).trans ?_
  refine Eq.trans ?_ (adamsSections_of p N f 0 U _ n).symm
  refine Eq.trans ?_ (levelComparison_tmul (k := A₀) _ (chartRing f U) 0 (1 : C) _).symm
  refine (congrArg (zeroForm C (a.point n).ring) (map_one (pointEval (a.point n)))).trans ?_
  rw [one_smul, changeForms_smul, changeForms_ιMulti]
  exact (zeroForm_eq (k := C) (1 : (a.point n).ring) _).trans
    (congrArg (· • _) (map_one (levelInclusion (k := A₀) _ (chartRing f U))).symm)

/-- The unit of the cohomology sheaves on a formal étale chart: the image of the constant function
`1` under the structure map. -/
@[expose] def cohomologyOne (V : FormalEt Y) : SH 0 V :=
  (structureUnit p N f).hom.app (op V) (omegaHatZero V 1)

/-- The unit respects restriction. -/
theorem cohomologyOne_restrict {V W : FormalEt Y} (r : V ⟶ W) :
    (adamsCohomologySheaf p N f 0).obj.map r.op (cohomologyOne p N f W) = cohomologyOne p N f V :=
  (ConcreteCategory.congr_hom ((structureUnit p N f).hom.naturality r.op)
    (omegaHatZero W 1)).symm.trans (congrArg ((structureUnit p N f).hom.app (op V))
      ((omegaHatZero_map r 1).trans (congrArg (omegaHatZero V) (map_one _))))

/-- On an induced chart the unit is the class of the constant function `1`. -/
theorem cohomologyOne_chart (U : X.AffineEtale) : cohomologyOne p N f ((Z).obj U) =
    (adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U 1) :=
  (congrArg ((structureUnit p N f).hom.app (op ((Z).obj U))) (omegaHatZero_one p N f U)).trans
    (structureUnit_function p N f U 1)

end Unit

section Laws

private theorem skew_of_square {S M P : Type*} [CommRing S] [AddCommGroup M] [AddCommGroup P]
    [Module S M] [Module S P] (b : M →ₗ[S] M →ₗ[S] P) (h : ∀ x, b x x = 0) (x y : M) :
    b x y + b y x = 0 := by
  have e := h (x + y)
  simpa only [map_add, LinearMap.add_apply, h, zero_add, add_zero, add_comm] using e

/-- Two sections of a cohomology sheaf agree if their restrictions to all induced charts agree. -/
theorem cohomology_ext {n : ℕ} {V : FormalEt Y} {x y : SH n V}
    (h : ∀ (U : X.AffineEtale) (r : (Z).obj U ⟶ V),
      (adamsCohomologySheaf p N f n).obj.map r.op x =
        (adamsCohomologySheaf p N f n).obj.map r.op y) : x = y :=
  dense_section_ext.{u, u + 1} (Z) (adamsCohomologySheaf p N f n) h

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The cup product of the cohomology sheaves is
associative on every formal étale chart. -/
theorem adamsCup_assoc {i j k l m n : ℕ} (h : i + j = l) (h' : j + k = m) (hn : l + k = n)
    (hn' : i + m = n) (V : FormalEt Y) (x : SH i V) (y : SH j V) (z : SH k V) :
    pairing (adamsCup p N f hn) V (pairing (adamsCup p N f h) V x y) z =
      pairing (adamsCup p N f hn') V x (pairing (adamsCup p N f h') V y z) := by
  refine cohomology_ext p N f fun U r => ?_
  have e₁ := (pairing_restrict (adamsCup p N f hn) r (pairing (adamsCup p N f h) V x y) z).trans
    (congrArg (fun a => pairing (adamsCup p N f hn) ((Z).obj U) a _)
      (pairing_restrict (adamsCup p N f h) r x y))
  have e₂ := (pairing_restrict (adamsCup p N f hn') r x (pairing (adamsCup p N f h') V y z)).trans
    (congrArg (pairing (adamsCup p N f hn') ((Z).obj U) _)
      (pairing_restrict (adamsCup p N f h') r y z))
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  obtain ⟨a, ha⟩ := (sectionClassEquiv p N f U i).surjective
    ((adamsCohomologySheaf p N f i).obj.map r.op x)
  obtain ⟨b, hb⟩ := (sectionClassEquiv p N f U j).surjective
    ((adamsCohomologySheaf p N f j).obj.map r.op y)
  obtain ⟨c, hc⟩ := (sectionClassEquiv p N f U k).surjective
    ((adamsCohomologySheaf p N f k).obj.map r.op z)
  rw [← ha, ← hb, ← hc]
  refine (congrArg (fun q => pairing (adamsCup p N f hn) ((Z).obj U) q _)
    (adamsCup_classes p N f h U a b)).trans ((adamsCup_classes p N f hn U _ c).trans ?_)
  refine Eq.trans ?_ ((congrArg (pairing (adamsCup p N f hn') ((Z).obj U) _)
    (adamsCup_classes p N f h' U b c)).trans (adamsCup_classes p N f hn' U a _)).symm
  exact congrArg ((adamsToCohomologySheaf p N f n).app (op ((Z).obj U)))
    (chartCup_assoc p N f h h' hn hn' a b c)

/-- The unit is a left unit for the cup product on every formal étale chart. -/
theorem adamsCup_one_left (n : ℕ) (V : FormalEt Y) (x : SH n V) :
    pairing (adamsCup p N f (Nat.zero_add n)) V (cohomologyOne p N f V) x = x := by
  refine cohomology_ext p N f fun U r => ?_
  refine (pairing_restrict (adamsCup p N f (Nat.zero_add n)) r _ x).trans ?_
  obtain ⟨a, ha⟩ := (sectionClassEquiv p N f U n).surjective
    ((adamsCohomologySheaf p N f n).obj.map r.op x)
  rw [← ha]
  refine (congrArg (fun q => pairing (adamsCup p N f (Nat.zero_add n)) ((Z).obj U) q _)
    ((cohomologyOne_restrict p N f r).trans (cohomologyOne_chart p N f U))).trans ?_
  exact (adamsCup_classes p N f (Nat.zero_add n) U _ a).trans
    (congrArg ((adamsToCohomologySheaf p N f n).app (op ((Z).obj U)))
      (chartCup_one_left p N f n a))

/-- The unit is a right unit for the cup product on every formal étale chart. -/
theorem adamsCup_one_right (n : ℕ) (V : FormalEt Y) (x : SH n V) :
    pairing (adamsCup p N f (Nat.add_zero n)) V x (cohomologyOne p N f V) = x := by
  refine cohomology_ext p N f fun U r => ?_
  refine (pairing_restrict (adamsCup p N f (Nat.add_zero n)) r x _).trans ?_
  obtain ⟨a, ha⟩ := (sectionClassEquiv p N f U n).surjective
    ((adamsCohomologySheaf p N f n).obj.map r.op x)
  rw [← ha]
  refine (congrArg (pairing (adamsCup p N f (Nat.add_zero n)) ((Z).obj U) _)
    ((cohomologyOne_restrict p N f r).trans (cohomologyOne_chart p N f U))).trans ?_
  exact (adamsCup_classes p N f (Nat.add_zero n) U a _).trans
    (congrArg ((adamsToCohomologySheaf p N f n).app (op ((Z).obj U)))
      (chartCup_one_right p N f n a))

/-- Sections of degree one have square zero on every formal étale chart. This also holds for
`p = 2`. -/
theorem adamsCup_square (V : FormalEt Y) (x : SH 1 V) :
    pairing (adamsCup p N f (rfl : 1 + 1 = 2)) V x x = 0 := by
  refine cohomology_ext p N f fun U r => ?_
  refine (pairing_restrict (adamsCup p N f (rfl : 1 + 1 = 2)) r x x).trans ?_
  obtain ⟨a, ha⟩ := (sectionClassEquiv p N f U 1).surjective
    ((adamsCohomologySheaf p N f 1).obj.map r.op x)
  rw [← ha]
  refine (adamsCup_classes p N f (rfl : 1 + 1 = 2) U a a).trans ?_
  refine (congrArg ((adamsToCohomologySheaf p N f 2).app (op ((Z).obj U)))
    (chartCup_square p N f a)).trans ?_
  exact (map_zero ((adamsToCohomologySheaf p N f 2).app (op ((Z).obj U))).hom).trans
    (map_zero ((adamsCohomologySheaf p N f 2).obj.map r.op).hom).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Sections of degree one anticommute on every
formal étale chart. -/
theorem adamsCup_skew (V : FormalEt Y) (x y : SH 1 V) :
    pairing (adamsCup p N f (rfl : 1 + 1 = 2)) V x y +
      pairing (adamsCup p N f (rfl : 1 + 1 = 2)) V y x = 0 :=
  skew_of_square _ (adamsCup_square p N f V) x y

end Laws

end Masullo.ADIV.PrimeComparison.HodgeTateCanonical
