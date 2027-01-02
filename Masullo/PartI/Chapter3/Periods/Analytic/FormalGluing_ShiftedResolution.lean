module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution_Big
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite

/-!
# From the integral torsion model to shifted analytic cochains

Paper: Complete Theorem I.3.5.3.2 and Proposition I.3.5.3.3, pp. 103–104.
We specify the finite coefficient comparison for an exact additive functor equipped
with its identification on the finite constant. The target resolution is a parameter,
so the same resolution may be used on every chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open AlgebraicGeometry CategoryTheory Limits Opposite HomologicalComplex Support
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Masullo.Foundations.PrismaticSite.AnalyticSite TauCeti

universe u v w
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Exact
variable {A : Type w} [Category.{v} A] [Abelian A]
  (F : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1} ⥤ A)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (m : ℕ) [NeZero m] {Q : A} (c : F.obj (coefficients m) ≅ Q)
  (J : InjectiveResolution Q)

local notation "K" => (Functor.obj (Functor.mapHomologicalComplex F (ComplexShape.up ℕ)) (big m))

/-- Exact pullback preserves concentration in degree one. -/
theorem mapped_onlyFirst : OnlyFirst K := by
  have h := big_onlyFirst.{u} m
  exact ⟨h.1.map F, fun n ↦ (h.2 n).map F⟩

/-- Identify the first cohomology by commuting the exact functor past cohomology,
then using reduction on the big site and the given coefficient identification. -/
@[expose] def mappedFirst : (K).homology 1 ≅ Q :=
  ((big m).sc 1).mapHomologyIso F ≪≫ F.mapIso (bigFirst m) ≪≫ c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cochain comparison for the image
of the actual torsion subcomplex of the fixed integral resolution. -/
def toResolution : K ⟶ shifted J.cocomplex :=
  compare K J (mappedFirst F m c) (mapped_onlyFirst F m)

/-- Cochain factorization through the quotient in degree one. -/
theorem toResolution_factorization :
    toResolution F m c J = projection K ≫
      shiftMap (descend K J (mappedFirst F m c) (mapped_onlyFirst F m)) :=
  compare_factorization K J (mappedFirst F m c) (mapped_onlyFirst F m)

/-- Normalization on cocycles before passing to cohomology. -/
theorem toResolution_cycles :
    (K).iCycles 1 ≫ (toResolution F m c J).f 1 =
      (K).homologyπ 1 ≫ (mappedFirst F m c).hom ≫ J.ι.f 0 :=
  compare_cycles K J (mappedFirst F m c) (mapped_onlyFirst F m)

/-- The first cohomology map, expressed in the coordinates of the given resolution. -/
theorem toResolution_homology :
    homologyMap (toResolution F m c J) 1 ≫ (shiftedFirst J).hom = (mappedFirst F m c).hom :=
  compare_homology K J (mappedFirst F m c) (mapped_onlyFirst F m)

/-- The comparison is a quasi-isomorphism at the sheaf level. -/
theorem toResolution_quasi : QuasiIso (toResolution F m c J) :=
  compare_quasi K J (mappedFirst F m c) (mapped_onlyFirst F m)

/-- Any other comparison with this effect on first cohomology is homotopic to it. -/
def toResolution_homotopy (f : K ⟶ shifted J.cocomplex)
    (hf : homologyMap f 1 ≫ (shiftedFirst J).hom = (mappedFirst F m c).hom) :
    Homotopy f (toResolution F m c J) :=
  uniqueness K J (mappedFirst F m c) (mapped_onlyFirst F m) f _ hf (toResolution_homology F m c J)

section
variable (E : A ⥤ AddCommGrpCat.{u+1}) [E.Additive]
  {X Y : Scheme.{u}}

/-- Given the map on sections into an analytic evaluation E, apply the comparison
to get a map to the sections of the fixed shifted resolution. -/
@[expose] def onSections (a : atScheme (op X) ⟶ F ⋙ E) :
    (ProperPunctured.sections m).obj (op X) ⟶
      (E.mapHomologicalComplex _).obj (shifted J.cocomplex) :=
  (sectionsIso m (op X)).inv ≫ (NatTrans.mapHomologicalComplex a _).app (big m) ≫
    (E.mapHomologicalComplex _).map (toResolution F m c J)

/-- The degree n + 1 component lands in the evaluation of the n-th injective.
The only maps are the kernel identification, the map on sections, and the chosen comparison. -/
theorem onSections_succ (a : atScheme (op X) ⟶ F ⋙ E) (n : ℕ) :
    (onSections F m c J E a).f (n + 1) =
      (sectionsIso m (op X)).inv.f (n + 1) ≫ a.app ((big m).X (n + 1)) ≫
        E.map ((toResolution F m c J).f (n + 1)) := by rfl

/-- Restricting the algebraic input to a chart amounts to precomposing the
sections transformation with restriction. This equality holds before cohomology. -/
theorem onSections_restrict (f : X ⟶ Y) (a : atScheme (op X) ⟶ F ⋙ E) :
    (ProperPunctured.sections m).map f.op ≫ onSections F m c J E a =
      onSections F m c J E (restriction f.op ≫ a) := by
  have hr : (ProperPunctured.sections m).map f.op ≫ (sectionsIso m (op X)).inv =
      (sectionsIso m (op Y)).inv ≫
        (NatTrans.mapHomologicalComplex (restriction f.op) _).app (big m) := by
    rw [Iso.eq_inv_comp, ← Category.assoc]
    exact ((sectionsIso m (op X)).eq_comp_inv.mpr (sectionsIso_natural m f.op)).symm
  unfold onSections
  rw [← Category.assoc, hr, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    Category.assoc, Category.assoc]

end

end Exact

section Analytic
/-- The constant sheaf on the analytic étale site, with the same coefficient universe
as the small étale comparison. -/
@[expose] def analyticConstant (V : TauCeti.AdicSpace.{0}) (m : ℕ) :
    Sheaf (AnalyticEtale.topology V) AddCommGrpCat.{1} :=
  (constantSheaf (AnalyticEtale.topology V) AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} (ZMod m)))

variable {V : TauCeti.AdicSpace.{0}}
  (F : Sheaf Scheme.etaleTopology.{0} AddCommGrpCat.{1} ⥤
    Sheaf (AnalyticEtale.topology V) AddCommGrpCat.{1}) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (p : ℕ) [Fact p.Prime] (k : ℕ)
  (c : F.obj (coefficients.{0} (p ^ k)) ≅ analyticConstant V (p ^ k))
  (J : InjectiveResolution (analyticConstant V (p ^ k)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The analytic comparison at every
prime power, including exponent zero. The resolution is fixed independently of F. -/
@[expose] def analytic :
    (F.mapHomologicalComplex _).obj (big (p ^ k)) ⟶ shifted J.cocomplex :=
  toResolution F (p ^ k) c J

/-- The analytic comparison has the specified effect on first cohomology. -/
theorem analytic_homology :
    homologyMap (analytic F p k c J) 1 ≫ (shiftedFirst J).hom =
      (mappedFirst F (p ^ k) c).hom :=
  toResolution_homology F _ c J

/-- Quasi-isomorphism for every exponent, including the zero coefficient sheaf at k = 0. -/
theorem analytic_quasi : QuasiIso (analytic F p k c J) :=
  toResolution_quasi F _ c J

/-- The normalization determines the analytic map up to homotopy for every exponent. -/
def analytic_homotopy
    (f : (F.mapHomologicalComplex _).obj (big (p ^ k)) ⟶ shifted J.cocomplex)
    (hf : homologyMap f 1 ≫ (shiftedFirst J).hom = (mappedFirst F (p ^ k) c).hom) :
    Homotopy f (analytic F p k c J) :=
  toResolution_homotopy F _ c J f hf

end Analytic

section Small
open Generic CategoryTheory.Abelian
attribute [local instance] HasExt.standard
variable (m : ℕ) [NeZero m] (X : Scheme.{0})
  [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]

/-- Evaluating the big sheaf complex gives the existing small-site comparison
in degree n + 1 by the explicit isomorphism on kernels. -/
def smallEquiv (n : ℕ) :
    ((Big.evaluate (big m)).obj (op X)).homology (n + 1) ≃+
      Sheaf.H.{w} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod m)))) n :=
  (homologyMapIso ((evaluationIso m).app (op X)) (n + 1)).addCommGroupIsoToAddEquiv.trans
    (bigSmallEquiv.{w} m integers X n)

/-- Compute the small-site comparison by the original big-small equivalence. -/
theorem smallEquiv_apply (n : ℕ)
    (x : ((Big.evaluate (big m)).obj (op X)).homology (n + 1)) :
    smallEquiv.{w} m X n x = bigSmallEquiv.{w} m integers X n
      (homologyMap ((evaluationIso m).hom.app (op X)) (n + 1) x) := by rfl

/-- The cohomological restriction formula uses the existing constant pullback. -/
theorem smallEquiv_restrict {Y : Scheme.{0}} (f : X ⟶ Y)
    [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]
    (n : ℕ) (x : ((Big.evaluate (big m)).obj (op Y)).homology (n + 1)) :
    constantPullback.{w} f (AddCommGrpCat.of (ULift.{1} (ZMod m))) n (smallEquiv m Y n x) =
      smallEquiv m X n (homologyMap ((Big.evaluate (big m)).map f.op) (n + 1) x) := by
  have h := congrArg (fun g ↦ homologyMap g (n + 1)) ((evaluationIso m).hom.naturality f.op)
  simp only [homologyMap_comp] at h
  exact (bigSmallEquiv_natural.{w} m integers f n
    (homologyMap ((evaluationIso m).hom.app (op Y)) (n + 1) x)).trans
      (congrArg (bigSmallEquiv.{w} m integers X n) (ConcreteCategory.congr_hom h x).symm)

end Small

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
