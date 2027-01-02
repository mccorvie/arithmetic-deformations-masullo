module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Transpose

/-!
# A pointwise criterion for the actual Witt Čech augmentation

The presentation of the named comparison is used throughout. In
particular the test at each Čech degree is evaluation of the same
injective resolution, with no change of coefficients.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ComplexShape
open AlgebraicTopology ModMuBypass.Coefficient
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck

variable {A : Type 2} [Category.{1} A] [Abelian A]
  {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "cc" => ComplexShape.up ℤ
local notation "M" => (ModuleCat R : Type 2)

/-- Almost comparison on the resolution after applying one functor. -/
@[expose] def AlmostOnResolution (U : A ⥤ ModuleCat.{1} R)
    [U.PreservesZeroMorphisms] (X : A) : Prop :=
  ∀ (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (u : (single A cc 0).obj X ⟶ I) [QuasiIso u],
      Almost p a (Q.map ((U.mapHomologicalComplex cc).map u))

/-- Identify tests through a natural isomorphism of the functors being evaluated. -/
theorem almostOnResolution_iso (U V : A ⥤ ModuleCat.{1} R)
    [U.PreservesZeroMorphisms] [V.PreservesZeroMorphisms] (e : U ≅ V) (X : A)
    (h : AlmostOnResolution p a U X) : AlmostOnResolution p a V X := by
  intro I _ _ u _
  let i := NatIso.mapHomologicalComplex e cc
  refine almost_iso p a _ _ (Q.mapIso (i.app _)) (Q.mapIso (i.app _)) ?_ (h I u)
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (i.hom.naturality u)).trans (Q.map_comp _ _))

/-- It suffices to check almost acyclicity in every degree of the
nonnegative complex of functors giving the augmentation. -/
theorem almost_of_presentation
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (F : A ⥤ CochainComplex (ModuleCat.{1} R) ℤ) [F.PreservesZeroMorphisms] (X : A)
    {W : DerivedCategory (ModuleCat.{1} R)} (g : Q.obj (F.obj X) ⟶ W)
    (hg : HasTotalPresentation F X g)
    (hF : ∀ Y j, j < 0 → IsZero ((F.obj Y).X j))
    (hv : ∀ j, 0 ≤ j → AlmostOnResolution p a (F ⋙ eval M cc j) X) :
    Almost p a g := by
  obtain ⟨I,hI,hi,u,hu,e,j,rfl⟩ := hg
  have h := almost_evaluated p a hrec F hF u (fun k hk => hv k hk I u)
  refine almost_post p a _ _ ?_ (Functor.map_isIso _ _)
  rw [Q.map_comp]
  exact almost_pre p a _ _ (Functor.map_isIso _ _) h

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (D : CosimplicialObject Cᵒᵖ) (X : Sheaf J (ModuleCat.{1} R))

/-- The pointwise condition is on the actual test objects of the nerve. -/
@[expose] def AlmostAt (Y : Cᵒᵖ) : Prop :=
  AlmostOnResolution p a (sheafToPresheaf J M ⋙ (evaluation Cᵒᵖ M).obj Y) X

private theorem pointwise
    (h : ∀ n : ℕ, AlmostAt p a J X (D.obj ⦋n⦌)) (j : ℤ) (hj : 0 ≤ j) :
    AlmostOnResolution p a
      ((cech J D R ⋙ embeddingUpNat.extendFunctor _) ⋙ eval M cc j) X := by
  let k := j.toNat
  have hk : embeddingUpNat.f k = j := Int.toNat_of_nonneg hj
  let e := Functor.isoWhiskerLeft (cech J D R) (embeddingUpNat.extendFunctorCompEvalIso M hk)
  refine almostOnResolution_iso p a _ _ ((Functor.associator _ _ _).trans e).symm X ?_
  exact h k

end

open ProEtale GlobalComparison AnalyticSite

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "J" => ProEtale.analyticTopology X hn

/-- Paper: BMS Proposition 9.14. The specified frame augmentation is
an almost comparison modulo p if derived Witt evaluation is one at
all the fibre powers of the cover. -/
theorem frameCechToSections_almost
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (W : Sheaf J (ModuleCat.{1} R))
    (h : ∀ n : ℕ, AlmostAt p a J W (op (frameFibrePowers c F n).Z)) :
    Almost p a (frameCechToSections c E F R W) := by
  refine almost_of_presentation p a hrec _ W _
    (frameCechToSections_presentation c E F R W) ?_ (pointwise p a J (frameNerve c F).rightOp W h)
  intro Y i hi
  exact ((cech J (frameNerve c F).rightOp R).obj Y).isZero_extend_X embeddingUpNat i
    (fun n => by change (n : ℤ) ≠ i; omega)

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
