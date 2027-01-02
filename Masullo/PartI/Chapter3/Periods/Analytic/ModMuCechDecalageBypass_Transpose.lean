module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Total
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitPointResolution

/-!
# Evaluation of a comparison on the Čech degrees

In the total comparison for a complex of functors the Čech degrees form
the inner direction. Transpose before applying the filtered estimate.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open StacksDraft.TotalComplexQuasiIso DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "cc" => ComplexShape.up ℤ
local notation "M" => (ModuleCat R : Type 2)
local notation "B" => HomologicalComplex₂ M cc cc
local notation "tot(" f ")" => HomologicalComplex₂.total.map f cc

/-- Apply the column result to the transpose. -/
theorem almost_rows (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    {Z Z' : B} (f : Z ⟶ Z')
    (h : ∀ u v, v < 0 → IsZero ((Z.X u).X v)) (k : ∀ u, u < 0 → IsZero (Z.X u))
    (h' : ∀ u v, v < 0 → IsZero ((Z'.X u).X v)) (k' : ∀ u, u < 0 → IsZero (Z'.X u))
    (hf : ∀ u, 0 ≤ u → Almost p a (Q.map
      (((HomologicalComplex₂.flipFunctor M cc cc).map f).f u))) :
    Almost p a (Q.map tot(f)) := by
  have ha := almost_total p a hrec (flipHom f)
    (fun u v hv => (eval M cc u).map_isZero (k v hv))
    (fun u hu => (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _
      fun v => (h v u hu).eq_of_src _ _))
    (fun u v hv => (eval M cc u).map_isZero (k' v hv))
    (fun u hu => (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _
      fun v => (h' v u hu).eq_of_src _ _)) hf
  refine almost_iso p a _ _ (Q.mapIso (Z.totalFlipIso cc)) (Q.mapIso (Z'.totalFlipIso cc))
    ?_ ha
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (totalFlipIso_naturality f)).trans
    (Q.map_comp _ _))

variable {A : Type 2} [Category.{1} A] [Abelian A]

/-- It is enough to test each of the functors in a nonnegative complex. -/
theorem almost_evaluated (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    (F : A ⥤ CochainComplex (ModuleCat.{1} R) ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    {X : A} {I : CochainComplex A ℤ} [I.IsStrictlyGE 0]
    (ι : (single A cc 0).obj X ⟶ I)
    (hv : ∀ j, 0 ≤ j → Almost p a
      (Q.map (((F ⋙ eval M cc j).mapHomologicalComplex cc).map ι))) :
    Almost p a (Q.map tot(((F.mapHomologicalComplex cc).map ι))) :=
  almost_rows p a hrec _
    (fun _ j hj => hF _ j hj)
    (fun _ hi => F.map_isZero (isZero_single_obj_X _ _ _ _ (ne_of_lt hi)))
    (fun _ j hj => hF _ j hj)
    (fun i hi => F.map_isZero (I.isZero_of_isStrictlyGE 0 i hi)) hv

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
