module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Tensor
public import Masullo.Foundations.ChartSite.NormalizedLimit
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-!
# Tensor extension of alternating and normalized cochains

Paper: Complete I.3.5.3.1, p. 102. Compare degreewise extension with
extension of the nonnegative cochain complex. The square with normalization
is proved before localization, on pure generators.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Masullo.ADII Masullo.ADII.Scholze RelativeTotal
open Hab.PrimePower.CosimplicialCup
open scoped Simplicial TensorProduct ChangeOfRings

variable {R D : Type} [CommRing R] [CommRing D] (f : R →+* D)

open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite NormalizedLimit
open AlgebraicTopology Stacks.CechPushforward

local notation "E₀" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℕ)
local notation "AC(" R ")" => affineCochains R

section

theorem coface {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (H : A ⥤ B) [H.Additive] (X : CosimplicialObject A) (n : ℕ) :
    H.map (((alternatingCofaceMapComplex A).obj X).d n (n+1)) =
      ((alternatingCofaceMapComplex B).obj
        (((CosimplicialObject.whiskering A B).obj H).obj X)).d n (n+1) := by
  rw [alternatingCofaceMapComplex_obj_d, alternatingCofaceMapComplex_obj_d]
  exact map_objD H X n

end

/-- The scalar comparison on all alternating cochains, with identity
components on the tensor modules. -/
@[expose] def tensorCochains :
    AC(R) ⋙ E₀ ≅ tensorNerve f ⋙ AC(D) :=
  NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun i j h => by
      obtain rfl : i + 1 = j := h
      dsimp only [Iso.refl_hom]
      erw [Category.id_comp, Category.comp_id]
      exact (coface (ModuleCat.extendScalars f) (levelModules X) i).symm))
    (fun {X Y} g => by
      ext n : 1
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
variable (g : Sh →+* D)
local notation "K" => Functor.mapHomologicalComplex (ModuleCat.extendScalars g) (ComplexShape.up ℕ)
local notation "μ₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj g)
local notation "N(" X ")" => Affine.normalize X

/-- Include the normalized cochains, then extend coefficients. -/
@[expose] def tensorInclusion :
    Affine.normalization ⋙ K ⟶ tensorNerve g ⋙ AC(D) :=
  Functor.whiskerRight Descent.normalizationInclusion (K) ≫ (tensorCochains g).hom

variable {X : SimplexCategory ⥤ CommAlgCat.{0} Sh} {Y : SimplexCategory ⥤ CommAlgCat.{0} D}

theorem tensorInclusion_one (n : ℕ) (x : Affine.normalizedTerm X n) :
    (((tensorInclusion g).app X).f n).hom (((μ₀).app ((N(X)).X n)).hom x) =
      (1 ⊗ₜ[Sh,g] x.val) := by
  exact congrArg (fun z : X.obj ⦋n⦌ => (1 : D) ⊗ₜ[Sh,g] z)
    (Descent.normalizationInclusion_apply X n x)

/-- The scalar extension of an algebra unit agrees with any normalized
chain representative having its stipulated values on the generators. -/
theorem tensor_square (u : X ⟶ Y ⋙ restrictAlgebras g)
    (v : (K).obj N(X) ⟶ normComplex (levelModules Y))
    (hv : ∀ (n : ℕ) (x : Affine.normalizedTerm X n),
      ((v.f n).hom (((μ₀).app ((N(X)).X n)).hom x)).val = (u.app ⦋n⦌).hom x.val) :
    (tensorInclusion g).app X ≫ (AC(D)).map (liftNerve g u) =
      v ≫ inclusion (levelModules Y) := by
  ext n : 1
  refine ((ModuleCat.extendRestrictScalarsAdj g).homEquiv ((N(X)).X n)
    (((AC(D)).obj Y).X n)).injective ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (tensorMap g (u.app ⦋n⦌)).hom
    ((((tensorInclusion g).app X).f n).hom (((μ₀).app ((N(X)).X n)).hom x)) =
      ((v.f n).hom (((μ₀).app ((N(X)).X n)).hom x)).val
  erw [tensorInclusion_one g (X := X) n x, tensorMap_one]
  exact (hv n x).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
