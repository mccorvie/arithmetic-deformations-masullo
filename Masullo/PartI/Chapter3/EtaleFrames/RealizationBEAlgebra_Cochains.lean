module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Normalized

/-! # The natural span from normalized cochains to the dg realization -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

open Masullo.Foundations.ChartSite
open scoped Simplicial

section
variable {R : Type} [CommRing R] (B : CosimplicialObject (CommAlgCat.{0} R))
local notation "RF" => RelativeAlgebra.functor R
local notation "RR" => CommRingCat.of R
local notation "forgetI" => ChainAlgebra.evaluation RR
local notation "ExtZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "H" => (RF ⋙ InjectionBar.realization RR)

/-- Both constructions take the same joint kernel of codegeneracies. -/
private def kernels (n : ℕ) : RelativeTotal.term (modules B) n ≃ₗ[R] normalized B n :=
  LinearEquiv.ofEq _ _ (by cases n <;> rfl)

private theorem kernels_d (n : ℕ) (x : RelativeTotal.term (modules B) n) :
    differential B n (kernels B n x) = kernels B (n+1) (RelativeTotal.step (modules B) n x) := by
  apply Subtype.ext
  change cosimplicialCofaceSum (modules B) n x.val = (RelativeTotal.step (modules B) n x).val
  rw [RelativeTotal.step_val]
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private def fromRelative : RelativeTotal.normalized (modules B) ⟶ normComplex B :=
  CochainComplex.ofHom (fun n ↦ (kernels B n).toModuleIso.hom) (fun n ↦ by
    rw [RelativeTotal.normalized_d, normComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x ↦ (kernels_d B n x).symm)))

private theorem fromRelative_iso : IsIso (fromRelative B) := by
  have (n : ℕ) : IsIso ((fromRelative B).f n) :=
    inferInstanceAs (IsIso (kernels B n).toModuleIso.hom)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem fromRelative_natural {B D : CosimplicialObject (CommAlgCat.{0} R)} (f : B ⟶ D) :
    (RelativeAlgebra.cochains R).map f ≫ fromRelative D =
      fromRelative B ≫ (normalization R).map f := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun x ↦ Subtype.ext ?_)
  exact RelativeTotal.normalization_map_val ((RelativeAlgebra.modules R).map f) n x

/-- The coordinate change is the identity on underlying normalized elements. -/
def normalizedCoordinates (R : Type) [CommRing R] :
    RelativeAlgebra.cochains R ≅ normalization R :=
  NatIso.ofComponents (fun B ↦ @asIso _ _ _ _ (fromRelative B) (fromRelative_iso B))
    (fun f ↦ fromRelative_natural f)

/-- The normalized-coordinate comparison leaves each coefficient unchanged. -/
theorem normalizedCoordinates_val (n : ℕ) (x : RelativeTotal.term (modules B) n) :
    (show normalized B n from ((normalizedCoordinates R).hom.app B).f n x).val = x.val := by
  change (kernels B n x).val = x.val
  cases n <;> rfl

variable (R)

/-- The left leg goes to the complex carrying the normalized vertex and edge formulas. -/
@[expose] def toNormalizedBar :
    RF ⋙ forgetI ⟶ totalization R :=
  RelativeAlgebra.κ R ≫ Functor.whiskerRight (normalizedCoordinates R).hom ExtZ

theorem toNormalizedBar_quasiIso : QuasiIso ((toNormalizedBar R).app B) := by
  have := RelativeAlgebra.quasiIso_κ_app R B
  exact quasiIso_comp ((RelativeAlgebra.κ R).app B)
    ((ExtZ).map ((normalizedCoordinates R).hom.app B))

/-- The right leg is the same singleton inclusion used in the graded comparison. -/
@[expose] def toRealizedBar : RF ⋙ forgetI ⟶ H where
  app B := RealizationBE.singleton ((RF).obj B)
  naturality _ _ f := (RealizationBE.singleton_natural _ ((RF).map f)).symm

/-- Paper: Complete I.1.6.4.3, p. 46. The natural derived comparison of
normalized cochains to the underlying realization, through singleton complexes. -/
def normalizedBarIso : totalization R ⋙ Q ≅ H ⋙ Q := by
  let l := Functor.whiskerRight (toNormalizedBar R) Q
  let r := Functor.whiskerRight (toRealizedBar R) Q
  have (B : CosimplicialObject (CommAlgCat.{0} R)) : IsIso (l.app B) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toNormalizedBar_quasiIso R B)
  have (B : CosimplicialObject (CommAlgCat.{0} R)) : IsIso (r.app B) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (RealizationBE.singleton_quasiIso ((RF).obj B))
  have := NatIso.isIso_of_isIso_app l
  have := NatIso.isIso_of_isIso_app r
  exact (asIso l).symm ≪≫ asIso r

end

open SiteMultiplication
variable (Y : SmSch)

/-- The normalized substitution and the strict dg morphism are the
same arrow in the derived category in the specified coordinates. -/
theorem geometricBar_realization :
    Q.map ((totalization Habiro).map (geometricBar Y)) ≫
      (normalizedBarIso Habiro).hom.app (chartNerve Y) =
    (normalizedBarIso Habiro).hom.app (siteNerve Y) ≫ Q.map (geometricBEMap Y).map :=
  (normalizedBarIso Habiro).hom.naturality (geometricBar Y)

theorem geometricBar_quasiIso : QuasiIso ((totalization Habiro).map (geometricBar Y)) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (isIso_comp_right_iff _ ((normalizedBarIso Habiro).hom.app (chartNerve Y))).mp
  rw [geometricBar_realization]
  exact IsIso.comp_isIso' ((normalizedBarIso Habiro).app (siteNerve Y)).isIso_hom
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ (geometricBEMap Y).map).mpr (geometricBEMap_weak Y))

end Masullo.Complete.EInfinity
