module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Cobar
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_SmoothForms
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_PointComparison
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsSheaf
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleZariskiCohomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.ZariskiSite
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsAcyclic

/-! Proof dependencies for the integral de Rham comparison. Keep the small-site
cohomology calculation private to this module. -/

namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Descent
local notation "ModZ" => (ModuleCat ℤ : Type 1)

/-- On an affine chart, evaluating an injective resolution of a single sheaf
of forms resolves its sections and has no positive homology. -/
public theorem formsResolution_onChart (Y : smoothSchemes.FullSubcategory) (q : ℕ)
    (I : InjectiveResolution (etaleFormsSheaf Y q)) (U : Y.obj.AffineEtale) :
    let G := sheafToPresheaf Y.obj.smallEtaleTopology ModZ ⋙
      (evaluation _ ModZ).obj (op ((Scheme.AffineEtale.Spec Y.obj).obj U))
    QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map I.ι) ∧
      ∀ p : ℕ, 0 < p → IsZero (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology p) := by
  let V := (Scheme.AffineEtale.Spec Y.obj).obj U
  have h := FormsSlice.isZero_forms_H' Y U q
  refine ⟨quasiIso_map_moduleResolution_ι I V h, fun p hp => ?_⟩
  have hz := (h p hp).of_iso (moduleResolutionHomologyIso I V p)
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp hz)

end Masullo.Complete.UncompletedCrystalline
