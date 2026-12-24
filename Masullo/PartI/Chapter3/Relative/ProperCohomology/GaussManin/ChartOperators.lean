module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Cocycle
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartHyper
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison
import Mathlib.Algebra.Homology.Functor

/-! Chart representatives of the comparison square. The top composite
is reduction on Taylor cochains followed by the ordinary connecting cocycle. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal GlobalFibre
open AlgebraicGeometry HomologicalComplex
open scoped TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "upN" => ComplexShape.up ℕ

private def additiveMap (M N : ModuleCat.{0} ℤ) (g : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom (X := M) (Y := N)
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun z x => by
        have hx := Int.cast_smul_eq_zsmul ℤ z x
        have hy := Int.cast_smul_eq_zsmul ℤ z (g x)
        simp only [Int.cast_id] at hx hy
        exact (congrArg g hx).trans ((map_zsmul g z x).trans hy.symm) }

local notation "W" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (RingHom.comp (constIncl R) (algebraMap ℤ R))) upN
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ R)) upN
local notation "P" => relChartComplex f (RelativeNerve.normalized F)
local notation "K" => relChartComplex f (specialModules F ⋙ normalization R)
local notation "L" => relChartComplex f (relDeRham R)

/-- The normalized connection on the affine basis. -/
def taylorOperator (i : Fin d) : (W).obj P ⟶ (W).obj P where
  f n :=
    { app := fun V => additiveMap _ _
        (((normalizedConnection F ((relChartRings f).obj V)).term n).D i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (normalized_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (normalizedConnection F ((relChartRings f).obj V)).comm_d m n i x)

/-- Ordinary connecting cocycle on charts. -/
def chartConnecting (i : Fin d) : (U).obj K ⟶ (U).obj L where
  f n :=
    { app := fun V => additiveMap _ _ (connecting F ((relChartRings f).obj V) n i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (connecting_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      connecting_d F ((relChartRings f).obj V) m n i x)

/-- Specialization on the affine basis. -/
def chartReduction : (W).obj P ⟶ (U).obj K where
  f n :=
    { app := fun V => additiveMap _ _
        (((reduction F).app ((relChartRings f).obj V)).f n).hom.toAddMonoidHom
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
          ((reduction F).naturality ((relChartRings f).map g)) n) x) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom (((reduction F).app ((relChartRings f).obj V)).comm m n) x)

theorem chart_square (i : Fin d) :
    chartReduction F f ≫ chartConnecting F f i =
      taylorOperator F f i ≫ chartReduction F f ≫ (U).map (chartMap f (specialToForms F)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  let E := (relChartRings f).obj V
  exact (connecting_apply F E n i (((reduction F).app E).f n x)).trans
    (congrArg (((specialToForms F).app E).f n) (specialD_reduce F E n i x))

/-- Commutation before sheafification. -/
theorem taylorOperator_commute (i j : Fin d) :
    taylorOperator F f j ≫ taylorOperator F f i =
      taylorOperator F f i ≫ taylorOperator F f j := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).comm i j x)

/-- The twisted Leibniz rule as an identity of additive endomorphisms,
which can therefore be passed through derived global sections. -/
theorem taylorOperator_leibniz (i : Fin d) (r : Ah(R)) :
    (W).map (chartScalar X P r) ≫ taylorOperator F f i =
      (W).map (chartScalar X P (F.lift.partialOp i r)) +
        taylorOperator F f i ≫ (W).map (chartScalar X P (F.lift.shift i r)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).leibniz i r x)


/-- The ordinary side of the roof is an isomorphism after derived sections. -/
theorem chart_forms_iso (j : ℤ) :
    IsIso ((chartH X j).map ((U).map (chartMap f (specialToForms F)))) := by
  have h' : QuasiIso ((U).map (chartMap f (specialToForms F))) := by
    apply (quasiIso_iff_evaluation _).mpr
    intro V
    have := specialToForms_quasiIso F ((relChartRings f).obj V)
    exact quasiIso_map_of_preservesHomology
      ((specialToForms F).app ((relChartRings f).obj V))
      (ModuleCat.restrictScalars.{0,0,0} (algebraMap ℤ R))
  unfold chartH
  rw [Functor.comp_map]
  infer_instance


theorem chartReduction_scalar (r : Ah(R)) :
    (W).map (chartScalar X P r) ≫ chartReduction F f =
      chartReduction F f ≫ (U).map (chartScalar X K (constAug R r)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((((reduction F).app ((relChartRings f).obj V)).f n).hom.map_smul r x))

theorem chartReduction_apply (n : ℕ) (V : X.AffineEtaleᵒᵖ)
    (x : ((P).X n).obj V) :
    ((chartReduction F f).f n).app V x =
      ((reduction F).app ((relChartRings f).obj V)).f n x := by rfl


theorem chartConnecting_apply (i : Fin d) (n : ℕ) (V : X.AffineEtaleᵒᵖ)
    (x : (((U).obj K).X n).obj V) :
    ((chartConnecting F f i).f n).app V x =
      connecting F ((relChartRings f).obj V) n i x := by rfl

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
