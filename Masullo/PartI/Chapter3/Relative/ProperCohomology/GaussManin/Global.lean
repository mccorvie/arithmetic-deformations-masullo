module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartIdentification
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartOperators
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete I.3.5.5.2, p. 109. A specified connection on the actual
relative cohomology, and the roof defining the ordinary Gauss–Manin
operator on relative de Rham cohomology. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal GlobalFibre
open AlgebraicGeometry HomologicalComplex
open scoped TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "upN" => ComplexShape.up ℕ
local notation "ι₀" => RingHom.comp (constIncl R) (algebraMap ℤ R)
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X ι₀) upN
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ R)) upN
local notation "P" => relChartComplex f (RelativeNerve.normalized F)
local notation "K" => relChartComplex f (specialModules F ⋙ normalization R)
local notation "L" => relChartComplex f (relDeRham R)
local notation "H" => chartH X j
local notation "M" => relCoh f (relativeComplex F) j
local notation "N" => relDeRhamCoh f j
local notation "A₁" => ModuleCat.restrictScalars ι₀
local notation "R₁" => ModuleCat.restrictScalars (algebraMap ℤ R)

def taylor_identification :
    {e : (A₁).obj M ≅ (H).obj ((W).obj P) // ∀ r : Ah(R),
      (A₁).map (r • 𝟙 M) ≫ e.hom = e.hom ≫ (H).map ((W).map (chartScalar X P r))} := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  have hι : (ι₀).Flat := RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (flat_constIncl R)
  exact chartH_comparison_iso ι₀ f hι j (modelIso F).symm

def deRham_identification :
    {e : (R₁).obj N ≅ (H).obj ((U).obj L) // ∀ r : R,
      (R₁).map (r • 𝟙 N) ≫ e.hom = e.hom ≫ (H).map ((U).map (chartScalar X L r))} := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  exact chartH_comparison (algebraMap ℤ R) f (relDeRham R)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) j

/-- Hypercohomology action in the Taylor model, using the model identification. -/
def act (a : (W).obj P ⟶ (W).obj P) : (A₁).obj M ⟶ (A₁).obj M :=
  let e := (taylor_identification F f j).val
  e.hom ≫ (H).map a ≫ e.inv

theorem act_comp (a b : (W).obj P ⟶ (W).obj P) :
    act F f j (a ≫ b) = act F f j a ≫ act F f j b := by
  simp only [act, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

theorem act_add (a b : (W).obj P ⟶ (W).obj P) :
    act F f j (a + b) = act F f j a + act F f j b := by
  simp only [act, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

theorem act_scalar (r : Ah(R)) :
    act F f j ((W).map (chartScalar X P r)) = (A₁).map (r • 𝟙 M) := by
  unfold act
  rw [← Category.assoc, ← (taylor_identification F f j).property r, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The connection induced by the actual normalized Taylor operators and
model comparison in each integer degree. -/
def globalConnection : QConnection F M where
  D i := (act F f j (taylorOperator F f i)).hom.toAddMonoidHom
  comm i k x := by
    have h := congrArg (act F f j) (taylorOperator_commute F f i k)
    rw [act_comp, act_comp] at h
    exact ConcreteCategory.congr_hom h x
  leibniz i r x := by
    have h := congrArg (act F f j) (taylorOperator_leibniz F f i r)
    rw [act_comp, act_add, act_comp, act_scalar, act_scalar, act_scalar] at h
    exact ConcreteCategory.congr_hom h x


/-- The quasi-isomorphism to the de Rham side of the roof after derived sections. -/
def formsIso : (H).obj ((U).obj K) ≅ (H).obj ((U).obj L) :=
  letI := chart_forms_iso F f j
  asIso ((H).map ((U).map (chartMap f (specialToForms F))))

/-- Ordinary Gauss–Manin via the connecting cocycle of the differential
of an absolute lift. The inverse in the roof is the comparison with
the relative de Rham complex. -/
def ordinaryOperator (i : Fin d) : (R₁).obj N ⟶ (R₁).obj N :=
  let e := (deRham_identification F f j).val
  e.hom ≫ (formsIso F f j).inv ≫ (H).map (chartConnecting F f i) ≫ e.inv

/-- Specialization on the chosen global cohomology through the same
model isomorphism used to define the connection. -/
def specializeGlobal : (A₁).obj M ⟶ (R₁).obj N :=
  let a := (taylor_identification F f j).val
  let e := (deRham_identification F f j).val
  a.hom ≫ (H).map (chartReduction F f) ≫ (formsIso F f j).hom ≫ e.inv

theorem global_square (i : Fin d) :
    specializeGlobal F f j ≫ ordinaryOperator F f j i =
      act F f j (taylorOperator F f i) ≫ specializeGlobal F f j := by
  have h := congrArg (H).map (chart_square F f i)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  simp only [specializeGlobal, ordinaryOperator, act, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((H).map (chartReduction F f)), h, Category.assoc, Category.assoc]
  rfl

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The actual Taylor
connection intertwines with the ordinary Gauss–Manin connecting operator
under specialization of the specified relative complex in every degree. -/
theorem global_boundary (i : Fin d) (x : M) :
    ordinaryOperator F f j i (specializeGlobal F f j x) =
      specializeGlobal F f j ((globalConnection F f j).D i x) :=
  ConcreteCategory.congr_hom (global_square F f j i) x

theorem specializeGlobal_eq :
    specializeGlobal F f j = (taylor_identification F f j).val.hom ≫
      (H).map (chartReduction F f) ≫ (formsIso F f j).hom ≫
        (deRham_identification F f j).val.inv := by rfl

theorem specializeGlobal_smul (r : Ah(R)) :
    (A₁).map (r • 𝟙 M) ≫ specializeGlobal F f j =
      specializeGlobal F f j ≫ (R₁).map (constAug R r • 𝟙 N) := by
  let e := (deRham_identification F f j).val
  let v := chartMap f (specialToForms F)
  let x := (U).map (chartScalar X K (constAug R r))
  let y := (U).map (chartScalar X L (constAug R r))
  have hv : (H).map x ≫ (formsIso F f j).hom = (formsIso F f j).hom ≫ (H).map y := by
    change (H).map x ≫ (H).map ((U).map v) = (H).map ((U).map v) ≫ (H).map y
    unfold x y
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, scalar_natural,
      Functor.map_comp]
  have hw := congrArg (H).map (chartReduction_scalar F f r)
  rw [Functor.map_comp, Functor.map_comp] at hw
  have he : (H).map y ≫ e.inv = e.inv ≫ (R₁).map (constAug R r • 𝟙 N) := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← (deRham_identification F f j).property (constAug R r),
      Category.assoc, e.hom_inv_id, Category.comp_id, e.hom_inv_id_assoc]
  rw [specializeGlobal_eq, ← Category.assoc, (taylor_identification F f j).property,
    Category.assoc, ← Category.assoc ((H).map _), hw, Category.assoc, ← Category.assoc ((H).map x),
    hv, Category.assoc, he]
  simp only [Category.assoc]
  rfl

/-- The actual specialization, retaining linearity over the augmentation. -/
def globalReduction : M ⟶ (ModuleCat.restrictScalars (constAug R)).obj N :=
  ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars (constAug R)).obj N)
    { toFun := fun x => specializeGlobal F f j x
      map_add' := fun x y => map_add (specializeGlobal F f j).hom x y
      map_smul' := fun r x => ConcreteCategory.congr_hom (specializeGlobal_smul F f j r) x }

theorem globalReduction_apply (x : M) : globalReduction F f j x = specializeGlobal F f j x := by
  rfl


/-- Characterizing equation for `ordinaryOperator` in terms of the roof inverse and
`chartConnecting`. -/
theorem ordinaryOperator_def (i : Fin d) :
    haveI := chart_forms_iso F f j
    ordinaryOperator F f j i = (deRham_identification F f j).val.hom ≫
      inv ((H).map ((U).map (chartMap f (specialToForms F)))) ≫
        (H).map (chartConnecting F f i) ≫ (deRham_identification F f j).val.inv := by
  rfl

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
