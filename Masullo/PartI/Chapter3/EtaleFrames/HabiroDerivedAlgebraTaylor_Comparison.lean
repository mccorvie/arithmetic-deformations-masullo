module

public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Regular
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Cochains
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Quotients
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Derived

/-!
# Strict commutative algebra realization of Taylor completion

Paper: Complete I.3.2.1.4, pp. 84–85. The limit of the quotients has
the prescribed derived completion unit. Its comparison with derived
completion intertwines the map on the whole tower.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open PrimePower PrimePower.CosimplicialCup TaylorNatural
open scoped Simplicial

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

open Masullo.ADIV.PrimeComparison PrincipalTower
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor
  (ModuleCat Habiro : Type 1))
local notation "Taylor" => taylorCompletionFunctor

/-- Taylor completion before alternating totalization. -/
@[expose] def taylorNerveLimit (X : Nerve) : Nerve := limit (tower H X)

/-- The compatible family of reductions. -/
@[expose] def taylorNerveUnit (X : Nerve) : X ⟶ taylorNerveLimit X :=
  limit.lift _ (reductions H X)

theorem taylorNerveUnit_π (X : Nerve) (n : ℕᵒᵖ) :
    taylorNerveUnit X ≫ limit.π (tower H X) n = (reductions H X).π.app n :=
  limit.lift_π _ _

variable {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro}

/-- Apply a morphism at all finite precisions, then take its limit. -/
@[expose] def taylorMap (f : X ⟶ Y) : taylorNerveLimit X ⟶ taylorNerveLimit Y :=
  lim.map (changeTower H f)

theorem taylorNerveUnit_natural (f : X ⟶ Y) :
    taylorNerveUnit X ≫ taylorMap f = f ≫ taylorNerveUnit Y := by
  apply limit.hom_ext
  intro n
  erw [Category.assoc, taylorMap, limMap_π, ← Category.assoc, taylorNerveUnit_π,
    reductions_natural, Category.assoc, taylorNerveUnit_π]

/-- Exact power quotients on all cochains, including negative degrees. -/
theorem taylorNerveUnit_quotient (X : Nerve) (n : ℕ) (i : ℤ) :
    let f := (Amap (taylorNerveUnit X) ≫ Amap (limit.π (tower H X) (op n))).f i
    Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ y, H^n • y = x := by
  have e : Amap (taylorNerveUnit X) ≫ Amap (limit.π (tower H X) (op n)) =
      Amap ((reductions H X).π.app (op n)) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map (taylorNerveUnit_π X (op n)))
  rw [e]
  exact cochain_quotient H X n i

/-- Derived completeness and the reduction test, for the actual unit. -/
theorem taylorNerveUnit_test (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    IsDerivedCompleteAt (Q.obj (A (taylorNerveLimit X))) H ∧
    IsIso ((derivedReduction H).map (Q.map (Amap (taylorNerveUnit X)))) := by
  have := preserveAC (J := ℕᵒᵖ)
  have r := TaylorQuotients.strictCompletion ((AC).mapCone (limit.cone (tower H X)))
    (isLimitOfPreserves (AC) (limit.isLimit _)) (Amap (taylorNerveUnit X))
    (regular H X hX) (taylorNerveUnit_quotient X)
  exact ⟨r.1, (isIso_derivedReduction_map_iff
    (DerivedCategory.mappingCone_triangle_distinguished (Amap (taylorNerveUnit X)))
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr r.2⟩

/-- Identification with the derived Taylor completion used by the chapter. -/
def taylorNerveIso (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    (Taylor).obj (Q.obj (A X)) ≅ Q.obj (A (taylorNerveLimit X)) :=
  @asIso _ _ _ _ _ (isIso_taylorCompletionFunctor_map (taylorNerveUnit_test hX).2) ≪≫
    (@asIso _ _ _ _ _ (isIso_taylorCompletionUnit_app (taylorNerveUnit_test hX).1)).symm

theorem taylorNerveIso_unit (hX : ∀ a, IsSMulRegular (X.obj a) H) :
    taylorCompletionUnit.app (Q.obj (A X)) ≫ (taylorNerveIso hX).hom =
      Q.map (Amap (taylorNerveUnit X)) := by
  let g := Q.map (Amap (taylorNerveUnit X))
  have := isIso_taylorCompletionUnit_app (taylorNerveUnit_test hX).1
  apply (cancel_mono (taylorCompletionUnit.app (Q.obj (A (taylorNerveLimit X))))).mp
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (taylorCompletionUnit.app _ ≫ ·)
    (show (taylorNerveIso hX).hom ≫ taylorCompletionUnit.app _ = (Taylor).map g from
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _)))).trans (taylorCompletionUnit.naturality g).symm

/-- The comparison intertwines the specified map on every finite quotient
with the derived completion of the original map. -/
theorem taylorNerveIso_natural (hX : ∀ a, IsSMulRegular (X.obj a) H)
    (hY : ∀ a, IsSMulRegular (Y.obj a) H) (f : X ⟶ Y) :
    (taylorNerveIso hX).hom ≫ Q.map (Amap (taylorMap f)) =
      (Taylor).map (Q.map (Amap f)) ≫ (taylorNerveIso hY).hom := by
  apply (taylorCompletionUnit_bijective _ (taylorNerveUnit_test hY).1).injective
  dsimp only
  have e : Amap (taylorNerveUnit X) ≫ Amap (taylorMap f) = Amap f ≫ Amap (taylorNerveUnit Y) :=
    ((AC).map_comp _ _).symm.trans ((congrArg (AC).map
      (taylorNerveUnit_natural f)).trans ((AC).map_comp _ _))
  erw [← Category.assoc, taylorNerveIso_unit, ← Q.map_comp, e, Q.map_comp,
    ← Category.assoc, ← taylorCompletionUnit.naturality, Category.assoc,
    taylorNerveIso_unit]
  rfl

/-- The strict quotient tower preserves equivalences on totalizations
of diagrams regular in every cosimplicial degree. -/
theorem taylorMap_quasiIso (hX : ∀ a, IsSMulRegular (X.obj a) H)
    (hY : ∀ a, IsSMulRegular (Y.obj a) H) (f : X ⟶ Y) (hf : QuasiIso (Amap f)) :
    QuasiIso (Amap (taylorMap f)) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have : IsIso ((taylorNerveIso hX).hom ≫ Q.map (Amap (taylorMap f))) := by
    rw [taylorNerveIso_natural hX hY]
    infer_instance
  exact IsIso.of_isIso_comp_left (taylorNerveIso hX).hom _

end Masullo.Complete.EInfinity.HabiroFamily
