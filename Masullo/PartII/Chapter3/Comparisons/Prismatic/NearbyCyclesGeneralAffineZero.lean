module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRingZero
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Maps
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The coefficients and the arc unit on affine charts in degree zero
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)
    (m : ℕ) [NeZero m]

local notation "H" => DerivedCategory.homologyFunctor
local notation "C₀" => modelCoefficients X m
local notation "G" => arcSections X
local notation "F" => testModel X
local notation "R₀" => testRing X

/-- Coefficient identification on affine models via the specified constant comparison. -/
@[expose] def scalars :
    (F).op ⋙ (H _ 0).obj (C₀) ≅ (R₀).op ⋙ ringConstant.{u} m :=
  (((restrictPresheaf (F)).mapDerivedCategoryHomologyIso 0).app (C₀)).symm ≪≫
    (H _ 0).mapIso (constantsIso X m) ≪≫
    ((restrictPresheaf (R₀)).mapDerivedCategoryHomologyIso 0).app _ ≪≫
    (restrictPresheaf (R₀)).mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app _)

/-- Degree zero of the actual arc reflection on affine tests. -/
@[expose] def sections :
    (F).op ⋙ (H _ 0).obj ((G).obj (C₀)) ≅ (R₀).op ⋙ functions p m :=
  (((restrictPresheaf (F)).mapDerivedCategoryHomologyIso 0).app _).symm ≪≫
    (H _ 0).mapIso (arcSectionsIso X m) ≪≫
    ((restrictPresheaf (R₀)).mapDerivedCategoryHomologyIso 0).app _ ≪≫
    (restrictPresheaf (R₀)).mapIso (ringZero p m)

private theorem diagram :
    (restrictPresheaf (F)).map ((H _ 0).map ((arcUnit X).app (C₀))) ≫ (sections X m).hom =
      (scalars X m).hom ≫ (restrictPresheaf (R₀)).map
        ((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ringConstant.{u} m) ≫
          (H _ 0).map (puncturedUnit p m) ≫ (ringZero p m).hom) := by
  let L := restrictPresheaf.{u+1} (F)
  let U := restrictPresheaf.{u+1} (R₀)
  let i := L.mapDerivedCategoryHomologyIso 0
  let j := U.mapDerivedCategoryHomologyIso 0
  let a := (arcUnit X).app (C₀)
  let b := puncturedUnit.{u} p m
  let k := (singleFunctorCompHomologyFunctorIso _ 0).app (ringConstant.{u} m)
  have hi := i.inv.naturality a
  have hj := j.hom.naturality b
  have ha : L.mapDerivedCategory.map a ≫ (arcSectionsIso X m).hom =
      (constantsIso X m).hom ≫ U.mapDerivedCategory.map b := arcSectionsIso_unit X m
  simp only [Functor.comp_map] at hi hj
  change L.map ((H _ 0).map a) ≫ i.inv.app _ ≫ (H _ 0).map (arcSectionsIso X m).hom ≫
      j.hom.app _ ≫ U.map (ringZero p m).hom =
    (i.inv.app _ ≫ (H _ 0).map (constantsIso X m).hom ≫ j.hom.app _ ≫ U.map k.hom) ≫
      U.map (k.inv ≫ (H _ 0).map b ≫ (ringZero p m).hom)
  erw [reassoc_of% hi, ← Functor.map_comp_assoc, ha, Functor.map_comp_assoc, reassoc_of% hj,
    assoc, assoc, assoc, ← U.map_comp k.hom, k.hom_inv_id_assoc, U.map_comp]

theorem sections_unit (Y : AffineTests X) :
    ((H _ 0).map ((arcUnit X).app (C₀))).app (op ((F).obj Y)) ≫ (sections X m).hom.app (op Y) =
      (scalars X m).hom.app (op Y) ≫ AddCommGrpCat.ofHom
        (LocallyConstant.constAddMonoidHom (X := PrimeSpectrum
          ((Big.punctured p).obj (((R₀).obj Y).unop)))) := by
  refine (NatTrans.congr_app (diagram X m) (op Y)).trans ?_
  let Z := ((R₀).obj Y).unop
  let k := (singleFunctorCompHomologyFunctorIso _ 0).app (ringConstant.{u} m)
  refine congrArg ((scalars X m).hom.app (op Y) ≫ ·) ?_
  change k.inv.app (op (op Z)) ≫ _ ≫ _ = _
  rw [ringZero_unit]
  exact (k.app _).inv_hom_id_assoc _

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
