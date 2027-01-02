module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Normalization
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCoefficientDelta
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCoefficientRead

/-!
# The coefficient boundary on an arbitrary chart

Complete II.3.8.1.2, p. 207. The connecting map on sections and the
rotated cone of the positive tail give the same negative cocycle.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart HodgeTate HodgeTateBockstein

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {S : Type u} [CommRing S] (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (Z : FormalEt Y)

local notation "I" => injectiveResolution F
local notation "G" => sectionsAt (JEt Y) S Z
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Functor.obj (evaluation (FormalEt Y)ᵒᵖ (ModuleCat S)) (op Z)) (ComplexShape.up ℤ)) (resolutionDiagram F)
local notation "M" => Functor.obj (Functor.mapHomologicalComplex G (ComplexShape.up ℕ)) (InjectiveResolution.cocomplex I)

private theorem connecting_class (q : (coefficients F).X₃.obj.obj (op Z)) :
    ∃ z : (M).cycles 1,
      (M).iCycles 1 z =
        -((G).map (cokernel.desc ((I).ι.f 0) ((I).cocomplex.d 0 1)
          (I).ι_f_zero_comp_complex_d) q) ∧
      (M).homologyπ 1 z =
        ((I).isoRightDerivedObj G 1).hom (connecting Z (coefficients_exact F) q) := by
  let w := cokernel.desc ((I).ι.f 0) ((I).cocomplex.d 0 1) (I).ι_f_zero_comp_complex_d
  obtain ⟨z, hz, he⟩ := coefficient_delta G (coefficients_exact F) I (𝟙 _)
    (Category.comp_id _) w ((cokernel.π_desc _ _ _).trans (Category.id_comp _).symm)
  refine ⟨z q, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom hz q).trans (ConcreteCategory.congr_hom (show (G).map (-w) = -(G).map w from (G).map_neg) q)
  · rw [connecting_formula]
    exact (ConcreteCategory.congr_hom he q).symm

private theorem model_class (c : cohomologyAt Z F 1)
    (z : (M).cycles 1) (hz : (M).homologyπ 1 z = ((I).isoRightDerivedObj G 1).hom c)
    (x : (K).cycles 1) (hx : (G).map ((I).cochainComplexXIso 1 1 rfl).hom ((K).iCycles 1 x) =
      (M).iCycles 1 z) :
    (homologyFunctorFactors (ModuleCat.{u + 1} S) 1).hom.app K
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (resolutionIso F) Z).hom ((chartCohomologyIso S Z F 1).inv c)) =
        (K).homologyπ 1 x := by
  obtain ⟨r, hr, hπ⟩ := readResolution_compare (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)) ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat S)).obj (op Z)) F 1 (resolutionIso F)
  have h₁ : r x = z :=
    (ModuleCat.mono_iff_injective ((M).iCycles 1)).mp inferInstance
      ((ConcreteCategory.congr_hom hr x).trans hx)
  have h₂ : ((I).isoRightDerivedObj G 1).inv ((M).homologyπ 1 (r x)) = c := by
    rw [h₁, hz]
    exact ConcreteCategory.congr_hom ((I).isoRightDerivedObj G 1).hom_inv_id c
  rw [chartCohomologyIso_formula]
  exact (congrArg (fun t => (homologyFunctorFactors (ModuleCat.{u + 1} S) 1).hom.app K
    ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (resolutionIso F) Z).hom
      ((readResolution (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)) ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat S)).obj (op Z)) F 1 (resolutionIso F)).inv t))) h₂.symm).trans
        (ConcreteCategory.congr_hom hπ x)

/-- The classical connecting map agrees with the coefficient boundary
for the specified resolution, with no cover hypothesis. -/
theorem coefficientComparison : CoefficientComparison F Z := by
  intro q t qt ht hqt
  obtain ⟨z, hz, he⟩ := connecting_class F Z q
  let R := ((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} S)).obj (op Z)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let D := R.obj (resolutionDiagram F)
  have h := coefficient_cocycle (tailInclusion D) t qt hqt
  refine HodgeTateBockstein.Represents.unique ?_ h
  obtain ⟨x, hx, -⟩ := h
  refine ⟨x, hx, (model_class F Z _ z he x ?_).symm⟩
  let w := cokernel.desc ((I).ι.f 0) ((I).cocomplex.d 0 1) (I).ι_f_zero_comp_complex_d
  have ef : quotientCycle F ≫ ((I).cochainComplexXIso 1 1 rfl).hom = w :=
    (Category.assoc _ _ _).trans ((congrArg (w ≫ ·)
      ((I).cochainComplexXIso 1 1 rfl).inv_hom_id).trans (Category.comp_id _))
  have h₀ : D.iCycles 1 x = -((quotientCycle F).hom.app (op Z) q) :=
    hx.trans (congrArg Neg.neg ht)
  erw [h₀, map_neg, hz]
  exact congrArg Neg.neg (ConcreteCategory.congr_hom
    (((G).map_comp _ _).symm.trans (congrArg (G).map ef)) q)

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
