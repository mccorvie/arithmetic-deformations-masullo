module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTensorLine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Normalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-!
# Tensor compatibility of the two-chart class

Complete II.3.8.1.2, p. 207. Tensor the two lifts, their difference
and the global quotient section, then use naturality of the connecting map.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {W V₀ V₁ Z : FormalEt Y} {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : Z ⟶ V₀} {b : Z ⟶ V₁}

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal

variable (M : ModuleCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
  [Module.Invertible (P.obj.carrier ⧸ P.obj.prism.ideal) M]

private theorem tensors (l : M) (T : ShortComplex (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)))
    {s : T.X₁.obj.obj (op Z)} {q : T.X₃.obj.obj (op W)}
    (hs : Represents f₀ f₁ a b T s q) :
    letI := tensorFunctor_isEquivalence M
    let L := sheafCompose (JEt Y) (tensorFunctor M)
    have : L.IsEquivalence :=
      (Stacks.EtaleCohomology.sheafComposeEquivalence (JEt Y)
        (tensorFunctor M).asEquivalence).isEquivalence_functor
    have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits L)
    Represents f₀ f₁ a b (T.map L) (s ⊗ₜ[C₀] l) (q ⊗ₜ[C₀] l) := by
  obtain ⟨x, y, hx, hy, h⟩ := hs
  refine ⟨x ⊗ₜ[C₀] l, y ⊗ₜ[C₀] l, ?_, ?_, ?_⟩
  · exact congrArg (fun z => z ⊗ₜ[C₀] l) hx
  · exact congrArg (fun z => z ⊗ₜ[C₀] l) hy
  · exact (congrArg (fun z => z ⊗ₜ[C₀] l) h).trans (TensorProduct.sub_tmul _ _ _)

/-- The two-chart class is preserved by tensor insertion. -/
theorem twoChart_tensor (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) (s : F.obj.obj (op Z)) (l : M) :
    (tensorCohomology F M W 1).hom (twoChartClass (tensorLine F M) h (s ⊗ₜ[C₀] l)) =
      twoChartClass F h s ⊗ₜ[C₀] l := by
  have := tensorFunctor_isEquivalence M
  let L := sheafCompose (JEt Y) (tensorFunctor M)
  have : L.IsEquivalence :=
    (Stacks.EtaleCohomology.sheafComposeEquivalence (JEt Y)
      (tensorFunctor M).asEquivalence).isEquivalence_functor
  have : L.Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits L)
  let T := coefficients F
  let η : 𝟭 _ ⟶ L := {
    app := insertSheaf M l
    naturality := fun X Y f => by
      ext V s
      exact (insertSheaf_apply M l Y V.unop (f.hom.app V s)).trans
        (congrArg ((L.map f).hom.app V) (insertSheaf_apply M l X V.unop s).symm) }
  let φ : T ⟶ T.map L := T.mapNatTrans η
  obtain ⟨q, hq⟩ := h.quotient_section F s
  have he := (coefficients_exact F).map_of_exact L
  have h₁ := twoChartClass_eq h (coefficients_exact F) hq
  have h₂ := twoChartClass_eq h he (tensors M l T hq)
  refine Eq.trans ?_ (tensor_insert M l F W 1 _)
  refine congrArg (tensorCohomology F M W 1).hom (h₂.trans ?_)
  erw [h₁]
  exact (congrArg (connecting W he) (insertSheaf_apply M l T.X₃ W q).symm).trans
    (connecting_natural W (coefficients_exact F) he φ q)

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
