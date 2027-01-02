module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsBoundary
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsScalars

/-!
# The reduction on the whole formal projective line

Complete II.3.8.1.2, p. 207. The marked comparison cancels with its
inverse after the extension unit. This gives the comparison on the same
diagram on which the integral boundary was taken.
-/

public section
noncomputable section
namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.StringCobar Masullo.Foundations.PrismaticSite.HodgeTate
open SectionModels DiagramExtension HodgeTateChart HodgeTateCup LineCohomology LineCohomology.TwoCharts
open TateAdamsLog TateDiagonalUnits TateBoundedLine
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => baseQuotient N p J
local notation "Pₚ" => completedBP p (JointCompletion.normalization J)
local notation "Qₚ" => ObjectProperty.FullSubcategory.obj (completedBP p (JointCompletion.normalization J))
local notation "C₀" => TauCeti.PrismCat.carrier Qₚ ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Qₚ)
local notation "Λ₀" => conormal (completedBP p (JointCompletion.normalization J))
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "H" => adamsSecond N p J
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "k₀" => Â ⧸ GlobalPrism.I (JointCompletion.prism J)
local notation "f" => projectiveLineMap k₀
local notation "Y" => adamsOver p (JointCompletion.normalization J) f
local notation "W" => FormalEt.whole Y
local notation "Z" => Functor.obj (adamsCharts p (JointCompletion.normalization J) f) (laurentChart k₀)
local notation "δ" => reductionToSheaf Y π
local notation "Γ" => chartSections Y C₀ W
local notation "K" => adamsHodgeTateSheaf p (JointCompletion.normalization J) f
local notation "α" => adamsAlphaB ℙ N k p J

local notation "i" => adamsLineChange N p J
local notation "j" => sectionDiagramAt Pₚ (Functor.op (forgetEt Y)) (op W)
local notation "D" => KpB ℙ N k p J
local notation "s" => lineFibreSections N k p J

private theorem sections_formula :
    (s).hom =
      (totalDerivedExtensionScalars.{u, u, u + 1} π).functor.map ((α).inv ≫ (i).hom) ≫
        reducedComparison Y π W := by
  obtain ⟨_, h⟩ := lineFibreSections_def N k p J
  erw [h, Iso.trans_hom, Functor.mapIso_hom, adamsHodgeTateEval_hom]
  rfl

private theorem whole_formula :
    (i).hom ≫ (j).inv ≫ (evalDerived (op W)).map δ ≫
        (evalSquare (FormalEt Y)ᵒᵖ π (op W)).app _ =
      (α).hom ≫ (totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app D ≫
        (ModuleCat.restrictScalars.{u + 1} π).mapDerivedCategory.map (s).hom := by
  let E := totalDerivedExtensionScalars.{u, u, u + 1} π
  have h := E.adjunction.unit.naturality ((α).inv ≫ (i).hom)
  erw [Functor.id_map, Functor.comp_map] at h
  erw [reductionToSheaf_app, Iso.inv_hom_id_assoc, sections_formula,
    (ModuleCat.restrictScalars.{u + 1} π).mapDerivedCategory.map_comp
      (E.functor.map ((α).inv ≫ (i).hom)), ← reassoc_of% h, Category.assoc (α).inv,
    Iso.hom_inv_id_assoc]
  rfl

private theorem reduction_formula (y : H) :
    adamsClassReduction N k p J y =
    ((ModuleCat.restrictScalars.{u + 1} π).mapDerivedCategoryHomologyIso 2).hom.app
      (lineFibre N k p J)
      ((homologyFunctor (ModuleCat.{u + 1} B) 2).map
        ((totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app D)
          ((homologyFunctor (ModuleCat.{u + 1} B) 2).map (α).hom
            (adamsSecondSite N p J y))) := by
  rw [adamsClassReduction_apply]
  refine (classEquiv_extension π 2
    ((totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app D)
    (adamsSecondMarked N k p J y)).trans ?_
  erw [adamsSecondMarked_spec]
  rfl

theorem reduction_on_whole (y : H) :
    reduceAt π δ W 2 (adamsOnWhole N p J y) =
      (homologyFunctor (ModuleCat.{u + 1} C₀) 2).map (s).hom (adamsClassReduction N k p J y) := by
  let H₂ := homologyFunctor (ModuleCat.{u + 1} B) 2
  let r := ModuleCat.restrictScalars.{u + 1} π
  have hn := (r.mapDerivedCategoryHomologyIso 2).hom.naturality (s).hom
  dsimp only [Functor.comp_map] at hn
  let t := (evalDerived (op W)).map δ ≫ (evalSquare (FormalEt Y)ᵒᵖ π (op W)).app _
  have e : ((i).hom ≫ (j).inv) ≫ t = _ :=
    (Category.assoc _ _ _).trans (whole_formula N k p J)
  have he := congrArg H₂.map e
  erw [H₂.map_comp ((i).hom ≫ (j).inv), H₂.map_comp (α).hom,
    H₂.map_comp ((totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app D)] at he
  have hh := congrArg (· ≫ (r.mapDerivedCategoryHomologyIso 2).hom.app ((Γ).obj K)) he
  erw [Category.assoc, Category.assoc (H₂.map (α).hom),
    Category.assoc (H₂.map ((totalDerivedExtensionScalars.{u, u, u + 1} π).adjunction.unit.app D)),
    hn] at hh
  erw [reduction_formula]
  exact ConcreteCategory.congr_hom hh (adamsSecondSite N p J y)

/-- The marked reduction is the named derived reduction on pure tensors. -/
theorem derivedReduction_class (hc : G.IsICrystalline) (c : C₀) (y : H) :
    letI := (π).toAlgebra
    adamsDerivedReduction N k p J hc (c ⊗ₜ[B] y) = c • adamsClassReduction N k p J y := by
  let _ := (π).toAlgebra
  obtain ⟨z, rfl⟩ := (inverseTateAdams N k p J hc).surjective y
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    erw [map_add, TensorProduct.tmul_add, map_add, map_add, smul_add, ha, hb]
  | tmul b x =>
    rw [adamsDerivedReduction_tmul, inverseTateAdams_tmul, map_smulₛₗ,
      adamsClassReduction_apply, toAdamsSecond_marked, smul_smul, mul_comm]

/-- On the distinguished integral map the actual reduction evaluated on
the whole chart is the reduction of the integral boundary. -/
theorem adamsChern_reduction (hc : G.IsICrystalline) (x : linePower L₀ (-1)) :
    letI := (π).toAlgebra
    (homologyFunctor (ModuleCat.{u + 1} C₀) 2).map (s).hom
      (adamsDerivedReduction N k p J hc ((1 : C₀) ⊗ₜ[B] adamsChern N p J x)) =
    reduceAt π δ W 2 (adamsBoundary N p J (laurentLog N p J x)) := by
  let _ := (π).toAlgebra
  erw [derivedReduction_class, one_smul, ← reduction_on_whole, adamsChern_boundary]

end Masullo.ADIV.TateTwist
