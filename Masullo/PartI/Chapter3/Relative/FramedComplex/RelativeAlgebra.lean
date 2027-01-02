module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra.Discrete
public import Masullo.PartI.Chapter1.TaylorModel.RelativeProjection
public import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonDiscrete
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.WeightUnit
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellProducts
import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonHomotopy
import Masullo.PartI.Chapter1.TaylorModel.Weights.TotalSwap
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAssoc
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellAug
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellNatural
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Totalization.CellUnit
import Masullo.PartI.Chapter1.TaylorModel.Totalization.OrdinalContractions
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete, Part I, Chapter 3.

ADII v1, Theorems 7.2.1 and 9.3.1. Complete, Proposition I.3.5.4.1
and Theorem I.3.5.5.1. The multiplicative totalization of a cosimplicial
commutative algebra and its comparison to the relative normalized complex.

The products on the finite-set levels come from joining cells in the §7
weights. Only after evaluating the algebra at the singleton do we pass to
ordinary simplex chains and project onto the codegeneracy kernels. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory AlgebraicTopology Higher Higher.Weighted

local notation "Δ" => SimplexCategory
local notation "oneI" => FintypeCat.of (Fin 1)

variable (B : Type) [CommRing B]

section

@[instance_reducible] private def orders : Cell.Orders := fun I => by
  letI : Fintype I := FintypeCat.fintype
  exact LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective

private def weights : WeightDiagram (CommRingCat.of B) :=
  Cell.diagram (CommRingCat.of B) orders

private def operations : (weights B).toSimplexWeights.Operations := by
  let R := CommRingCat.of B
  let P := Cell.products R orders
  refine P.operations (P.compatible_iff.mpr ?_) (P.unital_iff.mpr ?_)
    (P.symmetric_iff.mpr ?_) (P.associative_iff.mpr ?_)
  · exact fun {_ _ _ _} => Cell.products_compatible_apply R orders
  · exact Cell.products_unital_explicit R orders
  · exact Cell.products_symmetric R orders
  · exact Cell.products_associative R orders

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, using Theorem 7.2.1, pp. 14–15.
Apply the §7 commutative ℐ-chain algebra construction to the diagram
of discrete algebras over the given commutative base. -/
def functor : (Δ ⥤ CommAlgCat.{0} B) ⥤ ChainAlgebra (CommRingCat.of B) :=
  (Functor.whiskeringRight Δ _ _).obj (discrete B).embed ⋙
    (weights B).toSimplexWeights.functor (operations B)

/-- The underlying diagram of cosimplicial modules. -/
@[expose] def modules : (Δ ⥤ CommAlgCat.{0} B) ⥤ CosimplicialObject (ModuleCat.{0} B) :=
  (Functor.whiskeringRight Δ _ _).obj (underlying B)

/-- Paper: Complete (I.3.5.4.2), p. 106. The nonnegative normalized
cochains of the underlying cosimplicial modules. -/
@[expose] def cochains : (Δ ⥤ CommAlgCat.{0} B) ⥤ CochainComplex (ModuleCat.{0} B) ℕ :=
  modules B ⋙ RelativeTotal.normalization B

section
local notation "S₀" => HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) 0

private theorem evaluation :
    functor B ⋙ ChainAlgebra.evaluation (CommRingCat.of B) =
      (Functor.whiskeringRight Δ _ _).obj (underlying B ⋙ S₀) ⋙
        (weights B).toSimplexWeights.total oneI := by
  unfold functor
  rw [Functor.assoc, SimplexWeights.evaluation_functor, ← discrete_evaluation]
  rfl

/-- The comparison at the singleton with the ordinary simplex resolution,
followed by signed evaluation on each identity simplex. -/
def toAlternating :
    functor B ⋙ ChainAlgebra.evaluation (CommRingCat.of B) ⟶
      modules B ⋙ alternatingCofaceMapComplex (ModuleCat B) ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B) :=
  eqToHom (evaluation B) ≫
    Functor.whiskerLeft ((Functor.whiskeringRight Δ _ _).obj (underlying B ⋙ S₀))
      ((weights B).toSimplexTotal oneI ⟨0⟩) ≫
    Functor.whiskerLeft (modules B) (singletonDiscreteIso B).inv

/-- Each component of the comparison with unnormalized cochains is a quasi-isomorphism. -/
theorem quasiIso_toAlternating_app (X : Δ ⥤ CommAlgCat.{0} B) :
    QuasiIso ((toAlternating B).app X) := by
  have h := (weights B).quasiIso_toSimplexTotal_app oneI ⟨0⟩ (X ⋙ underlying B ⋙ S₀)
  exact quasiIso_comp ((eqToHom (evaluation B)).app X) _
    (hφ' := quasiIso_comp _ ((singletonDiscreteIso B).inv.app ((modules B).obj X)) (hφ := h))

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A natural chain map from the
singleton of the algebra to the relative normalization extended by zero
to integer degrees, in the direction required by `IsRelativeComplexModel`. -/
@[expose] def κ : functor B ⋙ ChainAlgebra.evaluation (CommRingCat.of B) ⟶
    cochains B ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B) :=
  toAlternating B ≫ Functor.whiskerLeft (modules B)
    (Functor.whiskerRight (RelativeTotal.projection B)
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B)))

/-- The comparison induces an isomorphism on cohomology in every degree. -/
theorem quasiIso_κ_app (X : Δ ⥤ CommAlgCat.{0} B) : QuasiIso ((κ B).app X) := by
  have hp := (HomologicalComplex.quasiIso_extendMap_iff
    ((RelativeTotal.projection B).app ((modules B).obj X)) ComplexShape.embeddingUpNat).mpr
      (RelativeTotal.projection_quasiIso _)
  exact quasiIso_comp _ _ (hφ := quasiIso_toAlternating_app B X) (hφ' := hp)

/-- Paper: Complete, Theorem I.3.5.5.1, p. 107. For a family of cosimplicial
algebras the same comparison works simultaneously on all arrows of the family. -/
theorem comparison {C : Type*} [Category* C] (N : C ⥤ Δ ⥤ CommAlgCat.{0} B) :
    ∃ κ : (N ⋙ functor B) ⋙ ChainAlgebra.evaluation _ ⟶
        (N ⋙ cochains B) ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} B),
      ∀ E, QuasiIso (κ.app E) :=
  ⟨Functor.whiskerLeft N (κ B), fun E => quasiIso_κ_app B (N.obj E)⟩

/-! ### Coherent limits in commutative ℐ-chain algebras -/

/-- Weak equivalences in the positive model over the given base ring. -/
@[expose] def weakEquivalences : MorphismProperty (ChainAlgebra (CommRingCat.of B)) :=
  (HomologicalComplex.quasiIso (ModuleCat B) (ComplexShape.up ℤ)).inverseImage
    (ChainAlgebra.evaluation (CommRingCat.of B))

section
local notation "U" => ChainAlgebra.evaluation (CommRingCat.of B)

private theorem front_weak (D : WeightDiagram (CommRingCat.of B))
    (O : D.toSimplexWeights.Operations) (X : Δ ⥤ ChainAlgebra (CommRingCat.of B)) (m : Δ) :
    weakEquivalences B ((D.toSimplexWeights.functor O).map (frontRow X m)) := by
  have he : Functor.whiskerRight (frontRow X m) (U) = frontRow (X ⋙ U) m := by
    apply NatTrans.ext
    funext n
    rw [Functor.whiskerRight_app, frontRow_app, frontRow_app]
    rfl
  change QuasiIso ((D.toSimplexWeights.total oneI).map (Functor.whiskerRight (frontRow X m) (U)))
  rw [he]
  refine D.front ?_ (X ⋙ U) m
  intro Y n
  refine quasiIso_total_map_of_alternatingHomotopy _ (frontRowRetraction Y n) ?_
    (frontRowHomotopy Y n)
  rw [frontRow_retraction_alternating]

private theorem back_weak (D : WeightDiagram (CommRingCat.of B))
    (O : D.toSimplexWeights.Operations) (X : Δ ⥤ ChainAlgebra (CommRingCat.of B)) (m : Δ) :
    weakEquivalences B ((D.toSimplexWeights.functor O).map (backColumn X m)) := by
  have he : Functor.whiskerRight (backColumn X m) (U) = backColumn (X ⋙ U) m := by
    apply NatTrans.ext
    funext n
    rw [Functor.whiskerRight_app, backColumn_app, backColumn_app]
    rfl
  change QuasiIso ((D.toSimplexWeights.total oneI).map (Functor.whiskerRight (backColumn X m) (U)))
  rw [he]
  refine D.back ?_ (X ⋙ U) m
  intro Y n
  refine quasiIso_total_map_of_alternatingHomotopy _ (backColumnRetraction Y n) ?_
    (backColumnHomotopy Y n)
  rw [backColumn_retraction_alternating]

/-- Keep the components of the constant comparison visible for the
singleton quasi-isomorphism test. -/
private def constantMap (D : WeightDiagram (CommRingCat.of B))
    (O : D.toSimplexWeights.Operations) (hO : D.PreservesConstants O) :
    𝟭 (ChainAlgebra (CommRingCat.of B)) ⟶ Functor.const Δ ⋙ D.toSimplexWeights.functor O where
  app A := {
    app := D.constantLevel A
    natural := D.constantLevel_rename A
    unit := hO.unit A
    mul := hO.mul A }
  naturality A A' f := by
    apply ChainAlgebra.Hom.ext
    funext I
    exact (constComparison (D.ε I)).naturality (f.app I)

private theorem limit_of_weights (D : WeightDiagram (CommRingCat.of B))
    (O : D.toSimplexWeights.Operations) (hO : D.PreservesConstants O)
    {C : Type*} [Category* C] (N : C ⥤ Δ ⥤ ChainAlgebra (CommRingCat.of B)) :
    IAlgebra.IsHomotopyLimit (IAlgebra.diagramEquivalences (weakEquivalences B) C)
      N.flip (N ⋙ D.toSimplexWeights.functor O) := by
  have : (weakEquivalences B).IsMultiplicative := by unfold weakEquivalences; infer_instance
  refine limit_family_of_ordinalSum (D.toSimplexWeights.functor O) (weakEquivalences B) ?_
    (constantMap B D O hO) ?_ (front_weak B D O) (back_weak B D O) ?_ N
  · intro X Y f hf
    exact D.toSimplexWeights.invariant (Functor.whiskerRight f (U)) hf
  · intro A
    exact D.quasiIso_constantLevel A oneI ⟨0⟩
  · intro X Y f hf
    exact quasiIso_total_of_flip (D.K oneI)
      (Functor.whiskerRight f ((Functor.whiskeringRight Δ _ _).obj (U))) hf

private theorem preservesConstants : (weights B).PreservesConstants (operations B) := by
  let R := CommRingCat.of B
  let P := Cell.products R orders
  exact P.preservesConstants _ _ _ _ (Cell.diagram_bounded R orders)
    (P.augmented_iff.mpr (Cell.products_augmented R orders))

end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Complete, Proposition I.3.5.4.1,
p. 106. The algebra functor computes the homotopy limit of the discrete
diagram, coherently over any category of parameters. -/
theorem limit_family {C : Type*} [Category* C] (N : C ⥤ Δ ⥤ CommAlgCat.{0} B) :
    IAlgebra.IsHomotopyLimit (IAlgebra.diagramEquivalences (weakEquivalences B) C)
      (N ⋙ (Functor.whiskeringRight Δ _ _).obj (discrete B).embed).flip (N ⋙ functor B) :=
  limit_of_weights B (weights B) (operations B) (preservesConstants B)
    (N ⋙ (Functor.whiskeringRight Δ _ _).obj (discrete B).embed)

end Masullo.ADII.Scholze.RelativeAlgebra

namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory Higher Higher.Weighted

section Regularity

private theorem total_regular {R : Type} [CommRing R]
    (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)
    (Y : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (r : R) (hr : ∀ a n, IsSMulRegular ((Y.obj a).X n) r) (n : ℤ) :
    IsSMulRegular (((total K).obj Y).X n) r := by
  intro x y h
  apply total_ext
  intro a i u
  apply hr
  have e := congrArg (projection K Y n i (i + n) rfl a) h
  change projection K Y n i (i + n) rfl a (r • x) =
    projection K Y n i (i + n) rfl a (r • y) at e
  rw [map_smul, map_smul] at e
  exact ConcreteCategory.congr_hom e u

/-- A scalar acting regularly on the cosimplicial coefficients acts
regularly on every term of every finite-set level of the strict algebra.
This includes the singleton used to compute derived specialization. -/
theorem level_regular {B : Type} [CommRing B] (Y : SimplexCategory ⥤ CommAlgCat.{0} B)
    (r : B) (hr : ∀ a, IsSMulRegular (Y.obj a) r) (I : FintypeCat.{0}) (n : ℤ) :
    IsSMulRegular ((((functor B).obj Y).level I).X n) r := by
  let Z := Y ⋙ (discrete B).embed ⋙ SimplexWeights.coefficients I
  refine total_regular ((weights B).K I) Z r ?_ n
  intro a j
  by_cases hj : j = 0
  · subst j
    exact (((discrete B).value (Y.obj a) I).toLinearEquiv.isSMulRegular_congr r).mpr (hr a)
  · have hZ := (discrete B).zero_off (Y.obj a) I j hj
    have hz (x : (Z.obj a).X j) : x = 0 :=
      ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 _) 0) x
    exact fun x y _ => (hz x).trans (hz y).symm

end Regularity
end Masullo.ADII.Scholze.RelativeAlgebra

namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory AlgebraicTopology Higher Higher.Weighted

section Evaluation

variable (B : Type) [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)

/-- Evaluate a finite-set level of a discrete diagram against a specified
comparison of weights. This retains the signed standard simplex convention. -/
@[expose] def weightEvaluation (I : FintypeCat.{0})
    {K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} B) ℤ}
    (u : simplexChains B ⟶ K) :
    (total K).obj ((X ⋙ (discrete B).embed) ⋙ SimplexWeights.coefficients I) ⟶ (((Alt).obj ((modules B).obj X)).extend ComplexShape.embeddingUpNat) :=
  (total K).map (((Functor.whiskeringLeft _ _ _).obj X).map
    (eqToHom (discrete_level B I))) ≫
  (precomp u).app _ ≫ (singletonDiscreteIso B).inv.app ((modules B).obj X)

/-- The chosen chain algebra and its particular singleton comparison
are obtained together by the weighted construction. In the presentation
the algebra unit and multiplication are precisely the augmented weight
unit and the product of the universal pairings. -/
theorem of_weightPresentation
    (T : ∀ A : ChainAlgebra (CommRingCat.of B), (A.level oneI ⟶ (((Alt).obj ((modules B).obj X)).extend ComplexShape.embeddingUpNat)) → Prop)
    (h : ∀ (D : WeightDiagram (CommRingCat.of B)) (W : D.Products)
      (O : D.toSimplexWeights.Operations), O.unit = D.unit → O.mul = W.mul →
      T ((D.toSimplexWeights.functor O).obj (X ⋙ (discrete B).embed))
        (weightEvaluation B X oneI (D.simplexEquiv oneI ⟨0⟩).inv)) :
    T ((functor B).obj X) ((toAlternating B).app X) := by
  have ht : (toAlternating B).app X =
      weightEvaluation B X oneI ((weights B).simplexEquiv oneI ⟨0⟩).inv := by
    unfold toAlternating weightEvaluation
    rw [NatTrans.comp_app, eqToHom_app, eqToHom_map, eqToHom_map]
    rfl
  rw [ht]
  let W := Cell.products (CommRingCat.of B) orders
  have he : (operations B).unit = (weights B).unit ∧ (operations B).mul = W.mul := by
    unfold operations
    exact W.operations_values _ _ _ _
  exact h (weights B) W (operations B) he.1 he.2

/-- Present the algebra and its singleton evaluation simultaneously over all
bases. The orders used to orient the cell weights are independent of the ring. -/
theorem cellPresentation_def :
    ∃ o : Cell.Orders, ∀ (B : Type) [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
      (T : ∀ A : ChainAlgebra (CommRingCat.of B), (A.level oneI ⟶
        (((alternatingCofaceMapComplex _).obj ((modules B).obj X)).extend
          ComplexShape.embeddingUpNat)) → Prop),
      let D := Cell.diagram (CommRingCat.of B) o
      let P := Cell.products (CommRingCat.of B) o
      let U := underlying B ⋙ HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) 0
      ∀ hn hu hc ha,
      let F := (Functor.whiskeringRight SimplexCategory _ _).obj (discrete B).embed ⋙
        D.toSimplexWeights.functor (P.operations hn hu hc ha)
      ∀ e : F ⋙ ChainAlgebra.evaluation (CommRingCat.of B) =
          (Functor.whiskeringRight SimplexCategory _ _).obj U ⋙ D.toSimplexWeights.total oneI,
        T ((functor B).obj X) ((toAlternating B).app X) =
          T (F.obj X) ((eqToHom e ≫ Functor.whiskerLeft
            ((Functor.whiskeringRight SimplexCategory _ _).obj U) (D.toSimplexTotal oneI ⟨0⟩) ≫
            Functor.whiskerLeft (modules B) (singletonDiscreteIso B).inv).app X) :=
  ⟨orders, fun _ _ _ _ _ _ _ _ _ => by rfl⟩

end Evaluation
end Masullo.ADII.Scholze.RelativeAlgebra

namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory Higher Higher.Weighted

attribute [local instance] FintypeCat.fintype
variable (B : Type) [CommRing B]

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Every finite-set level of
the relative algebra is the weighted total of the underlying discrete modules.
The presentation is natural in all maps of cosimplicial algebras, including
at the empty finite set. -/
theorem levelPresentation :
    ∃ o : Cell.Orders, ∀ I : FintypeCat.{0},
      functor B ⋙ SimplexWeights.coefficients I =
        (modules B ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
          (HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) 0)) ⋙
            total (Cell.cellWeight B (o I)) := by
  refine ⟨orders, fun I => ?_⟩
  let H := total (Cell.cellWeight B (orders I))
  change (Functor.whiskeringRight SimplexCategory _ _).obj
    ((discrete B).embed ⋙ SimplexWeights.coefficients I) ⋙ H = _
  rw [discrete_level]
  rfl

end Masullo.ADII.Scholze.RelativeAlgebra

namespace Masullo.ADII.Scholze.RelativeAlgebra

open CategoryTheory AlgebraicTopology Higher Higher.Weighted

local notation "oneI" => FintypeCat.of (Fin 1)

/-- Present the entire relative algebra functor and its singleton comparison
using one set of cellular orders in all rings. This retains the action of
the functor on arrows together with the multiplication on its objects. -/
theorem cellFunctorPresentation :
    ∃ o : Cell.Orders, ∀ (B : Type) [CommRing B],
      let D := Cell.diagram (CommRingCat.of B) o
      let P := Cell.products (CommRingCat.of B) o
      ∃ O : D.toSimplexWeights.Operations, O.unit = D.unit ∧ O.mul = P.mul ∧
        ∀ T : ∀ H : (SimplexCategory ⥤ CommAlgCat.{0} B) ⥤ ChainAlgebra (CommRingCat.of B),
          (∀ X, (H.obj X).level oneI ⟶ (((alternatingCofaceMapComplex _).obj
            ((modules B).obj X)).extend ComplexShape.embeddingUpNat)) → Prop,
          T ((Functor.whiskeringRight SimplexCategory _ _).obj (discrete B).embed ⋙
            D.toSimplexWeights.functor O)
            (fun X => weightEvaluation B X oneI (D.simplexEquiv oneI ⟨0⟩).inv) →
          T (functor B) (fun X => (toAlternating B).app X) := by
  refine ⟨orders, fun B _ => ?_⟩
  let W := Cell.products (CommRingCat.of B) orders
  have he : (operations B).unit = (weights B).unit ∧ (operations B).mul = W.mul := by
    unfold operations
    exact W.operations_values _ _ _ _
  refine ⟨operations B, he.1, he.2, fun T h => ?_⟩
  have ht : (fun X => (toAlternating B).app X) =
      (fun X => weightEvaluation B X oneI ((weights B).simplexEquiv oneI ⟨0⟩).inv) := by
    funext X
    unfold toAlternating weightEvaluation
    rw [NatTrans.comp_app, eqToHom_app, eqToHom_map, eqToHom_map]
    rfl
  rw [ht]
  exact h

end Masullo.ADII.Scholze.RelativeAlgebra
