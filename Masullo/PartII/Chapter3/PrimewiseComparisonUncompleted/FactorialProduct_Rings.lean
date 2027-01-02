module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap
public import Masullo.PartII.Chapter2.Globalisation.CupProducts

/-!
# Diagram of factorial limits of the rings of the site

Paper: Complete II.2.1.2.1 and II.3.7.1.2, pp. 159 and 202–203.
The input rings are taken directly from the factorial site, before any
reference to the marked prisms. Forgetting the algebra structure recovers
the chart diagram used for the site comparison, with all projections.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "D" => Functor.curry.obj (levelModules f N k)
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A


/-- The entire diagram of factorial stages, indexed by chart and degree. -/
@[expose] def stages : L ⥤ ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.curry.obj (show (L) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A from levelFunctor f N k)

/-- Limit on the actual factorial orders of the site, in algebras. -/
@[expose] def rings : L ⥤ CommAlgCat.{u} A := stages f N k ⋙ lim

local notation "R" => rings f N k
local notation "S" => stages f N k

/-- Forgetting the algebra commutes with this diagram of limits. -/
def underlying : (R) ⋙ algebraModule A ≅ (D) ⋙ lim := by
  have := preservesLimitsOfSize_shrink.{0, u, 0, u} (algebraModule.{u,u} A)
  have : IsIso (limitComparison (J := ℕ+ᵒᵈ) (algebraModule.{u,u} A)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
      have : PreservesLimit K (algebraModule.{u,u} A) := inferInstance
      inferInstanceAs (IsIso (limit.post K (algebraModule.{u,u} A)))
  exact Functor.isoWhiskerLeft S (asIso (limitComparison (J := ℕ+ᵒᵈ) (algebraModule.{u,u} A)))

/-- Both families of projections are the restriction from the same limit. -/
theorem underlying_proj (i : L) (r : ℕ+) :
    (underlying f N k).hom.app i ≫ limit.π ((D).obj i) (OrderDual.toDual r) =
      (algebraModule A).map (limit.π ((S).obj i) (OrderDual.toDual r)) :=
  limit.post_π ((S).obj i) (algebraModule A) (OrderDual.toDual r)

/-- Algebra identification of an actual chart limit with the factorial
ring of its original tower. All finite projections and the comparison
to the marked envelope are computed by the same identification. -/
theorem coordinates [Smooth f] (i : L) (T : T(i)) :
    letI := FactorialLimit.limitAlgebra T.S A
    ∃ e : T.S.limit ≃ₐ[A] ((R).obj i),
      (∀ x r, (limit.π ((S).obj i) (OrderDual.toDual r)).hom (e x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred)) ∧
      ∀ x, ((jointMap f N k p J M).app i).hom
        (ULift.up (((underlying f N k).hom.app i).hom (e x))) =
          ULift.up (M.ring i (T.t x)) := by
  let := FactorialLimit.limitAlgebra T.S A
  obtain ⟨t, ht, hu⟩ := jointMap_coordinates f N k p J M i T
  let a := underlying f N k
  let e : T.S.limit ≃ₗ[A] ((R).obj i) := t.trans (a.symm.app i).toLinearEquiv
  have h (x : T.S.limit) : (a.hom.app i).hom (e x) = t x :=
    ConcreteCategory.congr_hom (a.inv_hom_id_app i) (t x)
  have hπ (x : T.S.limit) (r : ℕ+) :
      (limit.π ((S).obj i) (OrderDual.toDual r)).hom (e x) =
        Ideal.Quotient.factor (T.level r).le (x.val r.natPred) := by
    refine Eq.trans (ConcreteCategory.congr_hom (underlying_proj f N k i r).symm (e x)) ?_
    change (limit.π ((D).obj i) _).hom ((a.hom.app i).hom (e x)) = _
    rw [h, ht]
  have he : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat.{u}))
  have hm (x y : T.S.limit) : e (x * y) = e x * e y := by
    refine Concrete.limit_ext ((S).obj i) _ _ ?_
    intro r
    change (limit.π ((S).obj i) (OrderDual.toDual (OrderDual.ofDual r))).hom (e (x * y)) =
      (limit.π ((S).obj i) (OrderDual.toDual (OrderDual.ofDual r))).hom (e x * e y)
    erw [map_mul (limit.π ((S).obj i) (OrderDual.toDual (OrderDual.ofDual r))).hom, hπ, hπ, hπ]
    exact map_mul (Ideal.Quotient.factor (T.level (OrderDual.ofDual r)).le) _ _
  refine ⟨AlgEquiv.ofLinearEquiv e hm, hπ, fun x => ?_⟩
  exact (congrArg (fun y => ((jointMap f N k p J M).app i).hom (ULift.up y)) (h x)).trans (hu x)

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
