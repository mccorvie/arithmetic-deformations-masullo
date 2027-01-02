module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Maps
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Products
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns

/-!
# Ordered comparison for the punctured model

Paper: Complete I.3.5.3.2–3, pp. 103–104. Use the affine model levels on the
algebraic side and the chosen fibre products of analytic opens on the other.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport ProperPunctured ProperPuncturedModel ProperAnalytic
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open ShiftedResolution
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic complexProducts
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] AffineCris.cochainSigns
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ch" => CochainComplex Ab ℕ
local notation "P(" J ")" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

section Assembly
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {B : C}
  (E : PreZeroHypercover.{0} B) (P : Cᵒᵖ ⥤ Ch) {L : CosimplicialObject Ch}
  (u : (n : SimplexCategory) → (x : Fin (n.len+1) → E.I₀) →
    L.obj n ⟶ P.obj (op (overlap E x).left))

private def assemble
    (h : ∀ {l n : SimplexCategory} (a : l ⟶ n) (x : Fin (n.len+1) → E.I₀),
      L.map a ≫ u n x = u l (x ∘ a.toOrderHom) ≫ P.map (face E a x).left.op) :
    L ⟶ diagram E P where
  app n := Pi.lift (u n)
  naturality l n a := by
    refine component_ext E P n fun x => ?_
    erw [Category.assoc, Category.assoc, map_component, ← Category.assoc]
    exact (congrArg (L.map a ≫ ·) (Pi.lift_comp_π (u n) x)).trans
      ((h a x).trans (congrArg (· ≫ _) (Pi.lift_comp_π (u l) (x ∘ a.toOrderHom)).symm))

private theorem assembly_square {K : Ch} (α : (Functor.const SimplexCategory).obj K ⟶ L)
    (f : K ⟶ P.obj (op B)) (v : L ⟶ diagram E P)
    (hv : ∀ n x, v.app n ≫ component E P n x = u n x)
    (h : ∀ n x, α.app n ≫ u n x =
      f ≫ P.map (overlap E x).hom.op) :
    α ≫ v = (Functor.const SimplexCategory).map f ≫ ProperAnalytic.augmentation E P := by
  refine NatTrans.ext (funext fun n => component_ext E P n fun x => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, augmentation_component, hv]
  exact h n x

end Assembly

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "q" => p.val
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "T" => AnalyticEtale.topology Y
local notation "BaseV" => AnalyticEtale.base (locallyNoetherian D)
local notation "U" => modelCover g d M.smooth M.W
local notation "R" => chartRings U ⋙ ProperPuncturedModel.punctured q
local notation "O(" x ")" => (fun t : Over BaseV => t.left) (@overlap _ _ M.limits BaseV M.cover _ x)

variable (k : ℕ) (J : InjectiveResolution
  (analyticConstant (SchemeCover.space (ModelCover.genericCover (model d g (Atlas.smooth M)))) (p.val ^ k)))
local notation "m" => p.val ^ k
local notation "S" => ProperPunctured.sections m
local notation "α" => padicAugmentation d g U k
local notation "E" => Atlas.cover M
local notation "Source" => (chartRings U ⋙ LiftConstants.completion q) ⋙ away q ⋙ etale m
local notation "Nerve" => @diagram _ _ M.limits BaseV E _ _ complexProducts P(J)
local notation "π(" n "," x ")" => @component _ _ M.limits BaseV E _ _ complexProducts P(J) n x

/-- The cochain comparison on cosimplicial objects, determined by its projections. -/
def comparison (h : Compatible M) : (Source) ⟶ Nerve :=
  @assemble _ _ M.limits BaseV E P(J) (Source) (vertical M k J)
    (fun {_ _} a x => vertical_natural M k J h a x)

theorem comparison_apply (h : Compatible M) (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι) :
    (comparison M k J h).app n ≫ π(n,x) = vertical M k J n x :=
  Pi.lift_comp_π (vertical M k J n) x

theorem augmentation_square (h : Compatible M) :
    (α) ≫ comparison M k J h =
      (Functor.const SimplexCategory).map (globalMap M k J) ≫ analyticAugmentation M k J :=
  @assembly_square _ _ M.limits BaseV E P(J) (Source) (vertical M k J)
    ((S).obj (op (padicFiber p g))) (α) (globalMap M k J) (comparison M k J h)
    (comparison_apply M k J h) (vertical_augmentation M k J)

/-- The augmented punctured cochains, based at the p-adic fibre. -/
@[expose] def algebraic : CosimplicialObject.Augmented Ch where
  left := (S).obj (op (padicFiber p g))
  right := Source
  hom := α

/-- The augmented analytic cochains, with a single shifted resolution. -/
@[expose] def analytic : CosimplicialObject.Augmented Ch where
  left := (P(J)).obj (op BaseV)
  right := Nerve
  hom := analyticAugmentation M k J

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The morphism of augmented
cosimplicial cochain complexes. -/
@[expose] def augmented (h : Compatible M) : algebraic M k ⟶ analytic M k J where
  left := globalMap M k J
  right := comparison M k J h
  w := (augmentation_square M k J h).symm

theorem augmented_project (h : Compatible M) (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι) :
    (augmented M k J h).right.app n ≫ π(n,x) = project M k n x ≫ tupleMap M k J n x :=
  (comparison_apply M k J h n x).trans (vertical_eq M k J n x)

/-- The total comparison commutes with the actual two augmentations. -/
theorem total_square (h : Compatible M) :
    totalAugmentation (α) ≫ (totalCochains Ab).map (comparison M k J h) =
      globalMap M k J ≫ totalAugmentation (analyticAugmentation M k J) :=
  totalAugmentation_naturality _ _ _ _ (augmentation_square M k J h)

theorem analytic_quasi : QuasiIso (totalAugmentation (analyticAugmentation M k J)) :=
  @ProperAnalytic.augmentation_quasi _ _ M.limits BaseV E T _ M.completed.covers
    (Support.shifted J.cocomplex) (Support.shifted_injective J.cocomplex)

theorem algebraic_quasi : QuasiIso (totalAugmentation (α)) := by
  rw [padicAugmentation_total]
  exact (quasiIso_iff_comp_left ((S).mapIso (fibreIso d g).op).hom _).mpr
    (restriction_quasi d g k U)

/-- Columnwise quasi-isomorphisms suffice for the total comparison. -/
theorem total_quasi (h : Compatible M) (hv : ∀ n, QuasiIso ((comparison M k J h).app n)) :
    QuasiIso ((totalCochains Ab).map (comparison M k J h)) :=
  TorsionTotal.total_map _ hv

/-- Quasi-isomorphism on global sections follows by the two augmentations. -/
theorem global_quasi (h : Compatible M) (hv : ∀ n, QuasiIso ((comparison M k J h).app n)) :
    QuasiIso (globalMap M k J) := by
  have ha := analytic_quasi M k J
  have hb := algebraic_quasi M k
  have ht := total_quasi M k J h hv
  apply (quasiIso_iff_comp_right _ (totalAugmentation (analyticAugmentation M k J))).mp
  rw [← total_square M k J h]
  exact quasiIso_comp _ _ (hφ := hb) (hφ' := ht)

/-- On the algebraic side this is exactly the product formula for the
punctured simplex, using the genuine projections in every degree. -/
@[expose] def Splits : Prop :=
  ∀ n i, Function.Bijective (fun z : ((Source).obj n).homology i =>
    fun x => homologyMap (project M k n x) i z)

theorem comparison_quasi (h : Compatible M) (hs : Splits M k)
    (hu : ∀ n x, QuasiIso (tupleMap M k J n x)) (n : SimplexCategory) :
    QuasiIso ((comparison M k J h).app n) := by
  have : Finite M.W.ι := M.W.finite
  exact product_quasi (B := fun x : Fin (n.len+1) → M.W.ι => (P(J)).obj (op O(x)))
    ((comparison M k J h).app n) (project M k n) (tupleMap M k J n)
    (hs n) (hu n) (augmented_project M k J h n)

theorem global_quasi_of_tuples (h : Compatible M) (hs : Splits M k)
    (hu : ∀ n x, QuasiIso (tupleMap M k J n x)) : QuasiIso (globalMap M k J) :=
  global_quasi M k J h (comparison_quasi M k J h hs hu)


/-- A geometric sufficient condition for the algebraic product formula.
The summands must be the original projections after completion and localization. -/
@[expose] def DisjointUnion : Prop :=
  ∀ n, Nonempty (IsColimit (Cofan.mk (Spec ((R).obj n))
    (fun x : Fin (n.len+1) → M.W.ι => Spec.map (projectRing M n x))))

theorem splits_of_disjointUnion (hs : DisjointUnion M) : Splits M k := by
  have : Finite M.W.ι := M.W.finite
  intro n i
  exact sections_product («Y» := fun x : Fin (n.len+1) → M.W.ι => Spec (tupleRing M n x))
    (fun x => Spec.map (projectRing M n x)) (hs n).some m i

/-- On a single tuple, both changes of coordinates are isomorphisms. -/
theorem tuple_quasi_of_chart (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι)
    (hu : QuasiIso (chartMap M k J n x)) : QuasiIso (tupleMap M k J n x) := by
  rw [tupleMap_chart]
  have hi : IsIso (Spec.map (coordinates M n x).hom) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (coordinates M n x).hom.op))
  exact (quasiIso_iff_comp_left ((S).map (Spec.map (coordinates M n x).hom).op) _).mpr
    ((quasiIso_iff_comp_right _ ((P(J)).map (M.orderedIso x).hom.op)).mpr hu)

/-- With the two ring and scheme compatibilities, the only cohomological
hypotheses are the individual comparisons on the bounded charts. -/
theorem total_quasi_of_charts (h : Compatible M) (hs : DisjointUnion M)
    (hu : ∀ n x, QuasiIso (chartMap M k J n x)) :
    QuasiIso ((totalCochains Ab).map (comparison M k J h)) :=
  total_quasi M k J h (comparison_quasi M k J h (splits_of_disjointUnion M k hs)
    (fun n x => tuple_quasi_of_chart M k J n x (hu n x)))

theorem global_quasi_of_charts (h : Compatible M) (hs : DisjointUnion M)
    (hu : ∀ n x, QuasiIso (chartMap M k J n x)) : QuasiIso (globalMap M k J) :=
  global_quasi_of_tuples M k J h (splits_of_disjointUnion M k hs)
    (fun n x => tuple_quasi_of_chart M k J n x (hu n x))

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
