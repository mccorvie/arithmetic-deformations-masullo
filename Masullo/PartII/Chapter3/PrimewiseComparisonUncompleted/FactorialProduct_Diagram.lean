module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Scalars

/-!
# The diagram of completed factorial algebras

Paper: Complete II.3.7.1.1–2, pp. 201–203. Restriction along every
map of charts and simplex operators preserves the joint ideal, and
extends to a map of algebras over the completed base.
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


local notation "R" => rings f N k
local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "Y(" i ")" => (Functor.obj R i : CommAlgCat A)
local notation "joint(" i ")" => Ideal.map (algebraMap A Y(i)) base

local notation "Z(" i ")" => completedRing f N k p i
local notation "ι(" i ")" => completionUnit f N k p i
local notation "K(" i ")" => Ideal.map ι(i) joint(i)
local notation "α" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "β(" i ")" => RingHom.comp ι(i) (algebraMap A Y(i))


section




theorem ring_image {i j : L} (g : i ⟶ j) : joint(i).map (ι(j).comp ((R).map g).hom.toRingHom) = K(j) := by
  have he : ((R).map g).hom.toRingHom.comp (algebraMap A Y(i)) = algebraMap A Y(j) :=
    RingHom.ext fun x => ((R).map g).hom.commutes x
  rw [Ideal.map_map, RingHom.comp_assoc, he, base_image]

theorem ringTransition_exists {i j : L} (g : i ⟶ j) :
    ∃! u : Z(i) →+* Z(j), u.comp ι(i) = (ι(j).comp ((R).map g).hom.toRingHom) := by
  have := complete_joint f N k p j
  exact extension (joint_fg f N k p i) (ring_image f N k p g).le

/-- Joint completion of the map on the rings of the factorial site. -/
def ringTransition {i j : L} (g : i ⟶ j) : Z(i) →+* Z(j) :=
  (ringTransition_exists f N k p g).exists.choose

theorem ringTransition_unit {i j : L} (g : i ⟶ j) : (ringTransition f N k p g).comp ι(i) = (ι(j).comp ((R).map g).hom.toRingHom) :=
  (ringTransition_exists f N k p g).exists.choose_spec

theorem ringTransition_apply {i j : L} (g : i ⟶ j) (x : Y(i)) :
    ringTransition f N k p g (ι(i) x) = ι(j) (((R).map g).hom x) :=
  RingHom.congr_fun (ringTransition_unit f N k p g) x

theorem ringTransition_id (i : L) : ringTransition f N k p (𝟙 i) = RingHom.id Z(i) := by
  apply (ringTransition_exists f N k p (𝟙 i)).unique (ringTransition_unit f N k p _)
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem ringTransition_comp {i j l : L} (g : i ⟶ j) (h : j ⟶ l) :
    ringTransition f N k p (g ≫ h) = (ringTransition f N k p h).comp (ringTransition f N k p g) := by
  apply (ringTransition_exists f N k p (g ≫ h)).unique (ringTransition_unit f N k p _)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, ringTransition_apply, ringTransition_apply,
    Functor.map_comp]
  rfl

theorem ringTransition_scalars {i j : L} (g : i ⟶ j) :
    (ringTransition f N k p g).comp (scalars f N k p J i) = scalars f N k p J j := by
  refine (scalars_exist f N k p J j).unique ?_ (scalars_base f N k p J j)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, scalars_apply, ringTransition_apply,
    AlgHom.commutes]
  rfl

end

instance instBaseAlgebra (i : L) : Algebra B Z(i) :=
  (scalars f N k p J i).toAlgebra

/-- Diagram of completed factorial algebras, independent of the choice of marked prisms. -/
@[expose] def completedRings : L ⥤ CommAlgCat.{u} B where
  obj i := CommAlgCat.of B Z(i)
  map g := CommAlgCat.ofHom { ringTransition f N k p g with
    commutes' := RingHom.congr_fun (ringTransition_scalars f N k p J g) }
  map_id i := by
    ext x
    exact RingHom.congr_fun (ringTransition_id f N k p i) x
  map_comp g h := by
    ext x
    exact RingHom.congr_fun (ringTransition_comp f N k p g h) x

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
