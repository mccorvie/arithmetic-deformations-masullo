module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Extension

/-!
# Scalars of the completed factorial site

Paper: Complete II.3.7.1.1–2, pp. 201–203. The scalars from the
completed base are forced by the original map out of A. They are
constructed independently of the marked chart diagram.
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


theorem base_extension {S : Type*} [CommRing S] {I : Ideal S} [IsAdicComplete I S]
    {g : A →+* S} (hg : (base).map g ≤ I) :
    ∃! a : B →+* S, a.comp α = g := by
  have := N.noetherian
  obtain ⟨e, he, -⟩ := jointCompletion_base J p
  obtain ⟨b, hb, ub⟩ := extension (base).fg_of_isNoetherianRing hg
  have ha (x : A) : e (α x) = algebraMap A (AdicCompletion base A) x := he x
  refine ⟨b.comp e.toRingHom, RingHom.ext (fun x =>
    (congrArg b (ha x)).trans (RingHom.congr_fun hb x)), fun a h => ?_⟩
  have h' : (a.comp e.symm.toRingHom).comp (algebraMap A _) = g := by
    apply RingHom.ext
    intro x
    exact (congrArg a ((congrArg e.symm (ha x).symm).trans
      (e.symm_apply_apply _))).trans (RingHom.congr_fun h x)
  apply RingHom.ext
  intro x
  exact (congrArg a (e.symm_apply_apply x).symm).trans (RingHom.congr_fun (ub _ h') (e x))

theorem base_image (i : L) : (base).map β(i) = K(i) := (Ideal.map_map _ _).symm

theorem scalars_exist (i : L) : ∃! a : B →+* Z(i), a.comp α = β(i) := by
  have := complete_joint f N k p i
  exact base_extension N p J (base_image f N k p i).le

/-- Structure map of the completed factorial site at a single chart and degree. -/
def scalars (i : L) : B →+* Z(i) := (scalars_exist f N k p J i).exists.choose

theorem scalars_base (i : L) : (scalars f N k p J i).comp α = β(i) :=
  (scalars_exist f N k p J i).exists.choose_spec

theorem scalars_apply (i : L) (a : A) :
    scalars f N k p J i (α a) = ι(i) (algebraMap A Y(i) a) :=
  RingHom.congr_fun (scalars_base f N k p J i) a

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
