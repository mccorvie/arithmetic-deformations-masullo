module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Comparison
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-!
# Uniqueness of maps on completed factorial rings

Paper: Complete II.3.7.1.1–2, pp. 201–203. Check extensions on the
uncompleted generators. Only the ideal used for completion on the
source needs to be finitely generated.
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


section Extension

variable {S T : Type*} [CommRing S] [CommRing T] {I : Ideal S} {K : Ideal T}

theorem adic_ext [IsHausdorff K T] (fg : I.FG) {g : S →+* T} (hg : I.map g ≤ K)
    (a b : AdicCompletion I S →+* T)
    (ha : a.comp (algebraMap S _) = g) (hb : b.comp (algebraMap S _) = g) : a = b := by
  let _ := g.toAlgebra
  let lift (c : AdicCompletion I S →+* T) (hc : c.comp (algebraMap S _) = g) :
      AdicCompletion I S →ₐ[S] T := { c with commutes' := RingHom.congr_fun hc }
  have h := AdicCompletion.algHom_ext_of_isHausdorff I fg K (lift a ha) (lift b hb)
    (RingHom.congr_fun (ha.trans hb.symm))
    (fun x hx => (RingHom.congr_fun ha x).symm ▸ hg (Ideal.mem_map_of_mem g hx))
  exact RingHom.ext (fun x => AlgHom.congr_fun h x)

theorem extension [IsAdicComplete K T] (fg : I.FG) {g : S →+* T} (hg : I.map g ≤ K) :
    ∃! a : AdicCompletion I S →+* T, a.comp (algebraMap S _) = g := by
  let b := AdicCompletion.liftOfComplete g hg
  have hb : b.comp (algebraMap S _) = g :=
    RingHom.ext fun x => AdicCompletion.liftOfComplete_algebraMap _ hg x
  exact ⟨b, hb, fun a ha => adic_ext fg hg a b ha hb⟩

end Extension

theorem joint_fg (i : L) : joint(i).FG := by
  have := N.noetherian
  exact Ideal.FG.map (base).fg_of_isNoetherianRing _

local notation "Z(" i ")" => completedRing f N k p i
local notation "ι(" i ")" => completionUnit f N k p i
local notation "K(" i ")" => Ideal.map ι(i) joint(i)

theorem complete_joint (i : L) : IsAdicComplete K(i) Z(i) := by
  change IsAdicComplete (joint(i).map (algebraMap Y(i) (AdicCompletion joint(i) Y(i))))
    (AdicCompletion joint(i) Y(i))
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr
    (AdicCompletion.isAdicComplete (joint_fg f N k p i))

theorem ring_ext (i : L) {S : Type*} [CommRing S] {I : Ideal S} [IsHausdorff I S]
    {g : Y(i) →+* S} (hg : joint(i).map g ≤ I) (a b : Z(i) →+* S)
    (ha : a.comp ι(i) = g) (hb : b.comp ι(i) = g) : a = b :=
  adic_ext (joint_fg f N k p i) hg a b ha hb

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
