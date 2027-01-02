module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Pairs
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Closed
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Chart_Imports

/-!
# Integral functions on the generic fibre of a complete ring

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5. The integral functions on the affinoid
space of a complete Tate chart form its plus ring. For the generic fibre of a `p`-complete ring `B`
which is integrally closed in `B[1/p]` they form the ring `B` itself.

* `chartFunctions_mem`, `chartPlus`: integral functions on a chart and the plus ring.
* `integralFunctions`: integral functions on the generic fibre of `B`, with the pullback along a
  map of integral models in `integralFunctions_natural`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite ProEtale AOmega
open scoped nonZeroDivisors

section Plus

/-- A function on an affinoid space is integral if and only if it lies in the plus ring. -/
theorem chartFunctions_mem (A : TateChart.{0}) (x : globalFunctions.obj (op A.space)) :
    (chartFunctions A).hom x ∈ A.pair.plus ↔ x ∈ A.space.obj.plusSubring ⊤ := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  let e := ofPairIsoOfPresentation A.pair A.sheaf P h
  let w := A.pair.isRingOfIntegralElements
  let z := (chartFunctions A).hom x
  have hz : presentationLimitAppTop P A.pair.plus w.isPowerBounded_of_mem h e.hom.hom z = x :=
    (chartFunctions A).commRingCatIsoToRingEquiv.injective
      (chartFunctions_presentationLimitAppTop A z)
  constructor
  · intro hx
    exact hz ▸ presentationLimitAppTop_mem_plus P A.pair.plus w.isPowerBounded_of_mem h e.hom.hom hx
  · intro hx
    let t := presentationLimitPreAdicSpaceTopIso P A.pair.plus w.isPowerBounded_of_mem h
    let y : globalFunctions.obj (op (ofPresentation A.pair P h (A.sheaf.isSheaf P h))) := t.inv.val z
    have hy : globalFunctions.map e.hom.op y = x := by
      rw [presentationLimitAppTop_eq_appTop_comp] at hz
      exact hz
    have hi : globalFunctions.map e.inv.op x = y := by
      rw [← hy]
      exact ConcreteCategory.congr_hom (globalFunctions.mapIso e.op).hom_inv_id y
    have ht : t.hom.val y = z :=
      ConcreteCategory.congr_hom ((forget₂ TopCommRingCat CommRingCat).mapIso t).inv_hom_id z
    have := w.isIntegrallyClosedIn
    have hm := presentationLimitPreAdicSpaceTopIso_hom_mem P A.pair.plus w.isPowerBounded_of_mem h
      w.isOpen (e.inv.hom.appTop_mem_plusSubring hx)
    have hv := (congrArg t.hom.val hi).trans ht
    exact Eq.mp (congrArg (· ∈ A.pair.plus) hv) hm

/-- Integral functions on an affinoid space are the elements of the plus ring. -/
def chartPlus (A : TateChart.{0}) : adicPlus.obj (op A.space) ≃+* A.pair.plus :=
  RingEquiv.ofBijective
    ((chartFunctions A).hom.hom.restrict (A.space.obj.plusSubring ⊤) A.pair.plus
      fun x hx => (chartFunctions_mem A x).mpr hx)
    ⟨fun x y h => Subtype.ext ((chartFunctions A).commRingCatIsoToRingEquiv.injective
        (congrArg Subtype.val h)), fun z => by
      obtain ⟨x, hx⟩ := (chartFunctions A).commRingCatIsoToRingEquiv.surjective z.val
      have hz : (chartFunctions A).hom x = z.val := hx
      exact ⟨(⟨x, (chartFunctions_mem A x).mp (hz.symm ▸ z.property)⟩ :
        A.space.obj.plusSubring ⊤), Subtype.ext hz⟩⟩

theorem chartPlus_val (A : TateChart.{0}) (x : A.space.obj.plusSubring ⊤) :
    (chartPlus A x).val = (chartFunctions A).hom x.val := by rfl

/-- Pullback of integral functions along a map of Huber pairs. -/
theorem chartPlus_natural {A B : TateChart.{0}} (φ : Pair.Hom A.pair B.pair)
    (x : adicPlus.obj (op A.space)) :
    (chartPlus B (adicPlus.map (comapOfPair A.sheaf B.sheaf φ).op x)).val =
      φ.toRingHom (chartPlus A x).val :=
  (chartPlus_val B _).trans ((congrArg (chartFunctions B).hom
    (adicPlus_val (comapOfPair A.sheaf B.sheaf φ) x)).trans
      (ConcreteCategory.congr_hom (chartFunctions_naturality φ)
        (show A.space.obj.plusSubring ⊤ from x).val))

end Plus

section Generic

variable (p : ℕ) [Fact p.Prime] {B B' : Type} [CommRing B] [CommRing B']
  [IsAdicComplete (Ideal.span {(p : B)}) B] [IsAdicComplete (Ideal.span {(p : B')}) B']

/-- The plus ring of the generic fibre of an integrally closed ring `B` is `B`. -/
def closedPlus (hB : (p : B) ∈ B⁰) (hc : IsIntegrallyClosedIn B (GenericRing p B)) :
    B ≃+* (GenericRing.pair p B).plus :=
  RingEquiv.ofBijective ((algebraMap B (GenericRing p B)).codRestrict (GenericRing.pair p B).plus
      (GenericRing.map_mem p B))
    ⟨fun _ _ e => KummerTorus.away_injective (GenericRing p B) hB (congrArg Subtype.val e), fun x => by
      obtain ⟨y, hy⟩ := show x.val ∈ (algebraMap B (GenericRing p B)).range from
        pair_plus_eq p (B := B) ▸ x.property
      exact ⟨y, Subtype.ext hy⟩⟩

theorem closedPlus_val (hB : (p : B) ∈ B⁰) (hc : IsIntegrallyClosedIn B (GenericRing p B)) (x : B) :
    (closedPlus p hB hc x).val = algebraMap B (GenericRing p B) x := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 5.5. The integral functions on the generic
fibre of a `p`-complete ring `B` which is integrally closed in `B[1/p]` are the elements of `B`. -/
def integralFunctions (hB : (p : B) ∈ B⁰) (hN : IsStronglyNoetherian (GenericRing p B))
    (hc : IsIntegrallyClosedIn B (GenericRing p B)) :
    adicPlus.obj (op (integralChart p B hB hN).space) ≃+* B :=
  (chartPlus (integralChart p B hB hN)).trans (closedPlus p hB hc).symm

/-- After inverting `p` the identification is the identification of functions with the chart ring.
-/
theorem integralFunctions_val (hB : (p : B) ∈ B⁰) (hN : IsStronglyNoetherian (GenericRing p B))
    (hc : IsIntegrallyClosedIn B (GenericRing p B))
    (x : adicPlus.obj (op (integralChart p B hB hN).space)) :
    algebraMap B (GenericRing p B) (integralFunctions p hB hN hc x) =
      (chartPlus (integralChart p B hB hN) x).val :=
  congrArg Subtype.val ((closedPlus p hB hc).apply_symm_apply (chartPlus (integralChart p B hB hN) x))

/-- Pullback of integral functions along the map of generic fibres given by a map of integral models
is this map. -/
theorem integralFunctions_natural (hB : (p : B) ∈ B⁰) (hN : IsStronglyNoetherian (GenericRing p B))
    (hc : IsIntegrallyClosedIn B (GenericRing p B)) (hB' : (p : B') ∈ B'⁰)
    (hN' : IsStronglyNoetherian (GenericRing p B')) (hc' : IsIntegrallyClosedIn B' (GenericRing p B'))
    (u : B →+* B') (x : adicPlus.obj (op (integralChart p B hB hN).space)) :
    integralFunctions p hB' hN' hc' (adicPlus.map (comapOfPair (integralChart p B hB hN).sheaf
      (integralChart p B' hB' hN').sheaf (genericHom p u)).op x) =
        u (integralFunctions p hB hN hc x) := by
  apply KummerTorus.away_injective (GenericRing p B') hB'
  refine (integralFunctions_val p hB' hN' hc' _).trans ?_
  refine (chartPlus_natural (A := integralChart p B hB hN) (B := integralChart p B' hB' hN')
    (genericHom p u) x).trans ?_
  refine (congrArg (genericHom p u).toRingHom (integralFunctions_val p hB hN hc x).symm).trans ?_
  exact genericHom_apply p u _

end Generic

end Masullo.Foundations.PrismaticSite.LocalizedTower
