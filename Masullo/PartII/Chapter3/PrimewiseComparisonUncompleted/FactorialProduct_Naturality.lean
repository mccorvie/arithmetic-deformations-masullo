module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Marked

/-!
# Naturality of the factorial-site algebra comparison

Paper: Complete II.3.7.1.1–2, pp. 201–203. The map is determined
on the dense image of each factorial ring. On that image its
naturality is exactly naturality of the site comparison.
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

local notation "T₀" => M.test ⋙ PrismTest.rings (J.structureMap f) J.normalization p
local notation "V(" i ")" => PrismTest.ring (Functor.obj M.test i)
local notation "target(" i ")" => RingHom.comp (algebraMap B V(i)) α
local notation "support(" i ")" => Ideal.map target(i) base


variable [Smooth f]
local notation "φ(" i ")" => markedEquiv f N k p J M i
local notation "C" => completedRings f N k p J

theorem markedEquiv_naturality_unit {i j : L} (g : i ⟶ j) (x : Y(i)) :
    φ(j) (ι(j) (((R).map g).hom x)) = ((T₀).map g).hom (φ(i) (ι(i) x)) := by
  let u := (underlying f N k).hom
  let v := jointMap f N k p J M
  have hu : (u.app j).hom (((R).map g).hom x) =
      (((D) ⋙ lim).map g).hom ((u.app i).hom x) :=
    ConcreteCategory.congr_hom (u.naturality g) x
  have hv : (v.app j).hom (ULift.up ((((D) ⋙ lim).map g).hom ((u.app i).hom x))) =
      ((markedModules f N k p J M).map g).hom ((v.app i).hom (ULift.up ((u.app i).hom x))) :=
    ConcreteCategory.congr_hom (v.naturality g) (ULift.up ((u.app i).hom x))
  have hw := (congrArg (v.app j).hom (congrArg ULift.up hu)).trans hv
  have he := (markedEquiv_unit f N k p J M j (((R).map g).hom x)).symm.trans hw
  exact congrArg ULift.down (he.trans
    (congrArg ((markedModules f N k p J M).map g).hom (markedEquiv_unit f N k p J M i x)))

theorem markedEquiv_naturality {i j : L} (g : i ⟶ j) (x : Z(i)) :
    φ(j) (ringTransition f N k p g x) = ((T₀).map g).hom (φ(i) x) := by
  have := marked_complete f N k p J M j
  let m := φ(j).toRingHom.comp (ι(j).comp ((R).map g).hom.toRingHom)
  have hm : joint(i).map m ≤ support(j) := by
    unfold m
    rw [← Ideal.map_map, ring_image, ← base_image, Ideal.map_map, markedEquiv_base]
  have e : φ(j).toRingHom.comp (ringTransition f N k p g) =
      ((T₀).map g).hom.toRingHom.comp φ(i).toRingHom := by
    refine ring_ext f N k p i hm _ _ ?_ ?_
    · rw [RingHom.comp_assoc, ringTransition_unit]
    · exact RingHom.ext fun y => (markedEquiv_naturality_unit f N k p J M g y).symm
  exact RingHom.congr_fun e x

private def markedComponent (i : L) : (C).obj i ≅ (T₀).obj i where
  hom := CommAlgCat.ofHom (markedAlgEquiv f N k p J M i).toAlgHom
  inv := CommAlgCat.ofHom (markedAlgEquiv f N k p J M i).symm.toAlgHom
  hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (markedAlgEquiv f N k p J M i).symm_apply_apply x)
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (markedAlgEquiv f N k p J M i).apply_symm_apply x)

/-- Identification with the marked-prism diagram by maps over B, including all
changes of chart and all simplex operators. -/
def markedIso : C ≅ T₀ :=
  NatIso.ofComponents (markedComponent f N k p J M)
    (fun g => by
      apply CommAlgCat.hom_ext
      refine AlgHom.ext fun x => ?_
      exact (markedAlgEquiv_apply f N k p J M _ (ringTransition f N k p g x)).trans
        ((markedEquiv_naturality f N k p J M g x).trans
          (congrArg ((T₀).map g).hom (markedAlgEquiv_apply f N k p J M _ x).symm)))

theorem markedIso_unit (i : L) (x : Y(i)) :
    ((jointMap f N k p J M).app i).hom
      (ULift.up (((underlying f N k).hom.app i).hom x)) =
      ULift.up (((markedIso f N k p J M).hom.app i).hom (ι(i) x)) :=
  (markedEquiv_unit f N k p J M i x).trans
    (congrArg ULift.up (markedAlgEquiv_apply f N k p J M i (ι(i) x)).symm)

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
