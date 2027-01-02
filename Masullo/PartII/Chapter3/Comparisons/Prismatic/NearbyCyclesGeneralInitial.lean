module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Points
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLift
public import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-!
# The initial pointed test of a perfect prism residue

Complete II.3.8.4.1, p. 211. The test supplied by a perfect marked
prism with bijective marking is initial among *all* pointed tests.
The assertions apply also when the quotient is trivial.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} {Q : CommAlgCat.{u} P.obj.carrier} (Z : RelativeMark p R Q)

section Marks

variable {D : CommAlgCat.{u} P.obj.carrier} (W : RelativeMark p R D)

local notation "I₀" => Ideal.map (algebraMap A D) J
local notation "L₀" => Ideal.span {(p.val : D)} ⊔ I₀

include W in
private theorem joint_complete (o : P.obj.prism.Orientation) :
    IsAdicComplete (L₀) D := by
  let := W.delta
  have h : W.prism.ideal = Ideal.span {algebraMap A D o.gen} := by
    rw [W.ideal_eq, o.ideal_eq, Ideal.map_span, Set.image_singleton]
  rw [← W.ideal_eq]
  exact boundedPrism_complete W.prism W.bounded ⟨_, h⟩

include W in
private theorem quotient_complete :
    IsAdicComplete (Ideal.span {(p.val : D ⧸ I₀)}) (D ⧸ I₀) := by
  let := W.delta
  rw [← W.ideal_eq]
  exact residue_complete W.prism W.bounded

/-- A perfect source and a bijective marking determine a unique
lift of every other marking on the same affine. -/
theorem perfectMark_lift (o : P.obj.prism.Orientation)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val Q)
    (hm : Function.Bijective Z.mark) :
    ∃! g : Q →+* D, ∀ r : R, ∀ y : Q, Z.mark r = Ideal.Quotient.mk _ y →
      W.mark r = Ideal.Quotient.mk (I₀) (g y) := by
  let := Z.delta
  have := joint_complete W o
  have := quotient_complete W
  let i := RingEquiv.ofBijective Z.mark hm
  let q := Ideal.Quotient.mk (Ideal.map (algebraMap A Q) J)
  let f := W.mark.comp (i.symm.toRingHom.comp q)
  obtain ⟨g, hg, hu⟩ := perfectResidue_lift hz f
  refine ⟨g, fun r y hy => ?_, fun k hk => hu k (RingHom.ext fun y => ?_)⟩
  · have h : W.mark r = f y := congrArg W.mark (i.eq_symm_apply.mpr hy)
    exact h.trans (RingHom.congr_fun hg y).symm
  · exact (hk (i.symm (q y)) y (i.apply_symm_apply _)).symm

/-- A lift of the marking respects the given base ring and the δ-structures. -/
theorem perfectMark_over (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val Q)
    (g : Q →+* D) (hg : ∀ r : R, ∀ y : Q, Z.mark r = Ideal.Quotient.mk _ y →
      W.mark r = Ideal.Quotient.mk (I₀) (g y)) :
    (∀ t, g (algebraMap A Q t) = algebraMap A D t) ∧
      ∀ y, g (Z.delta.delta y) = W.delta.delta (g y) := by
  let := Z.delta
  let := W.delta
  have := joint_complete W o
  have := quotient_complete W
  have h : (p.val : D) ∈ (L₀) :=
    (le_sup_left : Ideal.span {(p.val : D)} ≤ (L₀)) (Ideal.mem_span_singleton_self _)
  refine ⟨?_, (perfectHom_delta h hz g).map_delta⟩
  have H : g.comp (algebraMap A Q) = algebraMap A D :=
    (perfectResidue_lift hp (I := I₀) ((Ideal.Quotient.mk (I₀)).comp (algebraMap A D))).unique
      (RingHom.ext fun t => (hg _ _ (Z.over_base t)).symm.trans (W.over_base t)) rfl
  exact RingHom.congr_fun H

end Marks

section Pointed

variable (P) in
/-- The object of the pointed site defined by the given marking. -/
@[expose] def markedPoint : Pointed P R :=
  AsSmall.up.{u, u + 1, u + 1}.obj
    ((points P (target P R)).elementsMk (testOf P Z) (pointOf P Z))

private theorem markedPoint_unique (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val Q)
    (hm : Function.Bijective Z.mark) (c : Pointed P R) :
    ∃! _ : markedPoint P Z ⟶ c, True := by
  let U := (ULift.down c).obj
  let x : testPoint P (target P R) U := (ULift.down c).val
  let W := BoundedPoints.markOf P x
  obtain ⟨g, hg, hu⟩ := perfectMark_lift Z W o hz hm
  obtain ⟨hb, hd⟩ := perfectMark_over Z W o hp hz g hg
  let a : testOf P Z ⟶ U := homOf P Z g hb hd
  have ha : (points P (target P R)).map a (pointOf P Z) = x :=
    BoundedPoints.homOf_point P Z g hb hd x hg
  refine ⟨ULift.up (Functor.Elements.homMk a ha), trivial, fun k _ => ?_⟩
  let b : testOf P Z ⟶ U := (ULift.down k).hom
  have e : (points P (target P R)).map b (pointOf P Z) = x := (ULift.down k).map_val
  have he : (show Q →+* alg P U from b.right.hom.toRingHom) = g := by
    apply hu
    intro r y hy
    exact (congrArg (fun v => BoundedPoints.markHom P R v r) e.symm).trans
      (BoundedPoints.markHom_map P b _ r y (BoundedPoints.markHom_pointOf P Z hy))
  exact ULift.ext (Functor.Elements.hom_ext (test_hom_ext P Z fun y => RingHom.congr_fun he y))

/-- Paper: Complete II.3.8.4.1, p. 211. On the residue affine of a
perfect prism, the prism itself represents the initial pointed test. -/
theorem markedPoint_initial (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val Q)
    (hm : Function.Bijective Z.mark) :
    Nonempty (IsInitial (markedPoint P Z)) :=
  ⟨IsInitial.ofUniqueHom (fun c => (markedPoint_unique Z o hp hz hm c).choose)
    (fun c f => (markedPoint_unique Z o hp hz hm c).choose_spec.2 f trivial)⟩

end Pointed

end Masullo.Foundations.PrismaticSite.NearbyAssembly
