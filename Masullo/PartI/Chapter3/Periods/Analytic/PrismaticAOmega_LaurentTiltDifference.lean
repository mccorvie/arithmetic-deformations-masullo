module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry_Laurent
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Algebra
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Laurent differences on the completed tilted plus rings

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS, Lemma 5.6.
On the characteristic p Laurent overlap, reduce modulo a pseudouniformizer.
At each step split the scalar into two topologically nilpotent factors.
One gives the difference modulo the pseudouniformizer and the other keeps
the new error divisible by a topologically nilpotent base scalar.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open TauCeti Huber UniformSpace
open scoped Classical

section Lifting

variable {L R H : Type*} [CommRing L] [CommRing R] [CommRing H]

private theorem sumCoordinates (s : L) (t : R)
    [IsAdicComplete (Ideal.span {s}) L] [IsAdicComplete (Ideal.span {t}) R]
    (w : ℕ → L × R) :
    ∃ a, ∀ n, ∃ v : L × R, a =
      ∑ i ∈ Finset.range n, (s, t) ^ i * w i + (s, t) ^ n * v := by
  obtain ⟨a, ha⟩ := complete_sum s fun i => (w i).1
  obtain ⟨b, hb⟩ := complete_sum t fun i => (w i).2
  refine ⟨(a, b), fun n => ?_⟩
  obtain ⟨x, hx⟩ := ha n
  obtain ⟨y, hy⟩ := hb n
  refine ⟨(x, y), Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add, Prod.fst_sum]
    exact hx
  · rw [Prod.snd_add, Prod.snd_sum]
    exact hy

/-- Sum corrections on both sides using the two preimages of the same scalar. -/
private theorem liftAlongScalar (l : L →+* H) (r : R →+* H)
    (s : L) (t : R) (e : H) (hl : l s = e) (hr : r t = e)
    [IsAdicComplete (Ideal.span {s}) L] [IsAdicComplete (Ideal.span {t}) R]
    [IsAdicComplete (Ideal.span {e}) H] (Z : H → Prop)
    (step : ∀ z, Z z → ∃ a b w, Z w ∧ z = l a - r b + e * w)
    (z : H) (hz : Z z) : ∃ a b, z = l a - r b := by
  let d := (l.comp (RingHom.fst L R)).toAddMonoidHom -
    (r.comp (RingHom.snd L R)).toAddMonoidHom
  have hd (x : L × R) : d ((s, t) * x) = e * d x := by
    change l (s * x.1) - r (t * x.2) = e * (l x.1 - r x.2)
    rw [map_mul, map_mul, hl, hr, mul_sub]
  obtain ⟨a, ha⟩ := sum_approximation d (AddMonoidHom.mulLeft (s, t))
    (AddMonoidHom.mulLeft e) (AddMonoidHom.id H) hd Z (by
      intro y hy
      obtain ⟨u, v, w, hw, h⟩ := step y hy
      exact ⟨(u, v), w, hw, h⟩) (by
      simp only [AddMonoidHom.coe_mulLeft, mul_left_iterate]
      exact sumCoordinates s t) (by
      simp only [AddMonoidHom.coe_mulLeft, mul_left_iterate]
      exact complete_separated e) z hz
  exact ⟨a.1, a.2, ha.symm⟩

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

private theorem splitScalar (B : Subring A) (p : ℕ) [hp : Fact p.Prime] [PerfectRing B p]
    (u : B) (hu : IsTopologicallyNilpotent (u : A)) :
    ∃ c v : B, IsTopologicallyNilpotent (c : A) ∧ IsTopologicallyNilpotent (v : A) ∧
      u = c * v := by
  obtain ⟨v, hv⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective u
  have hn : IsTopologicallyNilpotent (v : A) := by
    rw [← hv, Subring.coe_pow, isTopologicallyNilpotent_pow_iff hp.out.ne_zero] at hu
    exact hu
  refine ⟨v ^ (p - 1), v, ?_, hn, ?_⟩
  · rw [Subring.coe_pow]
    exact hn.pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  · rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    exact hv.symm

private theorem liftTiltResidue (B : Subring A) (p : ℕ) [Fact p.Prime] [PerfectRing B p]
    (f : B →+* L) (g : B →+* R) (l : L →+* H) (r : R →+* H) (δ : B →+* H)
    (hl : ∀ x, l (f x) = δ x) (hr : ∀ x, r (g x) = δ x) (π : B)
    [IsAdicComplete (Ideal.span {f π}) L] [IsAdicComplete (Ideal.span {g π}) R]
    [IsAdicComplete (Ideal.span {δ π}) H]
    (test : ∀ v : B, IsTopologicallyNilpotent (v : A) → ∀ z : H,
      ∃ a b, Ideal.Quotient.mk (Ideal.span {δ π}) (δ v * z) =
        Ideal.Quotient.mk (Ideal.span {δ π}) (l a - r b))
    (u : B) (hu : IsTopologicallyNilpotent (u : A)) (z : H) :
    ∃ a b, δ u * z = l a - r b := by
  -- Dividing the error by δ π must leave a topologically nilpotent factor.
  refine liftAlongScalar l r (f π) (g π) (δ π) (hl π) (hr π)
    (fun t => ∃ x : B, IsTopologicallyNilpotent (x : A) ∧ δ x ∣ t) ?_ _ ⟨u, hu, z, rfl⟩
  rintro _ ⟨x, hx, y, rfl⟩
  obtain ⟨c, v, hc, hv, rfl⟩ := splitScalar B p x hx
  obtain ⟨a, b, hab⟩ := test v hv y
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab
  obtain ⟨w, hw⟩ := hab
  have he : δ v * y = l a - r b + δ π * w := by rw [← hw, add_sub_cancel]
  refine ⟨f c * a, g c * b, δ c * w, ⟨c, hc, w, rfl⟩, ?_⟩
  rw [map_mul, mul_assoc, he, mul_add, mul_sub, map_mul, map_mul, hl, hr,
    mul_left_comm (δ c) (δ π)]

end Lifting

section Localization

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (Q : Pair A)

private theorem idealInPlus (j : P.ringOfDefinition) (hj : j ∈ P.idealOfDefinition) :
    (j : A) ∈ Q.plus :=
  Q.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hj)

private theorem completePlus (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hp0 : (p : A) = 0)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (d : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    let V := P.completedPlusSubring Q.plus T s S d
    ∀ a : V, IsPseudoUniformizer (a : Completion S) → IsAdicComplete (Ideal.span {a}) V := by
  let _ := P.locUniformSpace T s S d
  have _ := P.isUniformAddGroup_locUniformSpace T s S d
  have _ := P.isTopologicalRing_locUniformSpace T s S d
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  have := P.isPerfectoidTateRing_completion_locTopology T s S d hp0
  have := Perfectoid.IsPerfectoidTateRing.isUniform p (R := Completion S)
  have h := P.isRingOfIntegralElements_completedPlusSubring Q.plus (idealInPlus P Q)
    Q.isRingOfIntegralElements.isPowerBounded_of_mem T s S d
  exact h.isAdicComplete_span_singleton

end Localization

section Laurent

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (Q : Pair A) (h : A)
  (L R H : Type*) [CommRing L] [Algebra A L] [IsLocalization.Away (1 : A) L]
  [CommRing R] [Algebra A R] [IsLocalization.Away h R]
  [CommRing H] [Algebra A H] [IsLocalization.Away h H]

local notation "Tl" => (Singleton.singleton h : Finset A)
local notation "Tr" => ({1} : Finset A)
local notation "T" => ({1, h * h} : Finset A)

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via BMS, Lemma 5.6.
On a perfect complete Tate pair in characteristic p, every topologically
nilpotent base scalar kills the cokernel of the Laurent difference on plus
rings. The four maps are specified by their values in the ambient completions. -/
theorem laurentTiltDifference (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hp0 : (p : A) = 0)
    (d : P.HasDenominatorPower Tl 1 L) (e : P.HasDenominatorPower Tr h R)
    (w : P.HasDenominatorPower T h H) :
    letI := P.locUniformSpace Tl 1 L d
    letI := P.isUniformAddGroup_locUniformSpace Tl 1 L d
    letI := P.isTopologicalRing_locUniformSpace Tl 1 L d
    letI := P.locUniformSpace Tr h R e
    letI := P.isUniformAddGroup_locUniformSpace Tr h R e
    letI := P.isTopologicalRing_locUniformSpace Tr h R e
    letI := P.locUniformSpace T h H w
    letI := P.isUniformAddGroup_locUniformSpace T h H w
    letI := P.isTopologicalRing_locUniformSpace T h H w
    let V := P.completedPlusSubring Q.plus Tl 1 L d
    let U := P.completedPlusSubring Q.plus Tr h R e
    let W := P.completedPlusSubring Q.plus T h H w
    let left := P.restrictionRingHom Tl 1 L d T h H w h (one_mul h).symm (by simp)
    let right := P.restrictionRingHom Tr h R e T h H w 1 (mul_one h).symm (by simp)
    ∀ (f : Q.plus →+* V) (g : Q.plus →+* U) (l : V →+* W) (r : U →+* W),
      (∀ x, (f x : Completion L) = P.toCompletionLoc Tl 1 L d x) →
      (∀ x, (g x : Completion R) = P.toCompletionLoc Tr h R e x) →
      W.subtype.comp l = left.comp V.subtype →
      W.subtype.comp r = right.comp U.subtype →
      ∀ u : Q.plus, IsTopologicallyNilpotent (u : A) → ∀ z : W,
        ∃ a b, l (f u) * z = l a - r b := by
  let _ := P.locUniformSpace Tl 1 L d
  have _ := P.isUniformAddGroup_locUniformSpace Tl 1 L d
  have _ := P.isTopologicalRing_locUniformSpace Tl 1 L d
  let _ := P.locUniformSpace Tr h R e
  have _ := P.isUniformAddGroup_locUniformSpace Tr h R e
  have _ := P.isTopologicalRing_locUniformSpace Tr h R e
  let _ := P.locUniformSpace T h H w
  have _ := P.isUniformAddGroup_locUniformSpace T h H w
  have _ := P.isTopologicalRing_locUniformSpace T h H w
  intro V U W left right f g l r hf hg hl hr
  let δ := l.comp f
  have hδ (x : Q.plus) : (δ x : Completion H) = P.toCompletionLoc T h H w x := by
    have hx : (δ x : Completion H) = left (f x) := DFunLike.congr_fun hl (f x)
    rw [hx, hf]
    exact DFunLike.congr_fun (P.restrictionRingHom_comp_toCompletionLoc Tl 1 L d T h H w h
      (one_mul h).symm (by simp)) x.val
  have comm (x : Q.plus) : r (g x) = δ x := by
    apply Subtype.ext
    have hx : (r (g x) : Completion H) = right (g x) := DFunLike.congr_fun hr (g x)
    rw [hx, hg, hδ]
    exact DFunLike.congr_fun (P.restrictionRingHom_comp_toCompletionLoc Tr h R e T h H w 1
      (mul_one h).symm (by simp)) x.val
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let π : Q.plus := ⟨ϖ, Q.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    hϖ.isTopologicallyNilpotent⟩
  have := completePlus P Q p hp0 Tl 1 L d (f π) (by
    rw [hf]
    exact hϖ.map (P.continuous_toCompletionLoc Tl 1 L d))
  have := completePlus P Q p hp0 Tr h R e (g π) (by
    rw [hg]
    exact hϖ.map (P.continuous_toCompletionLoc Tr h R e))
  have hw : IsPseudoUniformizer (δ π : Completion H) := by
    rw [hδ]
    exact hϖ.map (P.continuous_toCompletionLoc T h H w)
  have := completePlus P Q p hp0 T h H w (δ π) hw
  refine liftTiltResidue Q.plus p f g l r δ (fun _ => rfl) comm π ?_
  let σ := Ideal.Quotient.mk (Ideal.span {δ π})
  have hs : IsLocallyConstant σ := isLocallyConstant_of_ker_eq_span (ϖ := hw.isUnit.unit)
    (P.isOpen_completedPlusSubring Q.plus (idealInPlus P Q) T h H w) (δ π).property Ideal.mk_ker
  -- The restrictions supplied by laurentModel agree on the nose with l and r.
  obtain ⟨l₀, r₀, hl₀, hr₀, split⟩ := laurentModel P Q.plus h L R H p hp0 (idealInPlus P Q)
    Q.isRingOfIntegralElements.isPowerBounded_of_mem d e w (D := W ⧸ Ideal.span {δ π})
  have el : l₀ = l := RingHom.ext fun a => Subtype.ext (DFunLike.congr_fun (hl₀.trans hl.symm) a)
  have er : r₀ = r := RingHom.ext fun b => Subtype.ext (DFunLike.congr_fun (hr₀.trans hr.symm) b)
  subst l₀ r₀
  intro v hv
  apply split σ hs (δ v)
  rw [hδ]
  exact hv.map (P.continuous_toCompletionLoc T h H w)

end Laurent

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
