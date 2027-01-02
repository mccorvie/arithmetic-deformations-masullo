module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTower_Step
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreTower_Limit

/-!
# The polynomial tower for André flatness

Auxiliary algebra for Complete I.3.5.3.1, pp. 102–103 and BS §§7, 10.

Start with a polynomial ring over `A`, a regular parameter `t` and a monic
polynomial of positive degree. At step `n` adjoin `U` with `t^(p^n) U = gₙ`
and take `gₙ₊₁ = U^p + bₙ`. The parameter stays regular and the special
fiber of the colimit is faithfully flat over `A/(t)`.

The presentation maps allow any implementation of these quotients. For the
literal polynomial ring and quotient take the identity and the quotient maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre

open Ideal Polynomial

variable (p : ℕ) [Fact p.Prime]

section

variable {D E : Type} [CommRing D] [CommRing E]

private theorem powerStage (a g b : D) (c h : E) (n : ℕ) (π : D[X] →+* E)
    (hs : Function.Surjective π) (hk : RingHom.ker π = span {C a ^ (p ^ n) * X - C g})
    (hc : π (C a) = c) (hh : π (X ^ p + C b) = h) :
    c ∣ π (C g) ∧ IsRegular (Ideal.Quotient.mk (span {c}) h) ∧
      ∃ v : (D ⧸ span {a, g}) →+* E ⧸ span {c, h}, v.FaithfullyFlat ∧
        ∀ x, v (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (π (C x)) := by
  subst c h
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine ⟨?_, stepPower p a g b hp π hs hk⟩
  have hz : C a ^ (p ^ n) * X - C g ∈ RingHom.ker π := by
    rw [hk]
    exact subset_span (Set.mem_singleton _)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_pow] at hz
  rw [← hz]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne') _

end

variable {A : Type} [CommRing A] {D : ℕ → Type} [∀ n, CommRing (D n)]
  (t : A) (f : A[X]) (a g b : (n : ℕ) → D n)
  (j : A[X] →+* D 0) (π : (n : ℕ) → (D n)[X] →+* D (n + 1))

local notation "s" => (fun n ↦ RingHom.comp (π n) C)
local notation "ι" => DirectLimit.Ring.of D (along s)
local notation "L" => DirectLimit D (along s)

/-- For every tower with the indicated polynomial presentations, the image of
`t` in the colimit is regular. The map from `A/(t)` on the special fiber is
faithfully flat, with its action on representatives given by the initial inclusion.
The degree hypothesis only needs to be checked over a nonzero base. -/
theorem andreTower (ht : IsRegular t) (hm : f.Monic) (hd : Nontrivial A → 0 < f.natDegree)
    (hj : Function.Bijective j) (ha0 : j (C t) = a 0) (hg0 : j f = g 0)
    (hs : ∀ n, Function.Surjective (π n))
    (hk : ∀ n, RingHom.ker (π n) = span {C (a n) ^ (p ^ n) * X - C (g n)})
    (ha : ∀ n, π n (C (a n)) = a (n + 1))
    (hg : ∀ n, π n (X ^ p + C (b n)) = g (n + 1)) :
    IsRegular (ι 0 (j (C t))) ∧
      ∃ w : (A ⧸ span {t}) →+* L ⧸ span {ι 0 (j (C t))}, w.FaithfullyFlat ∧
        ∀ x, w (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ι 0 (j (C x))) := by
  have h0 := initialMonic t ht j hj hm hd
  rw [ha0, hg0] at h0
  obtain ⟨hr0, hr1, u, hu, he⟩ := h0
  have step (n : ℕ) := powerStage p (a n) (g n) (b n) _ _ n (π n) (hs n) (hk n) (ha n) (hg n)
  have hreg (n : ℕ) : IsRegular (a n) ∧ IsRegular (Ideal.Quotient.mk (span {a n}) (g n)) := by
    induction n with
    | zero => exact ⟨hr0, hr1⟩
    | succ n ih =>
      have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
      refine ⟨?_, (step n).2.1⟩
      rw [← ha n]
      exact stepRegular ih.1 ih.2 hp (π n) (hs n) (hk n)
  choose v hv hcomp using fun n ↦ (step n).2.2
  obtain ⟨hr, w, hw, hwc⟩ := sequentialLimit s a g v u ha (fun n ↦ (step n).1)
    (fun n ↦ (hreg n).1) hu hcomp hv
  rw [ha0]
  exact ⟨hr, w, hw, fun x ↦ hwc _ _ (he x)⟩

end Masullo.Foundations.PrismaticSite.AOmega.Andre
