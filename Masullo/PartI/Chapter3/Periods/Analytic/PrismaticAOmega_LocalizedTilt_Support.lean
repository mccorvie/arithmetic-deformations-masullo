module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Witt

/-!
# The localized limit is nonzero on nonempty opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(v), p. 46, and Proposition 9.14,
pp. 77–80. Fix an étale chart `g : ℤ[T₁^±, …, T_d^±] ⟶ R`. The value of the completed limit of the
Kummer tower on a principal formal open of `𝒪_C ⊗ R` is the zero ring exactly on the empty open. The
prime `p` is not a unit in the value on any other principal open. Hence the tilt of `limitPresheaf`
is Mathlib's `PreTilt` on every nonempty principal open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower TauCeti
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "S₀" => 𝒪[Cyclo.C c] ⊗[ℤ] R
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))

/-- If a power of `f` is divisible by `p`, then the principal formal open `D(f)` is empty. -/
theorem principalOpen_eq_bot {S : Type} [CommRing S] {φ : 𝒪[c.C] →+* S} {f : S} (n : ℕ)
    (h : (p.val : S) ∣ f ^ n) : principalOpen φ f = ⊥ := by
  refine le_bot_iff.mp fun y hy => ?_
  have hn : IsTopologicallyNilpotent ((p.val : 𝒪[c.C]) : c.C) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (prime_norm c).2
  have hpy : (p.val : S) ∈ y.1.asIdeal := by
    have h' : φ (p.val : 𝒪[c.C]) ∈ y.1.asIdeal := y.2 _ hn
    rwa [map_natCast] at h'
  exact hy (y.1.isPrime.mem_of_pow_mem n (Ideal.mem_of_dvd _ h hpy))

/-- The localized limit at `f` is zero only if a power of `f` is divisible by `p`. -/
theorem power_dvd_of_subsingleton (hg : g.Etale) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)
    (h : Subsingleton (LocalLimit c d g f)) : ∃ n : ℕ, (q : S₀) ∣ f ^ n := by
  have h₁ : (q : LocalStage c d g f 0) ^ 1 ∣ 1 :=
    local_into_dvd c d g f hg 0 1 1 (dvd_of_eq (Subsingleton.elim _ _))
  have h₂ : (q : AwayRing q (stageMapS c d g 0 f)) ^ 1 ∣ toAway q (stageMapS c d g 0 f) 1 := by
    rw [map_one]; exact h₁
  obtain ⟨n, hn⟩ := (toAway_dvd_iff _ 1 _).mp h₂
  rw [mul_one, pow_one] at hn
  have h₃ := map_dvd (groundEquiv c d g) hn
  have e : stageMapS c d g 0 f = groundMap c d g f := by
    rw [stageMapS, step_id]; rfl
  rw [map_natCast, map_pow, e, groundEquiv_groundMap, ← map_pow] at h₃
  refine ⟨n, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [← completionMod_of q S₀ (f ^ n),
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h₃), map_zero]

/-- Paper: BMS Proposition 9.14, pp. 77–80. The completed limit of the Kummer tower is nonzero on
every nonempty principal formal open, and zero on the empty one. -/
theorem limit_nontrivial_iff (hg : g.Etale) (b : BasisOpens 𝓑) :
    Nontrivial (OpenRing c (limitMapS c d g) b) ↔ b.open ≠ ⊥ := by
  constructor
  · intro h e
    exact not_subsingleton _ (openRing_empty c (limitMapS c d g) e)
  · intro h
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    obtain ⟨n, hd⟩ := power_dvd_of_subsingleton c d g hg (equation c b) hn
    exact h ((equation_open c b).symm.trans (principalOpen_eq_bot c n hd))

/-- The prime `p` is not a unit on any nonempty principal formal open. This is the hypothesis of
Mathlib's `PreTilt`. -/
theorem limit_nonunit_iff (hg : g.Etale) (b : BasisOpens 𝓑) :
    ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) ↔ b.open ≠ ⊥ := by
  rw [← limit_nontrivial_iff c d g hg b]
  constructor
  · intro h
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h (isUnit_of_subsingleton _)
  · exact fun h hu => not_subsingleton _ (subsingleton_of_unit (p := q) hu)

/-- Paper: BMS Definition 5.4(v), p. 46. On a nonempty principal formal open the tilted presheaf is
Mathlib's tilt of the completed limit. -/
def tiltNonempty (hg : g.Etale) (b : BasisOpens 𝓑) (h : b.open ≠ ⊥) :
    letI : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) :=
      ⟨(limit_nonunit_iff c d g hg b).mpr h⟩
    (tiltPresheaf c d g).obj (op b) ≃+* PreTilt (OpenRing c (limitMapS c d g) b) q :=
  letI : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) :=
    ⟨(limit_nonunit_iff c d g hg b).mpr h⟩
  tiltEquiv q (OpenRing c (limitMapS c d g) b)

/-- The identification with Mathlib's tilt on nonempty opens is compatible with restriction. -/
theorem tiltNonempty_restrict (hg : g.Etale) {b V : BasisOpens 𝓑} (i : V.open ≤ b.open)
    (hb : b.open ≠ ⊥) (hV : V.open ≠ ⊥) (x : (tiltPresheaf c d g).obj (op b)) :
    letI : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) :=
      ⟨(limit_nonunit_iff c d g hg b).mpr hb⟩
    letI : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) V) :=
      ⟨(limit_nonunit_iff c d g hg V).mpr hV⟩
    tiltNonempty c d g hg V hV (((tiltPresheaf c d g).map (basisHom i).op).hom x) =
      PreTilt.map q (openRestrict c (limitMapS c d g) i) (tiltNonempty c d g hg b hb x) := by
  let : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) :=
    ⟨(limit_nonunit_iff c d g hg b).mpr hb⟩
  let : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) V) :=
    ⟨(limit_nonunit_iff c d g hg V).mpr hV⟩
  exact tiltEquiv_map (openRestrict c (limitMapS c d g) i) x

/-- The values of the tilt and of `𝔸_inf` are nonzero on every nonempty principal formal open. -/
theorem tilt_nontrivial (hg : g.Etale) (b : BasisOpens 𝓑) (h : b.open ≠ ⊥) :
    Nontrivial ((tiltPresheaf c d g).obj (op b)) ∧
      Nontrivial ((ainfPresheaf c d g).obj (op b)) := by
  let : Fact ¬IsUnit (p.val : OpenRing c (limitMapS c d g) b) :=
    ⟨(limit_nonunit_iff c d g hg b).mpr h⟩
  have : Nontrivial (PreTilt (OpenRing c (limitMapS c d g) b) q) :=
    CharP.nontrivial_of_char_ne_one (v := q) hp.out.ne_one
  have h₁ : Nontrivial ((tiltPresheaf c d g).obj (op b)) :=
    (tiltNonempty c d g hg b h).toEquiv.nontrivial
  exact ⟨h₁, inferInstanceAs (Nontrivial (WittVector q ((tiltPresheaf c d g).obj (op b))))⟩

end Masullo.Foundations.PrismaticSite.LocalizedTower
