module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Taylor

/-! Complete III.4.3.5.1, p. 334. A Taylor map between bounded pairs preserves
the divided powers on the whole ideal once it does so on the defining relations. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Taylor
open NumberField IsDedekindDomain

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {V T : Type} [CommRing V] [CommRing T] [Algebra (𝓞 H) V] [Algebra (𝓞 H) T]
    {I : Ideal V} {J : Ideal T} (δ : RamifiedDividedPowers M I) (η : RamifiedDividedPowers M J)
    (b : V →ₐ[𝓞 H] T)

private def good : Ideal V where
  carrier := {x | x ∈ I ∧ b x ∈ J ∧ ∀ n, b (δ.dpow n x) = η.dpow n (b x)}
  zero_mem' := by
    refine ⟨I.zero_mem, (map_zero b).symm ▸ J.zero_mem, fun n ↦ ?_⟩
    rw [map_zero]
    rcases eq_or_ne n 0 with rfl | h
    · rw [δ.dpow_zero I.zero_mem, η.dpow_zero J.zero_mem, map_one]
    have hz : δ.dpow n 0 = 0 := by
      have e := δ.dpow_mul (a := 0) (n := n) I.zero_mem
      rwa [mul_zero, zero_pow h, zero_mul] at e
    have hz' : η.dpow n 0 = 0 := by
      have e := η.dpow_mul (a := 0) (n := n) J.zero_mem
      rwa [mul_zero, zero_pow h, zero_mul] at e
    rw [hz, hz', map_zero]
  add_mem' := by
    rintro x y ⟨hx, hx', ix⟩ ⟨hy, hy', iy⟩
    refine ⟨I.add_mem hx hy, by rw [map_add]; exact J.add_mem hx' hy', fun n ↦ ?_⟩
    simp only [δ.dpow_add hx hy, map_add, η.dpow_add hx' hy', map_sum, map_mul, b.commutes, ix, iy]
  smul_mem' := by
    rintro a x ⟨hx, hx', ih⟩
    rw [smul_eq_mul]
    refine ⟨I.mul_mem_left _ hx, by rw [map_mul]; exact J.mul_mem_left _ hx', fun n ↦ ?_⟩
    rw [δ.dpow_mul hx, map_mul, map_pow, ih, map_mul, η.dpow_mul hx']

private theorem good_dpow {x : V} (hx : x ∈ good δ η b) (n : ℕ) (hn : 1 ≤ n) :
    δ.dpow n x ∈ good δ η b := by
  obtain ⟨hx, hx', ih⟩ := hx
  refine ⟨δ.dpow_mem (Nat.ne_of_gt hn) hx, by rw [ih]; exact η.dpow_mem (Nat.ne_of_gt hn) hx',
    fun m ↦ ?_⟩
  rw [δ.dpow_comp hn hx, map_mul, b.commutes, ih, ih, η.dpow_comp hn hx']

variable {ι R : Type} [Finite ι] [CommRing R] [Algebra (𝓞 H) R] [Algebra.Smooth (𝓞 H) R]
    (u : ι → R)
local notation "S" => PowerSeries (𝓞 H)
local notation "PS" => MvPolynomial ι S
local notation "K" => RingHom.ker (presentationMap H u)
local notation "E" => adamsEnvelope M K
local notation "base" => algebraMap PS (E)

private theorem good_poly (hu : Function.Surjective (presentationMap H u)) (q : E →+* V)
    (hδ : Respects u δ q) (hη : Respects u η (b.toRingHom.comp q))
    {p : PS} (hp : p ∈ K) : q (base p) ∈ good δ η b := by
  have mem {A : Type} [CommRing A] [Algebra (𝓞 H) A] {L : Ideal A}
      (γ : RamifiedDividedPowers M L) (a : E →+* A) (ha : Respects u γ a) :
      a (base p) ∈ L := by
    have he := ha 1 p hp (base p) 0 (by
      rw [scalarFactorial_one, map_one, map_one, one_mul, pow_one, mul_zero, add_zero])
    by_contra hn
    exact hn ((he.trans (γ.dpow_null hn)).symm ▸ L.zero_mem)
  have h := mem δ q hδ
  have h' : b (q (base p)) ∈ J := mem η _ hη
  refine ⟨h, h', fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [δ.dpow_zero h, map_one, η.dpow_zero h']
  obtain ⟨w, w', _, hw⟩ := generator_relation (M := M) u hu p hp (n+1) (Nat.succ_pos _)
  exact (congrArg b (hδ _ p hp w w' hw).symm).trans (hη _ p hp w w' hw)

/-- A quotient whose augmentation has the expected polynomial kernel is generated
by its polynomial subring and the divided powers of this kernel. -/
theorem morphism (hu : Function.Surjective (presentationMap H u)) (q : E →+* V)
    (ho : Function.Surjective q) (hk : ∀ p, q (base p) ∈ I → p ∈ K)
    (h0 : q (algebraMap S _ PowerSeries.X) = 0)
    (hδ : Respects u δ q) (hη : Respects u η (b.toRingHom.comp q)) :
    δ.IsDPMorphism η b := by
  let G := good δ η b
  have add (x y : E) : q (x+y) = q x + q y := q.map_add' x y
  have hall (w : E) : ∃ p, q w - q (base p) ∈ G := by
    refine envelope_induction u hu (C := fun w ↦ ∃ p, q w - q (base p) ∈ G) ?_ ?_ ?_ ?_ ?_ w
    · intro z
      exact ⟨z, by rw [sub_self]; exact G.zero_mem⟩
    · intro n hn z hz v v' hv
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero, sub_zero, hδ _ z hz v v' hv]
      exact good_dpow δ η b (good_poly δ η b u hu q hδ hη hz) n hn
    · rintro x y ⟨p, hp⟩ ⟨r, hr⟩
      refine ⟨p + r, ?_⟩
      rw [add, map_add, add, add_sub_add_comm]
      exact G.add_mem hp hr
    · rintro x y ⟨p, hp⟩ ⟨r, hr⟩
      refine ⟨p * r, ?_⟩
      rw [map_mul, map_mul, map_mul, show q x * q y - q (base p) * q (base r) =
        (q x - q (base p)) * q y + q (base p) * (q y - q (base r)) by ring]
      exact G.add_mem (G.mul_mem_right _ hp) (G.mul_mem_left _ hr)
    · intro x y hx
      rw [add, map_mul, h0, zero_mul, add_zero]
      exact hx
  have hg (x) (hx : x ∈ I) : x ∈ G := by
    obtain ⟨w, rfl⟩ := ho x
    obtain ⟨p, hp⟩ := hall w
    have hm : q (base p) ∈ I := by simpa only [sub_sub_cancel] using I.sub_mem hx hp.1
    have hv := good_poly δ η b u hu q hδ hη (hk p hm)
    simpa only [sub_add_cancel] using G.add_mem hp hv
  exact ⟨Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (hg x hx).2.1, fun n x hx ↦ (hg x hx).2.2 n⟩

end Masullo.ADIII.LTCrystals.Taylor
