module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Series

import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# Reduction of the completed base change

The reduction of the integral coefficients is obtained from the actual
pushout of complete rings. Only the target of the expansion needs to be
known regular in advance.
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

namespace FrameLift

section

variable {k R V S : Type} [CommRing k] [CommRing R] [CommRing V] [CommRing S]
  (p : ℕ) (ξ : k) (θ : k →+* V) (sur : Function.Surjective θ)
  (ker : RingHom.ker θ = span {ξ}) (u : V →+* S) (v : R →+* S)
  (s : Square p (algebraMap ℤ V) (algebraMap ℤ R) u v)
local notation "I" => span {(p : k),ξ}
local notation "B" => k ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap k B) I) B
local notation "j" => functionsIn I R
local notation "J" => Ideal.map (algebraMap k M) I
local notation "π" => Ideal.Quotient.mk J
local notation "K" => span {(p : S)^1}
local notation "ρ" => Ideal.Quotient.mk K


theorem reduction_ext {D : Type} [CommRing D] (fg : (I).FG) (f g : M →+* D)
    (hf : J ≤ RingHom.ker f) (hg : J ≤ RingHom.ker g)
    (ha : ∀ a, f (algebraMap k M a) = g (algebraMap k M a))
    (hb : ∀ x, f (j x) = g (j x)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨y,hy⟩ := dense I R fg x
  rw [Ideal.smul_top_eq_map] at hy
  have h₁ := RingHom.mem_ker.mp (hf hy)
  have h₂ := RingHom.mem_ker.mp (hg hy)
  rw [map_sub,sub_eq_zero] at h₁ h₂
  rw [h₁,h₂]
  refine tensor_ind I (P := fun a => f a = g a) ?_ ?_ y
  · intro a b ha hb
    rw [map_add,ha,hb,map_add]
  · intro a b
    rw [map_mul,ha,hb,map_mul]

include ker in
private theorem forth :
    ∃ r : M →+* S ⧸ K, J ≤ RingHom.ker r ∧
      (∀ a, r (algebraMap k M a) = ρ (u (θ a))) ∧ ∀ x, r (j x) = ρ (v x) := by
  have hξ : θ ξ = 0 := RingHom.mem_ker.mp (ker.symm ▸ mem_span_singleton_self ξ)
  have hp : (p : S ⧸ K) = 0 := by
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact mem_span_singleton_self _
  let z := (ρ).comp (u.comp θ)
  let := z.toAlgebra
  have hz : Ideal.map z I = ⊥ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, hp]
    simp only [z, RingHom.comp_apply,hξ,map_zero,Set.insert_eq_of_mem (Set.mem_singleton _)]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hc : IsAdicComplete I (S ⧸ K) := by
    apply (IsAdicComplete.map_algebraMap_iff (S := S ⧸ K) I _).mp
    change IsAdicComplete (Ideal.map z I) _
    rw [hz]
    exact isAdicComplete_of_pow_smul_eq_bot (k := 1) (by rw [pow_one (⊥ : Ideal (S ⧸ K)), Submodule.bot_smul])
  obtain ⟨r,hr⟩ := extend I ((ρ).comp v)
  have hr₀ (a : k) : r (algebraMap k M a) = ρ (u (θ a)) := r.commutes a
  refine ⟨r.toRingHom,?_,hr₀,hr⟩
  rw [← Ideal.map_eq_bot_iff_le_ker,Ideal.map_map,show r.toRingHom.comp (algebraMap k M) = z
    from RingHom.ext hr₀]
  exact hz

include ker sur s in
private theorem back :
    ∃ t : S →+* M ⧸ J, (∀ a, t (u (θ a)) = π (algebraMap k M a)) ∧
      ∀ x, t (v x) = π (j x) := by
  have hπ (a : k) (ha : a ∈ I) : π (algebraMap k M a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hpm : (p : M ⧸ J) = 0 := by
    simpa only [map_natCast] using hπ p (Ideal.subset_span (Set.mem_insert ..))
  have := nil_complete (p := p) (k := 1) (T := M ⧸ J) (by rw [pow_one,hpm])
  let l := (π).comp (algebraMap k M)
  have hl : ∀ a ∈ RingHom.ker θ, l a = 0 := by
    rw [ker]
    intro a ha
    exact hπ a (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) ha)
  let g := (Ideal.Quotient.lift _ l hl).comp (RingHom.quotientKerEquivOfSurjective sur).symm.toRingHom
  have hg (a : k) : g (θ a) = π (algebraMap k M a) := by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingHom.quotientKerEquivOfSurjective_symm_apply,Ideal.Quotient.lift_mk]
    rfl
  obtain ⟨t,ht,ht'⟩ := s.lift g ((π).comp j) (by intro a; simp)
  exact ⟨t,fun a => (ht _).trans (hg a),ht'⟩

include sur ker s in
theorem modelReduction (fg : (I).FG) :
    ∃ r : M →+* S ⧸ K, Function.Surjective r ∧
      (∀ x, r x = 0 ↔ x ∈ I • (⊤ : Submodule k M)) ∧
      (∀ a, r (algebraMap k M a) = ρ (u (θ a))) ∧ ∀ x, r (j x) = ρ (v x) := by
  obtain ⟨r,hr,ha,hb⟩ := forth p ξ θ ker u v
  obtain ⟨t,ht,ht'⟩ := back p ξ θ sur ker u v s
  have hp : (p : S ⧸ K) = 0 := by
    rw [← map_natCast ρ, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact mem_span_singleton_self _
  have := nil_complete (p := p) (k := 1) (T := S ⧸ K) (by rw [pow_one (p : S ⧸ K),hp])
  let r' := Ideal.Quotient.lift J r (fun _ h => RingHom.mem_ker.mp (hr h))
  have hrt : r'.comp t = ρ := by
    apply s.ext
    · intro x
      obtain ⟨a,rfl⟩ := sur x
      rw [RingHom.comp_apply,ht]
      exact ha a
    · intro x
      rw [RingHom.comp_apply,ht']
      exact hb x
  refine ⟨r,?_,?_,ha,hb⟩
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (t x)
    exact ⟨y,by rw [← DFunLike.congr_fun hrt x, RingHom.comp_apply, ← hy]; rfl⟩
  intro x
  rw [Ideal.smul_top_eq_map]
  change r x = 0 ↔ x ∈ J
  refine ⟨fun hx => ?_,fun h => RingHom.mem_ker.mp (hr h)⟩
  have hpm : (p : M ⧸ J) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem, ← map_natCast (algebraMap k M)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert ..))
  let w := Ideal.Quotient.lift K t (by
    intro a h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp h
    rw [map_mul, map_pow,map_natCast,hpm,pow_one,zero_mul])
  have hwr : w.comp r = π := by
    refine reduction_ext p ξ fg _ _ ?_ (by rw [Ideal.mk_ker]) ?_ ?_
    · intro z hz
      rw [RingHom.mem_ker, RingHom.comp_apply,RingHom.mem_ker.mp (hr hz),map_zero]
    · intro a
      rw [RingHom.comp_apply,ha]
      exact ht a
    · intro y
      rw [RingHom.comp_apply,hb]
      exact ht' y
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hwr, RingHom.comp_apply,hx,map_zero]

end

section Linear

variable {k M N ι D : Type} [CommRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup D]
  {I : Ideal k} [IsAdicComplete I N]

/-- Lift a basis on the special fibre. Only the residue of each
individual monomial has to be computed. -/
theorem expansion_bijective (fg : I.FG) (a b : k) (e : I = span {a,b})
    (rel : ∀ x y, a • x + b • y = (0 : N) → ∃ z, x = b • z ∧ y = -(a • z))
    (f : ι → M →ₗ[k] N)
    (r : M →+ D) (hr : Function.Surjective r)
    (kr : ∀ x, r x = 0 ↔ x ∈ I • (⊤ : Submodule k M))
    (t : N →+ (ι →₀ D)) (ht : ∀ x, t x = 0 ↔ x ∈ I • (⊤ : Submodule k N))
    (h : ∀ i x, t (f i x) = Finsupp.single i (r x)) :
    Function.Bijective (prolong I (Finsupp.lsum k f)) := by
  classical
  let F := prolong I (Finsupp.lsum k f)
  have := AdicCompletion.isAdicComplete (M := ι →₀ M) fg
  have hf (i : ι) (x : M) : t (F (AdicCompletion.of I _ (Finsupp.single i x))) =
      Finsupp.single i (r x) := by
    rw [show F = prolong I (Finsupp.lsum k f) from rfl, prolong_of,Finsupp.lsum_single,h]
  apply pair_bijective a b e fg
  · exact rel
  · intro y
    choose z hz using fun i => hr (t y i)
    refine ⟨∑ i ∈ (t y).support, AdicCompletion.of I _ (Finsupp.single i (z i)),?_⟩
    apply (ht _).mp
    change t (F _ - y) = _
    simp only [map_sub,map_sum,hf,hz]
    exact sub_eq_zero.mpr (t y).sum_single
  · intro x hx
    change F x ∈ I • (⊤ : Submodule k N) at hx
    obtain ⟨y,hy⟩ := approx fg 1 x
    rw [pow_one] at hy
    have ht' : t (F (AdicCompletion.of I _ y)) = 0 := by
      have hv : F (x - AdicCompletion.of I _ y) ∈ I • (⊤ : Submodule k N) :=
        Submodule.smul_top_le_comap_smul_top _ _ hy
      rw [map_sub] at hv
      exact (ht _).mpr (by simpa only [sub_sub_cancel] using Submodule.sub_mem _ hx hv)
    have hr' (z : ι →₀ M) (i : ι) : t (F (AdicCompletion.of I _ z)) i = r (z i) := by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,map_add,Finsupp.add_apply,hx,hy,Finsupp.add_apply,map_add]
      | single j x => rw [hf,Finsupp.single_apply,Finsupp.single_apply]; split <;> simp
    have hmem := mem_finsupp (I := I) (x := y) (fun i =>
      (kr _).mp (by rw [← hr',ht',Finsupp.zero_apply]))
    have hh : AdicCompletion.of I _ y ∈ I • (⊤ : Submodule k (AdicCompletion I (ι →₀ M))) :=
      Submodule.smul_top_le_comap_smul_top _ _ hmem
    simpa only [sub_add_cancel] using Submodule.add_mem _ hy hh

end Linear
end FrameLift
end Masullo.Foundations.PrismaticSite.AOmega
