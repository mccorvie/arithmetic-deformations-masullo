module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import StacksFrontier.RingTheory.Flat.QuotientMap
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Rigidity
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.Pair

/-!
# Extension over derived-complete targets

Paper: Complete Theorem II.3.6.4.1, p. 197. General lemmas adapted from the proofs
in Chapter 1, Adams/Divisions. They are independent of any completeness assumption on A.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u

section
variable {B : Type*} [CommRing B]

/-- A regular generator acts bijectively on the kernel and cokernel of ordinary completion. -/
private theorem principal_kernel_cokernel (h : B) (hr : IsLeftRegular h) :
    let i := AdicCompletion.of (Ideal.span {h}) B
    Function.Bijective (fun x : LinearMap.ker i => h • x) ∧
      Function.Bijective (fun x : AdicCompletion (Ideal.span {h}) B ⧸ LinearMap.range i => h • x) := by
  let I := Ideal.span {h}
  let C := AdicCompletion I B
  let i := AdicCompletion.of I B
  have hfg : I.FG := Submodule.fg_span_singleton h
  have hc : IsSMulRegular C h := hr.isSMulRegular.adicCompletion
  have hk (x : B) : x ∈ i.ker ↔ ∀ n : ℕ, h ^ n ∣ x := AdicCompletion.of_span_singleton_eq_zero_iff
  refine ⟨⟨fun x y hxy => Subtype.ext (hr (congrArg Subtype.val hxy)), ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ : h ∣ x.val := by simpa only [pow_one] using (hk _).mp x.property 1
    have hy' : y ∈ i.ker := (hk _).mpr (fun n => by
      obtain ⟨z, hz⟩ := (hk _).mp x.property (n + 1)
      exact ⟨z, hr (by change h * y = h * (h ^ n * z); rw [← hy, hz, pow_succ', mul_assoc])⟩)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy.symm⟩
  constructor
  · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap B (C ⧸ i.range) h)).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show Submodule.Quotient.mk (h • x) = (0 : C ⧸ i.range) from hz)
    have hm := AdicCompletion.comap_of_smul_top_le hfg B
    have ha' : a ∈ I • (⊤ : Submodule B B) := hm (show i a ∈ I • (⊤ : Submodule B C) from
      ha ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self h) Submodule.mem_top)
    rw [Submodule.ideal_span_singleton_smul] at ha'
    obtain ⟨b, -, hb⟩ := ha'
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hc ((i.map_smul h b).symm.trans ((congrArg i hb).trans ha))⟩
  · intro z
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective z
    have hx : x ∈ i.range ⊔ I • (⊤ : Submodule B C) := by
      rw [AdicCompletion.range_of_sup_smul_top_eq_top hfg B]; exact Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.ideal_span_singleton_smul] at hy
    obtain ⟨b, -, rfl⟩ := hy
    have ha : i.range.mkQ (i a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    exact ⟨i.range.mkQ b, by rw [map_add, ha, zero_add]; exact (i.range.mkQ.map_smul h b).symm⟩
end

section
variable {B M V T : Type*} [CommRing B]
  [AddCommGroup M] [Module B M] [AddCommGroup V] [Module B V] [AddCommGroup T] [Module B T]

/-- Extending a linear map across a morphism whose kernel and cokernel are uniquely
divisible by the completing scalar. Compatible telescope expansions give its graph. -/
private theorem telescope_extend (j : M →ₗ[B] V) (r : B)
    (hk : Function.Surjective (fun x : j.ker => r • x))
    (hq : Function.Bijective (fun x : V ⧸ j.range => r • x))
    (ht : Function.Bijective (telescope T r)) (b : M →ₗ[B] T) :
    ∃! g : V →ₗ[B] T, g.comp j = b := by
  classical
  let graph (x : V) (y : T) := ∃ (s : ℕ → V) (t : ℕ → T) (a : ℕ → M),
    s 0 = x ∧ t 0 = y ∧ telescope V r s = j ∘ a ∧ telescope T r t = b ∘ a
  have existsGraph (x : V) : ∃ y, graph x y := by
    have step (z : V) : ∃ z' a, z - r • z' = j a := by
      obtain ⟨q, hq'⟩ := hq.surjective (j.range.mkQ z)
      obtain ⟨w, rfl⟩ := j.range.mkQ_surjective q
      change r • j.range.mkQ w = _ at hq'
      have hw : j.range.mkQ (z - r • w) = 0 := by rw [map_sub, map_smul, hq', sub_self]
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero j.range).mp hw
      exact ⟨w, a, ha.symm⟩
    choose next digit hstep using step
    let s (n : ℕ) := next^[n] x
    obtain ⟨t, ht'⟩ := ht.surjective (b ∘ digit ∘ s)
    exact ⟨t 0, s, t, digit ∘ s, rfl, rfl, funext (fun n => by
      simpa only [telescope_apply, s, Function.iterate_succ_apply', Function.comp_apply] using
        hstep (s n)), ht'⟩
  have kill {a : M} (ha : j a = 0) : b a = 0 := by
    let f : j.ker →ₗ[B] T := b.comp j.ker.subtype
    let s := Function.surjInv hk
    let w (n : ℕ) := s^[n] (⟨a, ha⟩ : j.ker)
    have h : telescope T r (f ∘ w) = 0 := by
      funext n
      rw [telescope_apply, Function.comp_apply, Function.comp_apply, ← f.map_smul]
      exact sub_eq_zero.mpr (congrArg f (by
        dsimp only [w]; rw [Function.iterate_succ_apply']; exact (Function.rightInverse_surjInv hk _).symm))
    exact congrFun (ht.injective (h.trans (map_zero _).symm)) 0
  have onlyZero {y : T} (hy : graph 0 y) : y = 0 := by
    obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hy
    have hq0 (n : ℕ) : j.range.mkQ (s n) = 0 := by
      induction n with
      | zero => rw [hs, map_zero]
      | succ n ih =>
        apply hq.injective
        have h := congrArg j.range.mkQ (congrFun hs' n)
        have hz : j.range.mkQ (j (a n)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
        simpa only [telescope_apply, map_sub, map_smul, ih, Function.comp_apply,
          hz, zero_sub, neg_eq_zero, smul_zero] using h
    choose w hw using fun n => (Submodule.Quotient.mk_eq_zero j.range).mp (hq0 n)
    have hw' : telescope T r (b ∘ w) = b ∘ a := by
      funext n
      have h : j ((w n - r • w (n+1)) - a n) = 0 := by
        rw [map_sub, map_sub, map_smul, hw, hw]
        exact sub_eq_zero.mpr (by simpa only [telescope_apply, Function.comp_apply] using congrFun hs' n)
      simpa only [telescope_apply, Function.comp_apply, map_sub, map_smul, sub_eq_zero] using kill h
    rw [← ht₀, congrFun (ht.injective (ht'.trans hw'.symm)) 0]
    exact kill ((hw 0).trans hs)
  have add {x x' y y'} (h : graph x y) (h' : graph x' y') : graph (x+x') (y+y') := by
    obtain ⟨s,t,a,rfl,rfl,hs,ht'⟩ := h
    obtain ⟨s',t',a',rfl,rfl,hs',ht''⟩ := h'
    exact ⟨s+s', t+t', a+a', rfl, rfl, by rw [map_add, hs, hs']; exact funext fun _ => (map_add ..).symm,
      by rw [map_add, ht', ht'']; exact funext fun _ => (map_add ..).symm⟩
  have smul (c : B) {x y} (h : graph x y) : graph (c • x) (c • y) := by
    obtain ⟨s,t,a,rfl,rfl,hs,ht'⟩ := h
    exact ⟨c • s, c • t, c • a, rfl, rfl, by
      rw [map_smul, hs]; exact funext fun _ => (j.map_smul c _).symm, by
      rw [map_smul, ht']; exact funext fun _ => (b.map_smul c _).symm⟩
  have uniq {x y z} (h : graph x y) (h' : graph x z) : y = z := by
    have hd := add h (smul (-1) h')
    simp only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at hd
    exact sub_eq_zero.mp (onlyZero hd)
  choose g hg using existsGraph
  let G : V →ₗ[B] T := ⟨⟨g, fun x y => uniq (hg _) (add (hg x) (hg y))⟩,
    fun c x => uniq (hg _) (smul c (hg x))⟩
  have ext' (a : M) : graph (j a) (b a) := by
    let w : ℕ → M := fun _ => a
    exact ⟨j ∘ w, b ∘ w, telescope M r w, rfl, rfl,
      funext (telescope_apply_compLeft r j w), funext (telescope_apply_compLeft r b w)⟩
  refine ⟨G, LinearMap.ext fun x => uniq (hg _) (ext' x), ?_⟩
  intro l hl
  apply LinearMap.ext
  intro x
  obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hg x
  have hh : telescope T r (l ∘ s) = b ∘ a := funext fun n => (telescope_apply_compLeft r l s n).trans
    ((congrArg l (congrFun hs' n)).trans (LinearMap.congr_fun hl _))
  exact (congrArg l hs.symm).trans ((congrFun (ht.injective (hh.trans ht'.symm)) 0).trans ht₀)
end

section
/-- A linear model for completion at a regular element has the ring extension property
for targets on which the telescope of that element is bijective. -/
theorem principal_extend {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] (h : R) (hr : IsLeftRegular h)
    (e : AdicCompletion (Ideal.span {h}) R ≃ₗ[R] B)
    (he : ∀ x, e (AdicCompletion.of (Ideal.span {h}) R x) = algebraMap R B x)
    (b : R →+* T) (ht : Function.Bijective (telescope T (b h))) :
    ∃ g : B →+* T, g.comp (algebraMap R B) = b := by
  let := b.toAlgebra
  let I := Ideal.span {h}
  have ht' : Function.Bijective (telescope T h) := by
    have hw : ⇑(telescope T h) = ⇑(telescope T (b h)) := by
      funext s n; simp only [telescope_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply]
    rw [hw]; exact ht
  obtain ⟨hk,hq⟩ := principal_kernel_cokernel h hr
  have inj (l m : B →ₗ[R] T) (hl : l 1 = m 1) : l = m := by
    let j := AdicCompletion.of I R
    let b' := (l.comp e.toLinearMap).comp j
    obtain ⟨_, _, hu⟩ := telescope_extend j h hk.surjective hq ht' b'
    have same (x : R) : l (algebraMap R B x) = m (algebraMap R B x) := by
      rw [Algebra.algebraMap_eq_smul_one, l.map_smul, m.map_smul, hl]
    have eq := (hu (l.comp e.toLinearMap) rfl).trans (hu (m.comp e.toLinearMap)
      (LinearMap.ext fun x => by change m (e (j x)) = l (e (j x)); rw [he]; exact (same x).symm)).symm
    exact LinearMap.ext fun x => by obtain ⟨y,rfl⟩ := e.surjective x; exact LinearMap.congr_fun eq y
  obtain ⟨a,ha,_⟩ := telescope_extend (AdicCompletion.of I R) h hk.surjective hq ht'
    (Algebra.linearMap R T)
  let l := a.comp e.symm.toLinearMap
  have hl (x : R) : l (algebraMap R B x) = b x := by
    rw [← he]
    change a (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact LinearMap.congr_fun ha x
  have h1 : l 1 = 1 := by simpa only [map_one] using hl 1
  refine ⟨{ __ := l.toAddMonoidHom, map_one' := h1, map_mul' := fun x y => ?_ },
    RingHom.ext hl⟩
  have hm := inj (l.comp (Algebra.lmul R B x))
    (((Algebra.lmul R T) (l x)).comp l) (by
      change l (x * 1) = l x * l 1; rw [mul_one, h1, mul_one])
  exact LinearMap.congr_fun hm y
end

/-- A map to a derived-complete target extends across ordinary completion at a regular principal ideal. -/
theorem lift_ordinary_completion {B T : Type*} [CommRing B] [CommRing T]
    (J : Ideal B) (hpr : J = ⊥ ∨ ∃ r : B, IsLeftRegular r ∧ J = Ideal.span {r})
    (b : B →+* T) (hc : TauCeti.IsDerivedComplete (J.map b) T) :
    ∃ g : AdicCompletion J B →+* T, g.comp (algebraMap B _) = b := by
  rcases hpr with rfl | ⟨r,hr,rfl⟩
  · let e := AdicCompletion.ofAlgEquiv (⊥ : Ideal B)
    exact ⟨b.comp e.symm.toRingEquiv.toRingHom,
      RingHom.ext fun x => congrArg b (e.symm_apply_apply x)⟩
  · exact principal_extend r hr (LinearEquiv.refl _ _) (fun _ => rfl) b
      (hc.bijective (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))

end Masullo.ADIV.AllOrders.AdamsCompletion
