module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Model
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Fractional monomials in the reduced framed tower
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


namespace FrameLift
open AddMonoidAlgebra

section
variable (p d : ℕ) [hp : Fact p.Prime]

/-- The half-open fundamental parallelepiped in the limit lattice. -/
@[expose] def box : Set (lattice p d) := {x | ∀ i, x.val i ∈ Set.Ico (0 : ℚ) 1}

theorem cosetBox : Function.Bijective (fun t : ↥(box p d) × stage p d 0 =>
    into p d 0 t.2 + t.1.val) := by
  have he (z : Fin d → ℤ) (i : Fin d) :
      (into p d 0 (numerators p d 0 z)).val i = z i := by
    change (frac p d 0 z).val i = _
    rw [frac_val,scale_apply,pow_zero,div_one]
  have hf (x : ↥(box p d)) (z : Fin d → ℤ) (i : Fin d) :
      ⌊(into p d 0 (numerators p d 0 z) + x.val).val i⌋ = z i := by
    change ⌊(into p d 0 (numerators p d 0 z)).val i + x.val.val i⌋ = _
    rw [he,Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr (x.property i), add_zero]
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    obtain ⟨s,rfl⟩ := (numerators p d 0).surjective u
    obtain ⟨t,rfl⟩ := (numerators p d 0).surjective v
    dsimp only at h
    have ht : s = t := funext fun i => (hf x s i).symm.trans (by rw [h,hf])
    subst t
    exact Prod.ext (Subtype.ext (add_left_cancel h)) rfl
  · intro x
    let z := fun i => ⌊x.val i⌋
    let y := numerators p d 0 z
    refine ⟨(⟨x - into p d 0 y, ?_⟩, y), add_sub_cancel _ _⟩
    intro i
    change x.val i - (into p d 0 (numerators p d 0 z)).val i ∈ Set.Ico (0 : ℚ) 1
    rw [he]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

private theorem reduced (n a : ℕ) (h : a < p^n) (ha : a ≠ 0) :
    ∃ m b : ℕ, ¬p ∣ b ∧ (a : ℚ) / p^n = (b : ℚ) / p^(m+1) := by
  induction n generalizing a with
  | zero => rw [pow_zero] at h; omega
  | succ n ih =>
    by_cases hd : p ∣ a
    · obtain ⟨b,rfl⟩ := hd
      rw [pow_succ'] at h
      obtain ⟨m,c,hc,he⟩ := ih b (Nat.lt_of_mul_lt_mul_left h)
        (fun hb => ha (by rw [hb,mul_zero]))
      refine ⟨m,c,hc,?_⟩
      rw [Nat.cast_mul, pow_succ', mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero), he]
    · exact ⟨n,a,hd,rfl⟩

/-- Each nonzero entry has a denominator p^(m+1) and numerator prime to p. -/
theorem digits (x : ↥(box p d)) (i : Fin d) :
    ∃ m a : ℕ, x.val.val i = (a : ℚ) / p^(m+1) ∧
      (x.val.val i = 0 → a = 0) ∧ (x.val.val i ≠ 0 → ¬p ∣ a) := by
  by_cases h : x.val.val i = 0
  · exact ⟨0,0,by rw [h,Nat.cast_zero,zero_div],fun _ => rfl,fun e => (e h).elim⟩
  obtain ⟨n,z,hz⟩ := exists_frac p d x.val
  have e := congrFun (congrArg Subtype.val hz) i
  rw [frac_val, scale_apply] at e
  have hp' : (0 : ℚ) < (p : ℚ)^n := pow_pos (by exact_mod_cast hp.out.pos) _
  have ha := x.property i
  rw [← e, Set.mem_Ico, le_div_iff₀ hp', div_lt_iff₀ hp',zero_mul,one_mul] at ha
  have hz' : 0 ≤ z i := by exact_mod_cast ha.1
  have hn : (z i).toNat < p ^ n := by
    exact_mod_cast (show ((z i).toNat : ℚ) < p ^ n by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz']; exact ha.2)
  have e' : ((z i).toNat : ℚ) / p^n = x.val.val i := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz', e]
  obtain ⟨m,b,hb,he⟩ := reduced p n _ hn (fun h₀ => h (by rw [← e', h₀, Nat.cast_zero,zero_div]))
  exact ⟨m,b,e'.symm.trans he,fun he => (h he).elim, fun _ => hb⟩

end

section Basis
variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  (R : Type) [CommRing R] (f : M →+ N) (r : ι → N)

/-- Monomial basis for an additive group algebra with chosen coset representatives. -/
theorem cosetBasis (hb : Function.Bijective (fun t : ι × M => f t.2 + r t.1)) :
    letI := (mapDomainRingHom R f).toAlgebra
    ∃ b : Module.Basis ι (AddMonoidAlgebra R M) (AddMonoidAlgebra R N),
      ∀ i, b i = single (r i) 1 := by
  classical
  let := (mapDomainRingHom R f).toAlgebra
  let e := Equiv.ofBijective _ hb
  let E : (ι →₀ AddMonoidAlgebra R M) ≃+ AddMonoidAlgebra R N :=
    (Finsupp.mapRange.addEquiv coeffAddEquiv).trans <|
      Finsupp.curryAddEquiv.symm.trans <|
        (Finsupp.domCongr e).trans coeffAddEquiv.symm
  have hsingle (i : ι) (m : M) (a : R) :
      E (Finsupp.single i (single m a)) = single (f m + r i) a := by
    simp [E, Finsupp.curryAddEquiv, Finsupp.curryEquiv, e]
  have he (i : ι) (a : AddMonoidAlgebra R M) :
      E (Finsupp.single i a) = a • single (r i) (1 : R) := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => rw [Finsupp.single_zero, map_zero, zero_smul]
    | add a b ha hb => rw [Finsupp.single_add, map_add, ha, hb, add_smul]
    | single m a =>
      rw [hsingle]
      change _ = mapDomain f (single m a) * _
      rw [mapDomain_single, single_mul_single, mul_one]
  let L : (ι →₀ AddMonoidAlgebra R M) ≃ₗ[AddMonoidAlgebra R M] AddMonoidAlgebra R N :=
    { E with
      map_smul' := by
        intro a x
        change E (a • x) = a • E x
        induction x using Finsupp.induction_linear with
        | zero => rw [smul_zero,map_zero,smul_zero]
        | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
        | single i b => rw [Finsupp.smul_single, he, he, smul_eq_mul,mul_smul] }
  refine ⟨Module.Basis.ofRepr L.symm, fun i => ?_⟩
  change E (Finsupp.single i 1) = _
  exact (he i 1).trans (one_smul _ _)

end Basis
section Reduction
variable {D A B T ι : Type} [CommRing D] [CommRing A] [CommRing B] [CommRing T]
  {f : D →+* A} {g : D →+* B} {l : A →+* T} {r : B →+* T}

private theorem baseBasis (s : Square 0 f g l r) (v : ι → B)
    (h : letI := g.toAlgebra
         ∃ b : Module.Basis ι D B, ∀ i, b i = v i) :
    letI := l.toAlgebra
    ∃ b : Module.Basis ι A T, ∀ i, b i = r (v i) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := l.toAlgebra
  have := zero_complete T
  have := zero_complete (A ⊗[D] B)
  let t := Square.tensor 0 D A B
  let e : A ⊗[D] B ≃ₐ[A] T := AlgEquiv.ofCommutes (t.equiv s) (t.equiv_left s)
  obtain ⟨b,hb⟩ := h
  refine ⟨(b.baseChange A).map e.toLinearEquiv,fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb]
  exact t.equiv_right s (v i)

variable (p : ℕ) (V : Type) [CommRing V] (M : Type) [AddCommGroup M]
local notation "red(" X ")" => X ⧸ span {(p : X)^1}
local notation "G" Y:max => AddMonoidAlgebra (red(V)) Y
local notation "T₀" Y:max => Torus(p, V, Y)

private theorem reduction_eq :
    ∃ e : (red(T₀ M)) ≃+* G M, ∀ x,
      e (Ideal.Quotient.mk _ x) = reduce M p V 1 x := by
  have h : span {(p : T₀ M)^1} = RingHom.ker (reduce M p V 1) := by
    ext x; rw [Ideal.mem_span_singleton,RingHom.mem_ker,reduce_zero]
  exact ⟨(Ideal.quotEquivOfEq h).trans
    (RingHom.quotientKerEquivOfSurjective (reduce_surjective M p V 1)),fun _ => by rfl⟩

variable [Fact p.Prime] (d : ℕ)
local notation "H" => stage p d 0
local notation "L" => lattice p d
local notation "j" => AlgHom.toRingHom (toLimit p d V 0)

/-- The mod p monomial basis after an arbitrary completed pushout. -/
theorem reducedBasis (a : T₀ H →+* A) (u : A →+* T) (v : T₀ L →+* T)
    (s : Square p a j u v) :
    letI := (modMap p 1 u).toAlgebra
    ∃ b : Module.Basis (↥(box p d)) (red(A)) (red(T)), ∀ i,
      b i = Ideal.Quotient.mk _ (v (algebraMap (AddMonoidAlgebra V L) _ (single i.val 1))) := by
  let := (modMap p 1 u).toAlgebra
  obtain ⟨e,he⟩ := reduction_eq p V H
  obtain ⟨w,hw⟩ := reduction_eq p V L
  have h := (s.modulo 1).reindex e w
  have ht : (w.toRingHom.comp (modMap p 1 j)).comp e.symm.toRingHom =
      mapDomainRingHom (red(V)) (into p d 0) := by
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    change w (modMap p 1 j (e.symm (e _))) = _
    rw [RingEquiv.symm_apply_apply, modMap_apply, hw, he]
    exact reduce_push p V (into p d 0) 1 z
  rw [ht] at h
  obtain ⟨b,hb⟩ := baseBasis h (fun i : ↥(box p d) => single i.val 1)
    (cosetBasis _ _ _ (cosetBox p d))
  refine ⟨b, fun i => ?_⟩
  rw [hb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have hs : w.symm (single i.val 1) = Ideal.Quotient.mk _
      (algebraMap (AddMonoidAlgebra V L) _ (single i.val 1)) := by
    rw [RingEquiv.symm_apply_eq, hw, reduce_of]
    simp
  rw [hs, modMap_apply]

end Reduction
end FrameLift
end Masullo.Foundations.PrismaticSite.AOmega
