module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Orders
public import StacksFrontier.RingTheory.DividedPowers.Extend.Existence
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Construction

/-!
# Flat extensions of a divided power ring

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15680–15685).

Let `(V, J)` be a divided power ring and `c : V → B` a flat map of rings. The divided powers extend to
`J B` (`flatExtension`). We prove for this divided power ring:

* `n! (J B)^{[n]} = n! J^{[n]} B` (`flatExtension_order`), so it vanishes if `n! J^{[n]} = 0`;
* maps of divided power rings out of `B` are the ring maps which are maps of divided power rings on `V`
  (`flatExtensionLift`), so `B` is the divided power envelope of its own ideal `J B` relative to
  `(V, J)` (`flatEnvelope`);
* a divided power ring with `n! J^{[n]} = 0` for one `n` is its own factorial completion
  (`factorialEquiv`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmoothLift

open Crystalline DividedPowers SpecialDiagonal

universe u

/-! ### Rings in which a factorial ideal vanishes -/

section Complete

/-- If one of the ideals of a decreasing sequence is zero, then the ring is complete for it. -/
theorem system_of_bijective {R : Type*} [CommRing R] (F : System R) {n : ℕ} (h : F.level n = ⊥) :
    Function.Bijective F.of := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h₁ : Ideal.Quotient.mk (F.level n) x = 0 := congrArg (fun z : F.limit => z.val n) hx
    exact Ideal.mem_bot.mp (h.le (Ideal.Quotient.eq_zero_iff_mem.mp h₁))
  · intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
    refine ⟨y, Subtype.ext (funext fun m => ?_)⟩
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (max m n))
    have hm : Ideal.Quotient.mk (F.level m) z = x.val m := by
      rw [← F.compat x (le_max_left m n), ← hz, Ideal.Quotient.factor_mk]
    have hn : Ideal.Quotient.mk (F.level n) z = x.val n := by
      rw [← F.compat x (le_max_right m n), ← hz, Ideal.Quotient.factor_mk]
    have hyz : y = z := sub_eq_zero.mp (Ideal.mem_bot.mp (h.le
      (Ideal.Quotient.eq.mp (hy.trans hn.symm))))
    exact (congrArg (Ideal.Quotient.mk (F.level m)) hyz).trans hm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. A divided power ring with `n! J^{[n]} = 0` "is
already factorially complete": it is the limit of its quotients by the ideals `k! J^{[k]}`. -/
@[expose] def factorialEquiv (T : DividedPowerRing.{u}) {n : ℕ} (h : order T n = ⊥) :
    T ≃+* (pdSystem T.dividedPowers).limit :=
  RingEquiv.ofBijective (pdSystem T.dividedPowers).of (system_of_bijective _ h)

/-- The comparison with the factorial completion is the canonical map. -/
theorem factorialEquiv_apply (T : DividedPowerRing.{u}) {n : ℕ} (h : order T n = ⊥) (x : T) :
    factorialEquiv T h x = (pdSystem T.dividedPowers).of x := by rfl

/-- The comparison with the factorial completion is compatible with maps of divided power rings. -/
theorem factorialEquiv_natural {T U : DividedPowerRing.{u}} (q : DPMorphism T.dividedPowers
    U.dividedPowers) {n m : ℕ} (h : order T n = ⊥) (h₁ : order U m = ⊥) (x : T) :
    (pdSystem T.dividedPowers).map (pdSystem U.dividedPowers) q.toRingHom id monotone_id
      (pd_le q.isDPMorphism) (factorialEquiv T h x) = factorialEquiv U h₁ (q.toRingHom x) := by rfl

/-- If `n! J^{[n]} = 0`, then the ideal `J` is nil. It need not be nilpotent. -/
theorem ideal_le_nilradical_of_order (T : DividedPowerRing.{u}) {n : ℕ} (h : order T n = ⊥) :
    T.ideal ≤ nilradical T := fun x hx => by
  refine mem_nilradical.mpr ⟨n, ?_⟩
  rw [← T.dividedPowers.factorial_mul_dpow_eq_pow hx]
  exact Ideal.mem_bot.mp (h.le (mem_order.mpr ⟨_, T.dividedPowers.dpow_mem_pdFiltration hx, rfl⟩))

end Complete

/-! ### The extension -/

section Extension

variable (V : DividedPowerRing.{u}) {B : Type u} [CommRing B] (c : V →+* B)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Flatness extends the base divided powers to this
ideal": the ring `B` with the ideal `J B` and the divided powers which extend those of `V`. -/
@[expose] def flatExtension (hc : c.Flat) : DividedPowerRing.{u} :=
  .of B (V.ideal.map c)
    (V.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat c (.inr (.inr hc)))

/-- The divided power ideal of the extension is `J B`. -/
theorem flatExtension_ideal (hc : c.Flat) : (flatExtension V c hc).ideal = V.ideal.map c := by rfl

/-- The structure map `V → B` as a map of divided power rings. -/
@[expose] def flatExtensionMap (hc : c.Flat) :
    DPMorphism V.dividedPowers (flatExtension V c hc).dividedPowers :=
  .mk' (V.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat c (.inr (.inr hc)))

/-- The underlying ring map of the structure map. -/
theorem flatExtensionMap_toRingHom (hc : c.Flat) : (flatExtensionMap V c hc).toRingHom = c := by rfl

/-- The divided powers of the extension on the image of `J`. -/
theorem flatExtension_dpow (hc : c.Flat) (k : ℕ) {x : V} (hx : x ∈ V.ideal) :
    (flatExtension V c hc).dividedPowers.dpow k (c x) = c (V.dividedPowers.dpow k x) :=
  (flatExtensionMap V c hc).dpow_comp x hx

/-- The divided powers of the extension are the only ones which extend those of `V`. -/
theorem flatExtension_unique (hc : c.Flat) (δ : DividedPowers (V.ideal.map c))
    (hδ : V.dividedPowers.IsDPMorphism δ c) : δ = (flatExtension V c hc).dividedPowers :=
  (existsUnique_extension V.dividedPowers c ⟨δ, hδ⟩).unique hδ
    (flatExtensionMap V c hc).isDPMorphism

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The divided power filtration of the extension is
the extension of the divided power filtration. -/
theorem flatExtension_pdFiltration (hc : c.Flat) (n : ℕ) :
    (flatExtension V c hc).dividedPowers.pdFiltration n = (V.dividedPowers.pdFiltration n).map c :=
  ((flatExtensionMap V c hc).isDPMorphism.map_pdFiltration_eq rfl n).symm

/-- The ideal `n! (J B)^{[n]}` is the extension of `n! J^{[n]}`. -/
theorem flatExtension_order (hc : c.Flat) (n : ℕ) :
    order (flatExtension V c hc) n = (order V n).map c := by
  refine le_antisymm (fun x hx => ?_) (order_map_le (flatExtensionMap V c hc) n)
  obtain ⟨z, hz, rfl⟩ := mem_order.mp hx
  have hz₁ : z ∈ (V.dividedPowers.pdFiltration n).map c := (flatExtension_pdFiltration V c hc n).le hz
  have key : ∀ y ∈ (V.dividedPowers.pdFiltration n).map c,
      (n.factorial : B) * y ∈ (order V n).map c := fun y hy => by
    refine Submodule.span_induction (p := fun y _ => (n.factorial : B) * y ∈ (order V n).map c)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, hw, rfl⟩
      have h := Ideal.mem_map_of_mem c (mem_order.mpr ⟨w, hw, rfl⟩)
      rwa [map_mul, map_natCast] at h
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [mul_add]
      exact Ideal.add_mem _ ha hb
    · intro a b _ hb
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ a hb
  exact key z hz₁

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`n! (J_n O_{Z_n})^{[n]} = 0`": a vanishing
factorial ideal of the base vanishes on every flat extension. -/
theorem flatExtension_order_eq_bot (hc : c.Flat) {n : ℕ} (h : order V n = ⊥) :
    order (flatExtension V c hc) n = ⊥ :=
  (flatExtension_order V c hc n).trans ((congrArg (Ideal.map c) h).trans Ideal.map_bot)

end Extension

/-! ### The universal property -/

section Universal

variable {V : DividedPowerRing.{u}} {B : Type u} [CommRing B] {c : V →+* B} {T : DividedPowerRing.{u}}

/-- A ring map out of a flat extension of `V` whose restriction to `V` is a map of divided power rings is
itself a map of divided power rings. -/
@[expose] def flatExtensionLift (hc : c.Flat) (a : DPMorphism V.dividedPowers T.dividedPowers)
    (q : B →+* T) (h : q.comp c = a.toRingHom) :
    DPMorphism (flatExtension V c hc).dividedPowers T.dividedPowers :=
  .mk' (f := q) <| by
    have hq (x : V) : q (c x) = a.toRingHom x := RingHom.congr_fun h x
    refine IsDPMorphism.on_span _ _ (S := c '' V.ideal) rfl ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (congrArg (· ∈ T.ideal) (hq x)).mpr (a.ideal_comp (Ideal.mem_map_of_mem _ hx))
    · rintro k _ ⟨x, hx, rfl⟩
      exact (congrArg q (flatExtension_dpow V c hc k hx)).trans ((hq _).trans
        ((a.dpow_comp x hx).symm.trans (congrArg (T.dividedPowers.dpow k) (hq x).symm)))

/-- The underlying ring map of `flatExtensionLift`. -/
theorem flatExtensionLift_toRingHom (hc : c.Flat) (a : DPMorphism V.dividedPowers T.dividedPowers)
    (q : B →+* T) (h : q.comp c = a.toRingHom) : (flatExtensionLift hc a q h).toRingHom = q := by rfl

/-- Maps of divided power rings are equal if the underlying ring maps are. -/
theorem dpMorphism_ext {U : DividedPowerRing.{u}} {q r : DPMorphism U.dividedPowers T.dividedPowers}
    (h : q.toRingHom = r.toRingHom) : q = r := DPMorphism.ext (congrArg (fun f : U →+* T => ⇑f) h)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Hence `Z_n` itself is the relative divided power
envelope": a flat extension `B` of `(V, J)` is the divided power envelope of `(B, K)` relative to
`(V, J)`, for `K = J B`. -/
@[expose] def flatEnvelope (hc : c.Flat) (K : Ideal B) (hK : V.ideal.map c ≤ K)
    (h : K ≤ V.ideal.map c) : DividedPowerEnvelope V c K hK where
  object := flatExtension V c hc
  structureMap := flatExtensionMap V c hc
  algebraMap := .ofRingHom (RingHom.id B) ((Ideal.map_id K).le.trans h)
  algebraMap_comp := RingHom.id_comp c
  homEquiv _ a :=
    { toFun q := ⟨(IdealPair.Hom.ofDPMorphism q.val).comp
          (.ofRingHom (RingHom.id B) ((Ideal.map_id K).le.trans h)),
        IdealPair.Hom.ext_toRingHom _ _ (congrArg DPMorphism.toRingHom q.property)⟩
      invFun t := ⟨flatExtensionLift hc a t.val.toRingHom (congrArg IdealPair.Hom.toRingHom t.property),
        dpMorphism_ext (congrArg IdealPair.Hom.toRingHom t.property)⟩
      left_inv _ := Subtype.ext (dpMorphism_ext rfl)
      right_inv _ := Subtype.ext (IdealPair.Hom.ext_toRingHom _ _ rfl) }
  homEquiv_apply _ _ _ := rfl

/-- The divided power ring of the envelope is the flat extension itself. -/
theorem flatEnvelope_object (hc : c.Flat) (K : Ideal B) (hK : V.ideal.map c ≤ K)
    (h : K ≤ V.ideal.map c) : (flatEnvelope hc K hK h).object = flatExtension V c hc := by rfl

/-- The map of `B` to its envelope is the identity. -/
theorem flatEnvelope_algebraMap (hc : c.Flat) (K : Ideal B) (hK : V.ideal.map c ≤ K)
    (h : K ≤ V.ideal.map c) (x : B) : (flatEnvelope hc K hK h).algebraMap.toRingHom x = x := by rfl

end Universal

end Masullo.PartII.Chapter3.EtaleMixed.SmoothLift
