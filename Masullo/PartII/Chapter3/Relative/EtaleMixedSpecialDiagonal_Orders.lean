module

public import Masullo.Foundations.DividedPowers.Factorial
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.Quotient

/-!
# The two factorial orders of a map of divided power rings

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15670).

Let `φ : (D, J) → (L, H)` be a map of divided power rings. For positive `n`, `k` we put

* `truncation D n = D/(n! J^{[n]})`, the ring `D_n` with its ideal `J_n` and the induced divided powers;
* `relativeQuotient φ n = L/(n! J^{[n]} L)`, the ring `L_n` with the image of `H` and the induced powers;
* `mixedOrderIdeal φ n k = n! J^{[n]} L + k! H^{[k]}`.

The order `n` of the base and the order `k` of the mixed envelope are independent. The quotient by
both is the quotient of `L_n` by `k! H_n^{[k]}` (`relativeQuotient_order`, `doubleQuotient`).
For `n = k` the sum is `k! H^{[k]}` (`mixedOrderIdeal_diagonal`).

No divided power ideal is assumed to be nilpotent. We only use `x ^ n = 0` for the single elements
`x` of `J_n` (`truncation_pow_eq_zero`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal

open Crystalline DividedPowers
open scoped Pointwise

universe u

/-! ### Quotients of divided power rings -/

section Quotients

variable (D : DividedPowerRing.{u}) {E T : DividedPowerRing.{u}}

/-- The quotient of a divided power ring by a sub-divided-power ideal, with the induced divided
powers on the image of the distinguished ideal. -/
@[expose] def quotientRing (K : Ideal D) (hK : D.dividedPowers.IsSubDPIdeal K) :
    DividedPowerRing.{u} :=
  .of (D ⧸ K) (D.ideal.map (Ideal.Quotient.mk K))
    (Quotient.dividedPowers D.dividedPowers (J := K)
      ((inf_eq_left.mpr hK.isSubideal).symm ▸ hK))

variable {D} {K : Ideal D}

/-- The quotient map as a map of divided power rings. -/
@[expose] def quotientMk
    (hK : D.dividedPowers.IsSubDPIdeal K) :
    DPMorphism D.dividedPowers (quotientRing D K hK).dividedPowers :=
  .mk' (Quotient.isDPMorphism D.dividedPowers (J := K)
    ((inf_eq_left.mpr hK.isSubideal).symm ▸ hK))

/-- The underlying ring map of `quotientMk`. -/
theorem quotientMk_toRingHom
    (hK : D.dividedPowers.IsSubDPIdeal K) :
    (quotientMk hK).toRingHom = Ideal.Quotient.mk K := by rfl

/-- The induced divided powers on classes. -/
theorem quotientRing_dpow
    (hK : D.dividedPowers.IsSubDPIdeal K) (k : ℕ) {x : D} (hx : x ∈ D.ideal) :
    (quotientRing D K hK).dividedPowers.dpow k (Ideal.Quotient.mk K x) =
      Ideal.Quotient.mk K (D.dividedPowers.dpow k x) :=
  Quotient.dpow_apply D.dividedPowers (J := K)
    ((inf_eq_left.mpr hK.isSubideal).symm ▸ hK) hx

/-- A map of divided power rings which vanishes on `K` factors through the quotient, as a map of
divided power rings. -/
@[expose] def quotientLift
    (hK : D.dividedPowers.IsSubDPIdeal K) (f : DPMorphism D.dividedPowers T.dividedPowers)
    (hf : K ≤ RingHom.ker f.toRingHom) :
    DPMorphism (quotientRing D K hK).dividedPowers T.dividedPowers where
  toRingHom := Ideal.Quotient.lift K f.toRingHom hf
  ideal_comp := Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr fun _ hx =>
    f.ideal_comp (Ideal.mem_map_of_mem f.toRingHom hx))
  dpow_comp := by
    intro k x hx
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
    rw [quotientRing_dpow hK k hy]
    exact f.dpow_comp y hy

/-- The factorization on classes. -/
theorem quotientLift_mk
    (hK : D.dividedPowers.IsSubDPIdeal K) (f : DPMorphism D.dividedPowers T.dividedPowers)
    (hf : K ≤ RingHom.ker f.toRingHom) (x : D) :
    (quotientLift hK f hf).toRingHom (Ideal.Quotient.mk K x) = f.toRingHom x := by rfl

/-- Maps of divided power rings out of a quotient agree if they agree on classes. -/
theorem quotientRing_hom_ext
    (hK : D.dividedPowers.IsSubDPIdeal K)
    {f g : DPMorphism (quotientRing D K hK).dividedPowers T.dividedPowers}
    (h : ∀ x : D, f.toRingHom (Ideal.Quotient.mk K x) = g.toRingHom (Ideal.Quotient.mk K x)) :
    f = g := by
  refine DPMorphism.ext (funext fun z => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact h x

/-- The map of quotients induced by a map of divided power rings. -/
@[expose] def quotientMap
    (hK : D.dividedPowers.IsSubDPIdeal K)
    (f : DPMorphism D.dividedPowers E.dividedPowers) {K' : Ideal E}
    (hK' : E.dividedPowers.IsSubDPIdeal K') (h : K ≤ K'.comap f.toRingHom) :
    DPMorphism (quotientRing D K hK).dividedPowers (quotientRing E K' hK').dividedPowers :=
  quotientLift hK ((quotientMk hK').comp f) fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h hx)

/-- The induced map on classes. -/
theorem quotientMap_mk
    (hK : D.dividedPowers.IsSubDPIdeal K)
    (f : DPMorphism D.dividedPowers E.dividedPowers) {K' : Ideal E}
    (hK' : E.dividedPowers.IsSubDPIdeal K') (h : K ≤ K'.comap f.toRingHom) (x : D) :
    (quotientMap hK f hK' h).toRingHom (Ideal.Quotient.mk K x) =
      Ideal.Quotient.mk K' (f.toRingHom x) := by rfl

end Quotients

/-! ### The factorial ideals of one divided power ring -/

section Order

variable (D : DividedPowerRing.{u})

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ideal `n! J^{[n]}`. -/
@[expose] def order (n : ℕ) : Ideal D := (pdSystem D.dividedPowers).level n

/-- The ideal `n! J^{[n]}` in terms of the divided power filtration. -/
theorem order_eq (n : ℕ) :
    order D n = (n.factorial : D) • D.dividedPowers.pdFiltration n := by rfl

/-- The ideals `n! J^{[n]}` decrease. -/
theorem order_antitone : Antitone (order D) := (pdSystem D.dividedPowers).anti

/-- The ideal of order one is `J`. -/
theorem order_one : order D 1 = D.ideal := by
  rw [order_eq, Nat.factorial_one, Nat.cast_one, one_smul, pdFiltration_one]

/-- For positive `n` the ideal `n! J^{[n]}` is contained in `J`. -/
theorem order_le_ideal (n : ℕ+) : order D n ≤ D.ideal :=
  (order_antitone D (Nat.one_le_iff_ne_zero.mpr n.ne_zero)).trans (order_one D).le

variable {D} in
/-- The elements of `n! J^{[n]}`. -/
theorem mem_order {n : ℕ} {x : D} :
    x ∈ order D n ↔ ∃ z ∈ D.dividedPowers.pdFiltration n, (n.factorial : D) * z = x :=
  Submodule.mem_smul_pointwise_iff_exists _ _ _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "For `z ∈ J^{[n]}` and `k ≥ 1` we have
`γ_k(n! z) = (n!)^k γ_k(z) ∈ n! J^{[n]}`." -/
theorem order_isSubDPIdeal (n : ℕ+) : D.dividedPowers.IsSubDPIdeal (order D n) where
  isSubideal := order_le_ideal D n
  dpow_mem k hk x hx := by
    obtain ⟨z, hz, rfl⟩ := mem_order.mp hx
    have hJ := D.dividedPowers.isSubDPIdeal_pdFiltration n.ne_zero
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [D.dividedPowers.dpow_mul (hJ.isSubideal hz), pow_succ, mul_assoc]
    exact (order D n).mul_mem_left _ (mem_order.mpr ⟨_, hJ.dpow_mem _ hk hz, rfl⟩)

variable {D} in
/-- The factorial ideals of a quotient by a sub-divided-power ideal are the images of the factorial
ideals. -/
theorem quotientRing_order {K : Ideal D} (hK : D.dividedPowers.IsSubDPIdeal K) (k : ℕ) :
    order (quotientRing D K hK) k = (order D k).map (Ideal.Quotient.mk K) := by
  have h := (quotientMk hK).isDPMorphism.map_pdFiltration_eq rfl k
  have hm (y : D) : ((k.factorial : ℕ) : D ⧸ K) * Ideal.Quotient.mk K y =
      Ideal.Quotient.mk K ((k.factorial : D) * y) :=
    (congrArg (· * Ideal.Quotient.mk K y) (map_natCast (Ideal.Quotient.mk K) _).symm).trans
      ((Ideal.Quotient.mk K).map_mul _ y).symm
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
  · obtain ⟨z, hz, rfl⟩ := mem_order.mp hx
    obtain ⟨y, hy, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (h.ge hz)
    exact (congrArg (· ∈ (order D k).map (Ideal.Quotient.mk K)) (hm y)).mpr
      (Ideal.mem_map_of_mem _ (mem_order.mpr ⟨y, hy, rfl⟩))
  · obtain ⟨y, hy, rfl⟩ := mem_order.mp hx
    exact mem_order.mpr ⟨Ideal.Quotient.mk K y, h.le (Ideal.mem_map_of_mem _ hy), hm y⟩

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The divided power ring `D_n = D/(n! J^{[n]})` with
the ideal `J_n = J D_n`. -/
@[expose] def truncation (n : ℕ+) : DividedPowerRing.{u} :=
  quotientRing D (order D n) (order_isSubDPIdeal D n)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ideal `J_n` is the image of `J`. -/
theorem truncation_ideal (n : ℕ+) :
    (truncation D n).ideal = D.ideal.map (Ideal.Quotient.mk (order D n)) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The divided powers of `D_n` are induced by
those of `D`. -/
theorem truncation_dpow (n : ℕ+) (k : ℕ) {x : D} (hx : x ∈ D.ideal) :
    (truncation D n).dividedPowers.dpow k (Ideal.Quotient.mk (order D n) x) =
      Ideal.Quotient.mk (order D n) (D.dividedPowers.dpow k x) :=
  quotientRing_dpow (order_isSubDPIdeal D n) k hx

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`x^n = n! γ_n(x) = 0` for every `x ∈ J_n`."
This is a statement on single elements. It does not say that `J_n` is a nilpotent ideal. -/
theorem truncation_pow_eq_zero (n : ℕ+) {x : truncation D n} (hx : x ∈ (truncation D n).ideal) :
    x ^ (n : ℕ) = 0 := by
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  refine ((Ideal.Quotient.mk (order D n)).map_pow y n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  rw [← D.dividedPowers.factorial_mul_dpow_eq_pow hy]
  exact mem_order.mpr ⟨_, D.dividedPowers.dpow_mem_pdFiltration hy, rfl⟩

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The ideal `J_n` is nil." -/
theorem truncation_ideal_le_nilradical (n : ℕ+) :
    (truncation D n).ideal ≤ nilradical (truncation D n) :=
  fun _ hx => mem_nilradical.mpr ⟨n, truncation_pow_eq_zero D n hx⟩

/-- The factorial ideal of order `n` of `D_n` vanishes. -/
theorem truncation_order (n : ℕ+) : order (truncation D n) n = ⊥ :=
  (quotientRing_order (order_isSubDPIdeal D n) n).trans (Ideal.map_quotient_self _)

end Order

/-! ### The base order and the mixed order -/

section Iterated

variable {R : Type*} [CommRing R] (I J : Ideal R)

/-- The quotient of `R/I` by the image of `J` is `R/(I + J)`. -/
@[expose] def quotientSupEquiv (K : Ideal (R ⧸ I)) (h : K = J.map (Ideal.Quotient.mk I)) :
    ((R ⧸ I) ⧸ K) ≃+* R ⧸ (I ⊔ J) :=
  (Ideal.quotEquivOfEq h).trans (DoubleQuot.quotQuotEquivQuotSup I J)

/-- The comparison on classes. -/
theorem quotientSupEquiv_mk (K : Ideal (R ⧸ I)) (h : K = J.map (Ideal.Quotient.mk I)) (x : R) :
    quotientSupEquiv I J K h (Ideal.Quotient.mk K (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (I ⊔ J) x := by rfl

end Iterated

section TwoOrders

variable {D L : DividedPowerRing.{u}} (φ : DPMorphism D.dividedPowers L.dividedPowers)

/-- A map of divided power rings respects the factorial ideals. -/
theorem order_map_le (n : ℕ) : (order D n).map φ.toRingHom ≤ order L n :=
  Ideal.map_le_iff_le_comap.mpr (pd_le φ.isDPMorphism n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ideal `n! J^{[n]} L`. -/
@[expose] def baseIdeal (n : ℕ+) : Ideal L := (order D n).map φ.toRingHom

/-- The ideal `n! J^{[n]} L` is stable under the divided powers of `H`. -/
theorem baseIdeal_isSubDPIdeal (n : ℕ+) : L.dividedPowers.IsSubDPIdeal (baseIdeal φ n) :=
  isSubDPIdeal_map_of_isSubDPIdeal φ.isDPMorphism (order_isSubDPIdeal D n)

/-- The ideals `n! J^{[n]} L` decrease. -/
theorem baseIdeal_antitone : Antitone (baseIdeal φ) :=
  fun _ _ h => Ideal.map_mono (order_antitone D h)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The divided power ring
`L_n = L/(n! J^{[n]} L)`. Its divided power ideal is the image of `H`. -/
@[expose] def relativeQuotient (n : ℕ+) : DividedPowerRing.{u} :=
  quotientRing L (baseIdeal φ n) (baseIdeal_isSubDPIdeal φ n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The divided power ideal of `L_n` is the image
of `H`." -/
theorem relativeQuotient_ideal (n : ℕ+) :
    (relativeQuotient φ n).ideal = L.ideal.map (Ideal.Quotient.mk (baseIdeal φ n)) := by rfl

/-- The divided powers of `L_n` are induced by those of `L`. -/
theorem relativeQuotient_dpow (n : ℕ+) (k : ℕ) {x : L} (hx : x ∈ L.ideal) :
    (relativeQuotient φ n).dividedPowers.dpow k (Ideal.Quotient.mk (baseIdeal φ n) x) =
      Ideal.Quotient.mk (baseIdeal φ n) (L.dividedPowers.dpow k x) :=
  quotientRing_dpow (baseIdeal_isSubDPIdeal φ n) k hx

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The structure map `D_n → L_n`, a map of divided
power rings. -/
@[expose] def relativeStructure (n : ℕ+) :
    DPMorphism (truncation D n).dividedPowers (relativeQuotient φ n).dividedPowers :=
  quotientMap (order_isSubDPIdeal D n) φ (baseIdeal_isSubDPIdeal φ n) Ideal.le_comap_map

/-- The structure map `D_n → L_n` on classes. -/
theorem relativeStructure_mk (n : ℕ+) (x : D) :
    (relativeStructure φ n).toRingHom (Ideal.Quotient.mk (order D n) x) =
      Ideal.Quotient.mk (baseIdeal φ n) (φ.toRingHom x) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ideal `n! J^{[n]} L + k! H^{[k]}` with the
order `n` of the base and the order `k` of the mixed envelope. -/
@[expose] def mixedOrderIdeal (n k : ℕ+) : Ideal L := baseIdeal φ n ⊔ order L k

/-- The ideal of the two orders is stable under the divided powers of `H`. -/
theorem mixedOrderIdeal_isSubDPIdeal (n k : ℕ+) :
    L.dividedPowers.IsSubDPIdeal (mixedOrderIdeal φ n k) :=
  isSubDPIdeal_sup (baseIdeal_isSubDPIdeal φ n) (order_isSubDPIdeal L k)

/-- The ideals decrease in both orders separately. -/
theorem mixedOrderIdeal_mono {n n' k k' : ℕ+} (hn : n ≤ n') (hk : k ≤ k') :
    mixedOrderIdeal φ n' k' ≤ mixedOrderIdeal φ n k :=
  sup_le_sup (baseIdeal_antitone φ hn) (order_antitone L hk)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "In fact the diagonal `n = k` is cofinal, and
there the sum is `k! H^{[k]}`." -/
theorem mixedOrderIdeal_diagonal (k : ℕ+) : mixedOrderIdeal φ k k = order L k :=
  sup_eq_right.mpr (order_map_le φ k)

/-- For the order `k = 1` the ideal is `H`, for every order `n` of the base. -/
theorem mixedOrderIdeal_one (n : ℕ+) : mixedOrderIdeal φ n 1 = L.ideal :=
  (sup_eq_right.mpr ((baseIdeal_isSubDPIdeal φ n).isSubideal.trans (order_one L).ge)).trans
    (order_one L)

/-- For the order `n = 1` the base contributes `J L`, and the order `k` is arbitrary. -/
theorem mixedOrderIdeal_one_left (k : ℕ+) :
    mixedOrderIdeal φ 1 k = D.ideal.map φ.toRingHom ⊔ order L k :=
  congrArg (fun I : Ideal D => I.map φ.toRingHom ⊔ order L k) (order_one D)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The diagonal ideal at any common bound of `n`
and `k` lies in the ideal of the orders `(n, k)`. -/
theorem order_le_mixedOrderIdeal {n k m : ℕ+} (hn : n ≤ m) (hk : k ≤ m) :
    order L m ≤ mixedOrderIdeal φ n k :=
  (mixedOrderIdeal_diagonal φ m).ge.trans (mixedOrderIdeal_mono φ hn hk)

/-- The ideal of the orders `(n, k)` lies in the diagonal ideal at any common lower bound. -/
theorem mixedOrderIdeal_le_order {n k m : ℕ+} (hn : m ≤ n) (hk : m ≤ k) :
    mixedOrderIdeal φ n k ≤ order L m :=
  (mixedOrderIdeal_mono φ hn hk).trans (mixedOrderIdeal_diagonal φ m).le

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The factorial ideal `k! H_n^{[k]}` of `L_n` is
the image of `k! H^{[k]}`. Here `n` and `k` are arbitrary. -/
theorem relativeQuotient_order (n : ℕ+) (k : ℕ) :
    order (relativeQuotient φ n) k = (order L k).map (Ideal.Quotient.mk (baseIdeal φ n)) :=
  quotientRing_order (baseIdeal_isSubDPIdeal φ n) k

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ring `L/(n! J^{[n]} L + k! H^{[k]})` of the
two independent orders, with the induced divided powers on the image of `H`. -/
@[expose] def twoOrderQuotient (n k : ℕ+) : DividedPowerRing.{u} :=
  quotientRing L (mixedOrderIdeal φ n k) (mixedOrderIdeal_isSubDPIdeal φ n k)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For independent `n` and `k` the quotient of
`L_n` by its own factorial ideal `k! H_n^{[k]}` is `L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def doubleQuotient (n k : ℕ+) :
    (relativeQuotient φ n ⧸ order (relativeQuotient φ n) k) ≃+* L ⧸ mixedOrderIdeal φ n k :=
  quotientSupEquiv (baseIdeal φ n) (order L k) _ (relativeQuotient_order φ n k)

/-- The comparison of the iterated and the joint quotient on classes. -/
theorem doubleQuotient_mk (n k : ℕ+) (x : L) :
    doubleQuotient φ n k (Ideal.Quotient.mk (order (relativeQuotient φ n) k)
      (Ideal.Quotient.mk (baseIdeal φ n) x)) = Ideal.Quotient.mk (mixedOrderIdeal φ n k) x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps in the two orders. -/
@[expose] def twoOrderTransition {n n' k k' : ℕ+} (hn : n ≤ n') (hk : k ≤ k') :
    L ⧸ mixedOrderIdeal φ n' k' →+* L ⧸ mixedOrderIdeal φ n k :=
  Ideal.Quotient.factor (mixedOrderIdeal_mono φ hn hk)

/-- The transition maps on classes. -/
theorem twoOrderTransition_mk {n n' k k' : ℕ+} (hn : n ≤ n') (hk : k ≤ k') (x : L) :
    twoOrderTransition φ hn hk (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "These quotients, and each tower with `n` fixed,
have surjective transition maps in the factorial order." -/
theorem twoOrderTransition_surjective {n n' k k' : ℕ+} (hn : n ≤ n') (hk : k ≤ k') :
    Function.Surjective (twoOrderTransition φ hn hk) :=
  Ideal.Quotient.factor_surjective (mixedOrderIdeal_mono φ hn hk)

/-- The transition maps compose. -/
theorem twoOrderTransition_comp {n₀ n₁ n₂ k₀ k₁ k₂ : ℕ+} (hn : n₀ ≤ n₁) (hn₁ : n₁ ≤ n₂)
    (hk : k₀ ≤ k₁) (hk₁ : k₁ ≤ k₂) :
    (twoOrderTransition φ hn hk).comp (twoOrderTransition φ hn₁ hk₁) =
      twoOrderTransition φ (hn.trans hn₁) (hk.trans hk₁) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

end TwoOrders

/-! ### Changes of both divided power rings -/

section Change

variable {D L D₁ L₁ D₂ L₂ : DividedPowerRing.{u}}
  {φ : DPMorphism D.dividedPowers L.dividedPowers}
  {φ₁ : DPMorphism D₁.dividedPowers L₁.dividedPowers}
  {φ₂ : DPMorphism D₂.dividedPowers L₂.dividedPowers}

/-- A commutative square of maps of divided power rings from `φ : D → L` to `φ₁ : D₁ → L₁`. -/
@[ext] structure Change (φ : DPMorphism D.dividedPowers L.dividedPowers)
    (φ₁ : DPMorphism D₁.dividedPowers L₁.dividedPowers) where
  base : DPMorphism D.dividedPowers D₁.dividedPowers
  total : DPMorphism L.dividedPowers L₁.dividedPowers
  comm : total.toRingHom.comp φ.toRingHom = φ₁.toRingHom.comp base.toRingHom

namespace Change

variable (φ) in
/-- The identity square. -/
@[expose] def refl : Change φ φ := ⟨.id _, .id _, rfl⟩

/-- Composition of squares. -/
@[expose] def trans (c : Change φ φ₁) (d : Change φ₁ φ₂) : Change φ φ₂ where
  base := d.base.comp c.base
  total := d.total.comp c.total
  comm := by
    refine RingHom.ext fun x => ?_
    exact (congrArg d.total.toRingHom (RingHom.congr_fun c.comm x)).trans
      (RingHom.congr_fun d.comm (c.base.toRingHom x))

variable (c : Change φ φ₁) (d : Change φ₁ φ₂)

/-- A change of divided power rings carries `n! J^{[n]} L` into `n! J₁^{[n]} L₁`. -/
theorem baseIdeal_le {n n₁ : ℕ+} (hn : n₁ ≤ n) :
    baseIdeal φ n ≤ (baseIdeal φ₁ n₁).comap c.total.toRingHom := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
  have h := RingHom.congr_fun c.comm x
  refine (congrArg (· ∈ baseIdeal φ₁ n₁) h).mpr (Ideal.mem_map_of_mem φ₁.toRingHom ?_)
  exact order_antitone D₁ hn (pd_le c.base.isDPMorphism n hx)

/-- A change of divided power rings respects both orders separately. -/
theorem mixedOrderIdeal_le {n n₁ k k₁ : ℕ+} (hn : n₁ ≤ n) (hk : k₁ ≤ k) :
    mixedOrderIdeal φ n k ≤ (mixedOrderIdeal φ₁ n₁ k₁).comap c.total.toRingHom :=
  sup_le ((c.baseIdeal_le hn).trans (Ideal.comap_mono le_sup_left))
    (((order_antitone L hk).trans (pd_le c.total.isDPMorphism k₁)).trans
      (Ideal.comap_mono le_sup_right))

/-- The map `D_n → (D₁)_{n₁}` of a change, for `n₁ ≤ n`. -/
@[expose] def truncationMap {n n₁ : ℕ+} (hn : n₁ ≤ n) :
    DPMorphism (truncation D n).dividedPowers (truncation D₁ n₁).dividedPowers :=
  quotientMap (order_isSubDPIdeal D n) c.base (order_isSubDPIdeal D₁ n₁)
    ((order_antitone D hn).trans (pd_le c.base.isDPMorphism n₁))

/-- The map `L_n → (L₁)_{n₁}` of a change, for `n₁ ≤ n`. -/
@[expose] def relativeMap {n n₁ : ℕ+} (hn : n₁ ≤ n) :
    DPMorphism (relativeQuotient φ n).dividedPowers (relativeQuotient φ₁ n₁).dividedPowers :=
  quotientMap (baseIdeal_isSubDPIdeal φ n) c.total (baseIdeal_isSubDPIdeal φ₁ n₁) (c.baseIdeal_le hn)

/-- The map `D_n → (D₁)_{n₁}` on classes. -/
theorem truncationMap_mk {n n₁ : ℕ+} (hn : n₁ ≤ n) (x : D) :
    (c.truncationMap hn).toRingHom (Ideal.Quotient.mk (order D n) x) =
      Ideal.Quotient.mk (order D₁ n₁) (c.base.toRingHom x) := by rfl

/-- The map `L_n → (L₁)_{n₁}` on classes. -/
theorem relativeMap_mk {n n₁ : ℕ+} (hn : n₁ ≤ n) (x : L) :
    (c.relativeMap hn).toRingHom (Ideal.Quotient.mk (baseIdeal φ n) x) =
      Ideal.Quotient.mk (baseIdeal φ₁ n₁) (c.total.toRingHom x) := by rfl

/-- The maps of `D_n` and `L_n` commute with the structure maps. -/
theorem relativeMap_structure {n n₁ : ℕ+} (hn : n₁ ≤ n) :
    (c.relativeMap hn).comp (relativeStructure φ n) =
      (relativeStructure φ₁ n₁).comp (c.truncationMap hn) :=
  quotientRing_hom_ext (order_isSubDPIdeal D n) fun x =>
    congrArg (Ideal.Quotient.mk (baseIdeal φ₁ n₁)) (RingHom.congr_fun c.comm x)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map of the quotients by the two orders
given by a change of divided power rings, with independent decreases of `n` and `k`. -/
@[expose] def twoOrderMap {n n₁ k k₁ : ℕ+} (hn : n₁ ≤ n) (hk : k₁ ≤ k) :
    L ⧸ mixedOrderIdeal φ n k →+* L₁ ⧸ mixedOrderIdeal φ₁ n₁ k₁ :=
  Ideal.quotientMap _ c.total.toRingHom (c.mixedOrderIdeal_le hn hk)

/-- The map of the quotients by the two orders on classes. -/
theorem twoOrderMap_mk {n n₁ k k₁ : ℕ+} (hn : n₁ ≤ n) (hk : k₁ ≤ k) (x : L) :
    c.twoOrderMap hn hk (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (c.total.toRingHom x) := by rfl

/-- The identity change gives the transition maps. -/
theorem twoOrderMap_refl {n n₁ k k₁ : ℕ+} (hn : n₁ ≤ n) (hk : k₁ ≤ k) :
    (refl φ).twoOrderMap hn hk = twoOrderTransition φ hn hk :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

/-- The maps of the quotients by the two orders compose, in both orders. -/
theorem twoOrderMap_trans {n n₁ n₂ k k₁ k₂ : ℕ+} (hn : n₁ ≤ n) (hn₁ : n₂ ≤ n₁) (hk : k₁ ≤ k)
    (hk₁ : k₂ ≤ k₁) : (c.trans d).twoOrderMap (hn₁.trans hn) (hk₁.trans hk) =
      (d.twoOrderMap hn₁ hk₁).comp (c.twoOrderMap hn hk) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

end Change

end Change

end Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal
