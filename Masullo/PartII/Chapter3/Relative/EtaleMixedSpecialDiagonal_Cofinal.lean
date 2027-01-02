module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Orders
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Cofinality of the diagonal for two independent orders

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15655–15670): for the completion `L̂` of `L`
along the ideals `k! H^{[k]}` one has `L̂ = lim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})`, since the diagonal
`n = k` is cofinal.

* `diagonal_initial`: the diagonal `ℕ+ᵒᵈ ⥤ (ℕ+ × ℕ+)ᵒᵈ` is an initial functor, so it may be used for
  limits with values in any category;
* `twoOrderDiagram`, `diagonalIso`: the diagram of the two orders and its restriction to the diagonal;
* `twoOrderLimit`, `twoOrderEquiv`: the explicit ring of compatible families and the isomorphism
  from `L̂`, with the coordinates in both directions;
* `rowMap`, `iteratedLimit`, `iteratedEquiv`: the limit taken first in `k` with `n` fixed, and then
  in `n`. The row at `n` is the factorial completion of `L_n`;
* naturality of all maps for changes of both divided power rings.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal

open CategoryTheory Crystalline DividedPowers

universe u

/-! ### The diagonal as a functor -/

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The diagonal `k ↦ (k, k)` of the two orders. -/
@[expose] def diagonal : ℕ+ᵒᵈ ⥤ (ℕ+ × ℕ+)ᵒᵈ :=
  Monotone.functor (f := fun k : ℕ+ᵒᵈ => OrderDual.toDual (OrderDual.ofDual k, OrderDual.ofDual k))
    fun _ _ h => ⟨h, h⟩

/-- The value of the diagonal. -/
theorem diagonal_obj (k : ℕ+ᵒᵈ) :
    diagonal.obj k = OrderDual.toDual (OrderDual.ofDual k, OrderDual.ofDual k) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The diagonal `n = k` is cofinal": the diagonal
is an initial functor on the inverse system of pairs of orders. -/
theorem diagonal_initial : diagonal.Initial :=
  Functor.initial_of_exists_of_isCofiltered diagonal
    (fun p => ⟨OrderDual.toDual (max (OrderDual.ofDual p).1 (OrderDual.ofDual p).2),
      ⟨homOfLE ⟨le_max_left _ _, le_max_right _ _⟩⟩⟩)
    (fun {_ c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩)

section Diagram

variable {D L : DividedPowerRing.{u}} (φ : DPMorphism D.dividedPowers L.dividedPowers)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The rings `L/(n! J^{[n]} L + k! H^{[k]})` as a
diagram on pairs of independent orders. -/
@[expose] def twoOrderDiagram : (ℕ+ × ℕ+)ᵒᵈ ⥤ CommRingCat.{u} where
  obj p := CommRingCat.of (L ⧸ mixedOrderIdeal φ (OrderDual.ofDual p).1 (OrderDual.ofDual p).2)
  map s := CommRingCat.ofHom (twoOrderTransition φ (leOfHom s).1 (leOfHom s).2)
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))
  map_comp _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

variable (L) in
/-- The quotients `L/(k! H^{[k]})` as a diagram. -/
@[expose] def orderDiagram : ℕ+ᵒᵈ ⥤ CommRingCat.{u} where
  obj k := CommRingCat.of (L ⧸ order L (OrderDual.ofDual k : ℕ+))
  map s := CommRingCat.ofHom (Ideal.Quotient.factor (order_antitone L (leOfHom s)))
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))
  map_comp _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On the diagonal the diagram of the two orders is
the tower of the quotients `L/(k! H^{[k]})`. -/
@[expose] def diagonalIso : diagonal ⋙ twoOrderDiagram φ ≅ orderDiagram L :=
  NatIso.ofComponents
    (fun k : ℕ+ᵒᵈ => RingEquiv.toCommRingCatIso (R := L ⧸ mixedOrderIdeal φ _ _) (S := L ⧸ order L _)
      (Ideal.quotEquivOfEq (mixedOrderIdeal_diagonal φ (OrderDual.ofDual k))))
    fun _ => CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

/-- The comparison on the diagonal on classes. -/
theorem diagonalIso_hom_mk (k : ℕ+ᵒᵈ) (x : L) :
    ((diagonalIso φ).hom.app k).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by rfl

end Diagram

/-! ### The joint limit -/

section Limit

variable {D L : DividedPowerRing.{u}} (φ : DPMorphism D.dividedPowers L.dividedPowers)

variable (L) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The factorial completion
`L̂ = lim_k L/(k! H^{[k]})`. The index `k = 0` contributes the zero ring. -/
@[expose] def completion : Subring (∀ k, L ⧸ (pdSystem L.dividedPowers).level k) :=
  (pdSystem L.dividedPowers).limit

/-- Every coordinate of an element of the completion has a representative which also represents all
lower coordinates. -/
theorem completion_representative (x : completion L) (m : ℕ) :
    ∃ y : L, ∀ k ≤ m, x.val k = Ideal.Quotient.mk (order L k) y := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val m)
  exact ⟨y, fun k hk => ((pdSystem L.dividedPowers).compat x hk).symm.trans
    (congrArg (Ideal.Quotient.factor ((pdSystem L.dividedPowers).anti hk)) hy.symm)⟩

/-- Elements of the completion agree if their coordinates of positive order agree. -/
theorem completion_ext {x y : completion L} (h : ∀ k : ℕ+, x.val k = y.val k) : x = y := by
  refine Subtype.ext (funext fun k => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ((pdSystem L.dividedPowers).compat x (Nat.zero_le 1)).symm.trans
      ((congrArg (Ideal.Quotient.factor ((pdSystem L.dividedPowers).anti (Nat.zero_le 1)))
        (h 1)).trans ((pdSystem L.dividedPowers).compat y (Nat.zero_le 1)))
  · exact h ⟨k, hk⟩

/-- A sequence of elements of `L` whose differences lie in the factorial ideals of positive order
defines an element of the completion. -/
theorem exists_completion (y : ℕ+ → L)
    (hy : ∀ k m : ℕ+, k ≤ m → y m - y k ∈ order L k) :
    ∃ x : completion L, ∀ k : ℕ+, x.val k = Ideal.Quotient.mk (order L k) (y k) := by
  refine ⟨⟨fun k => Ideal.Quotient.mk _ (y k.toPNat'), ?_⟩, fun k => ?_⟩
  · unfold completion System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro k
    refine Ideal.Quotient.eq.mpr ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h : (pdSystem L.dividedPowers).level 0 = ⊤ := by
        change order L 0 = ⊤
        rw [order_eq, Nat.factorial_zero, Nat.cast_one, one_smul, pdFiltration_zero]
      exact h ▸ Submodule.mem_top
    · have h := hy k.toPNat' (k + 1).toPNat' (PNat.coe_le_coe _ _ |>.mp (by
        rw [Nat.toPNat'_coe, Nat.toPNat'_coe]
        split_ifs <;> omega))
      have hc : ((k.toPNat' : ℕ+) : ℕ) = k := PNat.toPNat'_coe hk
      rw [hc] at h
      exact h
  · exact congrArg (fun i : ℕ+ => Ideal.Quotient.mk (order L k) (y i)) (PNat.coe_toPNat' k)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ring
`lim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})` of families compatible in both orders. -/
@[expose] def twoOrderLimit :
    Subring (∀ p : ℕ+ × ℕ+, L ⧸ mixedOrderIdeal φ p.1 p.2) where
  carrier := {x | ∀ (p q : ℕ+ × ℕ+) (h : p ≤ q), twoOrderTransition φ h.1 h.2 (x q) = x p}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' hx hy p q h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx p q h) (hy p q h))
  mul_mem' hx hy p q h := (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx p q h) (hy p q h))
  neg_mem' hx p q h := (map_neg _ _).trans (congrArg Neg.neg (hx p q h))

/-- Membership in the limit of the two orders. -/
theorem mem_twoOrderLimit {x : ∀ p : ℕ+ × ℕ+, L ⧸ mixedOrderIdeal φ p.1 p.2} :
    x ∈ twoOrderLimit φ ↔
      ∀ (p q : ℕ+ × ℕ+) (h : p ≤ q), twoOrderTransition φ h.1 h.2 (x q) = x p := Iff.rfl

/-- The coordinate of the orders `(n, k)` of an element of `L̂`, computed from the coordinate of order
`max n k`. -/
@[expose] def twoOrderCoordinate (n k : ℕ+) : completion L →+* L ⧸ mixedOrderIdeal φ n k :=
  (Ideal.Quotient.factor (order_le_mixedOrderIdeal φ (le_max_left n k) (le_max_right n k))).comp
    ((Pi.evalRingHom _ ((max n k : ℕ+) : ℕ)).comp (completion L).subtype)

/-- A common representative at any order `m ≥ n, k` computes the coordinate `(n, k)`. -/
theorem twoOrderCoordinate_mk {n k m : ℕ+} (hn : n ≤ m) (hk : k ≤ m) (x : completion L) (y : L)
    (hy : x.val m = Ideal.Quotient.mk (order L m) y) :
    twoOrderCoordinate φ n k x = Ideal.Quotient.mk (mixedOrderIdeal φ n k) y := by
  have h : x.val (max n k : ℕ+) = Ideal.Quotient.mk (order L (max n k : ℕ+)) y :=
    ((pdSystem L.dividedPowers).compat x (PNat.coe_le_coe _ _ |>.mpr (max_le hn hk))).symm.trans
      (congrArg (Ideal.Quotient.factor _) hy)
  exact congrArg (Ideal.Quotient.factor (order_le_mixedOrderIdeal φ (le_max_left n k)
    (le_max_right n k))) h

/-- The map from `L̂` to the limit in both orders. -/
@[expose] def toTwoOrderLimit : completion L →+* twoOrderLimit φ :=
  (RingHom.pi fun p : ℕ+ × ℕ+ => twoOrderCoordinate φ p.1 p.2).codRestrict (twoOrderLimit φ)
    fun x p q h => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (max q.1 q.2 : ℕ+))
      exact (congrArg (twoOrderTransition φ h.1 h.2) (twoOrderCoordinate_mk φ (le_max_left _ _)
        (le_max_right _ _) x y hy.symm)).trans (twoOrderCoordinate_mk φ
          (h.1.trans (le_max_left _ _)) (h.2.trans (le_max_right _ _)) x y hy.symm).symm

/-- The coordinates of `toTwoOrderLimit`. -/
theorem toTwoOrderLimit_val (x : completion L) (p : ℕ+ × ℕ+) :
    (toTwoOrderLimit φ x).val p = twoOrderCoordinate φ p.1 p.2 x := by rfl

/-- On the diagonal the coordinate `(k, k)` is the coordinate `k`. -/
theorem twoOrderCoordinate_diagonal (k : ℕ+) (x : completion L) :
    Ideal.quotEquivOfEq (mixedOrderIdeal_diagonal φ k) (twoOrderCoordinate φ k k x) = x.val k := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (congrArg _ (twoOrderCoordinate_mk φ le_rfl le_rfl x y hy.symm)).trans hy

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The diagonal is cofinal: the map from `L̂` to the
limit in both orders is bijective. -/
theorem toTwoOrderLimit_bijective : Function.Bijective (toTwoOrderLimit φ) := by
  constructor
  · intro x y h
    refine completion_ext fun k => ?_
    have e : twoOrderCoordinate φ k k x = twoOrderCoordinate φ k k y :=
      congrArg (fun z : twoOrderLimit φ => z.val (k, k)) h
    exact (twoOrderCoordinate_diagonal φ k x).symm.trans
      ((congrArg _ e).trans (twoOrderCoordinate_diagonal φ k y))
  · intro z
    choose y hy using fun k : ℕ+ => Ideal.Quotient.mk_surjective (z.val (k, k))
    have hz (k m : ℕ+) (h : k ≤ m) : Ideal.Quotient.mk (mixedOrderIdeal φ k k) (y m) =
        Ideal.Quotient.mk (mixedOrderIdeal φ k k) (y k) :=
      (congrArg (twoOrderTransition φ h h) (hy m)).trans
        ((z.property (k, k) (m, m) ⟨h, h⟩).trans (hy k).symm)
    obtain ⟨x, hx⟩ := exists_completion y fun k m h =>
      (mixedOrderIdeal_diagonal φ k).le (Ideal.Quotient.eq.mp (hz k m h))
    refine ⟨x, Subtype.ext (funext fun p => ?_)⟩
    let m := max p.1 p.2
    refine (twoOrderCoordinate_mk φ (le_max_left _ _) (le_max_right _ _) x (y m) (hx m)).trans ?_
    exact (congrArg (twoOrderTransition φ (le_max_left p.1 p.2) (le_max_right p.1 p.2)) (hy m)).trans
      (z.property p (m, m) ⟨le_max_left _ _, le_max_right _ _⟩)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189.
`L̂ = lim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def twoOrderEquiv : completion L ≃+* twoOrderLimit φ :=
  RingEquiv.ofBijective (toTwoOrderLimit φ) (toTwoOrderLimit_bijective φ)

/-- The coordinates of the isomorphism. -/
theorem twoOrderEquiv_val (x : completion L) (p : ℕ+ × ℕ+) :
    (twoOrderEquiv φ x).val p = twoOrderCoordinate φ p.1 p.2 x := by rfl

/-- The inverse isomorphism reads the coordinates on the diagonal. -/
theorem twoOrderEquiv_symm_val (z : twoOrderLimit φ) (k : ℕ+) :
    ((twoOrderEquiv φ).symm z).val k =
      Ideal.quotEquivOfEq (mixedOrderIdeal_diagonal φ k) (z.val (k, k)) :=
  (twoOrderCoordinate_diagonal φ k _).symm.trans (congrArg (fun w : twoOrderLimit φ =>
    Ideal.quotEquivOfEq (mixedOrderIdeal_diagonal φ k) (w.val (k, k)))
      ((twoOrderEquiv φ).apply_symm_apply z))

end Limit

/-! ### The limit in the mixed order for a fixed base order -/

section Iterated

variable {D L : DividedPowerRing.{u}} (φ : DPMorphism D.dividedPowers L.dividedPowers)

/-- A map of divided power rings induces a map of the factorial completions. -/
@[expose] def completionMap {E F : DividedPowerRing.{u}}
    (f : DPMorphism E.dividedPowers F.dividedPowers) : completion E →+* completion F :=
  (pdSystem E.dividedPowers).map (pdSystem F.dividedPowers) f.toRingHom id monotone_id
    (pd_le f.isDPMorphism)

/-- The coordinates of a map of completions in terms of representatives. -/
theorem completionMap_mk {E F : DividedPowerRing.{u}}
    (f : DPMorphism E.dividedPowers F.dividedPowers) (x : completion E) (k : ℕ) (y : E)
    (hy : x.val k = Ideal.Quotient.mk (order E k) y) :
    (completionMap f x).val k = Ideal.Quotient.mk (order F k) (f.toRingHom y) :=
  congrArg (Ideal.quotientMap _ f.toRingHom (pd_le f.isDPMorphism k)) hy

/-- Maps of factorial completions compose. -/
theorem completionMap_comp {E F K : DividedPowerRing.{u}}
    (f : DPMorphism E.dividedPowers F.dividedPowers)
    (h : DPMorphism F.dividedPowers K.dividedPowers) (x : completion E) :
    completionMap (h.comp f) x = completionMap h (completionMap f x) := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (completionMap_mk (h.comp f) x k y hy.symm).trans
    (completionMap_mk h _ k _ (completionMap_mk f x k y hy.symm)).symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `L̂` to the factorial completion
`lim_k L_n/(k! H_n^{[k]})` of `L_n`, for a fixed order `n` of the base. -/
@[expose] def rowMap (n : ℕ+) : completion L →+* completion (relativeQuotient φ n) :=
  completionMap (quotientMk (baseIdeal_isSubDPIdeal φ n))

/-- The rows in terms of representatives. -/
theorem rowMap_mk (n : ℕ+) (x : completion L) (k : ℕ) (y : L)
    (hy : x.val k = Ideal.Quotient.mk (order L k) y) :
    (rowMap φ n x).val k = Ideal.Quotient.mk (order (relativeQuotient φ n) k)
      (Ideal.Quotient.mk (baseIdeal φ n) y) :=
  completionMap_mk (quotientMk (baseIdeal_isSubDPIdeal φ n)) x k y hy

/-- The coordinate `k` of the row `n` is the coordinate `(n, k)` of the two orders. -/
theorem rowMap_coordinate (n k : ℕ+) (x : completion L) :
    doubleQuotient φ n k ((rowMap φ n x).val k) = twoOrderCoordinate φ n k x := by
  obtain ⟨y, hy⟩ := completion_representative x (max n k : ℕ+)
  exact (congrArg (doubleQuotient φ n k) (completionMap_mk _ x k y
    (hy k (PNat.coe_le_coe _ _ |>.mpr (le_max_right n k))))).trans
      (twoOrderCoordinate_mk φ (le_max_left n k) (le_max_right n k) x y (hy _ le_rfl)).symm

/-- The transition maps in the order `n` of the base between the completed rows. -/
@[expose] def rowTransition {n n' : ℕ+} (h : n ≤ n') :
    completion (relativeQuotient φ n') →+* completion (relativeQuotient φ n) :=
  completionMap ((Change.refl φ).relativeMap h)

/-- The rows of an element of `L̂` are compatible. -/
theorem rowTransition_rowMap {n n' : ℕ+} (h : n ≤ n') (x : completion L) :
    rowTransition φ h (rowMap φ n' x) = rowMap φ n x := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (completionMap_mk _ _ k _ (rowMap_mk φ n' x k y hy.symm)).trans
    (rowMap_mk φ n x k y hy.symm).symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The iterated limit
`lim_n lim_k L_n/(k! H_n^{[k]})`, as a limit of rings. -/
@[expose] def iteratedLimit : Subring (∀ n : ℕ+, completion (relativeQuotient φ n)) where
  carrier := {x | ∀ (n n' : ℕ+) (h : n ≤ n'), rowTransition φ h (x n') = x n}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' hx hy n n' h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx n n' h) (hy n n' h))
  mul_mem' hx hy n n' h := (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx n n' h) (hy n n' h))
  neg_mem' hx n n' h := (map_neg _ _).trans (congrArg Neg.neg (hx n n' h))

/-- The map from `L̂` to the iterated limit. -/
@[expose] def toIteratedLimit : completion L →+* iteratedLimit φ :=
  (RingHom.pi fun n => rowMap φ n).codRestrict (iteratedLimit φ)
    fun x _ _ h => rowTransition_rowMap φ h x

/-- The rows of `toIteratedLimit`. -/
theorem toIteratedLimit_val (x : completion L) (n : ℕ+) :
    (toIteratedLimit φ x).val n = rowMap φ n x := by rfl

private theorem row_step (z : iteratedLimit φ) (n n' k k' : ℕ+) (hn : n ≤ n') (hk : k ≤ k') :
    twoOrderTransition φ hn hk (doubleQuotient φ n' k' ((z.val n').val k')) =
      doubleQuotient φ n k ((z.val n).val k) := by
  obtain ⟨w, hw⟩ := completion_representative (z.val n') k'
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h := congrArg (fun t : completion (relativeQuotient φ n) => t.val k) (z.property n n' hn)
  refine (congrArg (fun t => twoOrderTransition φ hn hk (doubleQuotient φ n' k' t))
    (hw k' le_rfl)).trans ?_
  exact congrArg (doubleQuotient φ n k)
    ((completionMap_mk _ (z.val n') k _ (hw k (PNat.coe_le_coe _ _ |>.mpr hk))).symm.trans h)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The limit first in the mixed order `k`, for each
fixed `n`, and then in the base order `n` is `L̂`. -/
theorem toIteratedLimit_bijective : Function.Bijective (toIteratedLimit φ) := by
  have key (x : completion L) (z : iteratedLimit φ) : toIteratedLimit φ x = z ↔
      ∀ p : ℕ+ × ℕ+, twoOrderCoordinate φ p.1 p.2 x =
        doubleQuotient φ p.1 p.2 ((z.val p.1).val p.2) := by
    constructor
    · rintro rfl p
      exact (rowMap_coordinate φ p.1 p.2 x).symm
    · intro h
      refine Subtype.ext (funext fun n => completion_ext fun k => ?_)
      exact (doubleQuotient φ n k).injective ((rowMap_coordinate φ n k x).trans (h (n, k)))
  refine (Function.bijective_iff_existsUnique _).mpr fun z => ?_
  let w : twoOrderLimit φ := ⟨fun p => doubleQuotient φ p.1 p.2 ((z.val p.1).val p.2),
    fun p q h => row_step φ z p.1 q.1 p.2 q.2 h.1 h.2⟩
  obtain ⟨x, hx, hu⟩ := (toTwoOrderLimit_bijective φ).existsUnique w
  refine ⟨x, (key x z).mpr fun p => congrArg (fun t : twoOrderLimit φ => t.val p) hx,
    fun y hy => hu y (Subtype.ext (funext fun p => (key y z).mp hy p))⟩

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. `L̂ = lim_n lim_k L_n/(k! H_n^{[k]})`. -/
@[expose] def iteratedEquiv : completion L ≃+* iteratedLimit φ :=
  RingEquiv.ofBijective (toIteratedLimit φ) (toIteratedLimit_bijective φ)

/-- The rows of the isomorphism. -/
theorem iteratedEquiv_val (x : completion L) (n : ℕ+) :
    (iteratedEquiv φ x).val n = rowMap φ n x := by rfl

end Iterated

/-! ### Naturality -/

section Natural

variable {D L D₁ L₁ : DividedPowerRing.{u}}
  {φ : DPMorphism D.dividedPowers L.dividedPowers}
  {φ₁ : DPMorphism D₁.dividedPowers L₁.dividedPowers} (c : Change φ φ₁)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The coordinates in the two orders are natural
for changes of both divided power rings. -/
theorem twoOrderCoordinate_natural (n k : ℕ+) (x : completion L) :
    twoOrderCoordinate φ₁ n k (completionMap c.total x) =
      c.twoOrderMap le_rfl le_rfl (twoOrderCoordinate φ n k x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (max n k : ℕ+))
  exact (twoOrderCoordinate_mk φ₁ (le_max_left n k) (le_max_right n k) _ _
    (completionMap_mk c.total x _ y hy.symm)).trans (congrArg (c.twoOrderMap le_rfl le_rfl)
      (twoOrderCoordinate_mk φ (le_max_left n k) (le_max_right n k) x y hy.symm)).symm

/-- The map of the limits in both orders given by a change of divided power rings. -/
@[expose] def Change.limitMap : twoOrderLimit φ →+* twoOrderLimit φ₁ :=
  (RingHom.pi fun p : ℕ+ × ℕ+ => (c.twoOrderMap (le_refl p.1) (le_refl p.2)).comp
    ((Pi.evalRingHom _ p).comp (twoOrderLimit φ).subtype)).codRestrict (twoOrderLimit φ₁)
      fun x p q h => by
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val q)
        have hp : x.val p = Ideal.Quotient.mk (mixedOrderIdeal φ p.1 p.2) y :=
          (x.property p q h).symm.trans (congrArg (twoOrderTransition φ h.1 h.2) hy.symm)
        exact (congrArg (fun t => twoOrderTransition φ₁ h.1 h.2
          (c.twoOrderMap (le_refl q.1) (le_refl q.2) t)) hy.symm).trans
            (congrArg (c.twoOrderMap (le_refl p.1) (le_refl p.2)) hp).symm

/-- The coordinates of the map of limits. -/
theorem Change.limitMap_val (x : twoOrderLimit φ) (p : ℕ+ × ℕ+) :
    (c.limitMap x).val p = c.twoOrderMap (le_refl p.1) (le_refl p.2) (x.val p) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The isomorphism of `L̂` with the limit in both
orders is natural. -/
theorem twoOrderEquiv_natural (x : completion L) :
    twoOrderEquiv φ₁ (completionMap c.total x) = c.limitMap (twoOrderEquiv φ x) :=
  Subtype.ext (funext fun p => twoOrderCoordinate_natural c p.1 p.2 x)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completed rows are natural. -/
theorem rowMap_natural (n : ℕ+) (x : completion L) :
    rowMap φ₁ n (completionMap c.total x) =
      completionMap (c.relativeMap (le_refl n)) (rowMap φ n x) := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (rowMap_mk φ₁ n _ k _ (completionMap_mk c.total x k y hy.symm)).trans
    (completionMap_mk (c.relativeMap (le_refl n)) _ k _ (rowMap_mk φ n x k y hy.symm)).symm

end Natural

end Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal
