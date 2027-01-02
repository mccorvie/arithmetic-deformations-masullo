module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Orders
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.Limits.Perfect

/-!
# The tower of the rings `D_{c,n}`

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189. Let `c = (U, V, a)` be a base chart and let
`(D, J)` be the divided power envelope of its special fibre. The rings `D_n = D/(n! J^{[n]})`, `n ≥ 1`,
form a tower of rings.

* `ringTower`: the tower `n ↦ D_{n+1}`, indexed by `n ≥ 0`.
* `ringCone`, `ringCone_isLimit`: the ring `D̂` of `specialRing` is its limit.
* `ringTower_surjective`: the transition maps are surjective.
* `levelMap_ker_pow_eq_zero`, `ringTower_ker_isLocallyNilpotent`: every element `x` of the kernel of
  `D_{n+2} → D_{n+1}` satisfies `x^{n+2} = 0`, because `x^m = m! γ_m(x)` in `J`.
* `order_mul_le`, `levelMap_ker_mul_eq_zero`: if `n + 1` divides `n!`, then the kernel of
  `D_{n+1} → D_n` has square zero. This condition fails when `n + 1` is a prime. For such `n` only
  the nilpotence of single elements is proved here, and the theorems below use no more than that.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal

universe u

section Limits

variable {A : Type u} [CommRing A]

/-- The elements of a limit of algebras are the compatible families of elements. -/
theorem limit_elements {J : Type} [Category.{0} J] (P : J ⥤ CommAlgCat.{u} A) (y : ∀ j, P.obj j)
    (hy : ∀ {i j : J} (s : i ⟶ j), (P.map s).hom (y i) = y j) :
    ∃! x : ↑(limit P), ∀ j, (limit.π P j).hom x = y j := by
  have : PreservesLimitsOfShape J (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape J
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))
  exact (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P)⟩ y
    fun s => hy s

/-- A cone of rings is a limit if its elements are the compatible families of elements. -/
theorem isLimit_of_elements {J : Type} [Category.{0} J] {P : J ⥤ CommRingCat.{u}} (c : Cone P)
    (h : ∀ y : (∀ j, P.obj j), (∀ {i j : J} (s : i ⟶ j), (P.map s).hom (y i) = y j) →
      ∃! x : c.pt, ∀ j, (c.π.app j).hom x = y j) : Nonempty (IsLimit c) := by
  obtain ⟨t⟩ : Nonempty (IsLimit ((forget CommRingCat.{u}).mapCone c)) :=
    (Types.isLimit_iff _).mpr fun y hy => h y fun s => hy s
  have : ReflectsLimit P (forget CommRingCat.{u}) :=
    reflectsLimit_of_reflectsIsomorphisms P (forget CommRingCat.{u})
  exact ⟨isLimitOfReflects (forget CommRingCat.{u}) t⟩

end Limits

/-- The orders `n + 1` increase with `n`. -/
theorem succ_le {m n : ℕ} (h : m ≤ n) : m.succPNat ≤ n.succPNat := Nat.succ_le_succ h

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g]

section Tower

variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ring `D_{c,r} = D/(r! J^{[r]})` of a base chart. -/
@[expose] def levelRing (r : ℕ+) : CommAlgCat.{u} A := SpecialLevel ((baseSmooth g).obj (C, a)) r

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The transition map `D_{c,q} → D_{c,r}`, `r ≤ q`. -/
@[expose] def levelMap {q r : ℕ+} (h : r ≤ q) : levelRing C a q ⟶ levelRing C a r :=
  specialLevelMap (𝟙 ((baseSmooth g).obj (C, a))) h

/-- The transition maps are the identity on representatives. -/
theorem levelMap_mk {q r : ℕ+} (h : r ≤ q) (x : SpecialEnvelope ((baseSmooth g).obj (C, a))) :
    (levelMap C a h).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  congrArg (Ideal.Quotient.mk _) (specialMap_id _ x)

/-- The transition maps are surjective. -/
theorem levelMap_surjective {q r : ℕ+} (h : r ≤ q) : Function.Surjective (levelMap C a h).hom :=
  fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ x, levelMap_mk C a h x⟩

/-- The transition maps compose. -/
theorem levelMap_comp {q r m : ℕ+} (h : r ≤ q) (h' : m ≤ r) :
    levelMap C a h ≫ levelMap C a h' = levelMap C a (h'.trans h) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg (levelMap C a h').hom (levelMap_mk C a h x)).trans
      ((levelMap_mk C a h' x).trans (levelMap_mk C a (h'.trans h) x).symm))

/-- The transition map for equal orders is the identity. -/
theorem levelMap_refl (r : ℕ+) : levelMap C a (le_refl r) = 𝟙 _ :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact levelMap_mk C a le_rfl x)

/-- An element of the kernel of a transition map has a representative in `r! J^{[r]}`. -/
theorem mem_ker_levelMap {q r : ℕ+} (h : r ≤ q) {x : levelRing C a q}
    (hx : (levelMap C a h).hom x = 0) :
    ∃ y ∈ specialIdeal ((baseSmooth g).obj (C, a)) r,
      Ideal.Quotient.mk (specialIdeal ((baseSmooth g).obj (C, a)) q) y = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y, Ideal.Quotient.eq_zero_iff_mem.mp ((levelMap_mk C a h y).symm.trans hx), rfl⟩

/-- In `D/(q! J^{[q]})` the power `x^q` of the class of an element of `J` is zero. -/
private theorem class_pow (D : DividedPowerRing.{u}) (q : ℕ+) {y : D} (hy : y ∈ D.ideal) :
    (Ideal.Quotient.mk (order D q) y) ^ (q : ℕ) = 0 :=
  truncation_pow_eq_zero D q (Ideal.mem_map_of_mem _ hy)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189: "`x^n = n! γ_n(x) = 0`". Every element `x` of the
kernel of `D_{c,q} → D_{c,r}` satisfies `x^q = 0`. -/
theorem levelMap_ker_pow_eq_zero {q r : ℕ+} (h : r ≤ q) {x : levelRing C a q}
    (hx : (levelMap C a h).hom x = 0) : x ^ (q : ℕ) = 0 := by
  obtain ⟨y, hy, rfl⟩ := mem_ker_levelMap C a h hx
  exact class_pow ((baseSmooth g).obj (C, a)).presentation.pdEnvelope.object q
    (order_le_ideal _ r hy)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The tower of rings `n ↦ D_{c,n+1}`. -/
@[expose] def ringTower : ℕᵒᵖ ⥤ CommRingCat.{u} where
  obj n := CommRingCat.of (levelRing C a n.unop.succPNat)
  map s := CommRingCat.ofHom (levelMap C a (succ_le (leOfHom s.unop))).hom.toRingHom
  map_id n := CommRingCat.hom_ext (congrArg (fun z => z.hom.toRingHom)
    (levelMap_refl C a n.unop.succPNat))
  map_comp s t := CommRingCat.hom_ext (congrArg (fun z => z.hom.toRingHom)
    (levelMap_comp C a (succ_le (leOfHom s.unop)) (succ_le (leOfHom t.unop))).symm)

/-- The transition maps of the tower `ringTower` are the maps `levelMap`. -/
theorem ringTower_map (n : ℕ) : ((ringTower C a).map (homOfLE (Nat.le_succ n)).op).hom =
    (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps `D_{c,n+2} → D_{c,n+1}` are
surjective. -/
theorem ringTower_surjective (n : ℕ) :
    Function.Surjective ((ringTower C a).map (homOfLE (Nat.le_succ n)).op).hom :=
  levelMap_surjective C a (succ_le (Nat.le_succ n))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The kernels of the transition maps
`D_{c,n+2} → D_{c,n+1}` are locally nilpotent: the exponent `n + 2` suffices for every element. This is
a statement on single elements. It does not say that the kernels are nilpotent ideals. -/
theorem ringTower_ker_isLocallyNilpotent (n : ℕ) :
    (RingHom.ker ((ringTower C a).map (homOfLE (Nat.le_succ n)).op).hom).IsLocallyNilpotent :=
  fun _ hx => ⟨n + 2, levelMap_ker_pow_eq_zero C a (succ_le (Nat.le_succ n)) hx⟩

end Tower

section Cone

variable (f : X ⟶ Y) [Smooth f] (C : Chart g) (a : SimplexCategory)

/-- The projection `D̂ → D_{c,r}`. -/
@[expose] def ringProjection (r : ℕ+) : specialRing f C a ⟶ levelRing C a r :=
  (specialSystem g f).baseProj C a (OrderDual.toDual r)

/-- The projections are compatible with the transition maps. -/
theorem ringProjection_map {q r : ℕ+} (h : r ≤ q) :
    ringProjection f C a q ≫ levelMap C a h = ringProjection f C a r :=
  limit.w ((Functor.curry.obj (specialSystem g f).base).obj (C, a))
    (homOfLE h : OrderDual.toDual q ⟶ OrderDual.toDual r)

/-- The elements of `D̂` are the compatible families of elements of the rings `D_{c,r}`. -/
theorem specialRing_elements (y : ∀ r, levelRing C a r)
    (hy : ∀ {q r : ℕ+} (h : r ≤ q), (levelMap C a h).hom (y q) = y r) :
    ∃! x : specialRing f C a, ∀ r, (ringProjection f C a r).hom x = y r :=
  limit_elements ((Functor.curry.obj (specialSystem g f).base).obj (C, a))
    (fun r => y (OrderDual.ofDual r)) fun s => hy (leOfHom s)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ring `D̂` with its projections to the tower
`n ↦ D_{c,n+1}`. -/
@[expose] def ringCone : Cone (ringTower C a) where
  pt := CommRingCat.of (specialRing f C a)
  π :=
    { app := fun n => CommRingCat.ofHom (ringProjection f C a n.unop.succPNat).hom.toRingHom
      naturality := fun _ _ s => (Category.id_comp _).trans (CommRingCat.hom_ext (congrArg
        (fun z => z.hom.toRingHom) (ringProjection_map f C a (succ_le (leOfHom s.unop)))).symm) }

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ring `D̂` is the limit of the tower
`n ↦ D_{c,n+1}`, as a ring. -/
theorem ringCone_isLimit : Nonempty (IsLimit (ringCone f C a)) := by
  refine isLimit_of_elements _ fun y hy => ?_
  have le (r : ℕ+) : r ≤ r.natPred.succPNat := (PNat.succPNat_natPred r).ge
  let z : ∀ r, levelRing C a r := fun r => (levelMap C a (le r)).hom (y (op r.natPred))
  have hc {q r m : ℕ+} (h : r ≤ q) (h' : m ≤ r) (x : levelRing C a q) :
      (levelMap C a h').hom ((levelMap C a h).hom x) = (levelMap C a (h'.trans h)).hom x :=
    ConcreteCategory.congr_hom (levelMap_comp C a h h') x
  have hy' {m n : ℕ} (h : m ≤ n) : (levelMap C a (succ_le h)).hom (y (op n)) = y (op m) :=
    hy (homOfLE h).op
  have hz (n : ℕ) : z n.succPNat = y (op n) := hy' (Nat.natPred_succPNat n).ge
  obtain ⟨x, hx, hu⟩ := specialRing_elements f C a z fun {q r} h => by
    have h' : r.natPred ≤ q.natPred := PNat.natPred_le_natPred.mpr h
    exact (hc (le q) h (y (op q.natPred))).trans
      (((congrArg (levelMap C a (le r)).hom (hy' h')).symm.trans
        (hc (succ_le h') (le r) (y (op q.natPred)))).symm)
  refine ⟨x, fun n => (hx n.unop.succPNat).trans (hz n.unop), fun x' hx' => hu x' fun r => ?_⟩
  exact (ConcreteCategory.congr_hom (ringProjection_map f C a (le r)) x').symm.trans
    (congrArg (levelMap C a (le r)).hom (hx' (op r.natPred)))

end Cone

section Square

open DividedPowers

/-- If `n + 1` divides `n!`, then `(n! J^{[n]})² ⊆ (n+1)! J^{[n+1]}`. The condition fails if `n + 1` is a
prime. -/
theorem order_mul_le (D : DividedPowerRing.{u}) {n : ℕ} (hn : 1 ≤ n)
    (h : n + 1 ∣ n.factorial) : order D n * order D n ≤ order D (n + 1) := by
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  obtain ⟨u, hu, rfl⟩ := mem_order.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_order.mp hy
  obtain ⟨m, hm⟩ := h
  have huv : u * v ∈ D.dividedPowers.pdFiltration (n + 1) :=
    pdFiltration_antitone D.dividedPowers (Nat.add_le_add_left hn n)
      (pdFiltration_mul_le D.dividedPowers n n (Ideal.mul_mem_mul hu hv))
  refine mem_order.mpr ⟨(m : D) * (u * v), Ideal.mul_mem_left _ _ huv, ?_⟩
  have e : (n.factorial : D) = ((n + 1 : ℕ) : D) * (m : D) :=
    (congrArg (Nat.cast (R := D)) hm).trans (Nat.cast_mul _ _)
  rw [Nat.factorial_succ, Nat.cast_mul]
  calc _ = (n.factorial : D) * (((n + 1 : ℕ) : D) * (m : D)) * (u * v) := by ring
    _ = _ := by rw [← e]; ring

/-- If `r + 1` divides `r!`, then the kernel of `D_{c,r+1} → D_{c,r}` has square zero. No statement of
this kind is used in the other files, since `r + 1` may be a prime. -/
theorem levelMap_ker_mul_eq_zero (C : Chart g) (a : SimplexCategory) (r : ℕ+)
    (h : (r : ℕ) + 1 ∣ (r : ℕ).factorial) {x y : levelRing C a (r + 1)}
    (hx : (levelMap C a (PNat.lt_add_right r 1).le).hom x = 0)
    (hy : (levelMap C a (PNat.lt_add_right r 1).le).hom y = 0) : x * y = 0 := by
  obtain ⟨x, hx', rfl⟩ := mem_ker_levelMap C a _ hx
  obtain ⟨y, hy', rfl⟩ := mem_ker_levelMap C a _ hy
  exact (map_mul (Ideal.Quotient.mk (specialIdeal ((baseSmooth g).obj (C, a)) (r + 1))) x y).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (order_mul_le _ r.pos h (Ideal.mul_mem_mul hx' hy')))

end Square

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
