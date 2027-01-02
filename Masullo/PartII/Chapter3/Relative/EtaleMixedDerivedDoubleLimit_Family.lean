module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Successive

/-!
# The quotients by two orders of a family of divided power rings

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15670). Let `D_i → L_i` be a functorial
family of maps of divided power rings, indexed by a category `𝒞` (`OrderFamily`). In the application an
object of `𝒞` is a mixed chart with its two simplicial degrees. The following are functors on `𝒞` times the
orders, with values in rings:

* `OrderFamily.completed`: the completions `L̂ = lim_k L/(k! H^{[k]})`;
* `OrderFamily.twoOrders`: the quotients `L/(n! J^{[n]} L + k! H^{[k]})`;
* `OrderFamily.rows`: the completions `L̂_n = lim_k L_n/(k! H_n^{[k]})` for `n` fixed;
* `OrderFamily.diagonalTower`: the quotients `L/(k! H^{[k]})`.

The maps between them (`coordinates`, `rowCoordinates`, `rowProjections`, `diagonalCoordinates`) are
natural transformations. In each order the transition maps are surjective. For the completed rows this is
`rowTransition_surjective`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open CategoryTheory Crystalline DividedPowers SpecialDiagonal

universe u

/-! ### Maps of completions -/

section Completion

variable {E F : DividedPowerRing.{u}}

/-- Maps of divided power rings with the same underlying ring map give the same map of completions. -/
theorem completionMap_congr {f h : DPMorphism E.dividedPowers F.dividedPowers}
    (e : f.toRingHom = h.toRingHom) : completionMap f = completionMap h := by
  refine RingHom.ext fun x => Subtype.ext (funext fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (completionMap_mk f x k y hy.symm).trans ((congrArg (Ideal.Quotient.mk (order F k))
    (RingHom.congr_fun e y)).trans (completionMap_mk h x k y hy.symm).symm)

/-- The identity induces the identity of the completion. -/
theorem completionMap_of_id {f : DPMorphism E.dividedPowers E.dividedPowers}
    (e : f.toRingHom = RingHom.id E) : completionMap f = RingHom.id _ := by
  refine RingHom.ext fun x => Subtype.ext (funext fun k => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
  exact (completionMap_mk f x k y hy.symm).trans ((congrArg (Ideal.Quotient.mk (order E k))
    (RingHom.congr_fun e y)).trans hy)

/-- The completion of a divided power ring maps onto the completion of a quotient by a
sub-divided-power ideal. -/
theorem completionMap_quotientMk_surjective {K : Ideal E} (hK : E.dividedPowers.IsSubDPIdeal K) :
    Function.Surjective (completionMap (quotientMk hK)) := by
  intro z
  have rep (j : ℕ) : ∃ y : E, ∀ i ≤ j + 1, z.val i =
      Ideal.Quotient.mk (order (quotientRing E K hK) i) (Ideal.Quotient.mk K y) := by
    obtain ⟨w, hw⟩ := completion_representative z (j + 1)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨y, hw⟩
  choose y hy using rep
  have step (j : ℕ) : ∃ h ∈ order E (j + 1), y (j + 1) - y j - h ∈ K := by
    let v (i : ℕ) : quotientRing E K hK := Ideal.Quotient.mk K (y i)
    have h₁ : v (j + 1) - v j ∈ order (quotientRing E K hK) (j + 1) :=
      (Ideal.Quotient.eq (I := order (quotientRing E K hK) (j + 1))).mp ((hy (j + 1) (j + 1) (Nat.le_succ _)).symm.trans (hy j (j + 1) le_rfl))
    rw [quotientRing_order] at h₁
    obtain ⟨h, hh, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h₁
    refine ⟨h, hh, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_sub, map_sub, e]
    exact sub_self (v (j + 1) - v j)
  choose h hh hK' using step
  let w (j : ℕ) : E := y 0 + ∑ i ∈ Finset.range j, h i
  have hw (j : ℕ) : w j - y j ∈ K := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      have e : w (j + 1) - y (j + 1) = (w j - y j) - (y (j + 1) - y j - h j) := by
        simp only [w, Finset.sum_range_succ]
        ring
      rw [e]
      exact K.sub_mem ih (hK' j)
  have hd (j m : ℕ) (hj : j ≤ m) : w m - w j ∈ order E (j + 1) := by
    induction m, hj using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ m hm ih =>
      have e : w (m + 1) - w j = (w m - w j) + h m := by
        simp only [w, Finset.sum_range_succ]
        ring
      rw [e]
      exact Ideal.add_mem _ ih (order_antitone E (Nat.succ_le_succ hm) (hh m))
  obtain ⟨x, hx⟩ := exists_completion (fun k : ℕ+ => w k.natPred) fun k m hkm => by
    have := hd k.natPred m.natPred (PNat.natPred_le_natPred.mpr hkm)
    rwa [PNat.natPred_add_one] at this
  refine ⟨x, completion_ext fun k => ?_⟩
  refine (completionMap_mk (quotientMk hK) x k _ (hx k)).trans ?_
  have h₁ := hy k.natPred k (PNat.natPred_add_one k).ge
  exact (congrArg (Ideal.Quotient.mk (order (quotientRing E K hK) k))
    (Ideal.Quotient.eq.mpr (hw k.natPred))).trans h₁.symm

end Completion

section Rows

variable {D L : DividedPowerRing.{u}} (φ : DPMorphism D.dividedPowers L.dividedPowers)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completion `L̂` maps onto the completion of
`L_n`, for every order `n`. -/
theorem rowMap_surjective (n : ℕ+) : Function.Surjective (rowMap φ n) :=
  completionMap_quotientMk_surjective (baseIdeal_isSubDPIdeal φ n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completed rows have surjective transition maps
in the order `n` of the base. -/
theorem rowTransition_surjective {n n' : ℕ+} (h : n ≤ n') :
    Function.Surjective (rowTransition φ h) := fun z => by
  obtain ⟨x, rfl⟩ := rowMap_surjective φ n z
  exact ⟨rowMap φ n' x, rowTransition_rowMap φ h x⟩

end Rows

/-! ### Families -/

/-- A functorial family of maps of divided power rings `D_i → L_i`. -/
structure OrderFamily (𝒞 : Type (u + 1)) [Category.{u} 𝒞] where
  /-- The divided power ring `D_i`. -/
  base : 𝒞 → DividedPowerRing.{u}
  /-- The divided power ring `L_i`. -/
  total : 𝒞 → DividedPowerRing.{u}
  /-- The map `D_i → L_i`. -/
  hom (i : 𝒞) : DPMorphism (base i).dividedPowers (total i).dividedPowers
  /-- The change along an arrow. -/
  change {i j : 𝒞} (s : i ⟶ j) : Change (hom i) (hom j)
  /-- The change along an identity. -/
  change_id (i : 𝒞) : change (𝟙 i) = Change.refl (hom i)
  /-- The change along a composite. -/
  change_comp {i j k : 𝒞} (s : i ⟶ j) (t : j ⟶ k) : change (s ≫ t) = (change s).trans (change t)

namespace OrderFamily

variable {𝒞 : Type (u + 1)} [Category.{u} 𝒞] (Φ : OrderFamily.{u} 𝒞)

/-- The restriction of a family along a functor. -/
@[expose] def restrict {𝒟 : Type (u + 1)} [Category.{u} 𝒟] (T : 𝒟 ⥤ 𝒞) : OrderFamily.{u} 𝒟 where
  base i := Φ.base (T.obj i)
  total i := Φ.total (T.obj i)
  hom i := Φ.hom (T.obj i)
  change s := Φ.change (T.map s)
  change_id i := (congrArg Φ.change (T.map_id i)).trans (Φ.change_id _)
  change_comp s t := (congrArg Φ.change (T.map_comp s t)).trans (Φ.change_comp _ _)

/-- The completions `L̂_i = lim_k L_i/(k! H_i^{[k]})`. -/
@[expose] def completed : 𝒞 ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (completion (Φ.total i))
  map s := CommRingCat.ofHom (completionMap (Φ.change s).total)
  map_id i := CommRingCat.hom_ext (completionMap_of_id
    (congrArg (fun c : Change _ _ => c.total.toRingHom) (Φ.change_id i)))
  map_comp s t := CommRingCat.hom_ext ((completionMap_congr
    (congrArg (fun c : Change _ _ => c.total.toRingHom) (Φ.change_comp s t))).trans
      (RingHom.ext fun x => completionMap_comp (Φ.change s).total (Φ.change t).total x))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients `L/(n! J^{[n]} L + k! H^{[k]})`, as a
functor of the index and of the two independent orders. -/
@[expose] def twoOrders : 𝒞 × (ℕ+ × ℕ+)ᵒᵈ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (Φ.total i.1 ⧸
    mixedOrderIdeal (Φ.hom i.1) (OrderDual.ofDual i.2).1 (OrderDual.ofDual i.2).2)
  map s := CommRingCat.ofHom ((Φ.change s.1).twoOrderMap (leOfHom s.2).1 (leOfHom s.2).2)
  map_id i := CommRingCat.hom_ext ((congrArg (fun c : Change _ _ => c.twoOrderMap le_rfl le_rfl)
    (Φ.change_id i.1)).trans (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)))
  map_comp s t := CommRingCat.hom_ext ((congrArg (fun c : Change _ _ =>
    c.twoOrderMap ((leOfHom t.2).1.trans (leOfHom s.2).1) ((leOfHom t.2).2.trans (leOfHom s.2).2))
      (Φ.change_comp s.1 t.1)).trans
        (Change.twoOrderMap_trans _ _ (leOfHom s.2).1 (leOfHom t.2).1 (leOfHom s.2).2
          (leOfHom t.2).2))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `L_n → (L')_{n'}` along an arrow of the
index and a decrease `n' ≤ n` of the order. -/
@[expose] def rowChange {i j : 𝒞 × ℕ+ᵒᵈ} (s : i ⟶ j) :
    DPMorphism (relativeQuotient (Φ.hom i.1) (OrderDual.ofDual i.2)).dividedPowers
      (relativeQuotient (Φ.hom j.1) (OrderDual.ofDual j.2)).dividedPowers :=
  (Φ.change s.1).relativeMap (n := OrderDual.ofDual i.2) (n₁ := OrderDual.ofDual j.2) (leOfHom s.2)

/-- The map `rowChange` on classes. -/
theorem rowChange_mk {i j : 𝒞 × ℕ+ᵒᵈ} (s : i ⟶ j) (x : Φ.total i.1) :
    (Φ.rowChange s).toRingHom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (baseIdeal (Φ.hom j.1) (OrderDual.ofDual j.2))
        ((Φ.change s.1).total.toRingHom x) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completions `L̂_n = lim_k L_n/(k! H_n^{[k]})`
of the rows, as a functor of the index and of the order `n` of the base. -/
@[expose] def rows : 𝒞 × ℕ+ᵒᵈ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (completion (relativeQuotient (Φ.hom i.1) (OrderDual.ofDual i.2)))
  map s := CommRingCat.ofHom (completionMap (Φ.rowChange s))
  map_id i := CommRingCat.hom_ext (completionMap_of_id
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => congrArg (fun c : Change _ _ =>
      Ideal.Quotient.mk (baseIdeal (Φ.hom i.1) (OrderDual.ofDual i.2)) (c.total.toRingHom x))
        (Φ.change_id i.1))))
  map_comp {_ _ l} s t := CommRingCat.hom_ext ((completionMap_congr
    (h := (Φ.rowChange t).comp (Φ.rowChange s))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => congrArg (fun c : Change _ _ =>
      Ideal.Quotient.mk (baseIdeal (Φ.hom l.1) (OrderDual.ofDual l.2)) (c.total.toRingHom x))
        (Φ.change_comp s.1 t.1)))).trans
          (RingHom.ext fun x => completionMap_comp (Φ.rowChange s) (Φ.rowChange t) x))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients `L/(k! H^{[k]})` on the diagonal, as
a functor of the index and of the order. -/
@[expose] def diagonalTower : 𝒞 × ℕ+ᵒᵈ ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (Φ.total i.1 ⧸ order (Φ.total i.1) (OrderDual.ofDual i.2 : ℕ+))
  map s := CommRingCat.ofHom (Ideal.quotientMap _ (Φ.change s.1).total.toRingHom
    ((order_antitone _ (leOfHom s.2)).trans (pd_le (Φ.change s.1).total.isDPMorphism _)))
  map_id i := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x =>
    congrArg (fun c : Change _ _ => Ideal.Quotient.mk _ (c.total.toRingHom x)) (Φ.change_id i.1)))
  map_comp s t := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x =>
    congrArg (fun c : Change _ _ => Ideal.Quotient.mk _ (c.total.toRingHom x))
      (Φ.change_comp s.1 t.1)))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def coordinates : CategoryTheory.Prod.fst 𝒞 (ℕ+ × ℕ+)ᵒᵈ ⋙ Φ.completed ⟶ Φ.twoOrders where
  app i := CommRingCat.ofHom (twoOrderCoordinate (Φ.hom i.1) (OrderDual.ofDual i.2).1
    (OrderDual.ofDual i.2).2)
  naturality i j s := CommRingCat.hom_ext (RingHom.ext fun x => by
    let p := OrderDual.ofDual i.2
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val (max p.1 p.2 : ℕ+))
    have hs := leOfHom s.2
    exact (twoOrderCoordinate_mk (Φ.hom j.1) (hs.1.trans (le_max_left _ _))
      (hs.2.trans (le_max_right _ _)) _ _
        (completionMap_mk (Φ.change s.1).total x _ y hy.symm)).trans
          (congrArg ((Φ.change s.1).twoOrderMap hs.1 hs.2) (twoOrderCoordinate_mk (Φ.hom i.1)
            (le_max_left _ _) (le_max_right _ _) x y hy.symm)).symm)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L̂_n`. -/
@[expose] def rowCoordinates : CategoryTheory.Prod.fst 𝒞 ℕ+ᵒᵈ ⋙ Φ.completed ⟶ Φ.rows where
  app i := CommRingCat.ofHom (rowMap (Φ.hom i.1) (OrderDual.ofDual i.2))
  naturality i j s := CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (funext fun k => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val k)
    exact (rowMap_mk (Φ.hom j.1) _ _ k _ (completionMap_mk (Φ.change s.1).total x k y hy.symm)).trans
      (completionMap_mk (Φ.rowChange s) _ k _
        (rowMap_mk (Φ.hom i.1) _ x k y hy.symm)).symm))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps
`L̂_n → L_n/(k! H_n^{[k]}) = L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def rowProjections : CategoryTheory.Prod.fst (𝒞 × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙ Φ.rows ⟶
    splitOrders 𝒞 ⋙ Φ.twoOrders where
  app i := CommRingCat.ofHom ((doubleQuotient (Φ.hom i.1.1) (OrderDual.ofDual i.1.2)
    (OrderDual.ofDual i.2)).toRingHom.comp ((Pi.evalRingHom _ ((OrderDual.ofDual i.2 : ℕ+) : ℕ)).comp
      (completion (relativeQuotient (Φ.hom i.1.1) (OrderDual.ofDual i.1.2))).subtype))
  naturality i j s := CommRingCat.hom_ext (RingHom.ext fun x => by
    let n : ℕ+ := OrderDual.ofDual i.1.2
    let n' : ℕ+ := OrderDual.ofDual j.1.2
    let k : ℕ+ := OrderDual.ofDual i.2
    let k' : ℕ+ := OrderDual.ofDual j.2
    have hn : n' ≤ n := leOfHom s.1.2
    have hk : k' ≤ k := leOfHom s.2
    obtain ⟨w, hw⟩ := completion_representative x k
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    have h₁ := congrArg (doubleQuotient (Φ.hom j.1.1) n' k') (completionMap_mk
      (Φ.rowChange s.1) x k' _ (hw k' (PNat.coe_le_coe _ _ |>.mpr hk)))
    have h₂ := congrArg (fun z => (Φ.change s.1.1).twoOrderMap hn hk
      (doubleQuotient (Φ.hom i.1.1) n k z)) (hw k le_rfl)
    exact h₁.trans h₂.symm)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L/(k! H^{[k]})`. -/
@[expose] def diagonalCoordinates :
    CategoryTheory.Prod.fst 𝒞 ℕ+ᵒᵈ ⋙ Φ.completed ⟶ Φ.diagonalTower where
  app i := CommRingCat.ofHom ((Pi.evalRingHom _ ((OrderDual.ofDual i.2 : ℕ+) : ℕ)).comp
    (completion (Φ.total i.1)).subtype)
  naturality i j s := CommRingCat.hom_ext (RingHom.ext fun x => by
    let k : ℕ+ := OrderDual.ofDual i.2
    let k' : ℕ+ := OrderDual.ofDual j.2
    have hk : k' ≤ k := leOfHom s.2
    obtain ⟨y, hy⟩ := completion_representative x k
    exact (completionMap_mk (Φ.change s.1).total x k' y (hy k' (PNat.coe_le_coe _ _ |>.mpr hk))).trans
      (congrArg (Φ.diagonalTower.map s).hom (hy k le_rfl)).symm)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "There the sum is `k! H^{[k]}`": the restriction of
the quotients by two orders to the diagonal. -/
@[expose] def diagonalRestriction :
    Functor.prod (𝟭 𝒞) diagonal ⋙ Φ.twoOrders ≅ Φ.diagonalTower :=
  NatIso.ofComponents
    (fun i => RingEquiv.toCommRingCatIso
      (R := Φ.total i.1 ⧸ mixedOrderIdeal (Φ.hom i.1) (OrderDual.ofDual i.2) (OrderDual.ofDual i.2))
      (S := Φ.total i.1 ⧸ order (Φ.total i.1) (OrderDual.ofDual i.2 : ℕ+))
      (Ideal.quotEquivOfEq (mixedOrderIdeal_diagonal (Φ.hom i.1) (OrderDual.ofDual i.2))))
    fun _ => CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

/-- The coordinates in terms of the two orders. -/
theorem coordinates_app (i : 𝒞) (n k : ℕ+) (x : completion (Φ.total i)) :
    (Φ.coordinates.app (i, OrderDual.toDual (n, k))).hom x = twoOrderCoordinate (Φ.hom i) n k x := by
  rfl

/-- The row projections in terms of the coordinates of `L̂_n`. -/
theorem rowProjections_app (i : 𝒞) (n k : ℕ+) (x : completion (relativeQuotient (Φ.hom i) n)) :
    (Φ.rowProjections.app ((i, OrderDual.toDual n), OrderDual.toDual k)).hom x =
      doubleQuotient (Φ.hom i) n k (x.val k) := by rfl

/-- The composite `L̂ → L̂_n → L/(n! J^{[n]} L + k! H^{[k]})` is the coordinate of the orders `(n, k)`. -/
theorem rowProjections_rowCoordinates (i : (𝒞 × ℕ+ᵒᵈ) × ℕ+ᵒᵈ) :
    Φ.coordinates.app ((splitOrders 𝒞).obj i) = Φ.rowCoordinates.app i.1 ≫ Φ.rowProjections.app i :=
  CommRingCat.hom_ext (RingHom.ext fun x =>
    (rowMap_coordinate (Φ.hom i.1.1) (OrderDual.ofDual i.1.2) (OrderDual.ofDual i.2) x).symm)

/-- The coordinates on the diagonal are the coordinates of `L̂`. -/
theorem coordinates_diagonal (i : 𝒞 × ℕ+ᵒᵈ) :
    Φ.coordinates.app ((Functor.prod (𝟭 𝒞) diagonal).obj i) ≫ Φ.diagonalRestriction.hom.app i =
      Φ.diagonalCoordinates.app i :=
  CommRingCat.hom_ext (RingHom.ext fun x =>
    twoOrderCoordinate_diagonal (Φ.hom i.1) (OrderDual.ofDual i.2) x)

end OrderFamily

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
