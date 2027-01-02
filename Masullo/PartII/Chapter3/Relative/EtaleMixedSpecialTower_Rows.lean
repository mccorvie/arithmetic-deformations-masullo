module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Families
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Cofinal
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Orders

/-!
# The limit over the second order

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189: "These quotients, and each tower with `n` fixed,
have surjective transition maps in the factorial order". Let `T` be a diagram of algebras on pairs of
orders `(n, k)`, which also depends on further data `i`.

* `rows T`: the diagram `(i, n) ↦ lim_k T (i, (n, k))`.
* `rowsDiagonal T`: the map `lim_k T (i, (n, k)) → T (i, (n, n))`.
* `rowsDiagonal_families`: on compatible families in `n` this map is bijective. This is the cofinality of
  the diagonal. At a fixed `n` the map is not an isomorphism.
* `rowsLift`: a structure map into all `T (i, (n, k))` gives one into the rows.
* `rows_surjective`: for the rings `L/(n! J^{[n]} L + k! H^{[k]})` the transition maps of the rows in
  the order `n` are surjective.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SpecialDiagonal
open scoped CategoryTheory.Prod

universe u v

section Limits

variable {A : Type u} [CommRing A] {P : ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}

private theorem preserve : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
  inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))

private theorem limit_eq {x y : ↑(limit P)}
    (h : ∀ r, (limit.π P r).hom x = (limit.π P r).hom y) : x = y := by
  have := preserve (A := A)
  exact Concrete.limit_ext P x y h

private theorem limit_exists {x : ∀ r, P.obj r} (hx : x ∈ Family P) :
    ∃ y : ↑(limit P), ∀ r, (limit.π P r).hom y = x r := by
  have := preserve (A := A)
  let t : (P ⋙ forget (CommAlgCat.{u} A)).sections := ⟨x, fun {i j} s => hx s⟩
  exact ⟨(Types.isLimitEquivSections
    (isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P))).symm t,
      Types.isLimitEquivSections_symm_apply
        (isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P)) t⟩

end Limits

/-! ### Rows of a diagram on pairs of orders -/

section Rows

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]

variable (I) in
/-- The pair of two orders, as a functor. -/
@[expose] def pairing : (I × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ I × (ℕ+ × ℕ+)ᵒᵈ where
  obj x := (x.1.1, OrderDual.toDual (OrderDual.ofDual x.1.2, OrderDual.ofDual x.2))
  map s := (s.1.1, homOfLE ⟨leOfHom s.1.2, leOfHom s.2⟩)
  map_id _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext rfl (Subsingleton.elim _ _)

variable (T : I × (ℕ+ × ℕ+)ᵒᵈ ⥤ CommAlgCat.{u} A)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The limits `lim_k T (i, (n, k))` with the order `n`
fixed, as a diagram in `i` and `n`. -/
@[expose] def rows : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A := Functor.curry.obj (pairing I ⋙ T) ⋙ lim

/-- The coordinate `k` of the row `n`. -/
@[expose] def rowsProj (i : I) (n k : ℕ+ᵒᵈ) : (rows T).obj (i, n) ⟶ (pairing I ⋙ T).obj ((i, n), k) :=
  limit.π ((Functor.curry.obj (pairing I ⋙ T)).obj (i, n)) k

/-- The coordinates are natural in `i` and in both orders. -/
theorem rowsProj_naturality {i j : I} {n n' k k' : ℕ+ᵒᵈ} (s : i ⟶ j) (t : n ⟶ n') (r : k ⟶ k') :
    rowsProj T i n k ≫ (pairing I ⋙ T).map (((s, t), r) : ((i, n), k) ⟶ ((j, n'), k')) =
      (rows T).map ((s, t) : (i, n) ⟶ (j, n')) ≫ rowsProj T j n' k' :=
  curry_projection (pairing I ⋙ T) ((s, t) : (i, n) ⟶ (j, n')) r

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of the rows to the diagonal
`n = k`. -/
@[expose] def rowsDiagonal : rows T ⟶ Functor.prod (𝟭 I) diagonal ⋙ T where
  app x := rowsProj T x.1 x.2 x.2
  naturality _ _ s := (rowsProj_naturality T s.1 s.2 s.2).symm

variable {T} in
/-- The cone of a natural map into `T (i, (n, k))` from an object which does not depend on `k`. -/
@[expose] def rowsCone {B : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (σ : Functor.prod (𝟭 I) firstOrder ⋙ B ⟶ T) (x : I × ℕ+ᵒᵈ) :
    Cone ((Functor.curry.obj (pairing I ⋙ T)).obj x) where
  pt := B.obj x
  π :=
    { app := fun k => σ.app ((pairing I).obj (x, k))
      naturality := fun k k' t => by
        have h := σ.naturality ((pairing I).map ((𝟙 x, t) : (x, k) ⟶ (x, k')))
        have e : (Functor.prod (𝟭 I) firstOrder ⋙ B).map
            ((pairing I).map ((𝟙 x, t) : (x, k) ⟶ (x, k'))) = 𝟙 (B.obj x) :=
          (congrArg B.map (Prod.ext rfl (Subsingleton.elim _ _))).trans (B.map_id x)
        exact (congrArg (· ≫ σ.app ((pairing I).obj (x, k'))) e).symm.trans h }

variable {T} in
private theorem rowsCone_proj {B : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (σ : Functor.prod (𝟭 I) firstOrder ⋙ B ⟶ T) (x : I × ℕ+ᵒᵈ) (k : ℕ+ᵒᵈ) :
    limit.lift ((Functor.curry.obj (pairing I ⋙ T)).obj x) (rowsCone σ x) ≫ rowsProj T x.1 x.2 k =
      σ.app ((pairing I).obj (x, k)) :=
  limit.lift_π (rowsCone σ x) k

private theorem lift_paste {E : Type*} [Category* E] {a b c d p q : E} {m : a ⟶ b} {l : b ⟶ c}
    {π : c ⟶ q} {l' : a ⟶ d} {m' : d ⟶ c} {π' : d ⟶ p} {t : p ⟶ q} {σ : b ⟶ q} {σ' : a ⟶ p}
    (h₁ : l ≫ π = σ) (h₂ : l' ≫ π' = σ') (h₃ : π' ≫ t = m' ≫ π) (h₄ : m ≫ σ = σ' ≫ t) :
    (m ≫ l) ≫ π = (l' ≫ m') ≫ π := by
  rw [Category.assoc, h₁, h₄, ← h₂, Category.assoc, h₃, Category.assoc]

variable {T} in
/-- The maps into the rows which are given by a natural map into `T (i, (n, k))` are natural. -/
theorem rowsCone_naturality {B : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (σ : Functor.prod (𝟭 I) firstOrder ⋙ B ⟶ T) {x y : I × ℕ+ᵒᵈ} (s : x ⟶ y) :
    B.map s ≫ limit.lift ((Functor.curry.obj (pairing I ⋙ T)).obj y) (rowsCone σ y) =
      limit.lift ((Functor.curry.obj (pairing I ⋙ T)).obj x) (rowsCone σ x) ≫ (rows T).map s :=
  limit.hom_ext fun k => lift_paste (rowsCone_proj σ y k) (rowsCone_proj σ x k)
    (rowsProj_naturality T s.1 s.2 (𝟙 k))
      (σ.naturality ((pairing I).map ((s, 𝟙 k) : (x, k) ⟶ (y, k))))

variable {T} in
/-- A natural map into `T (i, (n, k))` from an object which does not depend on `k` gives a map into
the rows. -/
@[expose] def rowsLift {B : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (σ : Functor.prod (𝟭 I) firstOrder ⋙ B ⟶ T) : B ⟶ rows T where
  app x := limit.lift ((Functor.curry.obj (pairing I ⋙ T)).obj x) (rowsCone σ x)
  naturality _ _ s := rowsCone_naturality σ s

variable {T} in
/-- The coordinates of the map `rowsLift` are the given maps. -/
theorem rowsLift_proj {B : I × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
    (σ : Functor.prod (𝟭 I) firstOrder ⋙ B ⟶ T) (x : I × ℕ+ᵒᵈ) (k : ℕ+ᵒᵈ) :
    (rowsLift σ).app x ≫ rowsProj T x.1 x.2 k = σ.app ((pairing I).obj (x, k)) :=
  rowsCone_proj σ x k

/-- Elements of a row agree if all their coordinates agree. -/
theorem rows_ext {i : I} {n : ℕ+ᵒᵈ} {x y : (rows T).obj (i, n)}
    (h : ∀ k, (rowsProj T i n k).hom x = (rowsProj T i n k).hom y) : x = y :=
  limit_eq h

/-- A family in `k` which is compatible at a fixed order `n` is given by an element of the row. -/
theorem rows_exists {i : I} {n : ℕ+ᵒᵈ}
    {x : ∀ k, ((Functor.curry.obj (pairing I ⋙ T)).obj (i, n)).obj k} (hx : x ∈ Family _) :
    ∃ y : (rows T).obj (i, n), ∀ k, (rowsProj T i n k).hom y = x k :=
  limit_exists hx

private theorem map_eq {p q r : I × (ℕ+ × ℕ+)ᵒᵈ} (s : p ⟶ q) (t : q ⟶ r) (w : p ⟶ r)
    (h : s.1 ≫ t.1 = w.1) (x : T.obj p) :
    (T.map t).hom ((T.map s).hom x) = (T.map w).hom x :=
  ConcreteCategory.congr_hom ((T.map_comp s t).symm.trans
    (congrArg T.map (Prod.ext h (Subsingleton.elim _ _)))) x

private theorem map_self {p : I × (ℕ+ × ℕ+)ᵒᵈ} (w : p ⟶ p) (h : w.1 = 𝟙 _) (x : T.obj p) :
    (T.map w).hom x = x :=
  ConcreteCategory.congr_hom ((congrArg T.map (Prod.ext h (Subsingleton.elim _ _))).trans
    (T.map_id p)) x

/-- The pair of a diagonal order above two given orders. -/
private def above (i : I) (n k : ℕ+) {m : ℕ+} (hn : n ≤ m) (hk : k ≤ m) :
    (i, OrderDual.toDual (m, m)) ⟶ (i, OrderDual.toDual (n, k)) :=
  (𝟙 i, homOfLE ⟨hn, hk⟩)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The diagonal `n = k` is cofinal": on families
which are compatible in `n` the projection `lim_k T (i, (n, k)) → T (i, (n, n))` is bijective. -/
theorem rowsDiagonal_families (i : I) :
    ReducesFamilies 0 ((Functor.curry.map (rowsDiagonal T)).app i) where
  lift y hy := by
    have hy' {m m' : ℕ+} (h : m ≤ m') : (T.map (above i m m h h)).hom (y (OrderDual.toDual m')) =
        y (OrderDual.toDual m) := (congrArg (fun s => (T.map s).hom (y (OrderDual.toDual m')))
      (Prod.ext rfl (Subsingleton.elim _ _))).trans
        (hy (homOfLE h : OrderDual.toDual m' ⟶ OrderDual.toDual m))
    have key (n k : ℕ+) {m : ℕ+} (hn : n ≤ m) (hk : k ≤ m) :
        (T.map (above i n k hn hk)).hom (y (OrderDual.toDual m)) =
          (T.map (above i n k (le_max_left n k) (le_max_right n k))).hom
            (y (OrderDual.toDual (max n k))) :=
      (map_eq T (above i _ _ (max_le hn hk) (max_le hn hk)) (above i n k _ _) _
        (Category.comp_id _) _).symm.trans (congrArg _ (hy' (max_le hn hk)))
    have hex (n : ℕ+ᵒᵈ) := rows_exists T (i := i) (n := n)
      (x := fun k => (T.map (above i (OrderDual.ofDual n) (OrderDual.ofDual k) (le_max_left _ _)
        (le_max_right _ _))).hom (y (OrderDual.toDual (max (OrderDual.ofDual n) (OrderDual.ofDual k)))))
      (fun k k' s => (map_eq T _ ((pairing I).map ((𝟙 (i, n), s) : ((i, n), k) ⟶ ((i, n), k')))
        (above i _ _ (le_max_left _ _) ((show OrderDual.ofDual k' ≤ OrderDual.ofDual k from
          leOfHom s).trans (le_max_right _ _)))
          (Category.comp_id _) _).trans (key _ _ _ _))
    choose x hx using hex
    refine ⟨x, fun n n' s => rows_ext T fun k => ?_, fun n => ?_⟩
    · have h₁ := ConcreteCategory.congr_hom (rowsProj_naturality T (𝟙 i) s (𝟙 k)) (x n)
      refine h₁.symm.trans ((congrArg _ (hx n k)).trans (Eq.trans ?_ (hx n' k).symm))
      exact (map_eq T _ _ (above i _ _ ((show OrderDual.ofDual n' ≤ OrderDual.ofDual n from
        leOfHom s).trans (le_max_left _ _)) (le_max_right _ _))
        (Category.comp_id _) _).trans (key _ _ _ _)
    · exact (hx n n).trans ((key _ _ le_rfl le_rfl).symm.trans (map_self T _ rfl _))
  zero r := map_zero _
  kernel x hx h := by
    refine ⟨0, fun _ _ _ => map_zero _, fun n => (zero_smul A _).trans (Eq.symm ?_)⟩
    refine rows_ext T fun k => Eq.trans ?_ (map_zero _).symm
    let m : ℕ+ᵒᵈ := OrderDual.toDual (max (OrderDual.ofDual n) (OrderDual.ofDual k))
    let s : m ⟶ n := homOfLE (le_max_left (OrderDual.ofDual n) (OrderDual.ofDual k))
    let t : m ⟶ k := homOfLE (le_max_right (OrderDual.ofDual n) (OrderDual.ofDual k))
    have h₁ := ConcreteCategory.congr_hom (rowsProj_naturality T (𝟙 i) s t) (x m)
    have h₂ := congrArg (rowsProj T i n k).hom (hx s)
    let e := ((pairing I ⋙ T).map (((𝟙 i, s), t) : ((i, m), m) ⟶ ((i, n), k))).hom
    have h₃ : e ((rowsProj T i m m).hom (x m)) = e 0 := congrArg e (h m)
    exact h₂.symm.trans (h₁.symm.trans (h₃.trans (map_zero e)))

end Rows

/-! ### Surjectivity in the first order -/

section Surjective

/-- A sequence which is compatible modulo `J + O k` can be changed by elements of `J` so that it is
compatible modulo `O k`. -/
private theorem correct_sequence {L : Type*} [CommRing L] (J : Ideal L) (O : ℕ+ → Ideal L)
    (hO : Antitone O) (y : ℕ+ → L) (hy : ∀ k m, k ≤ m → y m - y k ∈ J ⊔ O k) :
    ∃ z : ℕ+ → L, (∀ k m, k ≤ m → z m - z k ∈ O k) ∧ ∀ k, z k - y k ∈ J := by
  have step (n : ℕ) : ∃ b ∈ J, y (n + 1).succPNat - y n.succPNat - b ∈ O n.succPNat := by
    obtain ⟨b, hb, c, hc, h⟩ := Submodule.mem_sup.mp
      (hy n.succPNat (n + 1).succPNat (Nat.succPNat_le_succPNat.mpr n.le_succ))
    exact ⟨b, hb, by rwa [← h, add_sub_cancel_left]⟩
  choose b hb hb' using step
  let z (n : ℕ) : L := y n.succPNat - ∑ j ∈ Finset.range n, b j
  have hz (n m : ℕ) (h : n ≤ m) : z m - z n ∈ O n.succPNat := by
    induction m, h using Nat.le_induction with
    | base => exact (sub_self (z n)).symm ▸ Ideal.zero_mem _
    | succ m h ih =>
      have h₁ : z (m + 1) - z m ∈ O n.succPNat := by
        refine hO (Nat.succPNat_le_succPNat.mpr h) ?_
        have e : z (m + 1) - z m = y (m + 1).succPNat - y m.succPNat - b m := by
          change y (m + 1).succPNat - ∑ j ∈ Finset.range (m + 1), b j -
            (y m.succPNat - ∑ j ∈ Finset.range m, b j) = _
          rw [Finset.sum_range_succ]
          ring
        exact e ▸ hb' m
      exact (sub_add_sub_cancel (z (m + 1)) (z m) (z n)) ▸ Ideal.add_mem _ h₁ ih
  refine ⟨fun k => z k.natPred, fun k m h => ?_, fun k => ?_⟩
  · have := hz k.natPred m.natPred (PNat.natPred_le_natPred.mpr h)
    rwa [PNat.succPNat_natPred] at this
  · have e : z k.natPred - y k = -∑ j ∈ Finset.range k.natPred, b j := by
      change y k.natPred.succPNat - _ - y k = _
      rw [PNat.succPNat_natPred, sub_sub_cancel_left]
    exact e ▸ neg_mem (Ideal.sum_mem _ fun j _ => hb j)

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

/-- The class of an element of `L` at the orders `(n, k)`. -/
private def pairMk (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+ᵒᵈ) :
    SpecialEnvelope ((mixedSmooth g f).obj i) →+* ((pairing _ ⋙ pairLevels g f).obj ((i, n), k)) :=
  Ideal.Quotient.mk (pairIdeal i (OrderDual.ofDual n) (OrderDual.ofDual k))

private theorem pairMk_eq {i : (MixedChart g f × SimplexCategory) × SimplexCategory} {n k : ℕ+ᵒᵈ}
    {x y : SpecialEnvelope ((mixedSmooth g f).obj i)} :
    pairMk i n k x = pairMk i n k y ↔ x - y ∈ pairIdeal i (OrderDual.ofDual n) (OrderDual.ofDual k) :=
  Ideal.Quotient.eq

private theorem transition_mk {i : (MixedChart g f × SimplexCategory) × SimplexCategory}
    {n n' k k' : ℕ+ᵒᵈ} (s : n ⟶ n') (t : k ⟶ k') (x : SpecialEnvelope ((mixedSmooth g f).obj i)) :
    ((pairing _ ⋙ pairLevels g f).map (((𝟙 i, s), t) : ((i, n), k) ⟶ ((i, n'), k'))).hom
      (pairMk i n k x) = pairMk i n' k' x := by
  refine congrArg (pairMk i n' k') ?_
  exact (congrArg (fun t => specialMap t x) ((mixedSmooth g f).map_id i)).trans (specialMap_id _ x)

private theorem row_sequence {i : (MixedChart g f × SimplexCategory) × SimplexCategory} {n : ℕ+ᵒᵈ}
    (x : (rows (pairLevels g f)).obj (i, n)) :
    ∃ y : ℕ+ → SpecialEnvelope ((mixedSmooth g f).obj i),
      (∀ k, pairMk i n (OrderDual.toDual k) (y k) =
        (rowsProj (pairLevels g f) i n (OrderDual.toDual k)).hom x) ∧
      ∀ k l, k ≤ l → y l - y k ∈ pairIdeal i (OrderDual.ofDual n) k := by
  choose y hy using fun k : ℕ+ => Ideal.Quotient.mk_surjective
    ((rowsProj (pairLevels g f) i n (OrderDual.toDual k)).hom x)
  have hy (k : ℕ+) : pairMk i n (OrderDual.toDual k) (y k) =
    (rowsProj (pairLevels g f) i n (OrderDual.toDual k)).hom x := hy k
  refine ⟨y, hy, fun k l h => pairMk_eq.mp ?_⟩
  let t : OrderDual.toDual l ⟶ OrderDual.toDual k := homOfLE h
  let e := ((pairing _ ⋙ pairLevels g f).map
    (((𝟙 i, 𝟙 n), t) : ((i, n), OrderDual.toDual l) ⟶ ((i, n), OrderDual.toDual k))).hom
  have h₁ : e ((rowsProj (pairLevels g f) i n (OrderDual.toDual l)).hom x) =
      (rowsProj (pairLevels g f) i n (OrderDual.toDual k)).hom x :=
    ConcreteCategory.congr_hom (limit.w ((Functor.curry.obj (pairing _ ⋙ pairLevels g f)).obj
      (i, n)) t) x
  exact (transition_mk (𝟙 n) t (y l)).symm.trans ((congrArg e (hy l)).trans (h₁.trans (hy k).symm))

private theorem row_of_sequence {i : (MixedChart g f × SimplexCategory) × SimplexCategory} (n : ℕ+ᵒᵈ)
    (z : ℕ+ → SpecialEnvelope ((mixedSmooth g f).obj i))
    (hz : ∀ k l, k ≤ l → z l - z k ∈ specialIdeal ((mixedSmooth g f).obj i) k) :
    ∃ x : (rows (pairLevels g f)).obj (i, n), ∀ k,
      (rowsProj (pairLevels g f) i n k).hom x = pairMk i n k (z (OrderDual.ofDual k)) :=
  rows_exists (pairLevels g f) (x := fun k => pairMk i n k (z (OrderDual.ofDual k))) fun _ _ t =>
    (transition_mk (𝟙 n) t _).trans (pairMk_eq.mpr (Ideal.mem_sup_right (hz _ _ (leOfHom t))))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps in the order `n` between the
completions `lim_k L/(n! J^{[n]} L + k! H^{[k]})` are surjective. -/
theorem rows_surjective (i : (MixedChart g f × SimplexCategory) × SimplexCategory) {n m : ℕ+ᵒᵈ}
    (s : m ⟶ n) : Function.Surjective
      ((rows (pairLevels g f)).map ((𝟙 i, s) : (i, m) ⟶ (i, n))).hom := by
  intro x
  obtain ⟨y, hy, hc⟩ := row_sequence x
  let J : Ideal (SpecialEnvelope ((mixedSmooth g f).obj i)) :=
    SpecialDiagonal.baseIdeal (baseToMixedEnvelope i.1.1 i.1.2.len i.2.len) (OrderDual.ofDual n)
  obtain ⟨z, hz, hz'⟩ := correct_sequence J (specialIdeal ((mixedSmooth g f).obj i))
    (fun _ _ h => specialIdeal_antitone _ h) y hc
  obtain ⟨w, hw⟩ := row_of_sequence m z hz
  refine ⟨w, rows_ext _ fun k => ?_⟩
  let e := ((pairing _ ⋙ pairLevels g f).map (((𝟙 i, s), 𝟙 k) : ((i, m), k) ⟶ ((i, n), k))).hom
  have h₁ := ConcreteCategory.congr_hom (rowsProj_naturality (pairLevels g f) (𝟙 i) s (𝟙 k)) w
  exact h₁.symm.trans ((congrArg e (hw k)).trans ((transition_mk s (𝟙 k) _).trans
    ((pairMk_eq.mpr (Ideal.mem_sup_left (hz' _))).trans (hy (OrderDual.ofDual k)))))

end Surjective

end Masullo.PartII.Chapter3.EtaleMixed
