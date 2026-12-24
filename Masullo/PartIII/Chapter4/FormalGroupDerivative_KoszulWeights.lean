module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_GaugeEstimate
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
import Masullo.PartIII.Chapter4.FormalGroupDerivative_KoszulWeights_Imports

/-! Weight projections and the signed contraction of a Koszul complex,
Complete (III.4.1.2.3–5), pp. 305–306. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory CochainComplex HomComplex

universe u
variable {S : Type u} [CommRing S] {V : ModuleCat.{u} S}
  {X : CochainComplex (ModuleCat.{u} S) ℤ} {d k : ℕ}
  {D : Fin d → (V ⟶ V)} {s : ℕ → S}

local notation "J" k => Fin k ↪o Fin d

/-- Degreewise coordinates exhibiting a Koszul differential in an
integer-indexed complex concentrated in nonnegative degrees. -/
public structure KoszulCoordinates (D : Fin d → (V ⟶ V))
    (X : CochainComplex (ModuleCat.{u} S) ℤ) where
  π : ∀ {k : ℕ}, (J k) → (X.X (k : ℤ) ⟶ V)
  ext : ∀ {k : ℕ} {A : ModuleCat.{u} S} (f g : A ⟶ X.X (k : ℤ)),
    (∀ I : J k, f ≫ π I = g ≫ π I) → f = g
  lift : ∀ {k : ℕ} {A : ModuleCat.{u} S} (f : (J k) → (A ⟶ V)),
    ∃ g : A ⟶ X.X (k : ℤ), ∀ I : J k, g ≫ π I = f I
  neg : ∀ i : ℤ, i < 0 → Limits.IsZero (X.X i)
  diff : ∀ {k : ℕ} (I : J (k+1)), X.d (k : ℤ) (k+1 : ℕ) ≫ π I =
    ∑ j : Fin (k+1), ((-1 : ℤ) ^ j.val) • (π (j.succAboveOrderEmb.trans I) ≫ D (I j))

/-- The two idempotents per coordinate select coefficient weights
`0` (slot absent) and `-1` (slot present) modulo the current prime power.
On the difference with the next level, `back` inverts the divided
directional derivative. Only one-variable operators are used here. -/
public structure DirectionalWeights (s : ℕ → S) (D : Fin d → (V ⟶ V)) where
  proj : Fin d → ℕ → Bool → (V ⟶ V)
  start : ∀ i b, proj i 0 b = 𝟙 _
  idem : ∀ i a b, proj i a b ≫ proj i a b = proj i a b
  left : ∀ i a b, proj i (a+1) b ≫ proj i a b = proj i (a+1) b
  right : ∀ i a b, proj i a b ≫ proj i (a+1) b = proj i (a+1) b
  commute : ∀ i j, i ≠ j → ∀ a n b c,
    proj i a b ≫ proj j n c = proj j n c ≫ proj i a b
  edge : ∀ i a, proj i a false ≫ D i = D i ≫ proj i a true
  other : ∀ i j, i ≠ j → ∀ a b, proj i a b ≫ D j = D j ≫ proj i a b
  divides : ∀ i a, ∃ f : V ⟶ V, proj i a false ≫ D i = s a • f
  back : Fin d → ℕ → (V ⟶ V)
  lower : ∀ i a, D i ≫ back i a = s a • (proj i a false - proj i (a+1) false)
  upper : ∀ i a, back i a ≫ D i = s a • (proj i a true - proj i (a+1) true)
  cross : ∀ i j, i ≠ j → ∀ a, back i a ≫ D j = D j ≫ back i a

namespace KoszulCoordinates

variable (C : KoszulCoordinates D X) (W : DirectionalWeights s D)
private def drop (I : J (k+1)) (j : Fin (k+1)) : J k := j.succAboveOrderEmb.trans I

private theorem range_drop (I : J (k+1)) (j : Fin (k+1)) :
    Set.range (drop I j) = Set.range I \ {I j} := by
  ext i
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨⟨j.succAbove l,rfl⟩,fun h ↦ Fin.succAbove_ne j l (I.injective h)⟩
  · rintro ⟨⟨l,rfl⟩,hl⟩
    have : l ∈ Set.range j.succAbove := by
      rw [Fin.range_succAbove]
      exact fun he ↦ hl (congrArg I he)
    obtain ⟨m,rfl⟩ := this
    exact ⟨m,rfl⟩

private theorem insert_exists (i : Fin d) (I : J k) (hi : i ∉ Set.range I) :
    ∃ (L : J (k+1)) (l : Fin (k+1)), L l = i ∧ drop L l = I := by
  let A := Finset.univ.image I
  have hi' : i ∉ A := by
    rintro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact hi ⟨j,hj⟩
  have hc : (insert i A).card = k+1 := by
    rw [Finset.card_insert_of_notMem hi', Finset.card_image_of_injective _ I.injective,
      Finset.card_univ, Fintype.card_fin]
  let L := (insert i A).orderEmbOfFin hc
  have hl : Set.range L = insert i (Set.range I) := by
    rw [Finset.range_orderEmbOfFin, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  obtain ⟨l,he⟩ := show i ∈ Set.range L from hl.symm ▸ Set.mem_insert _ _
  refine ⟨L,l,he,?_⟩
  have he' : Set.range (drop L l) = Set.range I := by
    rw [range_drop, he, hl]
    ext j
    by_cases h : j = i
    · subst j; simp only [Set.mem_sdiff,Set.mem_singleton_iff,not_true_eq_false,and_false,hi]
    · simp only [Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,h,not_false_eq_true,
        false_or,and_true]
  exact DFunLike.ext _ _ fun j ↦ congrFun
    (((drop L l).strictMono.range_inj_of_wellFoundedLT I.strictMono).mp he') j

private theorem insert_unique {L L' : J (k+1)} {l l' : Fin (k+1)}
    (hi : L l = L' l') (he : drop L l = drop L' l') : L = L' ∧ l = l' := by
  have e (M : J (k+1)) (m : Fin (k+1)) :
      Set.range M = insert (M m) (Set.range (drop M m)) := by
    rw [range_drop]
    ext x
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    have : M m ∈ Set.range M := Set.mem_range_self _
    by_cases hx : x = M m
    · subst x; simp only [this, true_or]
    · simp only [hx, false_or, not_false_eq_true, and_true]
  have h : Set.range L = Set.range L' := by rw [e L l, hi, he, ← e]
  have h' : L = L' := DFunLike.ext _ _ fun j ↦
    congrFun ((L.strictMono.range_inj_of_wellFoundedLT L'.strictMono).mp h) j
  subst L'
  exact ⟨rfl,L.injective hi⟩

open scoped Classical in
private def flag (i : Fin d) (I : J k) : Bool := decide (i ∈ Set.range I)

private theorem flag_drop (i : Fin d) (I : J (k+1)) (j : Fin (k+1)) :
    flag i (drop I j) = if i = I j then false else flag i I := by
  simp only [flag,range_drop,Set.mem_sdiff,Set.mem_singleton_iff]
  split <;> simp_all only [not_true_eq_false, not_false_eq_true, and_false, and_true,
    decide_false]

private theorem flag_hit (I : J k) (j : Fin k) : flag (I j) I = true :=
  decide_eq_true (Set.mem_range_self j)

private def endAt (i : Fin d) (a : ℕ) : ∀ n : ℤ, X.X n ⟶ X.X n
  | Int.ofNat k => (C.lift fun I : J k ↦ C.π I ≫ W.proj i a (flag i I)).choose
  | Int.negSucc _ => 0

private theorem endAt_π (i : Fin d) (a : ℕ) (I : J k) :
    endAt C W i a k ≫ C.π I = C.π I ≫ W.proj i a (flag i I) :=
  (C.lift fun L : J k ↦ C.π L ≫ W.proj i a (flag i L)).choose_spec I

private theorem endAt_comm (i : Fin d) (a k : ℕ) :
    endAt C W i a k ≫ X.d k (k+1 : ℕ) = X.d k (k+1 : ℕ) ≫ endAt C W i a (k+1 : ℕ) := by
  apply C.ext
  intro I
  rw [Category.assoc, Category.assoc, endAt_π, ← Category.assoc (X.d _ _), C.diff,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, ← Category.assoc]
  change _ • ((endAt C W i a k ≫ C.π (drop I j)) ≫ _) = _
  rw [endAt_π, Category.assoc, Category.assoc, flag_drop]
  split
  · rename_i he
    subst i
    rw [flag_hit, W.edge]
    rfl
  · rename_i he
    rw [W.other i (I j) he]
    rfl

private def leg (i : Fin d) (a : ℕ) : X ⟶ X where
  f := endAt C W i a
  comm' m n hmn := by
    change m+1 = n at hmn
    subst n
    cases m with
    | ofNat m => exact endAt_comm C W i a m
    | negSucc m => exact (C.neg _ (by omega : Int.negSucc m < 0)).eq_of_src _ _

private theorem leg_π (i : Fin d) (a : ℕ) (I : J k) :
    (leg C W i a).f k ≫ C.π I = C.π I ≫ W.proj i a (flag i I) := endAt_π C W i a I

private theorem ext_hom (f g : X ⟶ X)
    (he : ∀ (k : ℕ) (I : J k), f.f k ≫ C.π I = g.f k ≫ C.π I) : f = g := by
  ext i : 1
  cases i with
  | ofNat i => exact C.ext _ _ (he i)
  | negSucc i => exact (C.neg _ (by omega : Int.negSucc i < 0)).eq_of_src _ _

private theorem leg_start (i : Fin d) : leg C W i 0 = 𝟙 _ := by
  apply C.ext_hom
  intro k I
  rw [leg_π, W.start, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

private theorem leg_comm (i j : Fin d) (h : i ≠ j) (a b : ℕ) :
    leg C W i a ≫ leg C W j b = leg C W j b ≫ leg C W i a := by
  apply C.ext_hom
  intro k I
  simp only [HomologicalComplex.comp_f, Category.assoc, leg_π]
  rw [← Category.assoc, ← Category.assoc ((leg C W j b).f k), leg_π, leg_π,
    Category.assoc, Category.assoc, W.commute i j h]

private theorem leg_mul (i : Fin d) (a b c : ℕ)
    (he : ∀ t, W.proj i a t ≫ W.proj i b t = W.proj i c t) :
    leg C W i a ≫ leg C W i b = leg C W i c := by
  apply C.ext_hom
  intro k I
  rw [HomologicalComplex.comp_f, Category.assoc, leg_π, ← Category.assoc, leg_π,
      Category.assoc, he, leg_π]

open scoped Classical in
private def backComponent (i : Fin d) (a : ℕ) (I : J k) : X.X (k+1 : ℕ) ⟶ V :=
  if hi : i ∈ Set.range I then 0 else
    let L := (insert_exists i I hi).choose
    let j := (insert_exists i I hi).choose_spec.choose
    ((-1 : ℤ)^j.val) • (C.π L ≫ W.back i a)

private theorem back_hit (i : Fin d) (a : ℕ) (I : J k) (hi : i ∈ Set.range I) :
    backComponent C W i a I = 0 := by
  rw [backComponent, dite_eq_left hi]

private theorem back_drop (a : ℕ) (I : J (k+1)) (l : Fin (k+1)) :
    backComponent C W (I l) a (drop I l) = ((-1 : ℤ)^l.val) • (C.π I ≫ W.back (I l) a) := by
  have hi : I l ∉ Set.range (drop I l) := by
    rw [range_drop]
    exact fun h ↦ h.2 rfl
  rw [backComponent, dite_eq_right hi]
  let e := insert_exists (I l) (drop I l) hi
  obtain ⟨h,h'⟩ := insert_unique e.choose_spec.choose_spec.1 e.choose_spec.choose_spec.2
  dsimp only
  rw [h',h]

private def lowering (i : Fin d) (a : ℕ) : Cochain X X (-1) :=
  Cochain.mk fun m n h ↦
    match n, h with
    | Int.negSucc _, _ => 0
    | Int.ofNat k, h =>
        eqToHom (congrArg X.X (by change m + -1 = (k : ℤ) at h; omega : m = ((k+1 : ℕ) : ℤ))) ≫
        (C.lift (backComponent C W i a (k := k))).choose

private theorem lowering_π (i : Fin d) (a : ℕ) (I : J k) (h : ((k+1 : ℕ) : ℤ) + -1 = k) :
    (lowering C W i a).v (k+1 : ℕ) k h ≫ C.π I = backComponent C W i a I := by
  simp only [lowering,Cochain.mk_v,eqToHom_refl,Category.id_comp]
  exact (C.lift (backComponent C W i a (k := k))).choose_spec I

private theorem comp_back (i : Fin d) (a : ℕ) (I : J (k+1)) :
    (lowering C W i a).v (k+1 : ℕ) k (by omega) ≫ X.d k (k+1 : ℕ) ≫ C.π I =
    ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) • (backComponent C W i a (drop I j) ≫ D (I j)) := by
  rw [C.diff, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.comp_zsmul, ← Category.assoc, lowering_π]
  rfl

private theorem upper_sum (a : ℕ) (I : J (k+1)) (l : Fin (k+1)) :
    ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) • (backComponent C W (I l) a (drop I j) ≫ D (I j)) =
    s a • (C.π I ≫ (W.proj (I l) a true - W.proj (I l) (a+1) true)) := by
  rw [Finset.sum_eq_single l]
  · rw [back_drop, Preadditive.zsmul_comp, smul_smul, ← pow_add, Even.neg_one_pow
      (show Even (l.val+l.val) from ⟨_,rfl⟩), one_smul, Category.assoc, W.upper,
      Linear.comp_smul]
  · intro j _ hj
    have he : I l ∈ Set.range (drop I j) := by
      rw [range_drop]
      exact ⟨Set.mem_range_self l, fun h ↦ hj (I.injective h).symm⟩
    rw [back_hit _ _ _ _ _ he, Limits.zero_comp, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem lower_sum (a : ℕ) (I : J (k+1)) (l : Fin (k+1)) :
    X.d k (k+1 : ℕ) ≫ backComponent C W (I l) a (drop I l) =
    s a • (C.π (drop I l) ≫ (W.proj (I l) a false - W.proj (I l) (a+1) false)) +
    ∑ j : Fin k, ((-1 : ℤ)^l.val) • (((-1 : ℤ)^(l.succAbove j).val) •
      (C.π (drop I (l.succAbove j)) ≫ D (I (l.succAbove j)) ≫ W.back (I l) a)) := by
  rw [back_drop, Preadditive.comp_zsmul, ← Category.assoc, C.diff, Preadditive.sum_comp,
    Fin.sum_univ_succAbove _ l, smul_add, Finset.smul_sum, Preadditive.zsmul_comp,
    smul_smul, ← pow_add, Even.neg_one_pow (show Even (l.val+l.val) from ⟨_,rfl⟩), one_smul,
    Category.assoc, W.lower, Linear.comp_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.zsmul_comp, Category.assoc]
  rfl

private theorem opposite_sign (a : ℕ) (I : J (k+2)) (l : Fin (k+2)) (j : Fin (k+1)) :
    ((-1 : ℤ)^j.val) • (backComponent C W (I l) a (drop (drop I l) j) ≫ D (drop I l j)) =
    - (((-1 : ℤ)^l.val) • (((-1 : ℤ)^(l.succAbove j).val) •
      (C.π (drop I (l.succAbove j)) ≫ D (I (l.succAbove j)) ≫ W.back (I l) a))) := by
  have he : drop (drop I l) j = drop (drop I (l.succAbove j)) (j.predAbove l) :=
    DFunLike.ext _ _ fun b ↦ congrArg I (Fin.succAbove_succAbove_succAbove_predAbove l j b).symm
  have he' : (drop I (l.succAbove j)) (j.predAbove l) = I l :=
    congrArg I (Fin.succAbove_succAbove_predAbove l j)
  have hb := back_drop C W a (drop I (l.succAbove j)) (j.predAbove l)
  rw [he', ← he] at hb
  have hn : I l ≠ I (l.succAbove j) := fun h ↦ Fin.succAbove_ne l j (I.injective h).symm
  rw [hb, Preadditive.zsmul_comp, Category.assoc, show drop I l j = I (l.succAbove j) by rfl,
    W.cross _ _ hn, smul_smul, smul_smul, ← neg_smul]
  have hs := Fin.neg_one_pow_succAbove_add_predAbove (R := ℤ) l j
  rw [pow_add, pow_add] at hs
  have hl : ((-1 : ℤ)^l.val) * (-1)^l.val = 1 :=
    (pow_add _ _ _).symm.trans (Even.neg_one_pow (show Even (l.val+l.val) from ⟨_,rfl⟩))
  have hr : ((-1 : ℤ)^(j.predAbove l).val) * (-1)^(j.predAbove l).val = 1 :=
    (pow_add _ _ _).symm.trans (Even.neg_one_pow (show Even
      ((j.predAbove l).val + (j.predAbove l).val) from ⟨_,rfl⟩))
  congr 1
  calc
    _ = (1 : ℤ) * (((-1 : ℤ)^j.val) * (-1)^(j.predAbove l).val) := (one_mul _).symm
    _ = -((-1 : ℤ)^l.val) * (-((-1 : ℤ)^l.val * (-1)^j.val) *
        (-1)^(j.predAbove l).val) := by
      conv_lhs => lhs; rw [← hl]
      ring
    _ = _ := by rw [← hs, mul_assoc _ _ ((-1 : ℤ)^(j.predAbove l).val), hr, mul_one, neg_mul]

private theorem leg_delta_at (i : Fin d) (a : ℕ) (I : J k) :
    (δ (-1) 0 (lowering C W i a)).v k k (add_zero _) ≫ C.π I =
    s a • (C.π I ≫ (W.proj i a (flag i I) - W.proj i (a+1) (flag i I))) := by
  by_cases hi : i ∈ Set.range I
  · obtain ⟨l,rfl⟩ := hi
    cases k with
    | zero => exact Fin.elim0 l
    | succ k =>
      rw [δ_v _ _ (neg_add_cancel 1) _ _ _ _ (k : ℤ) ((k+2 : ℕ) : ℤ) (by omega) (by omega),
        Int.negOnePow_zero, one_smul, Preadditive.add_comp, Category.assoc, Category.assoc,
        lowering_π, back_hit _ _ _ _ _ (Set.mem_range_self l), Limits.comp_zero, add_zero,
        comp_back, upper_sum, flag_hit]
  · have hf : flag i I = false := decide_eq_false hi
    rw [hf]
    obtain ⟨L,l,rfl,rfl⟩ := insert_exists i I hi
    cases k with
    | zero =>
      rw [δ_v _ _ (neg_add_cancel 1) _ _ _ _ (-1) ((0+1 : ℕ) : ℤ) (by omega) (by omega),
        Int.negOnePow_zero, one_smul, (C.neg (-1) (by decide)).eq_of_src (X.d _ _) 0,
        Limits.comp_zero, zero_add, Category.assoc, lowering_π, lower_sum]
      rw [Fintype.sum_empty, add_zero]
    | succ k =>
      rw [δ_v _ _ (neg_add_cancel 1) _ _ _ _ (k : ℤ) ((k+2 : ℕ) : ℤ) (by omega) (by omega),
        Int.negOnePow_zero, one_smul, Preadditive.add_comp, Category.assoc, Category.assoc,
        lowering_π, lower_sum, comp_back]
      simp only [opposite_sign, Finset.sum_neg_distrib]
      abel

private theorem leg_boundary (i : Fin d) (a : ℕ) :
    δ (-1) 0 (lowering C W i a) = s a • Cochain.ofHom (leg C W i a - leg C W i (a+1)) := by
  apply Cochain.ext
  intro m n h
  have he : m = n := by omega
  obtain rfl := he
  cases m with
  | negSucc m => exact (C.neg _ (by omega : Int.negSucc m < 0)).eq_of_src _ _
  | ofNat k =>
    apply C.ext (k := k)
    intro I
    change (δ (-1) 0 (lowering C W i a)).v k k (add_zero _) ≫ C.π I =
      (s a • Cochain.ofHom (leg C W i a - leg C W i (a+1))).v k k (add_zero _) ≫ C.π I
    rw [Cochain.smul_v,Cochain.ofHom_sub, Cochain.sub_v, Cochain.ofHom_v, Cochain.ofHom_v, Linear.smul_comp,
      Preadditive.sub_comp, leg_π, leg_π, ← Preadditive.comp_sub]
    exact leg_delta_at C W i a I

private structure Partial (u : Finset (Fin d)) where
  proj : ℕ → (X ⟶ X)
  start : proj 0 = 𝟙 _
  idem : ∀ a, proj a ≫ proj a = proj a
  left : ∀ a, proj (a+1) ≫ proj a = proj (a+1)
  right : ∀ a, proj a ≫ proj (a+1) = proj (a+1)
  absorb : ∀ i ∈ u, ∀ a, proj a ≫ leg C W i a = proj a ∧ leg C W i a ≫ proj a = proj a
  commute : ∀ i ∉ u, ∀ a b, proj a ≫ leg C W i b = leg C W i b ≫ proj a
  diagonal : ∀ a (k : ℕ) (I : J k), ∃ q : V ⟶ V, (proj a).f k ≫ C.π I = C.π I ≫ q
  boundary : ∀ a, ∃ x : Cochain X X (-1),
    δ (-1) 0 x = s a • Cochain.ofHom (proj a - proj (a+1))

private theorem product_boundary (p p' q q' : X ⟶ X) (r : S)
    (x y : Cochain X X (-1))
    (hx : δ (-1) 0 x = r • Cochain.ofHom (p-p'))
    (hy : δ (-1) 0 y = r • Cochain.ofHom (q-q')) :
    ∃ z : Cochain X X (-1), δ (-1) 0 z = r • Cochain.ofHom (p ≫ q - p' ≫ q') := by
  refine ⟨x.comp (Cochain.ofHom q) (add_zero _) +
    (Cochain.ofHom p').comp y (zero_add _),?_⟩
  rw [δ_add, δ_comp_zero_cochain _ _ _ (by decide), δ_ofHom, Cochain.comp_zero, zero_add,
    δ_ofHom_comp, hx, hy, Cochain.smul_comp, Cochain.comp_smul,
    ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← smul_add, ← Cochain.ofHom_add,
    Preadditive.sub_comp, Preadditive.comp_sub, sub_add_sub_cancel]

private theorem multiply {p q p' q' u v : X ⟶ X}
    (hc : p' ≫ q = q ≫ p') (hp : p ≫ p' = u) (hq : q ≫ q' = v) :
    (p ≫ q) ≫ p' ≫ q' = u ≫ v := by
  rw [Category.assoc, ← Category.assoc q, ← hc, Category.assoc p', ← Category.assoc,
    hp, hq]

private theorem partial_exists (u : Finset (Fin d)) : Nonempty (Partial C W u) := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ ↦ 𝟙 _,rfl,fun _ ↦ Category.id_comp _,fun _ ↦ Category.id_comp _,
      fun _ ↦ Category.id_comp _,fun i hi ↦ (Finset.notMem_empty i hi).elim,?_,?_,?_⟩⟩
    · intro i _ a b
      rw [Category.id_comp, Category.comp_id]
    · intro a k I
      exact ⟨𝟙 _,by rw [HomologicalComplex.id_f, Category.id_comp, Category.comp_id]⟩
    · intro a
      exact ⟨0,by rw [δ_zero, sub_self, Cochain.ofHom_zero, smul_zero]⟩
  | insert i u hi ih =>
    obtain ⟨P⟩ := ih
    refine ⟨⟨fun a ↦ P.proj a ≫ leg C W i a,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [P.start, leg_start, Category.id_comp]
    · intro a
      exact multiply (P.commute i hi a a) (P.idem a) (leg_mul C W i a a a (W.idem i a))
    · intro a
      exact multiply (P.commute i hi a (a+1)) (P.left a)
        (leg_mul C W i (a+1) a (a+1) (W.left i a))
    · intro a
      exact multiply (P.commute i hi (a+1) a) (P.right a)
        (leg_mul C W i a (a+1) (a+1) (W.right i a))
    · intro j hj a
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have e := leg_mul C W j a a a (W.idem j a)
        constructor
        · rw [Category.assoc, e]
        · rw [← Category.assoc, ← P.commute j hi, Category.assoc, e]
      · have h : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
        constructor
        · rw [Category.assoc, leg_comm C W i j h, ← Category.assoc, (P.absorb j hj a).1]
        · rw [← Category.assoc, (P.absorb j hj a).2]
    · intro j hj a b
      rw [Finset.mem_insert,not_or] at hj
      rw [Category.assoc, leg_comm C W i j (Ne.symm hj.1), ← Category.assoc,
        P.commute _ hj.2, Category.assoc]
    · intro a k I
      obtain ⟨q,hq⟩ := P.diagonal a k I
      exact ⟨q ≫ W.proj i a (flag i I),by
        rw [HomologicalComplex.comp_f, Category.assoc, leg_π, ← Category.assoc, hq,
          Category.assoc]⟩
    · intro a
      obtain ⟨x,hx⟩ := P.boundary a
      exact product_boundary _ _ _ _ _ _ _ hx (leg_boundary C W i a)

private theorem Partial.diagonal_absorb (P : Partial C W Finset.univ)
    (a : ℕ) (I : J k) : ∃ q : V ⟶ V, (P.proj a).f k ≫ C.π I = C.π I ≫ q ∧
      ∀ i, q ≫ W.proj i a (flag i I) = q ∧ W.proj i a (flag i I) ≫ q = q := by
  obtain ⟨q,hq⟩ := P.diagonal a k I
  obtain ⟨f,hf⟩ := C.lift (fun _ : J k ↦ 𝟙 V)
  have inj (u v : V ⟶ V) (he : C.π I ≫ u = C.π I ≫ v) : u = v := by
    rw [← Category.id_comp u, ← Category.id_comp v, ← hf I, Category.assoc, Category.assoc, he]
  refine ⟨q,hq,fun i ↦ ?_⟩
  obtain ⟨hl,hr⟩ := P.absorb i (Finset.mem_univ i) a
  constructor
  · apply inj
    rw [← Category.assoc, ← hq, Category.assoc, ← leg_π, ← Category.assoc,
      ← HomologicalComplex.comp_f, hl]
  · apply inj
    rw [← Category.assoc, ← leg_π, Category.assoc, ← hq, ← Category.assoc,
      ← HomologicalComplex.comp_f, hr]

private theorem Partial.divides (P : Partial C W Finset.univ) (a : ℕ) (m n : ℤ) :
    ∃ g : X.X m ⟶ X.X n, (P.proj a).f m ≫ X.d m n = s a • g := by
  by_cases hm : m < 0
  · exact ⟨0,(C.neg m hm).eq_of_src _ _⟩
  by_cases hn : m+1 = n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hm)
    subst n
    rw [← Nat.cast_succ]
    choose f hf using fun i ↦ W.divides i a
    choose q hq using fun I : J k ↦ P.diagonal_absorb C W a I
    obtain ⟨g,hg⟩ := C.lift (fun I : J (k+1) ↦ ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) •
      (C.π (drop I j) ≫ q (drop I j) ≫ f (I j)))
    refine ⟨g,?_⟩
    apply C.ext (k := k+1)
    intro I
    rw [Category.assoc, C.diff, Linear.smul_comp, hg, Finset.smul_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha := ((hq (drop I j)).2 (I j)).1
    rw [flag_drop, ite_eq_left rfl] at ha
    rw [Preadditive.comp_zsmul, ← Category.assoc]
    change _ • (((P.proj a).f k ≫ C.π (drop I j)) ≫ _) = _
    rw [(hq (drop I j)).1, Category.assoc]
    conv_lhs => rw [← ha, Category.assoc (q (drop I j)), hf, Linear.comp_smul, Linear.comp_smul]
    rw [smul_comm]
  · exact ⟨0,by rw [X.shape m n hn, Limits.comp_zero, smul_zero]⟩

/-- Paper: Complete (III.4.1.2.3–5), pp. 305–306. The simultaneous
weight filtration is obtained by taking products of the commuting
coordinate projections. The signed homotopy telescopes over the factors. -/
public theorem tower :
    ∃ P : WeightTower s X, ∀ a (k : ℕ) (I : J k), ∃ q : V ⟶ V,
      (P.proj a).f k ≫ C.π I = C.π I ≫ q ∧ ∀ l : Fin k,
      q ≫ W.proj (I l) a true = q ∧ W.proj (I l) a true ≫ q = q := by
  obtain ⟨P⟩ := partial_exists C W Finset.univ
  choose x hx using P.boundary
  refine ⟨⟨P.proj,P.start,P.idem,P.left,P.right,P.divides C W,x,hx⟩,fun a k I ↦ ?_⟩
  obtain ⟨q,hq,he⟩ := P.diagonal_absorb C W a I
  refine ⟨q,hq,fun l ↦ ?_⟩
  simpa only [flag_hit] using he (I l)

private theorem divCong_of_components {u v : X.X (k : ℤ) ⟶ X.X (k : ℤ)} {c : S}
    (h : ∀ I : J k, DivCong c (u ≫ C.π I) (v ≫ C.π I)) : DivCong c u v := by
  choose f hf using h
  obtain ⟨g,hg⟩ := C.lift f
  refine ⟨g,C.ext _ _ fun I ↦ ?_⟩
  rw [Preadditive.sub_comp, Linear.smul_comp, hg, hf]

/-- A scalar congruence on the projection in one slot holds on the
simultaneous projection on either side of the corresponding Taylor map. -/
public theorem simultaneous_scalar {P : X.X (k : ℤ) ⟶ X.X (k : ℤ)}
    (a : ℕ) (l : Fin k)
    (hp : ∀ I : J k, ∃ q : V ⟶ V, P ≫ C.π I = C.π I ≫ q ∧
      ∀ j : Fin k, q ≫ W.proj (I j) a true = q ∧ W.proj (I j) a true ≫ q = q)
    {u : X.X (k : ℤ) ⟶ X.X (k : ℤ)} {v : Fin d → (V ⟶ V)}
    (hu : ∀ I : J k, u ≫ C.π I = C.π I ≫ v (I l)) {c b r : S}
    (hv : ∀ i, let e := W.proj i a true
      DivCong c (r • (e ≫ v i)) (b • e) ∧ DivCong c (r • (v i ≫ e)) (b • e)) :
    DivCong c (r • (P ≫ u)) (b • P) ∧ DivCong c (r • (u ≫ P)) (b • P) := by
  constructor
  · apply C.divCong_of_components
    intro I
    obtain ⟨q,hq,he⟩ := hp I
    have hm := (hv (I l)).1.pre q
    rw [Linear.comp_smul, Linear.comp_smul, ← Category.assoc, (he l).1] at hm
    have h := hm.pre (C.π I)
    rw [Linear.comp_smul, Linear.comp_smul] at h
    rw [Linear.smul_comp, Linear.smul_comp, Category.assoc, hu, ← Category.assoc,
      hq, Category.assoc]
    exact h
  · apply C.divCong_of_components
    intro I
    obtain ⟨q,hq,he⟩ := hp I
    have h := ((hv (I l)).2.post q).pre (C.π I)
    rw [Linear.smul_comp, Linear.smul_comp, Category.assoc, (he l).2, Linear.comp_smul,
      Linear.comp_smul] at h
    rw [Linear.smul_comp, Linear.smul_comp, Category.assoc, hq, ← Category.assoc,
      hu, Category.assoc]
    exact h

end KoszulCoordinates

section PrimeCoordinates

local notation "emb" => ComplexShape.embeddingUpNat
variable (p : {p : ℕ // p.Prime}) (K : CochainComplex (ModuleCat.{u} S) ℕ)
variable (e : (n : ℕ) → K.X n ≅ ModuleCat.of S ((Fin n ↪o Fin d) → V))
local notation "F" => primeFunctor S p

/-- Coordinate of a term of the original complex. -/
@[expose] public def coord (I : J k) : K.X k ⟶ V :=
  (e k).hom ≫ ModuleCat.ofHom (LinearMap.proj I)

open scoped Classical in
private def entry (I : J k) : V ⟶ K.X k :=
  ModuleCat.ofHom (LinearMap.single S (fun _ : J k ↦ V) I) ≫ (e k).inv

private theorem entry_same (I : J k) : entry K e I ≫ coord K e I = 𝟙 _ := by
  classical
  rw [entry, coord, Category.assoc, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Pi.single_eq_same I _

private theorem entry_other (I L : J k) (h : I ≠ L) : entry K e I ≫ coord K e L = 0 := by
  classical
  rw [entry, coord, Category.assoc, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Pi.single_eq_of_ne (Ne.symm h) _

private theorem entries (k : ℕ) : ∑ I : J k, coord K e I ≫ entry K e I = 𝟙 (K.X k) := by
  classical
  apply (cancel_mono (e k).hom).mp
  rw [Preadditive.sum_comp, Category.id_comp]
  simp only [entry, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext I
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single I]
  · exact Pi.single_eq_same I _
  · intro L _ h
    exact Pi.single_eq_of_ne (Ne.symm h) _
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem coord_ext {A : ModuleCat.{u} S} (f g : A ⟶ (F).obj (K.X k))
    (he : ∀ I : J k, f ≫ (F).map (coord K e I) = g ≫ (F).map (coord K e I)) : f = g := by
  have hid := congrArg (F).map (entries K e k)
  rw [Functor.map_sum, CategoryTheory.Functor.map_id] at hid
  rw [← Category.comp_id f, ← Category.comp_id g, ← hid, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Functor.map_comp, ← Category.assoc, he, Category.assoc]

private theorem coord_lift {A : ModuleCat.{u} S} (f : (J k) → (A ⟶ (F).obj V)) :
    ∃ g : A ⟶ (F).obj (K.X k), ∀ I : J k, g ≫ (F).map (coord K e I) = f I := by
  classical
  refine ⟨∑ I : J k, f I ≫ (F).map (entry K e I), fun I ↦ ?_⟩
  rw [Preadditive.sum_comp, Finset.sum_eq_single I]
  · rw [Category.assoc, ← Functor.map_comp, entry_same, CategoryTheory.Functor.map_id,
      Category.comp_id]
  · intro L _ h
    rw [Category.assoc, ← Functor.map_comp, entry_other K e L I h, Functor.map_zero,
      Limits.comp_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

variable (D₀ : Fin d → (V ⟶ V))

/-- Koszul coordinates commute with extension by zero and termwise
completion at the rational prime. -/
public theorem prime_coordinates
    (hd : ∀ k : ℕ, ∀ I : J (k+1), K.d k (k+1) ≫ coord K e I =
      ∑ j : Fin (k+1), ((-1 : ℤ)^j.val) •
        (coord K e (j.succAboveOrderEmb.trans I) ≫ D₀ (I j))) :
    ∃ C : KoszulCoordinates (fun i ↦ (F).map (D₀ i)) (primeComplex p (K.extend emb)),
      ∀ k : ℕ, ∀ I : J k, C.π I =
        (F).map (K.extendXIso emb (i := k) rfl).hom ≫ (F).map (coord K e I) := by
  let t (k : ℕ) := (F).mapIso (K.extendXIso emb (i := k) rfl)
  refine ⟨⟨fun {k} I ↦ (t k).hom ≫ (F).map (coord K e I), ?_, ?_, ?_, ?_⟩,fun _ _ ↦ rfl⟩
  · intro k A f g h
    apply (cancel_mono (t k).hom).mp
    exact coord_ext p K e _ _ (fun I ↦ by erw [Category.assoc, Category.assoc]; exact h I)
  · intro k A f
    obtain ⟨g,hg⟩ := coord_lift p K e f
    refine ⟨g ≫ (t k).inv,fun I ↦ ?_⟩
    erw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  · intro i hi
    have hz := K.isZero_extend_X emb i (fun n hn ↦
      (not_le.mpr hi) (hn ▸ Int.natCast_nonneg n))
    exact (F).map_isZero hz
  · intro k I
    change (F).map ((K.extend emb).d k (k+1 : ℕ)) ≫
      (t (k+1)).hom ≫ (F).map (coord K e I) = _
    rw [K.extend_d_eq emb (ComplexShape.embeddingUpNat_f k)
      (ComplexShape.embeddingUpNat_f (k+1)), Functor.map_comp, Functor.map_comp]
    change ((t k).hom ≫ (F).map (K.d k (k+1)) ≫ (t (k+1)).inv) ≫ _ = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hd,
      Functor.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Functor.map_zsmul, Functor.map_comp, Preadditive.comp_zsmul]
    exact congrArg (((-1 : ℤ)^j.val) • ·) (Category.assoc _ _ _).symm

end PrimeCoordinates

section SlotScalars

variable (p : {p : ℕ // p.Prime}) (K : CochainComplex (ModuleCat.{u} S) ℕ)
  (e : ∀ n : ℕ, K.X n ≅ ModuleCat.of S ((Fin n ↪o Fin d) → V))
local notation "F" => primeFunctor S p
local notation "emb" => ComplexShape.embeddingUpNat

/-- Transfer the coordinate congruence through completion and extension
by zero, in the two orders required by gauge conjugation. -/
public theorem projected_slot
    {D₀ : Fin d → (V ⟶ V)} (W : DirectionalWeights s (fun i ↦ (F).map (D₀ i)))
    (C : KoszulCoordinates (fun i ↦ (F).map (D₀ i)) (primeComplex p (K.extend emb)))
    (hc : ∀ n : ℕ, ∀ I : J n, C.π I =
        (F).map (K.extendXIso emb (i := n) rfl).hom ≫ (F).map (coord K e I))
    {P : (primeComplex p (K.extend emb)).X k ⟶ (primeComplex p (K.extend emb)).X k}
    (a : ℕ) (l : Fin k)
    (hp : ∀ I : J k, ∃ q : (F).obj V ⟶ (F).obj V, P ≫ C.π I = C.π I ≫ q ∧
      ∀ j : Fin k, q ≫ W.proj (I j) a true = q ∧ W.proj (I j) a true ≫ q = q)
    {u : K.X k ⟶ K.X k} {v : Fin d → (V ⟶ V)}
    (hu : ∀ I : J k, u ≫ coord K e I = coord K e I ≫ v (I l)) {c b r : S}
    (hv : ∀ i, let q := W.proj i a true
      DivCong c (r • (q ≫ (F).map (v i))) (b • q) ∧
      DivCong c (r • ((F).map (v i) ≫ q)) (b • q)) :
    let t := K.extendXIso emb (i := k) rfl
    let L := P ≫ (F).map t.hom
    let R := (F).map t.inv ≫ P
    DivCong c (r • (L ≫ (F).map u)) (b • L) ∧
      DivCong c (r • ((F).map u ≫ R)) (b • R) := by
  let t := (F).mapIso (K.extendXIso emb (i := k) rfl)
  let y := t.hom ≫ (F).map u ≫ t.inv
  have hy (I : J k) : y ≫ C.π I = C.π I ≫ (F).map (v (I l)) := by
    rw [hc]
    change (t.hom ≫ (F).map u ≫ t.inv) ≫ t.hom ≫ _ = (t.hom ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      hu, Functor.map_comp, Category.assoc]
  obtain ⟨hl,hr⟩ := C.simultaneous_scalar W a l hp hy hv
  have hl' := hl.post t.hom
  have hr' := hr.pre t.inv
  dsimp only [y] at hl' hr'
  erw [Linear.smul_comp, Linear.smul_comp, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc] at hl'
  erw [Linear.comp_smul, Linear.comp_smul, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    at hr'
  exact ⟨hl',hr'⟩

end SlotScalars

end Masullo.ADIII.FormalGroupDerivativeAux
