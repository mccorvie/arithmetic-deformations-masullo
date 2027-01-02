module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Alternating

/-!
# The Čech complex of two monomorphisms

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10. A tuple
is either constant or contains both indices. We compare the chosen products
in the slice with the members and the overlap, retaining all repetitions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite Amitsur

variable {D : Type 1} [Category.{0} D] {U : D} {E : PreZeroHypercover.{1} U}
  {T : Over U}

/-- Two subobjects with their intersection in the slice over the original object. -/
structure BinaryModel (E : PreZeroHypercover.{1} U) (T : Over U) where
  a : E.I₀
  b : E.I₀
  ne : a ≠ b
  cases : ∀ i, i = a ∨ i = b
  mono : ∀ i, Mono (E.f i)
  monoMeet : Mono T.hom
  leg : ∀ i, T ⟶ Over.mk (E.f i)
  lift : ∀ W : Over U, (W ⟶ Over.mk (E.f a)) → (W ⟶ Over.mk (E.f b)) → (W ⟶ T)

namespace BinaryModel

variable (H : BinaryModel E T)

section

private theorem uniqueOver {W L : Over U} (h : Mono L.hom) (f g : W ⟶ L) : f = g := by
  apply (Over.forget U).map_injective
  exact (cancel_mono L.hom).mp ((Over.w f).trans (Over.w g).symm)

include H in
private theorem allIndices {n : ℕ} (k : Fin (n+1) → E.I₀)
    (h : ¬ ∃ i, k = fun _ ↦ i) (i : E.I₀) : ∃ j, k j = i := by
  by_contra! hn
  apply h
  rcases H.cases i with rfl | rfl
  · exact ⟨H.b, funext fun j ↦ (H.cases _).resolve_left (hn j)⟩
  · exact ⟨H.a, funext fun j ↦ (H.cases _).resolve_right (hn j)⟩

private theorem projectionAt {n : ℕ} (k : Fin (n+1) → E.I₀)
    (s : Fan (fun j ↦ Over.mk (E.f (k j)))) (i : E.I₀) (hi : ∃ j, k j = i) :
    Nonempty (s.pt ⟶ Over.mk (E.f i)) := by
  obtain ⟨j, rfl⟩ := hi
  exact ⟨s.proj j⟩

include H in
private theorem productOf {n : ℕ} (k : Fin (n+1) → E.I₀)
    (A : Over U) (ha : Mono A.hom) (l : ∀ j, A ⟶ Over.mk (E.f (k j)))
    (v : ∀ s : Fan (fun j ↦ Over.mk (E.f (k j))), s.pt ⟶ A) :
    HasProduct (fun j ↦ Over.mk (E.f (k j))) :=
  ⟨⟨Fan.mk A l, Fan.IsLimit.mk _ v
    (fun _ j ↦ uniqueOver (H.mono (k j)) _ _) (fun _ _ _ ↦ uniqueOver ha _ _)⟩⟩

include H in
/-- All nonempty finite products exist without any ambient finite limit assumption. -/
theorem products (n : ℕ) (k : Fin (n+1) → E.I₀) :
    HasProduct (fun j ↦ Over.mk (E.f (k j))) := by
  classical
  by_cases h : ∃ i, k = fun _ ↦ i
  · obtain ⟨i, rfl⟩ := h
    exact H.productOf _ (Over.mk (E.f i)) (H.mono i) (fun _ ↦ 𝟙 _) (fun s ↦ s.proj 0)
  · exact H.productOf k T H.monoMeet (fun j ↦ H.leg (k j)) (fun s ↦ H.lift _
      (Classical.choice (projectionAt k s _ (H.allIndices k h H.a)))
      (Classical.choice (projectionAt k s _ (H.allIndices k h H.b))))

end

variable [∀ (n : ℕ) (k : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (k j)))]

section

include H in
private theorem uniq {n : ℕ} {k : Fin (n+1) → E.I₀} {A : Over U}
    (f g : A ⟶ meetAt E k) : f = g := by
  apply Pi.hom_ext
  intro j
  exact uniqueOver (H.mono (k j)) _ _

private def single (n : ℕ) (i : E.I₀) :
    Over.mk (E.f i) ⟶ meetAt E (fun _ : Fin (n+1) ↦ i) :=
  Pi.lift (fun _ ↦ 𝟙 _)

private def common {n : ℕ} (k : Fin (n+1) → E.I₀) : T ⟶ meetAt E k :=
  Pi.lift (fun j ↦ H.leg (k j))

include H in
private theorem isoSingle (n : ℕ) (i : E.I₀) : IsIso (single (E := E) n i) :=
  ⟨Pi.π _ 0, uniqueOver (H.mono i) _ _, H.uniq _ _⟩

private theorem isoCommon {n : ℕ} (k : Fin (n+1) → E.I₀)
    (h : ¬ ∃ i, k = fun _ ↦ i) : IsIso (H.common k) := by
  have leg (i : E.I₀) : Nonempty (meetAt E k ⟶ Over.mk (E.f i)) := by
    obtain ⟨j, rfl⟩ := H.allIndices k h i
    exact ⟨Pi.π _ j⟩
  exact ⟨H.lift _ (Classical.choice (leg H.a)) (Classical.choice (leg H.b)),
    uniqueOver H.monoMeet _ _, H.uniq _ _⟩

include H in
/-- A product closed under change of presentation is tested just on the
members and their intersection. -/
theorem product_mem (B : Set D) (stable : ∀ {V W : D}, (V ≅ W) → V ∈ B → W ∈ B)
    (sides : ∀ i, E.X i ∈ B) (meet : T.left ∈ B) (n : ℕ) (k : Fin (n+1) → E.I₀) :
    (meetAt E k).left ∈ B := by
  by_cases h : ∃ i, k = fun _ ↦ i
  · obtain ⟨i, rfl⟩ := h
    have := H.isoSingle n i
    exact stable ((Over.forget U).mapIso (asIso (single (E := E) n i))) (sides i)
  · have := H.isoCommon k h
    exact stable ((Over.forget U).mapIso (asIso (H.common k))) meet

end

variable {P : Dᵒᵖ ⥤ AddCommGrpCat.{1}}

section

private def readAt {n : ℕ} (x : (cechComplex E P).X n) (k : Fin (n+1) → E.I₀)
    {A : Over U} (r : A ⟶ meetAt E k) : P.obj (op A.left) :=
  P.map r.left.op (Pi.π (cochainFactor E P n) k x)

private def side {n : ℕ} (x : (cechComplex E P).X n) (i : E.I₀) : P.obj (op (E.X i)) :=
  readAt x _ (single n i)

private def onMeet {n : ℕ} (x : (cechComplex E P).X n) (k : Fin (n+1) → E.I₀) :
    P.obj (op T.left) :=
  readAt x k (H.common k)

private theorem transport {A B : Over U} (r : A ⟶ B) [IsIso r] :
    Function.Bijective (P.map r.left.op) := by
  have : IsIso r.left := inferInstanceAs (IsIso ((Over.forget U).map r))
  exact ConcreteCategory.bijective_of_isIso _

private theorem constant {n : ℕ} (x : (cechComplex E P).X n) (i : E.I₀) :
    H.onMeet x (fun _ ↦ i) = P.map (H.leg i).left.op (side x i) := by
  have h := H.uniq (H.common (fun _ : Fin (n+1) ↦ i)) (H.leg i ≫ single n i)
  unfold side onMeet readAt
  rw [h, Over.comp_left, op_comp, P.map_comp]
  rfl

include H in
private theorem detect {n : ℕ} {x y : (cechComplex E P).X n}
    (hs : ∀ i, side x i = side y i)
    (ht : ∀ k, H.onMeet x k = H.onMeet y k) : x = y := by
  apply cochain_ext
  intro k
  by_cases h : ∃ i, k = fun _ ↦ i
  · obtain ⟨i, rfl⟩ := h
    have := H.isoSingle n i
    exact (transport (P := P) (single (E := E) n i)).1 (hs i)
  · have := H.isoCommon k h
    exact (transport (P := P) (H.common k)).1 (ht k)

private theorem realize (n : ℕ) (s : ∀ i, P.obj (op (E.X i)))
    (z : (Fin (n+1) → E.I₀) → P.obj (op T.left))
    (h : ∀ i, z (fun _ ↦ i) = P.map (H.leg i).left.op (s i)) :
    ∃ x : (cechComplex E P).X n, (∀ i, side x i = s i) ∧ ∀ k, H.onMeet x k = z k := by
  have entries (k : Fin (n+1) → E.I₀) : ∃ t : cochainFactor E P n k,
      P.map (H.common k).left.op t = z k ∧
      ∀ (i : E.I₀) (e : k = fun _ ↦ i),
        P.map (single (E := E) n i).left.op (e ▸ t : cochainFactor E P n (fun _ ↦ i)) = s i := by
    by_cases hk : ∃ i, k = fun _ ↦ i
    · obtain ⟨i, rfl⟩ := hk
      have := H.isoSingle n i
      obtain ⟨t, ht⟩ := (transport (P := P) (single (E := E) n i)).2 (s i)
      refine ⟨t, ?_, ?_⟩
      · rw [H.uniq (H.common (fun _ : Fin (n+1) ↦ i)) (H.leg i ≫ single n i),
          Over.comp_left, op_comp, P.map_comp, ConcreteCategory.comp_apply, ht, h]
      · intro j hj
        obtain rfl : i = j := congrFun hj 0
        exact ht
    · have := H.isoCommon k hk
      obtain ⟨t, ht⟩ := (transport (P := P) (H.common k)).2 (z k)
      exact ⟨t, ht, fun i e ↦ (hk ⟨i, e⟩).elim⟩
  choose t ht hs using entries
  obtain ⟨x, hx⟩ := cochain_exists E P n t
  refine ⟨x, fun i ↦ ?_, fun k ↦ ?_⟩
  · unfold side readAt
    rw [hx]
    exact hs _ i rfl
  · unfold onMeet readAt
    rw [hx, ht]

end

section

private theorem readMap {n : ℕ} (x : (cechComplex E P).X n) (k : Fin (n+1) → E.I₀)
    {A : Over U} (r : A ⟶ meetAt E k) (φ : P ⟶ P) :
    readAt (cochainMap E φ n x) k r = φ.app (op A.left) (readAt x k r) := by
  unfold readAt
  rw [cochainMap_apply]
  exact ConcreteCategory.congr_hom (φ.naturality r.left.op).symm _

include H in
private theorem readD {n : ℕ} (x : (cechComplex E P).X n) (k : Fin (n+2) → E.I₀)
    {A : Over U} (r : A ⟶ meetAt E k)
    (u : ∀ i : Fin (n+2), A ⟶ meetAt E (k ∘ i.succAbove)) :
    readAt ((cechComplex E P).d n (n+1) x) k r =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • readAt x _ (u i) := by
  unfold readAt
  rw [differential_apply]
  change (P.map r.left.op).hom (∑ i : Fin (n+2), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  have e : r.left ≫ omitFace E k i = (u i).left := by
    let v : meetAt E k ⟶ meetAt E (k ∘ i.succAbove) :=
      Over.homMk _ (omitFace_over E k i)
    exact congrArg Over.Hom.left (H.uniq (r ≫ v) (u i))
  have h := P.map_comp (omitFace E k i).op r.left.op
  rw [← op_comp, e] at h
  exact congrArg (((-1 : ℤ) ^ i.val) • ·) (ConcreteCategory.congr_hom h.symm _)

end

section Alternating

variable {I : Type 1} {M : Type 1} [AddCommGroup M]

private def alt (n : ℕ) (x : M) := ∑ i : Fin n, (-1 : ℤ) ^ i.val • x

private def boundary (n : ℕ) (x : (Fin (n+1) → I) → M) (k : Fin (n+2) → I) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • x (k ∘ i.succAbove)

private theorem alt_succ (n : ℕ) (x : M) : alt (n+1) x = x - alt n x := by
  simp only [alt, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem boundary_const (n : ℕ) (x : (Fin (n+1) → I) → M) (i : I) :
    boundary n x (fun _ ↦ i) = alt (n+2) (x (fun _ ↦ i)) := rfl

private theorem contract (n : ℕ) (x : (Fin (n+2) → I) → M)
    (hx : ∀ k, boundary (n+1) x k = 0) (i : I) (k : Fin (n+2) → I) :
    boundary n (fun a ↦ x (Fin.cons i a)) k = x k := by
  have h := hx (Fin.cons i k)
  unfold boundary at h ⊢
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_smul,
    Fin.cons_comp_succ_succAbove, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

/-- Correct the primitive on constant tuples by a function of the second
index. The first two omissions cancel. -/
private theorem second (n : ℕ) (w : I → M) (hw : ∀ i, alt (n+3) (w i) = 0)
    (k : Fin (n+3) → I) :
    boundary (n+1) (fun a ↦ w (a (0 : Fin (n+1)).succ)) k = 0 := by
  let j := k (0 : Fin (n+2)).succ
  have h := hw j
  unfold alt at h
  unfold boundary
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h ⊢
  simp only [Function.comp_apply, Fin.zero_succAbove, Fin.succ_succAbove_succ,
    Fin.succ_succAbove_zero, Fin.val_zero, Fin.val_succ, Nat.zero_add, pow_zero, pow_one,
    one_smul, neg_smul, add_neg_cancel_left] at h ⊢
  exact h

private theorem positive (n : ℕ) (x : (Fin (n+3) → I) → M)
    (hx : ∀ k, boundary (n+2) x k = 0) (i : I) :
    ∃ y : (Fin (n+2) → I) → M, (∀ j, y (fun _ ↦ j) = x (fun _ ↦ j)) ∧
      ∀ k, boundary (n+1) y k = x k := by
  let y := fun k : Fin (n+2) → I ↦ x (Fin.cons i k)
  have hy : ∀ k, boundary (n+1) y k = x k := contract (n+1) x hx i
  let w := fun j ↦ x (fun _ ↦ j) - y (fun _ ↦ j)
  have hw (j : I) : alt (n+3) (w j) = 0 := by
    have h₁ := hx (fun _ ↦ j)
    have h₂ := hy (fun _ ↦ j)
    rw [boundary_const, alt_succ, sub_eq_zero] at h₁
    rw [boundary_const] at h₂
    dsimp only [w]
    rw [show ∀ u v : M, alt (n+3) (u - v) = alt (n+3) u - alt (n+3) v by
      intro u v
      simp only [alt, smul_sub, Finset.sum_sub_distrib], h₂, h₁.symm, sub_self]
  refine ⟨fun k ↦ y k + w (k (0 : Fin (n+1)).succ), ?_, ?_⟩
  · intro j
    exact add_sub_cancel _ _
  · intro k
    have h := second n w hw k
    unfold boundary at h ⊢
    simp only [smul_add, Finset.sum_add_distrib]
    rw [h, add_zero]
    exact hy k

private theorem pairBoundary (x : (Fin 1 → I) → M) (k : Fin 2 → I) :
    boundary 0 x k = x (fun _ ↦ k 1) - x (fun _ ↦ k 0) := by
  have h₀ : k ∘ (0 : Fin 2).succAbove = fun _ ↦ k 1 := by
    funext i
    fin_cases i
    rfl
  have h₁ : k ∘ (1 : Fin 2).succAbove = fun _ ↦ k 0 := by
    funext i
    fin_cases i
    rfl
  rw [boundary, Fin.sum_univ_two]
  simp only [ h₀, h₁, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, neg_smul, one_smul, sub_eq_add_neg]

end Alternating

section

include H in
private theorem sideD {n : ℕ} (x : (cechComplex E P).X n) (i : E.I₀) :
    side ((cechComplex E P).d n (n+1) x) i = alt (n+2) (side x i) :=
  H.readD x _ (single _ i) (fun _ ↦ single _ i)

private theorem meetD {n : ℕ} (x : (cechComplex E P).X n) (k : Fin (n+2) → E.I₀) :
    H.onMeet ((cechComplex E P).d n (n+1) x) k = boundary n (H.onMeet x) k :=
  H.readD x _ (H.common k) (fun _ ↦ H.common _)

include H in
private theorem closedSide {n : ℕ} (x : (cechComplex E P).X n)
    (hx : (cechComplex E P).d n (n+1) x = 0) (i : E.I₀) :
    alt (n+2) (side x i) = 0 := by
  rw [← H.sideD, hx]
  unfold side readAt
  rw [cochain_zero_apply]
  exact map_zero (P.map _).hom

private theorem closedMeet {n : ℕ} (x : (cechComplex E P).X n)
    (hx : (cechComplex E P).d n (n+1) x = 0) (k : Fin (n+2) → E.I₀) :
    boundary n (H.onMeet x) k = 0 := by
  rw [← H.meetD, hx]
  unfold onMeet readAt
  rw [cochain_zero_apply]
  exact map_zero (P.map _).hom

include H in
private theorem higher (n : ℕ) (x : (cechComplex E P).X (n+2))
    (hx : (cechComplex E P).d (n+2) (n+3) x = 0) :
    ∃ y : (cechComplex E P).X (n+1), (cechComplex E P).d (n+1) (n+2) y = x := by
  obtain ⟨z, h, hz⟩ := positive n (H.onMeet x) (H.closedMeet x hx) H.a
  obtain ⟨y, hs, ht⟩ := H.realize (P := P) (n+1) (side x) z
    (fun i ↦ (h i).trans (H.constant x i))
  refine ⟨y, H.detect (fun i ↦ ?_) (fun k ↦ ?_)⟩
  · rw [H.sideD, hs]
    have e := H.closedSide x hx i
    rw [alt_succ, sub_eq_zero] at e
    exact e.symm
  · rw [H.meetD, funext ht, hz]

end

section

private theorem altTwo (M : Type 1) [AddCommGroup M] (x : M) : alt 2 x = 0 := by
  simp only [alt, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul, add_neg_cancel]

include H in
private theorem detectZero {x y : (cechComplex E P).X 0} (h : ∀ i, side x i = side y i) :
    x = y := by
  refine H.detect h (fun k ↦ ?_)
  have hk : k = fun _ ↦ k 0 := funext fun i ↦ congrArg k (by omega)
  rw [hk, H.constant, H.constant, h]

private theorem sideFamily (s : ∀ i, P.obj (op (E.X i))) (i : E.I₀) :
    side (familyToCochain E P s) i = s i := by
  unfold side readAt
  erw [familyToCochain_π]
  let k := fun _ : Fin 1 ↦ i
  have h : (single (E := E) 0 i).left ≫ projection E k 0 = 𝟙 _ :=
    congrArg Over.Hom.left (Pi.lift_comp_π
      (f := fun j ↦ Over.mk (E.f (k j))) (fun _ ↦ 𝟙 (Over.mk (E.f i))) 0)
  have e := P.map_comp (projection E k 0).op (single 0 i).left.op
  erw [← op_comp, h, op_id, P.map_id] at e
  exact (ConcreteCategory.congr_hom e (s i)).symm

/-- The degree-zero lift for the actual restriction cochain. -/
theorem lift_zero (φ : P ⟶ P)
    (glue : ∀ (u : P.obj (op (E.X H.a))) (v : P.obj (op (E.X H.b))),
      P.map (H.leg H.a).left.op u = P.map (H.leg H.b).left.op v →
      ∃ z : P.obj (op U), P.map (E.f H.a).op z = φ.app _ u ∧
        P.map (E.f H.b).op z = φ.app _ v)
    (x : (cechComplex E P).X 0) (hx : (cechComplex E P).d 0 1 x = 0) :
    ∃ z : P.obj (op U), restrictCochain E P z = cochainMap E φ 0 x := by
  have he := H.closedMeet x hx (Fin.cons H.b (fun _ ↦ H.a))
  rw [pairBoundary, sub_eq_zero] at he
  have eq : H.onMeet x (fun _ ↦ H.a) = H.onMeet x (fun _ ↦ H.b) := he
  rw [H.constant, H.constant] at eq
  obtain ⟨z, ha, hb⟩ := glue _ _ eq
  refine ⟨z, H.detectZero (fun i ↦ ?_)⟩
  rw [restrictCochain, sideFamily]
  exact (H.cases i).elim (fun h ↦ by subst i; exact ha.trans (readMap x _ (single 0 H.a) φ).symm)
    (fun h ↦ by subst i; exact hb.trans (readMap x _ (single 0 H.b) φ).symm)

end

section

private theorem sideClosedOne (x : (cechComplex E P).X 1)
    (hx : (cechComplex E P).d 1 2 x = 0) (i : E.I₀) (H : BinaryModel E T) :
    side x i = 0 := by
  have h := H.closedSide x hx i
  rw [alt_succ, altTwo, sub_zero] at h
  exact h

private theorem one (x : (cechComplex E P).X 1)
    (hx : (cechComplex E P).d 1 2 x = 0)
    (u : P.obj (op (E.X H.a))) (v : P.obj (op (E.X H.b)))
    (e : H.onMeet x (Fin.cons H.b (fun _ ↦ H.a)) =
      P.map (H.leg H.a).left.op u - P.map (H.leg H.b).left.op v) :
    ∃ y : (cechComplex E P).X 0, (cechComplex E P).d 0 1 y = x := by
  classical
  let s : ∀ i, P.obj (op (E.X i)) := fun i ↦
    if h : H.a = i then h ▸ u else (show H.b = i from
      ((H.cases i).resolve_left (Ne.symm h)).symm) ▸ v
  let y := familyToCochain E P s
  have ha : side y H.a = u := (sideFamily s H.a).trans (dite_eq_left rfl)
  have hb : side y H.b = v := (sideFamily s H.b).trans (dite_eq_right H.ne)
  let c := P.map (H.leg H.b).left.op v
  have hom (i : E.I₀) :
      H.onMeet y (fun _ ↦ i) = H.onMeet x (Fin.cons H.b (fun _ ↦ i)) + c := by
    rcases H.cases i with rfl | rfl
    · rw [H.constant, ha, e, sub_add_cancel]
    · have he : H.onMeet x (Fin.cons H.b (fun _ ↦ H.b)) = 0 := by
        have hc : Fin.cons H.b (fun _ : Fin 1 ↦ H.b) = (fun _ : Fin 2 ↦ H.b) := by
          funext j
          fin_cases j <;> rfl
        rw [hc, H.constant, sideClosedOne x hx H.b H]
        exact map_zero (P.map _).hom
      rw [he, zero_add c, H.constant, hb]
  refine ⟨y, H.detect (fun i ↦ ?_) (fun k ↦ ?_)⟩
  · rw [H.sideD, altTwo, sideClosedOne x hx i H]
  · have h := contract 0 _ (H.closedMeet x hx) H.b k
    rw [pairBoundary] at h
    rw [H.meetD, pairBoundary, hom, hom, add_sub_add_right_eq_sub, h]

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10.
Surjectivity of the difference up to the specified endomorphism gives
the exact scalar coboundary assertion in all positive degrees. -/
theorem kills (φ : P ⟶ P)
    (diff : ∀ z : P.obj (op T.left), ∃ u v,
      φ.app _ z = P.map (H.leg H.a).left.op u - P.map (H.leg H.b).left.op v) :
    CechKills E φ := by
  intro n x hx
  have h : (cechComplex E P).d (n+1) (n+2) (cochainMap E φ (n+1) x) = 0 := by
    rw [cochainMap_d, hx]
    exact map_zero (cochainMap E φ _).hom
  cases n with
  | zero =>
    let k : Fin 2 → E.I₀ := Fin.cons H.b (fun _ ↦ H.a)
    obtain ⟨u, v, he⟩ := diff (H.onMeet x k)
    exact H.one _ h u v ((readMap x k (H.common k) φ).trans he)
  | succ n => exact H.higher n _ h

end

end BinaryModel

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
