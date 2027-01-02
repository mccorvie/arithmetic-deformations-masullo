module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cone
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic

/-!
# The homotopy limit of a coherent diagram of K-injective complexes

A simplex of cones over a coherent diagram of K-injective complexes of modules is the same as a
simplex of the differential graded nerve with last vertex the homotopy limit, by composition with
the projections. Hence the slice over the diagram is the slice over the homotopy limit, and the
cone of the projections is a limit cone.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve Opposite

namespace Masullo.Complete.EInfinity.Holim

namespace Splice

variable {R : Type} [CommRing R] {n m : ℕ} {x : Simplex R (KInj R) n} {z : Simplex R (KInj R) m}

/-- The mixed coherences of a simplex with given parts. -/
@[expose] def unlinkOf (g : Simplex R (KInj R) (n + m + 1)) (hl : g.map (lh n m) = x)
    (hr : g.map (rh n m) = z) : Link x z := hl ▸ hr ▸ unlink g

theorem unlinkOf_isCoherent (g : Simplex R (KInj R) (n + m + 1)) (hl : g.map (lh n m) = x)
    (hr : g.map (rh n m) = z) : (unlinkOf g hl hr).IsCoherent := by
  subst hl hr
  exact unlink_isCoherent g

theorem joined_unlinkOf (g : Simplex R (KInj R) (n + m + 1)) (hl : g.map (lh n m) = x)
    (hr : g.map (rh n m) = z) : joined (unlinkOf g hl hr) (unlinkOf_isCoherent g hl hr) = g := by
  subst hl hr
  exact joined_unlink g

theorem unlinkOf_heq (g : Simplex R (KInj R) (n + m + 1)) (hl : g.map (lh n m) = x)
    (hr : g.map (rh n m) = z) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (j : Fin (m + 1))
    (S' : Finset (Fin (m + 1))) (d : ℤ) :
    unlinkOf g hl hr i S j S' d ≍ tot g (lv i) (rv j) (jn S S') d := by
  subst hl hr
  rfl

/-- The mixed coherences of a reindexed simplex. -/
theorem unlinkOf_map {n' m' : ℕ} (α : Fin (n' + 1) →o Fin (n + 1))
    (β : Fin (m' + 1) →o Fin (m + 1)) (g : Simplex R (KInj R) (n + m + 1))
    (hl : g.map (lh n m) = x) (hr : g.map (rh n m) = z) {x' : Simplex R (KInj R) n'}
    {z' : Simplex R (KInj R) m'} (g' : Simplex R (KInj R) (n' + m' + 1))
    (hg : g' = g.map (star α β)) (hl' : g'.map (lh n' m') = x') (hr' : g'.map (rh n' m') = z')
    {i : Fin (n' + 1)} {S : Finset (Fin (n' + 1))} {j : Fin (m' + 1)}
    {S' : Finset (Fin (m' + 1))} (d : ℤ) (hS : S ⊆ Ioi i) (hS' : S' ⊆ Iio j) :
    unlinkOf g' hl' hr' i S j S' d ≍ if KeepsFrom α i S ∧ KeepsTo β j S' then
      unlinkOf g hl hr (α i) (S.image α) (β j) (S'.image β) d else 0 := by
  refine (unlinkOf_heq g' hl' hr' i S j S' d).trans ((tot_congr hg _ _ _ _).trans ?_)
  refine (heq_of_eq (tot_map g (star α β) (lv_lt_rv i j).le
    (subset_Ioo_iff.2 (by rw [lp_jn, rp_jn]; exact ⟨hS, hS'⟩)))).trans ?_
  by_cases hk : KeepsFrom α i S ∧ KeepsTo β j S'
  · rw [ite_eq_left ((keeps_star α β i S j S').2 hk), ite_eq_left hk]
    exact (tot_heq g d (star_lv α β i) (star_rv α β j) (image_star α β S S')).trans
      (unlinkOf_heq g hl hr _ _ _ _ d).symm
  · rw [ite_eq_right fun h ↦ hk ((keeps_star α β i S j S').1 h), ite_eq_right hk]
    exact zero_heq d
      ((congrArg g.obj (star_lv α β i)).trans (congrFun (congrArg Simplex.obj hl) (α i)))
      ((congrArg g.obj (star_rv α β j)).trans (congrFun (congrArg Simplex.obj hr) (β j)))

theorem Link.at_congr {v v' : Link x z} (h : ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1)))
      (j : Fin (m + 1)) (S' : Finset (Fin (m + 1))) (d : ℤ), S ⊆ Ioi i → S' ⊆ Iio j →
        d + (#S + #S') = 0 → v i S j S' d = v' i S j S' d) (hv : v.IsCoherent) :
    v'.IsCoherent := by
  intro i S j S' d hS hS' hd
  have e := hv i S j S' d hS hS' hd
  rw [Link.At, h i S j S' d hS hS' hd] at e
  refine e.trans (congrArg₂ (· + ·) (sum_congr rfl fun t ht ↦ ?_) (sum_congr rfl fun t ht ↦ ?_))
  · have hc := card_erase_add_one ht
    rw [h i (S.erase t) j S' (d + 1) ((erase_subset _ _).trans hS) hS' (by omega),
      h t {s ∈ S | t < s} j S' _ (fun a ha ↦ mem_Ioi.2 (mem_filter.1 ha).2) hS' (by omega)]
  · have hc := card_erase_add_one ht
    rw [h i S j (S'.erase t) (d + 1) hS ((erase_subset _ _).trans hS') (by omega),
      h i S t {s ∈ S' | s < t} _ hS (fun a ha ↦ mem_Iio.2 (mem_filter.1 ha).2) (by omega)]

variable (x) in
/-- Coherences from the vertices of a simplex to one object. -/
abbrev Tail (Z : KInj R) : Type :=
  ∀ (i : Fin (n + 1)) (_ : Finset (Fin (n + 1))) (d : ℤ), DGHom R d (x.obj i) Z

variable {Z : KInj R}

/-- The right hand side of the equation of the nerve for coherences to a last vertex. -/
@[expose] def Tail.bd (U : Tail x Z) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) :
    DGHom R (d + 1) (x.obj i) Z :=
  ∑ t ∈ S, sg S t • (U i (S.erase t) (d + 1) -
    mul (tot x i t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
      (U t {s ∈ S | t < s} (-#{s ∈ S | t < s})) (d + 1))

/-- The equation of the nerve for coherences to a last vertex. -/
@[expose] def Tail.IsCoherent (U : Tail x Z) : Prop :=
  ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ), S ⊆ Ioi i → d + #S = 0 →
    dgDifferential R d (U i S d) = U.bd i S d

/-- Coherences to a last vertex as mixed coherences. -/
@[expose] def Tail.link (U : Tail x Z) : Link x (Simplex.vertex (R := R) Z) :=
  fun i S _ S' d ↦ if S' = ∅ then U i S d else 0

theorem Tail.link_empty (U : Tail x Z) (i : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (j : Fin (0 + 1)) (d : ℤ) : U.link i S j ∅ d = U i S d := ite_eq_left rfl

theorem eq_empty_of_subset_Iio {S : Finset (Fin 1)} {i : Fin 1} (h : S ⊆ Iio i) : S = ∅ :=
  eq_empty_of_forall_notMem fun a ha ↦ by
    have := mem_Iio.1 (h ha)
    omega

theorem Link.at_vertex (v : Link x (Simplex.vertex (R := R) Z)) (i : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (j : Fin (0 + 1)) (d : ℤ) : v.At i S j ∅ d ↔
      dgDifferential R d (v i S j ∅ d) = Tail.bd (Z := Z) (fun i S d ↦ v i S j ∅ d) i S d := by
  rw [Link.At, sum_empty, add_zero]
  refine Eq.congr rfl (sum_congr rfl fun t _ ↦ ?_)
  rw [card_empty, Nat.cast_zero, Int.negOnePow_zero, one_mul, add_zero]
  rfl

theorem Tail.link_isCoherent {U : Tail x Z} (hU : U.IsCoherent) : U.link.IsCoherent := by
  intro i S j S' d hS hS' hd
  obtain rfl := eq_empty_of_subset_Iio hS'
  rw [card_empty, Nat.cast_zero, add_zero] at hd
  rw [Link.at_vertex]
  simp only [U.link_empty]
  exact hU i S d hS hd

/-- The coherences to the last vertex of a simplex with given last vertex. -/
@[expose] def tailOf (g : Simplex R (KInj R) (n + 0 + 1)) (hl : g.map (lh n 0) = x)
    (hr : g.map (rh n 0) = Simplex.vertex Z) : Tail x Z :=
  fun i S d ↦ unlinkOf (n := n) (m := 0) (z := Simplex.vertex (R := R) Z) g hl hr i S 0 ∅ d

theorem tailOf_isCoherent (g : Simplex R (KInj R) (n + 0 + 1)) (hl : g.map (lh n 0) = x)
    (hr : g.map (rh n 0) = Simplex.vertex Z) : (tailOf g hl hr).IsCoherent :=
  fun i S d hS hd ↦ (Link.at_vertex _ i S 0 d).1
    (unlinkOf_isCoherent (n := n) (m := 0) g hl hr i S 0 ∅ d hS (empty_subset _)
      (by rw [card_empty]; omega))

theorem joined_tailOf (g : Simplex R (KInj R) (n + 0 + 1)) (hl : g.map (lh n 0) = x)
    (hr : g.map (rh n 0) = Simplex.vertex Z) :
    joined (tailOf g hl hr).link (Tail.link_isCoherent (tailOf_isCoherent g hl hr)) = g := by
  refine ext_joined ((joined_left _ _).trans hl.symm) ((joined_right _ _).trans hr.symm)
    fun i S j S' d hS hS' hd ↦ (joined_cross _ _ hS hS' hd).trans ?_
  obtain rfl := eq_empty_of_subset_Iio hS'
  obtain rfl : j = 0 := Fin.eq_zero j
  exact (heq_of_eq (Tail.link_empty _ i S 0 d)).trans
    (unlinkOf_heq (n := n) (m := 0) g hl hr i S 0 ∅ d)

theorem tailOf_joined {U : Tail x Z} (hU : U.IsCoherent) {i : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0) :
    tailOf (joined U.link (Tail.link_isCoherent hU)) (joined_left _ _) (joined_right _ _) i S d =
      U i S d :=
  eq_of_heq ((unlinkOf_heq (n := n) (m := 0) _ _ _ i S 0 ∅ d).trans
    ((joined_cross _ _ hS (empty_subset _) (by rw [card_empty]; omega)).trans
      (heq_of_eq (U.link_empty i S 0 d))))

end Splice

open Splice

namespace Diagram

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J] {D : Diagram R J} {n : ℕ}
  {x : Simplex R (KInj R) n}

/-- Coherences to the homotopy limit, composed with the projections. -/
@[expose] def push (U : Tail x D.limit) {k : ℕ} (κ : ComposableArrows J k) :
    Link x (D.simplex κ) :=
  fun i S j S' d ↦ mul (Z := D.X (κ.obj j)) (U i S (-#S)) (D.pr κ j S' (-#S')) d

theorem push_at_iff (U : Tail x D.limit) {k : ℕ} (κ : ComposableArrows J k) (i : Fin (n + 1))
    (S : Finset (Fin (n + 1))) {j : Fin (k + 1)} {S' : Finset (Fin (k + 1))} {d : ℤ}
    (hS' : S' ⊆ Iio j) (hd : d + (#S + #S') = 0) : (push U κ).At i S j S' d ↔
      mul (Z := D.X (κ.obj j)) (dgDifferential R (-#S) (U i S (-#S))) (D.pr κ j S' (-#S')) (d + 1) =
        mul (Z := D.X (κ.obj j)) (U.bd i S (-#S)) (D.pr κ j S' (-#S')) (d + 1) := by
  have h' := D.pr_d κ hS' (neg_add_cancel (#S' : ℤ))
  have hd' := (d_mul (Z := D.X (κ.obj j)) (U i S (-#S)) (D.pr κ j S' (-#S'))
    (c := d) (by omega)).trans (add_comm _ _)
  have e₂ : mul (Z := D.X (κ.obj j)) (U i S (-#S))
      (dgDifferential R (-#S') (D.pr κ j S' (-#S'))) (d + 1) =
      ∑ t ∈ S', sg S' t • (push U κ i S j (S'.erase t) (d + 1) -
        mul (push U κ i S t {s ∈ S' | s < t} (-(#S + #{s ∈ S' | s < t})))
          (tot (D.simplex κ) t j {s ∈ S' | t < s} (-#{s ∈ S' | t < s})) (d + 1)) := by
    rw [h', mul_sum_right]
    refine sum_congr rfl fun t ht ↦ ?_
    have hc := Finset.card_filter_lt_add_card_filter_gt_add_one ht
    have he : (-#S' + 1 : ℤ) = -#(S'.erase t) := by
      have := card_erase_add_one ht
      omega
    have e := mul_mul (W := x.obj i) (X := D.limit) (Y := D.X (κ.obj t)) (Z := D.X (κ.obj j))
      (ab := -(#S + #{s ∈ S' | s < t})) (bc := -#S' + 1) (e := d + 1) (U i S (-#S))
      (D.pr κ t {s ∈ S' | s < t} (-#{s ∈ S' | s < t}))
      (tot (D.simplex κ) t j {s ∈ S' | t < s} (-#{s ∈ S' | t < s})) (by omega) (by omega)
    rw [mul_smul_right, mul_sub_right]
    refine congrArg (sg S' t • ·) (congrArg₂ (· - ·) ?_ e.symm)
    rw [he]
    rfl
  have e₁ : (-#S' : ℤ).negOnePow • mul (Z := D.X (κ.obj j)) (U.bd i S (-#S))
      (D.pr κ j S' (-#S')) (d + 1) =
      ∑ t ∈ S, ((#S' : ℤ).negOnePow * sg S t) • (push U κ i (S.erase t) j S' (d + 1) -
        mul (tot x i t {s ∈ S | s < t} (-#{s ∈ S | s < t}))
          (push U κ t {s ∈ S | t < s} j S' (-(#{s ∈ S | t < s} + #S'))) (d + 1)) := by
    rw [Tail.bd, mul_sum_left, smul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have hc := Finset.card_filter_lt_add_card_filter_gt_add_one ht
    have he : (-#S + 1 : ℤ) = -#(S.erase t) := by
      have := card_erase_add_one ht
      omega
    rw [mul_smul_left, smul_smul, mul_sub_left, mul_mul (bc := -(#{s ∈ S | t < s} + #S'))
      _ _ _ (by omega) (by omega), Int.negOnePow_neg, he]
    rfl
  rw [Link.At]
  refine (Eq.congr hd' (congrArg₂ (· + ·) e₁ e₂).symm).trans ?_
  rw [add_left_inj]
  exact (MulAction.injective _).eq_iff

theorem push_isCoherent {U : Tail x D.limit} (hU : U.IsCoherent) {k : ℕ}
    (κ : ComposableArrows J k) : (push U κ).IsCoherent := by
  intro i S j S' d hS hS' hd
  rw [push_at_iff U κ i S hS' hd, hU i S (-#S) hS (neg_add_cancel _)]

/-- Morphisms to the homotopy limit are determined by their composites with the projections. -/
theorem ext_mul {Y : KInj R} {a : ℤ} {f f' : DGHom R a Y D.limit}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)) (S' : Finset (Fin (k + 1))),
      S' ⊆ Iio j → mul (Z := D.X (κ.obj j)) f (D.pr κ j S' (-#S')) (a + -#S') =
        mul (Z := D.X (κ.obj j)) f' (D.pr κ j S' (-#S')) (a + -#S')) : f = f' := by
  refine D.proj_ext D.isKInjective_lim fun k κ j S' d' hS' hd' ↦ ?_
  obtain rfl : d' = -#S' := by omega
  have := h k κ j S' hS'
  rw [mul_eq _ _ rfl, mul_eq _ _ rfl] at this
  exact MulAction.injective _ this

/-- Coherences to the homotopy limit are coherent if all their projections are. -/
theorem isCoherent_of_push {U : Tail x D.limit}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k), (push U κ).IsCoherent) : U.IsCoherent := by
  intro i S d hS hd
  obtain rfl : d = -#S := by omega
  refine ext_mul fun k κ j S' hS' ↦ ?_
  have := (push_at_iff U κ i S hS' (d := -#S + -#S') (by omega)).1
    (h k κ i S j S' _ hS hS' (by omega))
  rwa [show (-#S + -#S' + 1 : ℤ) = -#S + 1 + -#S' by ring] at this

theorem push_map {n' : ℕ} (α : Fin (n' + 1) →o Fin (n + 1)) {x' : Simplex R (KInj R) n'}
    {U : Tail x D.limit} (hU : U.IsCoherent) {U' : Tail x' D.limit} (hU' : U'.IsCoherent)
    (hx : x.map α = x')
    (h : ∀ (i : Fin (n' + 1)) (S : Finset (Fin (n' + 1))) (d : ℤ), S ⊆ Ioi i → d + #S = 0 →
      U' i S d ≍ if KeepsFrom α i S then U (α i) (S.image α) d else 0) {k l : ℕ}
    (κ : ComposableArrows J k) (β : Fin (l + 1) →o Fin (k + 1)) :
    (joined (push U κ) (push_isCoherent hU κ)).map (star α β) =
      joined (push U' (pull κ β)) (push_isCoherent hU' _) := by
  subst hx
  refine joined_map α β _ _ _ _ rfl (D.simplex_map κ β) fun i S j S' d hS hS' hd ↦ ?_
  have e₁ := eq_of_heq (h i S (-#S) hS (neg_add_cancel _))
  have e₂ := D.proj_pull D.isKInjective_lim κ β j S' (-#S') hS'
  simp only [push]
  refine heq_of_eq ?_
  refine (congrArg₂ (fun a b ↦ mul (X := x.obj (α i)) (Z := D.X (κ.obj (β j))) a b d)
    e₁ e₂).trans ?_
  by_cases h₁ : KeepsFrom α i S
  · by_cases h₂ : KeepsTo β j S'
    · refine Eq.trans ?_ (ite_eq_left (And.intro h₁ h₂)).symm
      rw [ite_eq_left h₁, ite_eq_left h₂, h₁.1, h₂.1]
    · refine Eq.trans ?_ (ite_eq_right fun h : KeepsFrom α i S ∧ KeepsTo β j S' ↦ h₂ h.2).symm
      rw [ite_eq_right h₂, mul_zero_right]
      rfl
  · refine Eq.trans ?_ (ite_eq_right fun h : KeepsFrom α i S ∧ KeepsTo β j S' ↦ h₁ h.1).symm
    rw [ite_eq_right h₁, mul_zero_left]
    rfl

theorem keepsFrom_id {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hS : S ⊆ Ioi i) :
    KeepsFrom OrderHom.id i S := by
  have h : S.image (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = S := image_id
  rw [KeepsFrom, h]
  exact ⟨rfl, hS⟩

theorem push_reindex {U : Tail x D.limit} (hU : U.IsCoherent) {k l : ℕ}
    (κ : ComposableArrows J k) (β : Fin (l + 1) →o Fin (k + 1)) :
    joined (push U (pull κ β)) (push_isCoherent hU _) =
      (joined (push U κ) (push_isCoherent hU κ)).map (star OrderHom.id β) := by
  refine (push_map OrderHom.id hU hU (Simplex.map_id x) (fun i S d hS _ ↦ ?_) κ β).symm
  rw [ite_eq_left (keepsFrom_id hS)]
  have h : S.image (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = S := image_id
  rw [h]
  rfl

end Diagram

end Masullo.Complete.EInfinity.Holim

attribute [local instance] uliftCategory

open Simplicial SSet

namespace Masullo.Complete.EInfinity.Holim.Diagram

open Splice

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J] {D : Diagram R J} {n : ℕ}
  {x : Simplex R (KInj R) n}

section Cone

variable {U : Tail x D.limit}

theorem coneOf_left (hU : U.IsCoherent) {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    (joined (push U (down κ)) (push_isCoherent hU _)).map (lh n k) = x := joined_left _ _

theorem coneOf_natural (hU : U.IsCoherent) {k l : ℕ} (β : ⦋l⦌ ⟶ ⦋k⦌)
    (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    joined (push U (down ((nerve (ULift.{1} J)).map β.op κ))) (push_isCoherent hU _) =
      (joined (push U (down κ)) (push_isCoherent hU _)).map (star OrderHom.id β.toOrderHom) :=
  push_reindex hU (down κ) β.toOrderHom

/-- The simplex of cones over a diagram given by coherences to the homotopy limit. -/
@[expose] def coneOf (hU : U.IsCoherent) : join Δ[n] (nerve (ULift.{1} J)) ⟶ dgNerve R (KInj R) :=
  assemble x (fun κ ↦ joined (push U (down κ)) (push_isCoherent hU _)) (coneOf_left hU)
    (coneOf_natural hU)

theorem part_coneOf (hU : U.IsCoherent) {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) :
    part (coneOf hU) κ = joined (push U (down κ)) (push_isCoherent hU _) :=
  part_assemble _ _ (coneOf_left hU) (coneOf_natural hU) κ

theorem inl_coneOf (hU : U.IsCoherent) : join.inl _ _ ≫ coneOf hU = cell x :=
  inl_assemble _ _ (coneOf_left hU) (coneOf_natural hU)

theorem inr_coneOf (hU : U.IsCoherent) : join.inr _ _ ≫ coneOf hU = D.toNerve := by
  ext ⟨⟨k⟩⟩ κ
  exact (inr_assemble_app _ _ (coneOf_left hU) (coneOf_natural hU) κ).trans (joined_right _ _)

theorem map_coneOf (hU : U.IsCoherent) {n' : ℕ} (α : ⦋n'⦌ ⟶ ⦋n⦌) {x' : Simplex R (KInj R) n'}
    {U' : Tail x' D.limit} (hU' : U'.IsCoherent) (hx : x.map α.toOrderHom = x')
    (h : ∀ (i : Fin (n' + 1)) (S : Finset (Fin (n' + 1))) (d : ℤ), S ⊆ Ioi i → d + #S = 0 →
      U' i S d ≍ if KeepsFrom α.toOrderHom i S then U (α.toOrderHom i) (S.image α.toOrderHom) d
        else 0) :
    join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ coneOf hU = coneOf hU' := by
  refine ext_part ?_ fun k κ ↦ ?_
  · rw [join.inl_map_assoc, inl_coneOf, inl_coneOf, map_cell, hx]
  · have e := part_map (coneOf hU) α (𝟙 _) κ
    rw [op_id, CategoryTheory.Functor.map_id] at e
    refine e.trans ?_
    rw [part_coneOf, part_coneOf]
    exact push_map α.toOrderHom hU hU' hx h (down κ) OrderHom.id

theorem eq_of_coneOf (hU : U.IsCoherent) {U' : Tail x D.limit} (hU' : U'.IsCoherent)
    (h : coneOf hU = coneOf hU')
    {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} {d : ℤ} (hS : S ⊆ Ioi i) (hd : d + #S = 0) :
    U i S d = U' i S d := by
  obtain rfl : d = -#S := by omega
  refine ext_mul fun k κ j S' hS' ↦ ?_
  have e := congrArg (fun τ ↦ part τ (k := k)
    (show (nerve (ULift.{1} J)) _⦋k⦌ from κ ⋙ ULift.upFunctor)) h
  have e' : joined (push U κ) (push_isCoherent hU κ) = joined (push U' κ) (push_isCoherent hU' κ) :=
    (part_coneOf hU _).symm.trans (e.trans (part_coneOf hU' _))
  have hd' : (-#S + -#S' : ℤ) + (#S + #S') = 0 := by omega
  exact eq_of_heq ((joined_cross _ (push_isCoherent hU κ) hS hS' hd').symm.trans
    ((tot_congr e' _ _ _ _).trans (joined_cross _ (push_isCoherent hU' κ) hS hS' hd')))

end Cone

section Family

/-- A family of mixed coherences is compatible with reindexing of strings. -/
@[expose] def Natural
    (w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ)) : Prop :=
  ∀ {k l : ℕ} (κ : ComposableArrows J k) (β : Fin (l + 1) →o Fin (k + 1)) (i : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (j : Fin (l + 1)) (S' : Finset (Fin (l + 1))) (d : ℤ),
    S ⊆ Ioi i → S' ⊆ Iio j → d + (#S + #S') = 0 → w l (pull κ β) i S j S' d =
      if KeepsTo β j S' then w k κ i S (β j) (S'.image β) d else 0

/-- The family of components with given projections. -/
@[expose] def family
    (w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ))
    (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    (System.homSystem (x.obj i).obj D.system).Family :=
  fun k κ j S' e ↦ if S' ⊆ Iio j ∧ e + #S' = -#S then w k κ i S j S' e else 0

theorem family_mem
    {w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ)}
    (hw : Natural w) {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Ioi i) :
    family w i S ∈ (System.homSystem (x.obj i).obj D.system).total (-#S) := by
  refine ⟨fun κ j S' e h ↦ ite_eq_right h, fun {l k} κ β j S' e hS' ↦ ?_⟩
  by_cases he : e + #S' = -#S
  · refine (ite_eq_left ⟨hS', he⟩).trans ((hw κ β i S j S' e hS hS' (by omega)).trans ?_)
    by_cases hk : KeepsTo β j S'
    · exact (ite_eq_left hk).trans ((ite_eq_left (And.intro hk.2
        (by rw [hk.1]; exact he))).symm.trans
        (ite_eq_left hk).symm)
    · exact (ite_eq_right hk).trans (ite_eq_right hk).symm
  · refine (ite_eq_right fun h ↦ he h.2).trans ?_
    by_cases hk : KeepsTo β j S'
    · exact ((ite_eq_left hk).trans (ite_eq_right fun h ↦ he (by rw [← hk.1]; exact h.2))).symm
    · exact (ite_eq_right hk).symm

/-- Coherences to the homotopy limit with given projections. -/
@[expose] def lift
    (w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ))
    (hw : Natural w) : Tail x D.limit := fun i S d ↦
  if h : S ⊆ Ioi i ∧ d = -#S then
    h.2 ▸ System.ofComponents (x.obj i).obj D.system ⟨family w i S, family_mem hw h.1⟩ else 0

theorem lift_eq
    {w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ)}
    (hw : Natural w) {i : Fin (n + 1)} {S : Finset (Fin (n + 1))} (hS : S ⊆ Ioi i) :
    lift w hw i S (-#S) =
      System.ofComponents (x.obj i).obj D.system ⟨family w i S, family_mem hw hS⟩ :=
  dite_eq_left ⟨hS, rfl⟩

theorem push_lift
    {w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ)}
    (hw : Natural w) {k : ℕ} (κ : ComposableArrows J k) {i : Fin (n + 1)}
    {S : Finset (Fin (n + 1))} {j : Fin (k + 1)} {S' : Finset (Fin (k + 1))} {d : ℤ}
    (hS : S ⊆ Ioi i) (hS' : S' ⊆ Iio j) (hd : d + (#S + #S') = 0) :
    push (lift w hw) κ i S j S' d = w k κ i S j S' d := by
  refine ev_ext (X := x.obj i) (Y := D.X (κ.obj j)) fun p q hq y ↦ ?_
  refine (congrArg (ev (Y := D.X (κ.obj j)) R y d q hq) (mul_eq (Z := D.X (κ.obj j))
    (lift w hw i S (-#S)) (D.pr κ j S' (-#S')) (by omega))).trans ?_
  refine (map_zsmul_unit (ev (Y := D.X (κ.obj j)) R y d q hq) _ _).trans ?_
  refine (congrArg _ (ev_comp R y (lift w hw i S (-#S)) (D.pr κ j S' (-#S')) (by omega)
    (r := p + -#S) rfl (by omega))).trans ?_
  rw [smul_smul, Int.units_mul_self, one_smul]
  refine (D.ev_proj D.isKInjective_lim κ j S' (-#S') (p + -#S) q (by omega) _).trans
    ((D.coord_apply D.isKInjective_lim κ j S' (p + -#S) q _).trans ?_)
  rw [ev_apply, lift_eq hw hS]
  refine (System.value_ofComponents (x.obj i).obj D.system ⟨family w i S, family_mem hw hS⟩ y _ rfl
    κ j S' q d hq).trans ?_
  refine Eq.trans ?_ (ev_apply (Y := D.X (κ.obj j)) R y d q hq _).symm
  exact congrArg (System.value (X := (D.X (κ.obj j)).obj) y d q hq)
    (ite_eq_left ⟨hS', by omega⟩)

theorem lift_isCoherent
    {w : ∀ (k : ℕ) (κ : ComposableArrows J k), Link x (D.simplex κ)}
    (hw : Natural w) (hc : ∀ (k : ℕ) (κ : ComposableArrows J k),
    (w k κ).IsCoherent) : (lift w hw).IsCoherent :=
  isCoherent_of_push fun k κ ↦ Link.at_congr (fun _ _ _ _ _ hS hS' hd ↦
    (push_lift hw κ hS hS' hd).symm) (hc k κ)

end Family

/-- Every simplex of cones over the diagram is given by coherences to the homotopy limit. -/
theorem exists_coneOf (σ : join Δ[n] (nerve (ULift.{1} J)) ⟶ dgNerve R (KInj R))
    (hσ : join.inr _ _ ≫ σ = D.toNerve) (hx : join.inl _ _ ≫ σ = cell x) :
    ∃ (U : Tail x D.limit) (hU : U.IsCoherent), coneOf hU = σ := by
  let up {k : ℕ} (κ : ComposableArrows J k) : (nerve (ULift.{1} J)) _⦋k⦌ := κ ⋙ ULift.upFunctor
  have hl {k : ℕ} (κ : ComposableArrows J k) : (part σ (up κ)).map (lh n k) = x := by
    rw [part_left, hx, yonedaEquiv_cell]
  have hr {k : ℕ} (κ : ComposableArrows J k) : (part σ (up κ)).map (rh n k) = D.simplex κ := by
    rw [part_right, hσ]
    rfl
  let w (k : ℕ) (κ : ComposableArrows J k) : Link x (D.simplex κ) :=
    unlinkOf (part σ (up κ)) (hl κ) (hr κ)
  have hw : Natural w := by
    intro k l κ β i S j S' d hS hS' hd
    have h := unlinkOf_map OrderHom.id β (part σ (up κ)) (hl κ) (hr κ) (part σ (up (pull κ β)))
      (part_reindex σ (SimplexCategory.mkHom β) (up κ)) (hl _) (hr _) (i := i) d hS hS'
    have hS₀ : S.image (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = S := image_id
    rw [hS₀] at h
    refine (eq_of_heq h).trans ?_
    by_cases hk : KeepsTo β j S'
    · exact (ite_eq_left ⟨keepsFrom_id hS, hk⟩).trans (ite_eq_left hk).symm
    · exact (ite_eq_right fun h ↦ hk h.2).trans (ite_eq_right hk).symm
  have hc (k : ℕ) (κ : ComposableArrows J k) : (w k κ).IsCoherent := unlinkOf_isCoherent _ _ _
  refine ⟨lift w hw, lift_isCoherent hw hc, ext_part ((inl_coneOf _).trans hx.symm) fun k κ ↦ ?_⟩
  refine (part_coneOf _ κ).trans ?_
  refine Eq.trans ?_ (joined_unlinkOf (part σ (up (down κ))) (hl _) (hr _))
  refine ext_joined ((joined_left _ _).trans (joined_left _ _).symm)
    ((joined_right _ _).trans (joined_right _ _).symm) fun i S j S' d hS hS' hd ↦ ?_
  exact (joined_cross _ _ hS hS' hd).trans ((heq_of_eq (push_lift hw _ hS hS' hd)).trans
    (joined_cross _ (hc k (down κ)) hS hS' hd).symm)

end Masullo.Complete.EInfinity.Holim.Diagram

namespace Masullo.Complete.EInfinity.Holim

open SectionLimit Splice

section Constant

/-- The degenerate cone at a vertex is a limit cone over this vertex. -/
theorem isLimitCone_vertex {C : SSet.{1}} [Quasicategory C] (v : Δ[0] ⟶ C) :
    IsLimitCone (K := Δ[0]) (stdSimplex.isTerminalObj₀.from _ ≫ v) := by
  rw [isLimitCone_iff]
  intro n τ hτ
  let f : join (∂Δ[n + 1] : SSet.{1}) Δ[0] ⟶ join Δ[n + 1] Δ[0] := join.map ∂Δ[n + 1].ι (𝟙 _)
  let i := join.stdSimplexIso.{1} (n + 1) 0
  have hr : (Subcomplex.range f).preimage i.inv = Λ[n + 1 + 0 + 1, Fin.last _] :=
    join.preimage_range_map_boundary_ι_id (n + 1)
  let φ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{1}) ⟶ (Subcomplex.range f : SSet.{1}) :=
    Subcomplex.lift (Λ[n + 2, Fin.last (n + 2)].ι ≫ i.inv) (by
      rintro ⟨k⟩ _ ⟨y, rfl⟩
      have h : y.val ∈ ((Subcomplex.range f).preimage i.inv).obj _ := hr.symm ▸ y.property
      exact h)
  let ψ : join (∂Δ[n + 1] : SSet.{1}) Δ[0] ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet.{1}) :=
    Subcomplex.lift (f ≫ i.hom) (by
      rintro ⟨k⟩ _ ⟨y, rfl⟩
      have h : (f ≫ i.hom).app _ y ∈ ((Subcomplex.range f).preimage i.inv).obj _ :=
        ⟨y, by simp⟩
      exact hr ▸ h)
  have hφ : φ ≫ (Subcomplex.range f).ι = Λ[n + 2, Fin.last (n + 2)].ι ≫ i.inv := rfl
  have hψ : ψ ≫ Λ[n + 2, Fin.last (n + 2)].ι = f ≫ i.hom := rfl
  have hψφ : ψ ≫ φ = Subcomplex.toRange f := by
    rw [← cancel_mono (Subcomplex.range f).ι, Category.assoc, hφ, reassoc_of% hψ, i.hom_inv_id,
      Category.comp_id, Subcomplex.toRange_ι]
  let σ₀ := φ ≫ inv (Subcomplex.toRange f) ≫ τ
  have hσ₀ : ψ ≫ σ₀ = τ := by
    rw [← Category.assoc, hψφ, IsIso.hom_inv_id_assoc]
  let ε := horn.edge.{1} (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
    (Fin.last (n + 2)) (Fin.le_last _) (by simp)
  have hε : yonedaEquiv.symm ε = (join.stdSimplexIso 0 0).inv ≫
      join.map (lastVertex n) (𝟙 _) ≫ ψ := by
    have h := map_stdSimplexIso (n := n + 1) (m := 0)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at h
    rw [← cancel_mono Λ[n + 2, Fin.last (n + 2)].ι, Category.assoc, Category.assoc, hψ,
      ← Category.assoc (join.map _ _), ← join.map_comp, Category.comp_id, lastVertex_ι]
    refine Eq.trans ?_ ((Iso.eq_inv_comp _).2 h.symm)
    refine yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j ↦ ?_)
    fin_cases j
    · rfl
    · rfl
  have hedge : σ₀.app _ ε = C.σ 0 (yonedaEquiv v) := by
    have h₁ : σ₀.app _ ε = yonedaEquiv (yonedaEquiv.symm ε ≫ σ₀) :=
      (congrArg _ (yonedaEquiv.apply_symm_apply ε)).symm
    have h₂ : C.σ 0 (yonedaEquiv v) = yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ v) :=
      SSet.yonedaEquiv_naturality (SimplexCategory.σ 0) v
    rw [h₁, h₂, hε, Category.assoc, Category.assoc, hσ₀, hτ, ← Category.assoc]
    exact congrArg (fun t ↦ yonedaEquiv (t ≫ v)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨σ', h⟩ := Quasicategory.hornFilling_last σ₀
    ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (σ₀.app _ ε))
      (e' := Edge.id (yonedaEquiv v)) (hedge.trans (Edge.id_edge _).symm)).2
      (Edge.isEquivalence_id _))
  refine ⟨i.hom ≫ σ', ?_⟩
  rw [← hσ₀, h, reassoc_of% hψ]

end Constant

namespace Diagram

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J] {D : Diagram R J} {n : ℕ}
  {x : Simplex R (KInj R) n}

theorem coneOf_congr {U U' : Tail x D.limit} (hU : U.IsCoherent) (hU' : U'.IsCoherent)
    (h : ∀ (i : Fin (n + 1)) (S : Finset (Fin (n + 1))), S ⊆ Ioi i →
      U i S (-#S) = U' i S (-#S)) : coneOf hU = coneOf hU' := by
  refine ext_part ((inl_coneOf hU).trans (inl_coneOf hU').symm) fun k κ ↦ ?_
  rw [part_coneOf, part_coneOf]
  refine ext_joined ((joined_left _ _).trans (joined_left _ _).symm)
    ((joined_right _ _).trans (joined_right _ _).symm) fun i S j S' d hS hS' hd ↦ ?_
  refine (joined_cross _ _ hS hS' hd).trans (HEq.trans (heq_of_eq ?_)
    (joined_cross _ (push_isCoherent hU' _) hS hS' hd).symm)
  rw [push, h i S hS]
  rfl

variable (D) in
/-- The vertex of the homotopy limit. -/
abbrev limitVertex : Δ[0] ⟶ dgNerve R (KInj R) := cell (Simplex.vertex (R := R) D.limit)

theorem ofJoin_vertex {τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R)}
    (h : join.inr _ _ ≫ τ = D.limitVertex) :
    (ofJoin τ).map (rh n 0) = Simplex.vertex D.limit := by
  rw [ofJoin_right, h, yonedaEquiv_cell]

/-- The cones over the diagram given by a simplex with last vertex the homotopy limit. -/
@[expose] def compose (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R))
    (h : join.inr _ _ ≫ τ = D.limitVertex) :
    join Δ[n] (nerve (ULift.{1} J)) ⟶ dgNerve R (KInj R) :=
  coneOf (tailOf_isCoherent (ofJoin τ) rfl (ofJoin_vertex h))

theorem compose_eq (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R))
    (h : join.inr _ _ ≫ τ = D.limitVertex) (hl : (ofJoin τ).map (lh n 0) = x) :
    compose τ h = coneOf (tailOf_isCoherent (ofJoin τ) hl (ofJoin_vertex h)) := by
  subst hl
  rfl

theorem inr_compose (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R))
    (h : join.inr _ _ ≫ τ = D.limitVertex) : join.inr _ _ ≫ compose τ h = D.toNerve :=
  inr_coneOf _

theorem inl_compose (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R))
    (h : join.inr _ _ ≫ τ = D.limitVertex) :
    join.inl _ _ ≫ compose τ h = cell ((ofJoin τ).map (lh n 0)) := inl_coneOf _

theorem compose_injective {τ τ' : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R)}
    (h : join.inr _ _ ≫ τ = D.limitVertex) (h' : join.inr _ _ ≫ τ' = D.limitVertex)
    (e : compose τ h = compose τ' h') : τ = τ' := by
  have hl : (ofJoin τ').map (lh n 0) = (ofJoin τ).map (lh n 0) := by
    have := (inl_compose τ h).symm.trans ((congrArg _ e).trans (inl_compose τ' h'))
    exact (yonedaEquiv.symm.injective this).symm
  rw [compose_eq τ' h' hl] at e
  refine ofJoin_injective (ext_joined hl.symm
    ((ofJoin_vertex h).trans (ofJoin_vertex h').symm) fun i S j S' d hS hS' hd ↦ ?_)
  obtain rfl := eq_empty_of_subset_Iio hS'
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [card_empty, Nat.cast_zero, add_zero] at hd
  exact (unlinkOf_heq (n := n) (m := 0) (ofJoin τ) rfl (ofJoin_vertex h) i S 0 ∅ d).symm.trans
    ((heq_of_eq (eq_of_coneOf _ _ e hS hd)).trans
      (unlinkOf_heq (n := n) (m := 0) (ofJoin τ') hl (ofJoin_vertex h') i S 0 ∅ d))

theorem compose_congr {τ τ' : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R)} (e : τ = τ')
    (h : join.inr _ _ ≫ τ = D.limitVertex) (h' : join.inr _ _ ≫ τ' = D.limitVertex) :
    compose τ h = compose τ' h' := by
  subst e
  rfl

theorem inr_toJoin_link {U : Tail x D.limit} (hU : U.IsCoherent) :
    join.inr _ _ ≫ toJoin (n := n) (m := 0) (joined U.link (Tail.link_isCoherent hU)) =
      D.limitVertex :=
  (inr_toJoin (n := n) (m := 0) _).trans (congrArg cell (joined_right U.link _))

theorem tailOf_eq {U : Tail x D.limit} (hU : U.IsCoherent) (g : Simplex R (KInj R) (n + 0 + 1))
    (hg : g = joined U.link (Tail.link_isCoherent hU)) (hl : g.map (lh n 0) = x)
    (hr : g.map (rh n 0) = Simplex.vertex D.limit) {i : Fin (n + 1)} {S : Finset (Fin (n + 1))}
    (hS : S ⊆ Ioi i) : tailOf g hl hr i S (-#S) = U i S (-#S) := by
  subst hg
  exact tailOf_joined hU hS (neg_add_cancel _)

theorem compose_toJoin {U : Tail x D.limit} (hU : U.IsCoherent) :
    compose (toJoin (n := n) (m := 0) (joined U.link (Tail.link_isCoherent hU)))
      (inr_toJoin_link hU) = coneOf hU := by
  have hg := ofJoin_toJoin (n := n) (m := 0) (joined U.link (Tail.link_isCoherent hU))
  have hl : (ofJoin (toJoin (n := n) (m := 0) (joined U.link (Tail.link_isCoherent hU)))).map
      (lh n 0) = x := by
    rw [hg]
    exact joined_left _ _
  rw [compose_eq _ (inr_toJoin_link hU) hl]
  exact coneOf_congr _ _ fun i S hS ↦ tailOf_eq hU _ hg hl _ hS

theorem compose_surjective (σ : join Δ[n] (nerve (ULift.{1} J)) ⟶ dgNerve R (KInj R))
    (hσ : join.inr _ _ ≫ σ = D.toNerve) :
    ∃ (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R)) (h : join.inr _ _ ≫ τ = D.limitVertex),
      compose τ h = σ := by
  obtain ⟨U, hU, h⟩ := exists_coneOf σ hσ (cell_yonedaEquiv _).symm
  exact ⟨_, inr_toJoin_link hU, (compose_toJoin hU).trans h⟩

theorem map_compose {n' : ℕ} (α : ⦋n'⦌ ⟶ ⦋n⦌) (τ : join Δ[n] Δ[0] ⟶ dgNerve R (KInj R))
    (h : join.inr _ _ ≫ τ = D.limitVertex)
    (h' : join.inr _ _ ≫ join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ τ = D.limitVertex) :
    join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ compose τ h =
      compose (join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ τ) h' := by
  have e : ofJoin (join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ τ) =
      (ofJoin τ).map (star (n := n) (m := 0) (n' := n') (m' := 0) α.toOrderHom OrderHom.id) := by
    have := ofJoin_map α (𝟙 ⦋0⦌) τ
    rwa [CategoryTheory.Functor.map_id] at this
  have hl : ((ofJoin τ).map (lh n 0)).map α.toOrderHom =
      (ofJoin (join.map (SSet.stdSimplex.map α) (𝟙 _) ≫ τ)).map (lh n' 0) := by
    rw [e, Simplex.map_map, Simplex.map_map, star_comp_lh]
  refine map_coneOf _ α _ hl fun i S d hS hd ↦ ?_
  refine (unlinkOf_map (n := n) (m := 0) (n' := n') (m' := 0) α.toOrderHom OrderHom.id (ofJoin τ)
    rfl (ofJoin_vertex h) _ e rfl (ofJoin_vertex h') d hS (empty_subset (Iio 0))).trans ?_
  have hk : KeepsTo (OrderHom.id : Fin (0 + 1) →o Fin (0 + 1)) 0 ∅ := ⟨by simp, by simp⟩
  by_cases hk' : KeepsFrom α.toOrderHom i S
  · rw [ite_eq_left ⟨hk', hk⟩, ite_eq_left hk', image_empty]
    rfl
  · rw [ite_eq_right fun h ↦ hk' h.1, ite_eq_right hk']
    rfl

variable (D) in
/-- Composition with the projections, from the slice over the homotopy limit to the slice over the
diagram. -/
@[expose] def sliceMap : slice D.limitVertex ⟶ slice D.toNerve where
  app Δ := TypeCat.ofHom fun y ↦ slice.objEquiv.symm
    ⟨compose (n := Δ.unop.len) (slice.objEquiv y).val (slice.objEquiv y).property, inr_compose _ _⟩
  naturality Δ Δ' f := by
    ext y
    refine slice.objEquiv.injective (Subtype.ext ?_)
    refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans ?_
    refine Eq.trans ?_ ((slice.objEquiv_map_coe f _).trans (congrArg
      (fun t ↦ join.map (SSet.stdSimplex.map f.unop) (𝟙 _) ≫ Subtype.val t)
      (Equiv.apply_symm_apply _ _))).symm
    have h' := (slice.objEquiv ((slice D.limitVertex).map f y)).property
    rw [slice.objEquiv_map_coe] at h'
    refine Eq.trans ?_ (map_compose f.unop (slice.objEquiv y).val
      (slice.objEquiv y).property h').symm
    exact compose_congr (slice.objEquiv_map_coe f y)
      (slice.objEquiv ((slice D.limitVertex).map f y)).property h'

theorem sliceMap_app {k : ℕ} (y : (slice D.limitVertex) _⦋k⦌) :
    (slice.objEquiv (D.sliceMap.app _ y)).val =
      compose (n := k) (slice.objEquiv y).val (slice.objEquiv y).property :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

instance isIso_sliceMap : IsIso D.sliceMap := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨k⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro y y' h
    have h' := congrArg (fun t ↦ (slice.objEquiv t).val) h
    refine slice.objEquiv.injective (Subtype.ext (compose_injective (slice.objEquiv y).property
      (slice.objEquiv y').property ?_))
    exact (sliceMap_app y).symm.trans (h'.trans (sliceMap_app y'))
  · intro s
    obtain ⟨τ, h, e⟩ := compose_surjective (slice.objEquiv s).val (slice.objEquiv s).property
    refine ⟨slice.objEquiv.symm ⟨τ, h⟩, slice.objEquiv.injective (Subtype.ext ?_)⟩
    refine (sliceMap_app _).trans (Eq.trans ?_ e)
    exact compose_congr (congrArg Subtype.val (Equiv.apply_symm_apply slice.objEquiv _)) _ _

theorem ofJoin_from (f : join Δ[0] Δ[0] ⟶ Δ[0]) (y : Simplex R (KInj R) 0) :
    ofJoin (n := 0) (m := 0) (f ≫ cell y) = y.map ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ := by
  have e : (join.stdSimplexIso 0 0).inv ≫ f =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0 + 0 + 1⦌ ⦋0⦌ 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [ofJoin, ← Category.assoc, e, map_cell, yonedaEquiv_cell]
  rfl

theorem inr_from (f : join Δ[0] Δ[0] ⟶ Δ[0]) :
    join.inr _ _ ≫ f ≫ D.limitVertex = D.limitVertex := by
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (join.inr _ _ ≫ f) (𝟙 _),
    Category.id_comp]

theorem tot_constant {Y : KInj R} {m : ℕ} (α : Fin (m + 1) →o Fin (0 + 1)) (i j : Fin (m + 1))
    (hij : i ≤ j) (S : Finset (Fin (m + 1))) (hS : S = ∅) (d : ℤ) (hd : d = 0) :
    tot ((Simplex.vertex (R := R) Y).map α) i j S d ≍ dgId R Y := by
  subst hS hd
  refine (heq_of_eq (tot_map _ α hij (empty_subset _))).trans ?_
  have hk : Keeps α i j ∅ := ⟨by simp, by simp⟩
  rw [ite_eq_left hk, image_empty]
  refine (tot_heq _ 0 (Fin.eq_zero _) (Fin.eq_zero _) rfl).trans (heq_of_eq (tot_self _ 0))

theorem mul_dgId {X Y : KInj R} {a b : ℤ} (f : DGHom R a X X) (ha : a = 0) (hf : f ≍ dgId R X)
    (g : DGHom R b X Y) : mul f g b = g := by
  subst ha
  obtain rfl := eq_of_heq hf
  rw [mul_eq _ _ (zero_add b), zero_mul, Int.negOnePow_zero, one_smul]
  exact dgId_dgComp R g

/-- The degenerate cone at the homotopy limit goes to the cone of the projections. -/
theorem compose_from (f : join Δ[0] Δ[0] ⟶ Δ[0]) :
    compose (f ≫ D.limitVertex) (inr_from f) = D.cone := by
  have hg := ofJoin_from f (Simplex.vertex (R := R) D.limit)
  have hl : (ofJoin (n := 0) (m := 0) (f ≫ D.limitVertex)).map (lh 0 0) =
      Simplex.vertex D.limit := by
    rw [hg, Simplex.map_map]
    exact (congrArg _ (OrderHom.ext _ _ (funext fun i ↦ (Fin.eq_zero _).symm))).trans
      (Simplex.map_id _)
  rw [compose_eq _ (inr_from f) hl]
  refine ext_part ((inl_coneOf _).trans D.inl_cone.symm) fun k κ ↦ ?_
  rw [part_coneOf, part_cone]
  refine ext_joined ((joined_left _ _).trans (joined_left _ _).symm)
    ((joined_right _ _).trans (joined_right _ _).symm) fun i S j S' d hS hS' hd ↦ ?_
  refine (joined_cross _ _ hS hS' hd).trans (HEq.trans (heq_of_eq ?_)
    (joined_cross _ (D.projLink_isCoherent _) hS hS' hd).symm)
  obtain rfl := eq_empty_of_subset_Ioi hS
  obtain rfl : d = -#S' := by
    rw [card_empty] at hd
    omega
  rw [projLink_empty]
  refine mul_dgId _ (by simp) ?_ _
  refine (unlinkOf_heq (n := 0) (m := 0) _ hl (ofJoin_vertex (inr_from f)) i ∅ 0 ∅ _).trans ?_
  refine (tot_congr hg _ _ _ _).trans ?_
  exact tot_constant _ _ _ (lv_lt_rv _ _).le _ (by decide) _ (by simp)

/-- **The projections make the total complex the homotopy limit.** The cone of the projections
from the total complex of a coherent diagram of K-injective complexes is a limit cone.

Paper: Complete, I.1.6.4.3, p. 46. -/
theorem isLimitCone_cone (D : Diagram R J) : IsLimitCone D.cone := by
  let f : join Δ[0] Δ[0] ⟶ (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.from _
  let y : (slice D.limitVertex) _⦋0⦌ := slice.objEquiv.symm ⟨f ≫ D.limitVertex, inr_from f⟩
  have hy : (slice.objEquiv y).val = f ≫ D.limitVertex :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ : slice.IsLimit D.limitVertex y := by
    rw [← isLimitCone_objEquiv, hy]
    exact isLimitCone_vertex D.limitVertex
  have h₂ : slice.IsLimit D.toNerve (D.sliceMap.app _ y) :=
    (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_iso (asIso D.sliceMap) y).2
      ((slice.isLimit_iff _).1 h₁))
  have h₃ := (isLimitCone_objEquiv _).2 h₂
  have h₄ : (slice.objEquiv (D.sliceMap.app _ y)).val = D.cone :=
    (sliceMap_app y).trans ((compose_congr hy _ (inr_from f)).trans (compose_from f))
  rwa [h₄] at h₃

end Diagram

end Masullo.Complete.EInfinity.Holim
