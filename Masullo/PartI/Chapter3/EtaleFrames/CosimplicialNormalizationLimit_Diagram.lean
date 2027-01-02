module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_System
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Modules

/-!
# Coherent diagrams of K-injective complexes

A map from the nerve of a small category to the differential graded nerve of the K-injective
complexes, recorded by its objects and coherences, together with the coherent system of complexes
of modules which it carries. The nerve may live in a smaller universe than the target.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable (R : Type) [CommRing R] (J : Type) [Category.{0} J]

/-- Evaluation of a morphism of degree `e` at an element. -/
def ev {X Y : KInj R} {p : ℤ} (x : X.obj.X p) (e q : ℤ) (h : p + e = q) :
    DGHom R e X Y →ₗ[R] Y.obj.X q :=
  cochainEval R (K := X.obj) (L := Y.obj) x e q h

theorem ev_apply {X Y : KInj R} {p : ℤ} (x : X.obj.X p) (e q : ℤ) (h : p + e = q)
    (z : DGHom R e X Y) : ev R x e q h z = ((z : Cochain X.obj Y.obj e).v p q h).hom x :=
  cochainEval_apply R (K := X.obj) (L := Y.obj) x e q h z

theorem ev_comp {X Y Z : KInj R} {p a b c r q : ℤ} (x : X.obj.X p) (f : DGHom R a X Y)
    (g : DGHom R b Y Z) (h : a + b = c) (h₁ : p + a = r) (h₂ : r + b = q) :
    ev R x c q (by omega) (dgComp R f g h) =
      (a * b).negOnePow • ev R (ev R x a r h₁ f) b q h₂ g := by
  rw [ev_apply, ev_apply, ev_apply, DGFullSubcategory.dgComp_eq]
  exact congrArg (fun z ↦ z.hom x)
    (dgComp_v R (K := X.obj) (L := Y.obj) (M := Z.obj) f g h p r q h₁ h₂)

theorem ev_d {X Y : KInj R} {p p' q q' a : ℤ} (x : X.obj.X p) (f : DGHom R a X Y)
    (h : p + (a + 1) = q) (hp : p + 1 = p') (hq : q' + 1 = q) :
    ev R x (a + 1) q h (dgDifferential R a f) =
      (Y.obj.d q' q).hom (ev R x a q' (by omega) f) +
        (a + 1).negOnePow • ev R ((X.obj.d p p').hom x) a q (by omega) f := by
  rw [ev_apply, ev_apply, ev_apply]
  exact congrArg (fun z ↦ z.hom x)
    (δ_v a (a + 1) rfl (f : Cochain X.obj Y.obj a) p q h q' p' (by omega) (by omega))

/-- A coherent diagram: a map from the nerve of `J` to the differential graded nerve of the
K-injective complexes, given by its objects and coherences. -/
structure Diagram where
  /-- The objects. -/
  X : J → KInj R
  /-- The coherences of a string. -/
  coh {k : ℕ} (κ : ComposableArrows J k) : Coherences R (fun i ↦ X (κ.obj i))
  /-- Normalization at a vertex. -/
  coh_self {k : ℕ} (κ : ComposableArrows J k) (i : Fin (k + 1)) :
    coh κ i i ∅ 0 le_rfl (empty_subset _) (by simp) = dgId R (X (κ.obj i))
  /-- The equation of the differential graded nerve. -/
  coh_d {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ)
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    dgDifferential R d (coh κ i j S d hij hS hd) = boundary R (coh κ) i j S d hij hS hd
  /-- Reindexing a string. -/
  coh_pull {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1))
    (i j : Fin (m + 1)) (S : Finset (Fin (m + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) :
    coh (pull κ α) i j S d hij hS hd =
      if h : Keeps α i j S then
        coh κ (α i) (α j) (S.image α) d (α.monotone hij) h.2 (by rw [h.1]; exact hd)
      else 0

namespace Diagram

variable {R J} (D : Diagram R J)

/-- The simplex of a string. -/
@[expose] def simplex {k : ℕ} (κ : ComposableArrows J k) : Simplex R (KInj R) k where
  obj i := D.X (κ.obj i)
  coh := D.coh κ
  coh_self := D.coh_self κ
  dgDifferential_coh := D.coh_d κ

theorem simplex_map {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1)) :
    (D.simplex κ).map α = D.simplex (pull κ α) := by
  refine Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  rw [Simplex.map_coh]
  refine Eq.trans ?_ (D.coh_pull κ α i j S d hij hS hd).symm
  by_cases h : Keeps α i j S
  · rw [dite_eq_left h]
    exact (D.simplex κ).mapCoh_eq_coh α h
  · rw [dite_eq_right h]
    exact (D.simplex κ).mapCoh_eq_zero α h

/-- A coherence, as a cochain of complexes of modules. -/
@[expose] def cochain {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    Cochain (D.X (κ.obj i)).obj (D.X (κ.obj j)).obj d := D.coh κ i j S d hij hS hd

/-- The value of a coherence in given degrees, extended by zero. -/
@[expose] def act {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q : ℤ) :
    ((D.X (κ.obj i)).obj.X p) →ₗ[R] ((D.X (κ.obj j)).obj.X q) :=
  if h : i ≤ j ∧ S ⊆ Ioo i j ∧ q + #S = p then
    ((D.cochain κ i j S (-#S) h.1 h.2.1 (neg_add_cancel _)).v p q (by omega)).hom
  else 0

theorem act_eq {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hq : q + #S = p)
    (hd : d + #S = 0) :
    D.act κ i j S p q = ((D.cochain κ i j S d hij hS hd).v p q (by omega)).hom := by
  obtain rfl : d = -#S := by omega
  exact dite_eq_left ⟨hij, hS, hq⟩

theorem act_ev {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q d : ℤ) (x : (D.X (κ.obj i)).obj.X p) (hij : i ≤ j)
    (hS : S ⊆ Ioo i j) (hq : q + #S = p) {hd : d + #S = 0} :
    D.act κ i j S p q x = ev R x d q (by omega) (D.coh κ i j S d hij hS hd) := by
  rw [D.act_eq κ i j S p q d hij hS hq hd, ev_apply]
  rfl

theorem act_d {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1)))
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (p p' q q' : ℤ) (hp : p + 1 = p') (hq : q' + 1 = q)
    (h : q' + #S = p) (x : (D.X (κ.obj i)).obj.X p) :
    ((D.X (κ.obj j)).obj.d q' q).hom (D.act κ i j S p q' x) +
        (#S + 1 : ℤ).negOnePow • D.act κ i j S p' q (((D.X (κ.obj i)).obj.d p p').hom x) =
      ∑ t ∈ S, sg S t • (D.act κ i j (S.erase t) p q x -
        D.act κ t j {s ∈ S | t < s} (p - #{s ∈ S | s < t}) q
          (D.act κ i t {s ∈ S | s < t} p (p - #{s ∈ S | s < t}) x)) := by
  have e := congrArg (ev R x (-#S + 1) q (by omega)) (D.coh_d κ i j S (-#S) hij hS
      (neg_add_cancel _))
  have hs : (-(#S : ℤ) + 1).negOnePow = (#S + 1 : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-#S, by ring⟩
  rw [ev_d R x _ _ hp hq, hs, ← D.act_ev κ i j S p q' _ x hij hS h,
    ← D.act_ev κ i j S p' q _ _ hij hS (by omega)] at e
  rw [e, boundary_def, map_sum, ← sum_attach S]
  refine sum_congr rfl fun t _ ↦ ?_
  have ht := mem_Ioo.1 (hS t.property)
  have hh : #S = #{s ∈ S | s < t.val} + #{s ∈ S | t.val < s} + 1 := by
    rw [← card_erase_add_one t.property,
      ← card_filter_add_card_filter_not (s := S.erase t.val) (· < t.val),
      filter_erase, filter_erase, erase_eq_of_notMem (by simp)]
    congr 3
    ext s
    simp only [mem_erase, mem_filter, not_lt]
    exact ⟨fun h ↦ ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1.symm⟩, fun h ↦ ⟨h.2.ne', h.1, h.2.le⟩⟩
  have he := card_erase_add_one t.property
  have h₁ : {s ∈ S | s < t.val} ⊆ Ioo i t.val := fun s hs ↦
    mem_Ioo.2 ⟨(mem_Ioo.1 (hS (mem_filter.1 hs).1)).1, (mem_filter.1 hs).2⟩
  have h₂ : {s ∈ S | t.val < s} ⊆ Ioo t.val j := fun s hs ↦
    mem_Ioo.2 ⟨(mem_filter.1 hs).2, (mem_Ioo.1 (hS (mem_filter.1 hs).1)).2⟩
  rw [map_zsmul_unit, map_sub, map_zsmul_unit,
    ev_comp R x _ _ _ (r := p - #{s ∈ S | s < t.val}) (by omega) (by omega),
    ← D.act_ev κ i j (S.erase t.val) p q _ x hij ((erase_subset _ _).trans hS) (by omega),
    ← D.act_ev κ i t.val {s ∈ S | s < t.val} p _ _ x ht.1.le h₁ (by omega),
    ← D.act_ev κ t.val j {s ∈ S | t.val < s} _ q _ _ ht.2.le h₂ (by omega), smul_smul, neg_mul_neg,
    Int.units_mul_self, one_smul]
  rfl

/-- The coherent system of complexes of modules carried by a diagram. -/
@[expose] def system : System R J where
  A j := (D.X j).obj
  act := D.act
  act_self κ i p := by
    rw [D.act_eq κ i i ∅ p p 0 le_rfl (empty_subset _) (by simp) (by simp)]
    have : D.cochain κ i i ∅ 0 le_rfl (empty_subset _) (by simp) =
        Cochain.ofHom (𝟙 (D.X (κ.obj i)).obj) := by
      refine (D.coh_self κ i).trans ?_
      rw [DGFullSubcategory.dgId_eq, dgId_linearHomComplex]
    rw [this, Cochain.ofHom_v]
    rfl
  act_d := D.act_d
  act_pull κ α i j S hij hS p q h := by
    rw [D.act_eq (pull κ α) i j S p q (-#S) hij hS h (neg_add_cancel _)]
    have e := D.coh_pull κ α i j S (-#S) hij hS (neg_add_cancel _)
    split_ifs with hk
    · rw [D.act_eq κ (α i) (α j) (S.image α) p q (-#S) (α.monotone hij) hk.2 (by rw [hk.1, h])
        (by rw [hk.1, neg_add_cancel])]
      rw [dite_eq_left hk] at e
      exact congrArg (fun z : Cochain (D.X (κ.obj (α i))).obj (D.X (κ.obj (α j))).obj (-#S) ↦
        (z.v p q (by omega)).hom) e
    · rw [dite_eq_right hk] at e
      exact congrArg (fun z : Cochain (D.X (κ.obj (α i))).obj (D.X (κ.obj (α j))).obj (-#S) ↦
        (z.v p q (by omega)).hom) e

/-- Restriction of a diagram along a functor. -/
@[expose] def comap {J' : Type} [Category.{0} J'] (u : J' ⥤ J) : Diagram R J' where
  X j := D.X (u.obj j)
  coh κ := D.coh (κ ⋙ u)
  coh_self κ := D.coh_self (κ ⋙ u)
  coh_d κ := D.coh_d (κ ⋙ u)
  coh_pull κ := D.coh_pull (κ ⋙ u)

/-- The order-preserving map of vertices of a string in a finite ordinal. -/
abbrev vertices {n k : ℕ} (κ : ComposableArrows (Fin (n + 1)) k) : Fin (k + 1) →o Fin (n + 1) :=
  ⟨κ.obj, κ.monotone⟩

/-- A simplex of the differential graded nerve, as a diagram on a finite ordinal. -/
@[expose] def ofSimplex {n : ℕ} (x : Simplex R (KInj R) n) : Diagram R (Fin (n + 1)) where
  X := x.obj
  coh κ := x.mapCoh (vertices κ)
  coh_self κ i := by
    have := (x.map (vertices κ)).coh_self i
    rw [Simplex.map_coh] at this
    exact this
  coh_d κ i j S d hij hS hd := x.dgDifferential_mapCoh (vertices κ) hij hS hd
  coh_pull κ α i j S d hij hS hd := by
    have hi : (S.image α).image (vertices κ) = S.image (vertices (pull κ α)) := image_image
    have hk : Keeps (vertices (pull κ α)) i j S ↔
        Keeps α i j S ∧ Keeps (vertices κ) (α i) (α j) (S.image α) := by
      have h₁ : #((S.image α).image (vertices κ)) ≤ #(S.image α) := card_image_le
      have h₂ : #(S.image α) ≤ #S := card_image_le
      constructor
      · rintro ⟨h, h'⟩
        rw [← hi] at h h'
        have h₃ : #(S.image α) = #S := le_antisymm h₂ (h ▸ h₁)
        refine ⟨⟨h₃, fun a ha ↦ ?_⟩, h.trans h₃.symm, h'⟩
        have := mem_Ioo.1 (h' (mem_image_of_mem (vertices κ) ha))
        exact mem_Ioo.2 ⟨(vertices κ).monotone.reflect_lt this.1,
          (vertices κ).monotone.reflect_lt this.2⟩
      · rintro ⟨h, h'⟩
        exact ⟨by rw [← hi, h'.1, h.1], by rw [← hi]; exact h'.2⟩
    by_cases h : Keeps α i j S
    · rw [dite_eq_left h]
      by_cases h' : Keeps (vertices κ) (α i) (α j) (S.image α)
      · refine (x.mapCoh_eq_coh (vertices (pull κ α)) (hk.2 ⟨h, h'⟩)).trans
          (Eq.trans ?_ (x.mapCoh_eq_coh (vertices κ) h').symm)
        exact Coherences.congr x.coh hi.symm
      · exact (x.mapCoh_eq_zero (vertices (pull κ α)) (fun H ↦ h' (hk.1 H).2)).trans
          (x.mapCoh_eq_zero (vertices κ) h').symm
    · rw [dite_eq_right h]
      exact x.mapCoh_eq_zero (vertices (pull κ α)) fun H ↦ h (hk.1 H).1

private theorem coh_heq_of_eq {n : ℕ} {x y : Simplex R (KInj R) n} (h : x = y)
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) : x.coh i j S d hij hS hd ≍ y.coh i j S d hij hS hd := by
  subst h
  rfl

private theorem copy_map_coh {m k : ℕ} (z : Simplex R (KInj R) k) (Y : Fin (k + 1) → KInj R)
    (hY : z.obj = Y) (α : Fin (m + 1) →o Fin (k + 1)) (i j : Fin (m + 1))
    (S : Finset (Fin (m + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (((z.copy Y hY).map α).coh i j S d hij hS hd : DGHom R d (Y (α i)) (Y (α j))) =
      if h : Keeps α i j S then
        ((z.copy Y hY).coh (α i) (α j) (S.image α) d (α.monotone hij) h.2
          (by rw [h.1]; exact hd) : DGHom R d (Y (α i)) (Y (α j)))
      else 0 := by
  obtain ⟨Z, c, h₁, h₂⟩ := z
  obtain rfl : Z = Y := hY
  by_cases hk : Keeps α i j S
  · rw [dite_eq_left hk]
    exact Simplex.mapCoh_eq_coh _ α hk
  · rw [dite_eq_right hk]
    exact Simplex.mapCoh_eq_zero _ α hk

/-- A diagram given by a natural family of simplices, with prescribed objects. -/
@[expose] def ofSimplices (X : J → KInj R)
    (y : ∀ {k : ℕ}, ComposableArrows J k → Simplex R (KInj R) k)
    (hX : ∀ {k : ℕ} (κ : ComposableArrows J k), (y κ).obj = fun i ↦ X (κ.obj i))
    (hy : ∀ {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1)),
      (y κ).map α = y (pull κ α)) : Diagram R J where
  X := X
  coh κ := ((y κ).copy _ (hX κ)).coh
  coh_self κ := ((y κ).copy _ (hX κ)).coh_self
  coh_d κ := ((y κ).copy _ (hX κ)).dgDifferential_coh
  coh_pull κ α i j S d hij hS hd := by
    have h : ((y κ).copy _ (hX κ)).map α = (y (pull κ α)).copy _ (hX (pull κ α)) := by
      rw [Simplex.copy_eq, Simplex.copy_eq, hy]
    exact (eq_of_heq (coh_heq_of_eq h i j S d hij hS hd)).symm.trans
      (copy_map_coh (y κ) _ (hX κ) α i j S d hij hS hd)

theorem ofSimplices_simplex (X : J → KInj R)
    (y : ∀ {k : ℕ}, ComposableArrows J k → Simplex R (KInj R) k)
    (hX : ∀ {k : ℕ} (κ : ComposableArrows J k), (y κ).obj = fun i ↦ X (κ.obj i))
    (hy : ∀ {m k : ℕ} (κ : ComposableArrows J k) (α : Fin (m + 1) →o Fin (k + 1)),
      (y κ).map α = y (pull κ α)) {k : ℕ} (κ : ComposableArrows J k) :
    (ofSimplices X y hX hy).simplex κ = y κ :=
  (y κ).copy_eq _ (hX κ)

/-- A strict diagram of complexes, replaced by K-injective complexes, as a coherent diagram. -/
@[expose] def ofFunctor (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) : Diagram R J :=
  ofSimplices (fun j ↦ replacement (F.obj j))
    (fun κ ↦ Simplex.ofComposableArrows
      (κ ⋙ F ⋙ replacementFunctor R))
    (fun _ ↦ rfl) fun κ α ↦ Simplex.map_ofComposableArrows
      (κ ⋙ F ⋙ replacementFunctor R) α

end Diagram

end Masullo.Complete.EInfinity.Holim
