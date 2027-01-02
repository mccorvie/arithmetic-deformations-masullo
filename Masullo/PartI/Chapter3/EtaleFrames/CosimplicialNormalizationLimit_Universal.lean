module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Projection
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_KInjective
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Glue
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Paths
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Strict
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Elements

/-!
# The universal transformation to the first vertex

The total complexes of the simplices of the differential graded nerve form a strict diagram on the
category of simplices. The components at the first vertices of a chain of simplices are the mixed
coherences of a homotopy from this strict diagram to the first vertex map.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve Opposite Simplicial MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R]

section Post

/-- Transport of a morphism along an equality of targets. -/
@[expose] def post {A X X' : KInj R} (e : X = X') (d : ℤ) : DGHom R d A X →ₗ[R] DGHom R d A X' :=
  e ▸ LinearMap.id

variable {A X X' : KInj R}

theorem post_heq (e : X = X') (d : ℤ) (z : DGHom R d A X) : post e d z ≍ z := by
  subst e
  rfl

theorem post_congr {Y : KInj R} (h : X = Y) (e : X = X') (e' : Y = X') (d : ℤ)
    {z : DGHom R d A X} {z' : DGHom R d A Y} (hz : z ≍ z') : post e d z = post e' d z' := by
  subst h
  obtain rfl := eq_of_heq hz
  rfl

theorem dgDifferential_post (e : X = X') (d : ℤ) (z : DGHom R d A X) :
    dgDifferential R d (post e d z) = post e (d + 1) (dgDifferential R d z) := by
  subst e
  rfl

theorem dgComp_post {Z Z' : KInj R} (e : X = X') (e' : Z = Z') {a b c : ℤ} (h : a + b = c)
    (f : DGHom R a A X) (g : DGHom R b X Z) (g' : DGHom R b X' Z') (hg : g ≍ g') :
    dgComp R (post e a f) g' h = post e' c (dgComp R f g h) := by
  subst e e'
  obtain rfl := eq_of_heq hg
  rfl

theorem dgComp_post_right {Z Z' : KInj R} (e' : Z = Z') {a b c : ℤ} (h : a + b = c)
    (f : DGHom R a A X) (g : DGHom R b X Z) :
    dgComp R f (post e' b g) h = post e' c (dgComp R f g h) := by
  subst e'
  rfl

theorem ev_post (e : X = X') {p : ℤ} (x : A.obj.X p) (d q : ℤ) (h : p + d = q)
    (z : DGHom R d A X) : ev R x d q h (post e d z) = carry e q (ev R x d q h z) := by
  subst e
  rfl

theorem zero_heq (e : X = X') (d : ℤ) : (0 : DGHom R d A X) ≍ (0 : DGHom R d A X') := by
  subst e
  rfl

theorem ev_heq (e : X = X') {p : ℤ} (x : A.obj.X p) (d q : ℤ) (h : p + d = q)
    {z : DGHom R d A X} {z' : DGHom R d A X'} (hz : z ≍ z') : ev R x d q h z ≍ ev R x d q h z' := by
  subst e
  obtain rfl := eq_of_heq hz
  rfl

theorem carry_congr {Y : KInj R} (h : X = Y) (e : X = X') (e' : Y = X') (d : ℤ)
    {x : X.obj.X d} {y : Y.obj.X d} (hz : x ≍ y) : carry e d x = carry e' d y := by
  subst h
  obtain rfl := eq_of_heq hz
  rfl

theorem dgComp_left_zero {A B C : KInj R} {a b c : ℤ} {f : DGHom R a A B} (hf : f = 0)
    (g : DGHom R b B C) (h : a + b = c) : dgComp R f g h = 0 := by
  subst hf
  exact zero_dgComp R g h

theorem dgComp_right_zero {A B C : KInj R} {a b c : ℤ} (f : DGHom R a A B)
    {g : DGHom R b B C} (hg : g = 0) (h : a + b = c) : dgComp R f g h = 0 := by
  subst hg
  exact dgComp_zero R f h

theorem dgComp_left {A B C : KInj R} {a b c : ℤ} {f f' : DGHom R a A B} (hf : f = f')
    (g : DGHom R b B C) (h : a + b = c) : dgComp R f g h = dgComp R f' g h := by
  subst hf
  rfl

theorem dgComp_right {A B C : KInj R} {a b c : ℤ} (f : DGHom R a A B)
    {g g' : DGHom R b B C} (hg : g = g') (h : a + b = c) : dgComp R f g h = dgComp R f g' h := by
  subst hg
  rfl

end Post

namespace Cell

/-- The string of a finite ordinal given by an order-preserving map. -/
abbrev string {n k : ℕ} (a : Fin (k + 1) →o Fin (n + 1)) : ComposableArrows (Fin (n + 1)) k :=
  a.monotone.functor

/-- The total complex of a cell, as a K-injective complex. -/
abbrev total (p : Cell R) : KInj R := p.diagram.holim p.diagram.isKInjective_lim

/-- The strict diagram of the total complexes of cells. -/
abbrev strictPath : Cell R ⥤ ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R) :=
  strict path fun p ↦ p.diagram.isKInjective_lim

variable {k : ℕ} (κ : ComposableArrows (Cell R) k)

/-- The vertices of a cell of a chain hit by the first vertices of the later cells. -/
@[expose] def hits (i : Fin (k + 1)) : Fin (k + 1) →o Fin ((κ.obj i).obj.unop.len + 1) where
  toFun v := vert (κ.map (homOfLE (le_max_left i v))) 0
  monotone' v v' h := by
    have e : κ.map (homOfLE (le_max_left i v')) =
        κ.map (homOfLE (le_max_left i v)) ≫ κ.map (homOfLE (max_le_max_left i h)) := by
      rw [← κ.map_comp]
      rfl
    dsimp only
    rw [e]
    exact (vert (κ.map (homOfLE (le_max_left i v)))).monotone (Fin.zero_le _)

theorem hits_apply {i j : Fin (k + 1)} (h : i ≤ j) : hits κ i j = vert (κ.map (homOfLE h)) 0 := by
  have key : ∀ (v : Fin (k + 1)) (hv : i ≤ v), v = j →
      vert (κ.map (homOfLE hv)) 0 = vert (κ.map (homOfLE h)) 0 := by
    rintro v hv rfl
    rfl
  exact key _ _ (max_eq_right h)

/-- The first vertices of the later cells hit in an earlier cell and in a cell between. -/
theorem vert_hits {i s v : Fin (k + 1)} (h : i ≤ s) (hv : s ≤ v) :
    vert (κ.map (homOfLE h)) (hits κ s v) = hits κ i v := by
  rw [hits_apply κ hv, hits_apply κ (h.trans hv)]
  have e : κ.map (homOfLE (h.trans hv)) = κ.map (homOfLE h) ≫ κ.map (homOfLE hv) := by
    rw [← κ.map_comp]
    rfl
  rw [e]
  rfl

theorem hits_obj {i s v : Fin (k + 1)} (h : i ≤ s) (hv : s ≤ v) :
    (κ.obj s).simplex.obj (hits κ s v) = (κ.obj i).simplex.obj (hits κ i v) := by
  rw [← vert_hits κ h hv, obj_eq]

/-- The strict simplex of total complexes and the simplex of first vertices of a chain. -/
@[expose] def sides (a : Fin 2) : Simplex R (KInj R) k :=
  match a with
  | 0 => Simplex.ofComposableArrows (κ ⋙ strictPath)
  | 1 => (κ.obj 0).simplex.map (SectionLimit.firstPath κ).toOrderHom

theorem firstPath_eq : (SectionLimit.firstPath κ).toOrderHom = hits κ 0 :=
  OrderHom.ext _ _ (funext fun i ↦ (hits_apply κ (Fin.zero_le i)).symm)

theorem hits_side {i j : Fin (k + 1)} (h : i ≤ j) :
    (κ.obj i).diagram.X ((string (hits κ i)).obj j) = (sides κ 1).obj j := by
  refine (hits_obj κ (Fin.zero_le i) h).trans ?_
  exact congrArg (κ.obj 0).simplex.obj (congrArg (fun a ↦ a j) (firstPath_eq κ).symm)

/-- The component of the total complex of a cell of a chain at the first vertices of the later
cells. -/
@[expose] def component (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) :
    DGHom R d (κ.obj i).total ((κ.obj i).diagram.X ((string (hits κ i)).obj j)) :=
  (κ.obj i).diagram.proj _ (string (hits κ i)) j S d

/-- The mixed coherences of a chain of cells with a cut. -/
@[expose] def mixed (t : Fin (k + 1) →o Fin 2) : Mixed (sides κ) := fun i j S d ↦
  if h : i ≤ j ∧ ∀ s ∈ S, t s = 1 then post (hits_side κ h.1) d (component κ i j S d) else 0

theorem mixed_eq (t : Fin (k + 1) →o Fin 2) {i j : Fin (k + 1)} {S : Finset (Fin (k + 1))}
    {d : ℤ} (h : i ≤ j) (hS : ∀ s ∈ S, t s = 1) :
    mixed κ t i j S d = post (hits_side κ h) d (component κ i j S d) := dite_eq_left ⟨h, hS⟩

theorem mixed_zero (t : Fin (k + 1) →o Fin 2) {i j : Fin (k + 1)} {S : Finset (Fin (k + 1))}
    {d : ℤ} {s : Fin (k + 1)} (hs : s ∈ S) (ht : t s = 0) : mixed κ t i j S d = 0 :=
  dite_eq_right fun h ↦ absurd (ht.symm.trans (h.2 s hs)) (by decide)

/-- Components at strings which agree on the relevant vertices. -/
theorem proj_congr {J : Type} [Category.{0} J] (D : Diagram R J) (hT : D.system.lim.IsKInjective)
    (κ : ComposableArrows J k) (α : Fin (k + 1) →o Fin (k + 1)) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (hS : S ⊆ Iio j) (hj : α j = j) (h : ∀ s ∈ S, α s = s) :
    D.proj hT (pull κ α) j S d ≍ D.proj hT κ j S d := by
  have hi : S.image α = S := (image_congr h).trans image_id
  rw [D.proj_pull hT κ α j S d hS, ite_eq_left (show KeepsTo α j S from
    ⟨by rw [hi], by rw [hi, hj]; exact hS⟩), hi]
  congr 1

/-- The strict map of total complexes of an arrow of a chain. -/
@[expose] def strictMap {i s : Fin (k + 1)} (h : i ≤ s) :
    DGHom R 0 (κ.obj i).total (κ.obj s).total :=
  (Cochain.ofHom (pathMap (κ.map (homOfLE h))) :
    Cochain (path.obj (κ.obj i)) (path.obj (κ.obj s)) 0)

theorem sides_coh_empty {i s : Fin (k + 1)} (h : i ≤ s) :
    (sides κ 0).coh i s ∅ 0 h (empty_subset _) (by simp) = strictMap κ h :=
  (Simplex.ofComposableArrows_coh_empty (κ ⋙ strictPath) h).trans (dgClosedHom_closedOf _ _ _)

theorem ev_strictMap {i s : Fin (k + 1)} (h : i ≤ s) (p : ℤ) (c : (κ.obj i).total.obj.X p) :
    ev R c 0 p (add_zero p) (strictMap κ h) = ((pathMap (κ.map (homOfLE h))).f p).hom c := by
  rw [ev_apply]
  exact congrArg (fun z ↦ z.hom c) (Cochain.ofHom_v (pathMap (κ.map (homOfLE h))) p)

/-- The strict maps of total complexes carry components to components. -/
theorem component_strict {i s j : Fin (k + 1)} (h : i ≤ s) (hj : s ≤ j)
    {S : Finset (Fin (k + 1))} (d : ℤ) (hS : S ⊆ Iio j) (hs : ∀ x ∈ S, s ≤ x) :
    dgComp R (strictMap κ h) (component κ s j S d) (zero_add d) =
      post ((hits_side κ (h.trans hj)).trans (hits_side κ hj).symm) d (component κ i j S d) := by
  refine ev_ext fun p q hq c ↦ ?_
  rw [ev_post, ev_comp R c _ _ _ (r := p) (by omega) hq, ev_strictMap, zero_mul,
    Int.negOnePow_zero, one_smul]
  refine ((κ.obj s).diagram.ev_proj _ (string (hits κ s)) j S d p q hq _).trans ?_
  refine (pathMap_val (κ.map (homOfLE h)) p c (string (hits κ s)) j S q).trans ?_
  let α : Fin (k + 1) →o Fin (k + 1) := ⟨fun v ↦ max s v, fun _ _ h ↦ max_le_max_left s h⟩
  have hα : string ((vert (κ.map (homOfLE h))).comp (hits κ s)) =
      pull (string (hits κ i)) α := by
    refine congrArg string (a₂ := (hits κ i).comp α) (OrderHom.ext _ _ (funext fun v ↦ ?_))
    refine Eq.trans ?_ (vert_hits κ h (le_max_left s v))
    exact congrArg (vert (κ.map (homOfLE h))) (hits_apply κ (le_max_left s v)).symm
  have hX : (κ.obj i).diagram.X ((string ((vert (κ.map (homOfLE h))).comp (hits κ s))).obj j) =
      (κ.obj i).diagram.X ((string (hits κ i)).obj j) :=
    congrArg (κ.obj i).simplex.obj (vert_hits κ h hj)
  have h₁ := proj_congr (κ.obj i).diagram (κ.obj i).diagram.isKInjective_lim
    (string (hits κ i)) α j S d hS (max_eq_right hj) fun x hx ↦ max_eq_right (hs x hx)
  rw [← hα] at h₁
  exact carry_congr hX _ _ q (((heq_of_eq ((κ.obj i).diagram.ev_proj _
    (string ((vert (κ.map (homOfLE h))).comp (hits κ s))) j S d p q hq c).symm).trans
      (ev_heq hX c d q hq h₁)))

theorem mixed_strict {i s j : Fin (k + 1)} (h : i ≤ s) (hj : s ≤ j)
    {S S₀ S₁ : Finset (Fin (k + 1))} (e₀ : S₀ = ∅) (e₁ : S = S₁) {a b d : ℤ} (hab : a + b = d)
    (h₀ : S₀ ⊆ Ioo i s) (ha : a + #S₀ = 0) (hS : S ⊆ Iio j) (hs : ∀ x ∈ S, s ≤ x) :
    dgComp R ((sides κ 0).coh i s S₀ a h h₀ ha) (post (hits_side κ hj) b (component κ s j S₁ b))
      hab = post (hits_side κ (h.trans hj)) d (component κ i j S d) := by
  subst e₀ e₁
  obtain rfl : a = 0 := by simpa using ha
  obtain rfl : b = d := by omega
  refine (congrArg (fun z ↦ dgComp R z _ _) (sides_coh_empty κ h)).trans ?_
  refine (dgComp_post_right (hits_side κ hj) hab (strictMap κ h) _).trans ?_
  refine (congrArg (post _ _) (component_strict κ h hj b hS hs)).trans ?_
  exact eq_of_heq ((post_heq _ _ _).trans ((post_heq _ _ _).trans (post_heq _ _ _).symm))

/-- The coherences of the simplex of first vertices, seen from a later cell. -/
theorem coh_hits {i s j : Fin (k + 1)} (h : i ≤ s) (hj : s ≤ j) (S : Finset (Fin (k + 1))) (d : ℤ)
    (hS : S ⊆ Ioo s j) (hd : d + #S = 0) :
    (κ.obj i).diagram.coh (string (hits κ i)) s j S d hj hS hd ≍
      (sides κ 1).coh s j S d hj hS hd := by
  have e : ∀ v, i ≤ v → vert (κ.map (homOfLE (Fin.zero_le i))) (hits κ i v) =
      (SectionLimit.firstPath κ).toOrderHom v := fun v hv ↦
    (vert_hits κ (Fin.zero_le i) hv).trans (congrArg (fun a ↦ a v) (firstPath_eq κ).symm)
  have h₁ : (κ.obj i).simplex.map (hits κ i) =
      (κ.obj 0).simplex.map ((vert (κ.map (homOfLE (Fin.zero_le i)))).comp (hits κ i)) := by
    rw [← Simplex.map_map]
    exact congrArg (fun x : Simplex R (KInj R) _ ↦ x.map (hits κ i)) (simplex_map _).symm
  refine HEq.trans ?_ ((Diagram.coh_heq h₁ s j S d hj hS hd).trans
    ((κ.obj 0).simplex.map_coh_heq (e s h) (e j (h.trans hj)) fun x hx ↦
      e x (h.trans (mem_Ioo.1 (hS hx)).1.le)))
  exact heq_of_eq (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    ((κ.obj i).simplex.map_coh (hits κ i)).symm s) j) S) d) hj) hS) hd)

theorem mixed_isCoherent (t : Fin (k + 1) →o Fin 2) : (mixed κ t).IsCoherent t := by
  intro i j S d hS hd hij hi hj
  by_cases hz : ∃ s ∈ S, t s = 0
  · obtain ⟨s₀, hs₀, ht₀⟩ := hz
    rw [mixed_zero κ t hs₀ ht₀, map_zero]
    refine (sum_eq_zero fun s _ ↦ ?_).symm
    have hs := mem_Ioo.1 (hS s.property)
    have key : ∀ (u v : DGHom R (d + 1) ((sides κ 0).obj i) ((sides κ 1).obj j)) (n : ℤ),
        u = v → n = 0 → sg S s.val • (u - n.negOnePow • v) = 0 := by
      rintro u _ _ rfl rfl
      rw [Int.negOnePow_zero, one_smul, sub_self, smul_zero]
    have key' : ∀ (u v : DGHom R (d + 1) ((sides κ 0).obj i) ((sides κ 1).obj j)) (n : ℤ),
        u = 0 → v = 0 → sg S s.val • (u - n.negOnePow • v) = 0 := by
      rintro _ _ n rfl rfl
      rw [smul_zero, sub_self, smul_zero]
    obtain hs' | hs' : t s = 0 ∨ t s = 1 := by omega
    · rw [hs']
      by_cases hl : S.filter (· < s.val) = ∅
      · have he : S.erase s.val = S.filter (s.val < ·) := by
          ext x
          rw [mem_erase, mem_filter]
          refine ⟨fun h ↦ ⟨h.2, lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) h.1.symm⟩,
            fun h ↦ ⟨h.2.ne', h.1⟩⟩
          exact absurd (hl ▸ mem_filter.2 ⟨h.2, h'⟩) (notMem_empty x)
        refine key _ _ _ ?_ (by rw [hl, card_empty, Nat.cast_zero, zero_mul])
        by_cases hr : ∃ x ∈ S.erase s.val, t x = 0
        · obtain ⟨x, hx, hx'⟩ := hr
          rw [mixed_zero κ t hx hx']
          exact (dgComp_right_zero _ (mixed_zero κ t (he ▸ hx) hx') _).symm
        · have hr' : ∀ x ∈ S.erase s.val, t x = 1 := fun x hx ↦ by
            by_contra h
            exact hr ⟨x, hx, by omega⟩
          have hS' : S.erase s.val ⊆ Iio j := fun x hx ↦
            mem_Iio.2 (mem_Ioo.1 (hS (mem_of_mem_erase hx))).2
          have hd' : d + 1 = -(#(S.filter (s.val < ·)) : ℤ) := by
            have := card_erase_add_one s.property
            rw [he] at this
            omega
          refine (mixed_eq κ t hij.le hr').trans (Eq.symm ?_)
          refine (dgComp_right _ (mixed_eq κ t hs.2.le fun x hx ↦ hr' x (he ▸ hx)) _).trans ?_
          exact mixed_strict κ hs.1.le hs.2.le hl he _ _ _ hS' fun x hx ↦
            (mem_filter.1 (he ▸ hx)).2.le
      · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hl
        have hx' : t x = 0 := by
          have := t.monotone (mem_filter.1 hx).2.le
          omega
        refine key' _ _ _ (mixed_zero κ t (mem_erase.2 ⟨(mem_filter.1 hx).2.ne,
          (mem_filter.1 hx).1⟩) hx') ?_
        exact dgComp_left_zero (Simplex.ofComposableArrows_coh_of_ne_empty _ hl) _ _
    · rw [hs']
      have hlt : s₀ < s.val := lt_of_not_ge fun h ↦ by
        have := t.monotone h
        omega
      refine key' _ _ _ (mixed_zero κ t (mem_erase.2 ⟨hlt.ne, hs₀⟩) ht₀) ?_
      exact dgComp_left_zero (mixed_zero κ t (S := S.filter (· < s.val))
        (mem_filter.2 ⟨hs₀, hlt⟩) ht₀) _ _
  · have hz' : ∀ s ∈ S, t s = 1 := fun s hs ↦ by
      by_contra h
      exact hz ⟨s, hs, by omega⟩
    refine (congrArg (dgDifferential R d) (mixed_eq κ t hij.le hz')).trans
      ((dgDifferential_post _ _ _).trans ((congrArg (post _ _) (Diagram.proj_d _ _ _ _ _ _
        (hS.trans fun x hx ↦ mem_Iio.2 (mem_Ioo.1 hx).2) hd)).trans
          ((map_sum _ _ _).trans (sum_congr rfl fun s _ ↦ ?_))))
    have hs := mem_Ioo.1 (hS s.property)
    refine (map_zsmul_unit _ _ _).trans (congrArg (sg S s.val • ·) ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) ?_ ((map_zsmul_unit _ _ _).trans (congrArg (_ • ·) ?_)))))
    · exact (mixed_eq κ t hij.le fun x hx ↦ hz' x (mem_of_mem_erase hx)).symm
    · rw [hz' s s.property]
      refine Eq.symm (Eq.trans ?_ (dgComp_post (hits_side κ hs.1.le) (hits_side κ hij.le) _
        (component κ i s (S.filter (· < s.val)) _) _ _ (coh_hits κ hs.1.le hs.2.le _ _ _ _)))
      exact dgComp_left (mixed_eq κ t hs.1.le fun x hx ↦ hz' x (mem_filter.1 hx).1) _ _

theorem proj_string_congr {n : ℕ} (D : Diagram R (Fin (n + 1)))
    (hT : D.system.lim.IsKInjective) {a b : Fin (k + 1) →o Fin (n + 1)} (h : a = b)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) :
    D.proj hT (string a) j S d ≍ D.proj hT (string b) j S d := by
  subst h
  rfl

section Reindex

variable {κ} {l : ℕ} (α : Fin (l + 1) →o Fin (k + 1))

theorem hits_reindex (i : Fin (l + 1)) :
    hits (α.monotone.functor ⋙ κ) i = (hits κ (α i)).comp α := by
  refine OrderHom.ext _ _ (funext fun v ↦ ?_)
  have key : ∀ (w : Fin (k + 1)) (hw : α i ≤ w), w = max (α i) (α v) →
      vert (κ.map (homOfLE hw)) 0 = hits κ (α i) (α v) := by
    rintro w hw rfl
    rfl
  exact key _ (α.monotone (le_max_left i v)) (α.monotone.map_max)

theorem sides_reindex (a : Fin 2) : (sides κ a).map α = sides (α.monotone.functor ⋙ κ) a := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact Simplex.map_ofComposableArrows (κ ⋙ strictPath) α
  · exact (ConcreteCategory.congr_hom ((SectionLimit.firstVertex (dgNerve R (KInj R))).naturality
      (SimplexCategory.mkHom α).op) κ).symm

theorem mixed_reindex (t : Fin (k + 1) →o Fin 2) {i j : Fin (l + 1)} {S : Finset (Fin (l + 1))}
    {d : ℤ} (hij : i < j) (hS : S ⊆ Ioo i j) (hi : t (α i) = 0) :
    mixed (α.monotone.functor ⋙ κ) (t.comp α) i j S d ≍
      if Keeps α i j S then mixed κ t (α i) (α j) (S.image α) d else 0 := by
  have hX : (sides (α.monotone.functor ⋙ κ) 1).obj j = (sides κ 1).obj (α j) :=
    (congrArg (fun x : Simplex R (KInj R) l ↦ x.obj j) (sides_reindex α 1)).symm
  by_cases hz : ∃ s ∈ S, t (α s) = 0
  · obtain ⟨s, hs, ht⟩ := hz
    rw [mixed_zero (α.monotone.functor ⋙ κ) (t.comp α) hs ht,
      mixed_zero κ t (mem_image_of_mem α hs) ht, ite_self]
    exact zero_heq hX d
  · have hz' : ∀ s ∈ S, t (α s) = 1 := fun s hs ↦ by
      by_contra h
      exact hz ⟨s, hs, by omega⟩
    have hk : KeepsTo α j S ↔ Keeps α i j S := by
      refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
        refine mem_Ioo.2 ⟨lt_of_not_ge fun h' ↦ ?_, mem_Iio.1 (h hx)⟩
        have := t.monotone h'
        rw [hi, hz' s hs] at this
        exact absurd this (by decide)
      · exact mem_Iio.2 (mem_Ioo.1 (h hx)).2
    rw [mixed_eq (α.monotone.functor ⋙ κ) (t.comp α) hij.le hz']
    refine (post_heq _ _ _).trans ((proj_string_congr (κ.obj (α i)).diagram _
      (hits_reindex α i) j S d).trans ?_)
    refine (heq_of_eq ((κ.obj (α i)).diagram.proj_pull _ (string (hits κ (α i))) α j S d
      (hS.trans fun x hx ↦ mem_Iio.2 (mem_Ioo.1 hx).2))).trans ?_
    by_cases h : Keeps α i j S
    · rw [ite_eq_left h, ite_eq_left (hk.2 h), mixed_eq κ t (α.monotone hij.le) fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
        exact hz' s hs]
      exact (post_heq _ _ _).symm
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hk.1 h')]
      exact zero_heq (hits_side κ (α.monotone hij.le)) d

end Reindex

/-- The cut of the vertices given by a simplex of the interval. -/
@[expose] def cut {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{1}).obj n) :
    Fin (n.unop.len + 1) →o Fin 2 := (SSet.stdSimplex.objEquiv s).toOrderHom

/-- **The universal transformation** from the strict diagram of total complexes of cells to the
first vertex. -/
@[expose] def universal : Δ[1] ⊗ nerve (Cell R) ⟶ dgNerve R (KInj R) where
  app n := ↾fun x ↦ glue (mixed (k := n.unop.len) x.2 (cut x.1)) (cut x.1)
    (mixed_isCoherent _ (cut x.1))
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (glue_map (mixed (k := n.unop.len) x.2 (cut x.1)) (cut x.1) (mixed_isCoherent _ _)
      f.unop.toOrderHom ((cut x.1).comp f.unop.toOrderHom) (mixed_isCoherent _ _) (fun _ ↦ rfl)
      (sides_reindex f.unop.toOrderHom) fun i j S d hij hS _ hi _ ↦
        mixed_reindex f.unop.toOrderHom (cut x.1) hij hS hi).symm

theorem atEnd_app_cut {n : SimplexCategoryᵒᵖ} (a : Fin 2) (κ : (nerve (Cell R)).obj n) :
    (SectionLimit.atEnd a (nerve (Cell R)) ≫ universal).app n κ = sides (k := n.unop.len) κ a :=
  glue_const (mixed (k := n.unop.len) κ _) _ (mixed_isCoherent _ _) a fun _ ↦ rfl

theorem atEnd_universal_one : SectionLimit.atEnd 1 (nerve (Cell R)) ≫ universal =
    SectionLimit.firstVertex (dgNerve R (KInj R)) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ atEnd_app_cut 1 κ)

theorem atEnd_universal_zero : SectionLimit.atEnd 0 (nerve (Cell R)) ≫ universal =
    nerveMap strictPath ≫ dgNerve.fromNerve R (KInj R) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ (atEnd_app_cut 0 κ).trans
    (dgNerve.fromNerve_app_apply R (KInj R) _).symm)

end Cell

end Masullo.Complete.EInfinity.Holim
