module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.LimCobar

/-!
# Cutting a Roos string at an arrow

For the comparison in Complete II.3.8.2.1, pp. 208–209. We move the last
vertex of the prefix onto the front of the suffix. The last Roos coface
supplies the incoming arrow, and the contraction inserts the vertex.
-/

public section
noncomputable section

namespace Masullo.Roos.CobarHomotopy

open CategoryTheory Limits Preadditive

universe u
variable {R E : Type u} [CommRing R] [Category.{u} E] (M : E ⥤ ModuleCat.{u} R)

local notation "Z" => complexFunctor.obj
local notation "C" => cbObj

section Operations

private def face (n : ℕ) (i : Fin (n + 2)) : (Z M).X n ⟶ (Z M).X (n+1) :=
  (cosimp M).δ i

private def lastFace (n : ℕ) : (Z M).X n ⟶ (Z M).X (n+1) :=
  face M n (Fin.last _)

private theorem d_faces (n : ℕ) :
    (Z M).d n (n+1) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • face M n i := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  exact complexFunctor_d M n

private theorem lastFace_apply (n : ℕ) (x : Cochains M n) (σ : Fin (n+2) ⥤ E) :
    (lastFace M n).hom x σ =
      (M.map (σ.map (homOfLE (Fin.le_last (Fin.last n).castSucc)))).hom
        (x (Fin.castSuccFunctor (n+1) ⋙ σ)) := by
  have e : (SimplexCategory.δ (n := n) (Fin.last _)).toOrderHom =
      (⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ : Fin (n+1) →o Fin (n+2)) :=
    OrderHom.ext _ _ Fin.succAbove_last
  change cmapₗ M (SimplexCategory.δ (n := n) (Fin.last _)).toOrderHom x σ = _
  rw [e]
  rfl

private def lower (q n : ℕ) : (Z (C M (q+1))).X n ⟶ (Z (C M q)).X n :=
  ModuleCat.ofHom (X := ModuleCat.of R (Cochains (C M (q+1)) n))
    (Y := ModuleCat.of R (Cochains (C M q) n))
    { toFun := fun x σ => cbContr M q _ (x σ)
      map_add' := fun x y => funext fun σ => map_add (cbContr M q _) (x σ) (y σ)
      map_smul' := fun r x => funext fun σ => map_smul (cbContr M q _) r (x σ) }

private def step (q n : ℕ) : (Z (C M (q+1))).X n ⟶ (Z (C M q)).X (n+1) :=
  lastFace (C M (q+1)) n ≫ lower M q (n+1)

private theorem lower_face (q n : ℕ) (i : Fin (n+1)) :
    lower M q n ≫ face (C M q) n i.castSucc =
      face (C M (q+1)) n i.castSucc ≫ lower M q (n+1) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  let θ := (SimplexCategory.δ (n := n) i.castSucc).toOrderHom
  have e : θ (Fin.last n) = Fin.last (n+1) := Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)
  have aux {k l : E} (hkl : k = l) (f : k ⟶ l) (hf : HEq f (𝟙 l)) (a : (C M (q+1)).obj k) :
      ((C M q).map f).hom (cbContr M q k a) =
        cbContr M q l (((C M (q+1)).map f).hom a) := by
    subst k
    rw [eq_of_heq hf, (C M q).map_id, (C M (q+1)).map_id]
    rfl
  exact aux (congrArg σ.obj e) (σ.map (homOfLE (Fin.le_last (θ (Fin.last n)))))
    (by rw [← σ.map_id]; exact map_homOfLE_heq σ e _ le_rfl) (x (θ.monotone.functor ⋙ σ))

/-- The nonfinal cofaces commute with the contraction. The omitted final
coface is the new prefix face at the join. -/
private theorem step_d (q n : ℕ) :
    step M q n ≫ (Z (C M q)).d (n+1) (n+2) =
      (Z (C M (q+1))).d n (n+1) ≫ step M q (n+1) +
        (-1 : ℤ)^(n+2) • (step M q n ≫ lastFace (C M q) (n+1)) := by
  rw [d_faces, Fin.sum_univ_castSucc, comp_add, comp_zsmul, d_faces, comp_sum, sum_comp]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [comp_zsmul, zsmul_comp, Fin.val_castSucc]
  apply congrArg (_ • ·)
  unfold step lastFace
  rw [Category.assoc, lower_face, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ lower M q (n+2))
    ((cosimp (C M (q+1))).δ_comp_δ (Fin.le_last i)).symm

end Operations

/-- The limit edge before inclusion in the total complex. -/
def cone (q : ℕ) : (Z M).X q ⟶ (Z (C M q)).X 0 :=
  ModuleCat.ofHom (X := ModuleCat.of R (Cochains M q))
    (Y := ModuleCat.of R (Cochains (C M q) 0))
    (LinearMap.pi fun σ => limπₗ M q (σ.obj (Fin.last 0)))

theorem cone_apply (q : ℕ) (z : Cochains M q) (σ : Fin 1 ⥤ E) :
    (cone M q).hom z σ = limπₗ M q (σ.obj (Fin.last 0)) z := by rfl

theorem cone_limit (q : ℕ) (z : Cochains M q) (σ : Fin 1 ⥤ E) :
    (cone M q).hom z σ =
      (((limCobarIso M).inv.f q ≫ limit.π (C M q) (σ.obj (Fin.last 0))).hom z) := by
  refine cbObj_ext M fun τ g => ?_
  rw [cone_apply, cbEv_limπₗ]
  change _ = cbEv M τ g ((limit.π (C M q) _).hom ((limCobarXIso M q).inv.hom z))
  rw [cbEv_limit_π]
  exact (congrFun (ConcreteCategory.congr_hom (limCobarXIso M q).inv_hom_id z) τ).symm

/-- The other edge before inclusion in the total complex. -/
def aug (n : ℕ) : (Z M).X n ⟶ (Z (C M 0)).X n :=
  (complexFunctor.map (cbAug M)).f n

theorem aug_def (n : ℕ) : aug M n = (complexFunctor.map (cbAug M)).f n := by rfl

theorem aug_apply (n : ℕ) (z : Cochains M n) (σ : Fin (n+1) ⥤ E)
    (τ : Fin 1 ⥤ E) (g : σ.obj (Fin.last n) ⟶ τ.obj 0) :
    cbEv M τ g ((aug M n).hom z σ) = (M.map g).hom (z σ) :=
  cbEv_cbAug M _ τ g

/-- Differential in the coefficient direction. -/
def vertical (q n : ℕ) : (Z (C M q)).X n ⟶ (Z (C M (q+1))).X n :=
  (complexFunctor.map ((cobar M).d q (q+1))).f n

theorem vertical_def (q n : ℕ) :
    vertical M q n = (complexFunctor.map ((cobar M).d q (q+1))).f n := by rfl

section Identities

private theorem cone_face (q : ℕ) (i : Fin 2) :
    cone M q ≫ face (C M q) 0 i = cone M q ≫ lastFace (C M q) 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => cbObj_ext M fun τ g => ?_)
  rfl

theorem cone_d (q : ℕ) : cone M q ≫ (Z (C M q)).d 0 1 = 0 := by
  rw [d_faces, Fin.sum_univ_two, comp_add, comp_zsmul, comp_zsmul, cone_face, cone_face M q 1,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul, add_neg_cancel]

theorem cone_vertical (q : ℕ) :
    cone M q ≫ vertical M q 0 = (Z M).d q (q+1) ≫ cone M (q+1) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => cbObj_ext M fun τ g => ?_)
  change cbEv M τ g (cbDₗ M q _ (limπₗ M q _ x)) =
    cbEv M τ g (limπₗ M (q+1) _ (dₗ M q x))
  rw [cbEv_cobar_d, cbEv_limπₗ]
  exact (dₗ_apply M q x τ).symm

theorem aug_vertical (n : ℕ) : aug M n ≫ vertical M 0 n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  exact cbAug_d M _ (x σ)

private theorem vertical_last (q n : ℕ) :
    vertical M q n ≫ lastFace (C M (q+1)) n =
      lastFace (C M q) n ≫ vertical M q (n+1) :=
  ((cosimpFunctor.map ((cobar M).d q (q+1))).naturality
    (SimplexCategory.δ (n := n) (Fin.last _))).symm

private theorem lower_vertical (q n : ℕ) :
    vertical M (q+1) n ≫ lower M (q+1) n =
      𝟙 _ - lower M q n ≫ vertical M q n := by
  rw [eq_sub_iff_add_eq, add_comm (_ ≫ _)]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  exact cbContr_spec M q _ (x σ)

private def counit (n : ℕ) : (Z (C M 0)).X n ⟶ (Z M).X n :=
  ModuleCat.ofHom (X := ModuleCat.of R (Cochains (C M 0) n))
    (Y := ModuleCat.of R (Cochains M n))
    (LinearMap.pi fun σ => (cbEv M (ComposableArrows.mk₀ (σ.obj (Fin.last n))) (𝟙 _)).comp
      (LinearMap.proj σ))

private theorem vertical_zero (n : ℕ) :
    vertical M 0 n ≫ lower M 0 n = 𝟙 _ - counit M n ≫ aug M n := by
  rw [eq_sub_iff_add_eq, add_comm (_ ≫ _)]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  exact cbAug_spec M _ (x σ)

end Identities

/-- Evaluate an ordinary cochain with the cut after vertex `n`, leaving
`q+1` vertices in the suffix. The sign is applied separately. -/
def cut (k : ℕ) : ∀ (q n : ℕ), q+n+1 = k → ((Z M).X k ⟶ (Z (C M q)).X n)
  | q, 0, h => by
    subst k
    exact cone M (q+1) ≫ lower M q 0
  | q, n+1, h => cut k (q+1) n (by omega) ≫ step M q n

private theorem cut_zero (q : ℕ) :
    cut M (q+1) q 0 rfl = cone M (q+1) ≫ lower M q 0 := by
  rw [cut]

private theorem cut_succ (k q n : ℕ) (h : q+(n+1)+1 = k) :
    cut M k q (n+1) h = cut M k (q+1) n (by omega) ≫ step M q n := by
  rw [cut]

theorem cut_zero_apply (q : ℕ) (z : Cochains M (q+1)) (σ : Fin 1 ⥤ E)
    (τ : Fin (q+1) ⥤ E) (g : σ.obj (Fin.last 0) ⟶ τ.obj 0) :
    cbEv M τ g ((cut M (q+1) q 0 rfl).hom z σ) = z (ComposableArrows.precomp τ g) := by
  rw [cut_zero]
  rfl

theorem cut_succ_apply (k q n : ℕ) (h : q+(n+1)+1 = k)
    (z : Cochains M k) (σ : Fin (n+2) ⥤ E)
    (τ : Fin (q+1) ⥤ E) (g : σ.obj (Fin.last (n+1)) ⟶ τ.obj 0) :
    cbEv M τ g ((cut M k q (n+1) h).hom z σ) =
      cbEv M (ComposableArrows.precomp τ g)
        (σ.map (homOfLE (Fin.le_last (Fin.last n).castSucc)))
        ((cut M k (q+1) n (by omega)).hom z (Fin.castSuccFunctor (n+1) ⋙ σ)) := by
  rw [cut_succ]
  let y := (cut M k (q+1) n (by omega)).hom z
  change cbEv M τ g (cbContr M q _ ((lastFace (C M (q+1)) n).hom y σ)) = _
  erw [lastFace_apply, cbEv_cbContr, cbEv_map, Category.comp_id]

/-- Concatenate two strings across `g`, retaining the identification of
the last object with the last object of the suffix. -/
@[expose] def splice (k : ℕ) : ∀ {q n : ℕ}, q+n+1 = k →
    (σ : Fin (n+1) ⥤ E) → (τ : Fin (q+1) ⥤ E) → (σ.obj (Fin.last n) ⟶ τ.obj 0) →
    {w : Fin (k+1) ⥤ E // w.obj (Fin.last k) = τ.obj (Fin.last q)}
  | q, 0, h, _, τ, g => by
    subst k
    exact ⟨ComposableArrows.precomp τ g, rfl⟩
  | q, n+1, h, σ, τ, g =>
    splice k (q := q+1) (n := n) (by omega) (Fin.castSuccFunctor (n+1) ⋙ σ)
      (ComposableArrows.precomp τ g) (σ.map (homOfLE (Fin.le_last (Fin.last n).castSucc)))

theorem cut_apply (k q n : ℕ) (h : q+n+1 = k) (z : Cochains M k)
    (σ : Fin (n+1) ⥤ E) (τ : Fin (q+1) ⥤ E) (g : σ.obj (Fin.last n) ⟶ τ.obj 0) :
    cbEv M τ g ((cut M k q n h).hom z σ) =
      (M.map (eqToHom (splice k h σ τ g).property)).hom (z (splice k h σ τ g).val) := by
  induction n generalizing q with
  | zero =>
    subst k
    rw [cut_zero_apply, splice]
    change _ = (M.map (𝟙 _)).hom _
    rw [M.map_id]
    rfl
  | succ n ih =>
    rw [cut_succ_apply, splice]
    exact ih (q+1) _ _ _ _

section Reassembly

/-- Cutting a string into an initial and a terminal interval and joining
them along the intervening arrow recovers the original functor. -/
theorem splice_split (k q n : ℕ) (h : q+n+1 = k) (w : Fin (k+1) ⥤ E)
    (a : Fin (n+1) ⥤ Fin (k+1)) (b : Fin (q+1) ⥤ Fin (k+1))
    (ha : ∀ i, (a.obj i).val = i.val) (hb : ∀ j, (b.obj j).val = n+1+j.val)
    (v : a.obj (Fin.last n) ⟶ b.obj 0) :
    (splice k h (a ⋙ w) (b ⋙ w) (w.map v)).val = w := by
  induction n generalizing q with
  | zero =>
    subst k
    rw [splice]
    change ComposableArrows.precomp (b ⋙ w) (w.map v) = w
    erw [precomp_comp_functor b v w]
    have e : ComposableArrows.precomp b v = 𝟭 _ := by
      refine finFunctor_ext fun i => Fin.cases ?_ (fun j => ?_) i
      · exact Fin.ext (ha (Fin.last 0))
      · exact Fin.ext ((hb j).trans (Nat.add_comm _ _))
    rw [e]
    rfl
  | succ n ih =>
    rw [splice]
    let c := ComposableArrows.precomp b v
    have hc : ∀ j, (c.obj j).val = n+1+j.val := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact ha (Fin.last (n+1))
      · change (b.obj i).val = n+1+(i.val+1)
        rw [hb]
        omega
    let u := a.map (homOfLE (Fin.le_last (Fin.last n).castSucc))
    have e := ih (q+1) (by omega) (Fin.castSuccFunctor (n+1) ⋙ a) c
      (fun i => ha i.castSucc) hc u
    dsimp only [c] at e
    have aux (s t : Fin (q+2) ⥤ E) (he : s = t)
        (f : w.obj (a.obj (Fin.last n).castSucc) ⟶ s.obj 0)
        (g : w.obj (a.obj (Fin.last n).castSucc) ⟶ t.obj 0) (hf : HEq f g) :
        (splice k (q := q+1) (n := n) (by omega) (Fin.castSuccFunctor (n+1) ⋙ a ⋙ w) s f).val =
        (splice k (q := q+1) (n := n) (by omega) (Fin.castSuccFunctor (n+1) ⋙ a ⋙ w) t g).val := by
      subst t
      rw [eq_of_heq hf]
    exact (aux _ _ (precomp_comp_functor b v w) (w.map u) (w.map u) (HEq.rfl)).trans e

private theorem cut_counit (n : ℕ) :
    cut M (n+1) 0 n (by omega) ≫ lastFace (C M 0) n ≫ counit M (n+1) = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => ?_)
  let y := (cut M (n+1) 0 n (by omega)).hom z
  change cbEv M (ComposableArrows.mk₀ (σ.obj (Fin.last (n+1)))) (𝟙 _)
    ((lastFace (C M 0) n).hom y σ) = z σ
  erw [lastFace_apply, cbEv_map, Category.comp_id]
  let b := ComposableArrows.mk₀ (Fin.last (n+1))
  let u := homOfLE (Fin.le_last (Fin.last n).castSucc)
  have hb : ∀ j, (b.obj j).val = n+1+j.val := by
    intro j
    rw [show j = 0 from Fin.ext (by change j.val = 0; omega)]
    rfl
  have e := splice_split (n+1) 0 n (by omega) σ (Fin.castSuccFunctor (n+1)) b
    (fun _ => rfl) hb u
  have aux (w : Fin (n+2) ⥤ E) (hw : w = σ)
      (hl : w.obj (Fin.last (n+1)) = σ.obj (Fin.last (n+1))) :
      (M.map (eqToHom hl)).hom (z w) = z σ := by
    subst w
    rw [eqToHom_refl, M.map_id]
    rfl
  have eb : ComposableArrows.mk₀ (σ.obj (Fin.last (n+1))) = b ⋙ σ :=
    ComposableArrows.ext₀ rfl
  have auxb (s t : Fin 1 ⥤ E) (he : s = t)
      (f : σ.obj (Fin.last n).castSucc ⟶ s.obj 0)
      (g : σ.obj (Fin.last n).castSucc ⟶ t.obj 0) (hf : HEq f g) :
      HEq (cbEv M s f (y (Fin.castSuccFunctor (n+1) ⋙ σ)))
        (cbEv M t g (y (Fin.castSuccFunctor (n+1) ⋙ σ))) := by
    subst t
    rw [eq_of_heq hf]
  refine (eq_of_heq (auxb _ _ eb (σ.map u) (σ.map u) HEq.rfl)).trans ?_
  refine (cut_apply M (n+1) 0 n (by omega) z (Fin.castSuccFunctor (n+1) ⋙ σ)
    (b ⋙ σ) (σ.map u)).trans ?_
  exact aux _ e _

end Reassembly

/-- The degree zero component of the cobar augmentation. -/
theorem aug_cobarι (n : ℕ) :
    aug M n = (complexFunctor.map ((cobarι M).f 0)).f n := by
  have e : (cobarι M).f 0 = cbAug M := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [e, aug_def]
  rfl

/-- Prefix faces, including the cone when the prefix is a single vertex. -/
@[expose] def prefixFaces (k q : ℕ) : ∀ n, q+n = k → ((Z M).X k ⟶ (Z (C M q)).X n)
  | 0, h => by subst k; exact cone M q
  | n+1, h => cut M k q n h ≫ (Z (C M q)).d n (n+1)

/-- Suffix faces with local numbering starting at zero. -/
@[expose] def suffixFaces (k : ℕ) : ∀ q n, q+n = k → ((Z M).X k ⟶ (Z (C M q)).X n)
  | 0, n, h => by rw [zero_add] at h; subst k; exact aug M n
  | q+1, n, h => cut M k q n (by omega) ≫ vertical M q n

theorem prefixFaces_zero (q : ℕ) : prefixFaces M q q 0 rfl = cone M q := by
  rw [prefixFaces]

theorem prefixFaces_succ (k q n : ℕ) (h : q+(n+1) = k) :
    prefixFaces M k q (n+1) h = cut M k q n h ≫ (Z (C M q)).d n (n+1) := by
  rw [prefixFaces]

theorem suffixFaces_zero (n : ℕ) : suffixFaces M n 0 n (zero_add n) = aug M n := by
  rw [suffixFaces]

theorem suffixFaces_succ (k q n : ℕ) (h : q+1+n = k) :
    suffixFaces M k (q+1) n h = cut M k q n (by omega) ≫ vertical M q n := by
  rw [suffixFaces]

section Recursion

private theorem prefix_next (k q n : ℕ) (h : q+(n+1) = k) :
    prefixFaces M k q (n+1) h =
      prefixFaces M k (q+1) n (by omega) ≫ step M q n +
        (-1 : ℤ)^(n+1) • (cut M k q n h ≫ lastFace (C M q) n) := by
  rw [prefixFaces_succ]
  cases n with
  | zero =>
    subst k
    rw [cut_zero, prefixFaces_zero, d_faces, Fin.sum_univ_two, comp_add, comp_zsmul,
      comp_zsmul, Fin.val_zero, pow_zero, one_smul, Category.assoc]
    erw [lower_face M q 0 0, ← Category.assoc, cone_face]
    rw [Category.assoc]
    rfl
  | succ n =>
    rw [cut_succ, Category.assoc, step_d, comp_add, comp_zsmul, prefixFaces_succ,
      Category.assoc, Category.assoc]

private theorem suffix_next (k q n : ℕ) (h : q+(n+1) = k) :
    suffixFaces M k (q+1) n (by omega) ≫ step M q n =
      cut M k q n h ≫ lastFace (C M q) n - suffixFaces M k q (n+1) h := by
  rw [suffixFaces_succ, step, Category.assoc, ← Category.assoc (vertical M q n), vertical_last,
    Category.assoc]
  cases q with
  | zero =>
    rw [zero_add] at h
    subst h
    rw [vertical_zero, comp_sub, Category.comp_id, comp_sub, suffixFaces_zero,
      ← Category.assoc _ _ (aug M (n+1)), ← Category.assoc _ _ (aug M (n+1)),
      cut_counit, Category.id_comp]
  | succ q =>
    rw [lower_vertical, comp_sub, Category.comp_id, comp_sub, suffixFaces_succ, cut_succ M k q n]
    simp only [step, Category.assoc]

end Recursion

/-- Cut the differential at the join. The suffix starts at global index `n+1`. -/
theorem d_cut (k q n : ℕ) (h : q+n = k) :
    (Z M).d k (k+1) ≫ cut M (k+1) q n (by omega) =
      prefixFaces M k q n h + (-1 : ℤ)^(n+1) • suffixFaces M k q n h := by
  induction n generalizing q with
  | zero =>
    subst k
    simp only [Nat.add_zero, Nat.zero_add]
    rw [cut_zero, ← Category.assoc, ← cone_vertical, Category.assoc, prefixFaces_zero,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
    cases q with
    | zero =>
      rw [vertical_zero, comp_sub, Category.comp_id, suffixFaces_zero,
        ← Category.assoc, show cone M 0 ≫ counit M 0 = 𝟙 _ from by
          refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun σ => ?_)
          have e : ComposableArrows.mk₀ (σ.obj (Fin.last 0)) = σ := ComposableArrows.ext₀ rfl
          change z (ComposableArrows.mk₀ (σ.obj (Fin.last 0))) = z σ
          have aux (s t : Fin 1 ⥤ E) (he : s = t) : HEq (z s) (z t) := by subst t; rfl
          exact eq_of_heq (aux _ _ e), Category.id_comp]
    | succ q =>
      rw [lower_vertical, comp_sub, Category.comp_id, suffixFaces_succ, cut_zero, Category.assoc]
  | succ n ih =>
    rw [cut_succ, ← Category.assoc, ih (q+1) (by omega), add_comp, zsmul_comp,
      suffix_next, smul_sub, prefix_next, pow_succ _ (n+1), mul_neg_one, neg_smul,
      ← sub_eq_add_neg, add_sub_assoc]

end Masullo.Roos.CobarHomotopy
