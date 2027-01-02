module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.CobarHomotopyFaces
public import Masullo.GeneralBases.Sec5
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The two edges of the Roos complex of the cobar resolution

For Complete II.3.8.2.1, pp. 208–209. The coefficient degree `q` is outermost,
so the sign on the ordinary Roos differential is `(-1)^q`.
-/

public section
noncomputable section

namespace Masullo.Roos.CobarHomotopy

open CategoryTheory Limits Preadditive

universe u
variable {R E : Type u} [CommRing R] [Category.{u} E] (M : E ⥤ ModuleCat.{u} R)

local notation "Z" => complexFunctor.obj
local notation "C" => cbObj

open HomologicalComplex₂
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] AffineCris.cochainSigns

/-- Roos cochains preserve zero maps in every degree. -/
instance roosPreservesZero :
    (complexFunctor : (E ⥤ ModuleCat.{u} R) ⥤ _).PreservesZeroMorphisms where
  map_zero _ _ := HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- The bicomplex with terms the degree `n` Roos cochains of cobar degree `q`. -/
@[expose] def bicomplex : HomologicalComplex₂ (ModuleCat.{u} R) upN upN :=
  (complexFunctor.mapHomologicalComplex upN).obj (cobar M)

local notation "B" => bicomplex M
local notation "T" => HomologicalComplex₂.total (B) upN

/-- Inclusion of a bidegree, with both Roos degrees displayed. -/
@[expose] def incl (q n k : ℕ) (h : q+n = k) : (Z (C M q)).X n ⟶ (T).X k :=
  (B).ιTotal upN q n k h

private def outer (k : ℕ) : (T).X k ⟶ (T).X (k+1) := (B).D₁ upN k (k+1)
private def inner (k : ℕ) : (T).X k ⟶ (T).X (k+1) := (B).D₂ upN k (k+1)

private theorem total_diff (k : ℕ) : (T).d k (k+1) = outer M k + inner M k := rfl

section Differential

private theorem incl_one (k q n : ℕ) (h : q+n = k) :
    incl M q n k h ≫ outer M k =
      vertical M q n ≫ incl M (q+1) n (k+1) (show q+1+n = k+1 by omega) := by
  unfold incl outer
  erw [ι_D₁, d₁_eq _ _ (show (upN).Rel q (q+1) from rfl) n (k+1)
    (show q+1+n = k+1 by omega), vertical_def]
  exact one_smul ℤˣ _

private theorem incl_two (k q n : ℕ) (h : q+n = k) :
    incl M q n k h ≫ inner M k =
      (-1 : ℤ)^q • ((Z (C M q)).d n (n+1) ≫
        incl M q (n+1) (k+1) (show q+(n+1) = k+1 by omega)) := by
  unfold incl inner
  erw [ι_D₂, d₂_eq _ _ q (show (upN).Rel n (n+1) from rfl) (k+1)
    (show q+(n+1) = k+1 by omega)]
  change ((↑((-1 : ℤˣ)^q) : ℤ) • ((Z (C M q)).d n (n+1) ≫ incl M q (n+1) (k+1) (by omega))) = _
  rfl

end Differential

/-- The edge in inner degree zero from the degreewise limit cone. -/
def limitEdge : Z M ⟶ T :=
  CochainComplex.ofHom (fun q => cone M q ≫ incl M q 0 q rfl) (fun q => by
    symm
    rw [Category.assoc, total_diff, comp_add, incl_one M q q 0 rfl, incl_two M q q 0 rfl,
      comp_add, comp_zsmul, ← Category.assoc, cone_vertical, ← Category.assoc (cone M q),
      cone_d, zero_comp, smul_zero, add_zero, Category.assoc])

theorem limitEdge_f (q : ℕ) :
    (limitEdge M).f q = cone M q ≫ incl M q 0 q rfl := by rfl

/-- The edge in outer degree zero from the coefficient augmentation. -/
def augEdge : Z M ⟶ T :=
  CochainComplex.ofHom (fun n => aug M n ≫ incl M 0 n n (zero_add n)) (fun n => by
    symm
    rw [Category.assoc, total_diff, comp_add, incl_one M n 0 n (zero_add n),
      incl_two M n 0 n (zero_add n), comp_add, pow_zero, one_smul,
      ← Category.assoc, aug_vertical, zero_comp, zero_add, ← Category.assoc]
    simp only [aug_def]
    exact congrArg (· ≫ _) ((complexFunctor.map (cbAug M)).comm n (n+1)) |>.trans
      (Category.assoc _ _ _))

theorem augEdge_f (n : ℕ) :
    (augEdge M).f n = aug M n ≫ incl M 0 n n (zero_add n) := by rfl

/-- The signed component of the homotopy landing in bidegree `(q,n)`. -/
def component (k q n : ℕ) (h : q+n = k) : (Z M).X (k+1) ⟶ (Z (C M q)).X n :=
  (-1 : ℤ)^(n*(q+1)) • cut M (k+1) q n (by omega)

theorem component_def (k q n : ℕ) (h : q+n = k) :
    component M k q n h = (-1 : ℤ)^(n*(q+1)) • cut M (k+1) q n (by omega) := by rfl

theorem component_apply (k q n : ℕ) (h : q+n = k) (z : Cochains M (k+1))
    (σ : Fin (n+1) ⥤ E) (τ : Fin (q+1) ⥤ E) (g : σ.obj (Fin.last n) ⟶ τ.obj 0) :
    cbEv M τ g ((component M k q n h).hom z σ) =
      (-1 : ℤ)^(n*(q+1)) •
        (M.map (eqToHom (splice (k+1) (by omega) σ τ g).property)).hom
          (z (splice (k+1) (by omega) σ τ g).val) := by
  rw [component_def]
  change cbEv M τ g ((-1 : ℤ)^(n*(q+1)) • ((cut M (k+1) q n (by omega)).hom z σ)) = _
  rw [map_zsmul, cut_apply]

/-- The finite sum over one antidiagonal. -/
def diagonal (k : ℕ) : (Z M).X (k+1) ⟶ (T).X k :=
  ∑ p ∈ Finset.antidiagonal k, if h : p.1+p.2 = k then
    component M k p.1 p.2 h ≫ incl M p.1 p.2 k h else 0

theorem diagonal_def (k : ℕ) : diagonal M k =
    ∑ p ∈ Finset.antidiagonal k, if h : p.1+p.2 = k then
      component M k p.1 p.2 h ≫ incl M p.1 p.2 k h else 0 := by rfl

section Sum

private def pre (k : ℕ) (p : ℕ × ℕ) : (Z M).X k ⟶ (T).X k :=
  if h : p.1+p.2 = k then
    (-1 : ℤ)^(p.2*(p.1+1)) • (prefixFaces M k p.1 p.2 h ≫ incl M p.1 p.2 k h)
  else 0

private def post (k : ℕ) (p : ℕ × ℕ) : (Z M).X k ⟶ (T).X k :=
  if h : p.1+p.2 = k then
    (-1 : ℤ)^(p.2*(p.1+1)) •
      ((-1 : ℤ)^(p.2+1) • (suffixFaces M k p.1 p.2 h ≫ incl M p.1 p.2 k h))
  else 0

private theorem d_diagonal (k : ℕ) :
    (Z M).d k (k+1) ≫ diagonal M k =
      (∑ p ∈ Finset.antidiagonal k, pre M k p) +
        ∑ p ∈ Finset.antidiagonal k, post M k p := by
  rw [diagonal_def, comp_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [pre, post, dite_eq_left h, dite_eq_left h, dite_eq_left h, component_def,
    ← Category.assoc, comp_zsmul, d_cut M k _ _ h, zsmul_comp, add_comp, zsmul_comp, smul_add]

private theorem pre_zero (k : ℕ) : pre M k (k,0) = (limitEdge M).f k := by
  simp only [pre, Nat.add_zero, dite_eq_left, zero_mul, pow_zero, one_smul, prefixFaces_zero, limitEdge_f]

private theorem post_zero (k : ℕ) : post M k (0,k) = -(augEdge M).f k := by
  simp only [post, dite_eq_left, zero_add, mul_one, suffixFaces_zero, augEdge_f]
  rw [← mul_smul, ← pow_add, ← add_assoc, ← two_mul, pow_succ, pow_mul]
  norm_num

-- Shifting the prefix degree gives the negative of the signed inner differential.
private theorem pre_succ (k q n : ℕ) (h : q+n = k) :
    pre M (k+1) (q,n+1) =
      -((component M k q n h ≫ incl M q n k h) ≫ inner M k) := by
  have e : q+(n+1) = k+1 := by omega
  unfold pre
  dsimp only
  rw [dite_eq_left e, prefixFaces_succ, Category.assoc, Category.assoc,
    incl_two M k q n h, component_def, zsmul_comp, comp_zsmul,
    add_mul, one_mul, pow_add, pow_succ _ q, mul_neg_one, mul_neg, neg_smul, mul_smul]

-- Shifting the suffix degree absorbs the offset of the suffix faces.
private theorem post_succ (k q n : ℕ) (h : q+n = k) :
    post M (k+1) (q+1,n) =
      -((component M k q n h ≫ incl M q n k h) ≫ outer M k) := by
  have e : q+1+n = k+1 := by omega
  unfold post
  dsimp only
  rw [dite_eq_left e, suffixFaces_succ, Category.assoc, Category.assoc,
    incl_one M k q n h, component_def, zsmul_comp, ← mul_smul, ← pow_add]
  have hs : n*(q+1+1)+(n+1) = n*(q+1)+2*n+1 := by rw [mul_add, mul_one]; omega
  rw [hs, pow_succ, pow_add, pow_mul _ 2 n, neg_one_sq, one_pow, mul_one, mul_neg_one, neg_smul]

private theorem sum_pre (k : ℕ) :
    (∑ p ∈ Finset.antidiagonal (k+1), pre M (k+1) p) =
      (limitEdge M).f (k+1) - diagonal M k ≫ inner M k := by
  rw [Finset.Nat.sum_antidiagonal_succ', pre_zero, diagonal_def, sum_comp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
  have h := Finset.mem_antidiagonal.mp hp
  rw [dite_eq_left h, pre_succ M k _ _ h]

private theorem sum_post (k : ℕ) :
    (∑ p ∈ Finset.antidiagonal (k+1), post M (k+1) p) =
      -(augEdge M).f (k+1) - diagonal M k ≫ outer M k := by
  rw [Finset.Nat.sum_antidiagonal_succ, post_zero, diagonal_def, sum_comp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p hp => ?_)
  have h := Finset.mem_antidiagonal.mp hp
  rw [dite_eq_left h, post_succ M k _ _ h]

private theorem comm_zero :
    (limitEdge M).f 0 = (Z M).d 0 1 ≫ diagonal M 0 + (augEdge M).f 0 := by
  rw [d_diagonal, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton,
    pre_zero, post_zero, add_assoc, neg_add_cancel, add_zero]

private theorem comm_succ (k : ℕ) :
    (limitEdge M).f (k+1) =
      (Z M).d (k+1) (k+2) ≫ diagonal M (k+1) +
        diagonal M k ≫ (T).d k (k+1) + (augEdge M).f (k+1) := by
  rw [d_diagonal, sum_pre, sum_post, total_diff, comp_add]
  abel

end Sum

/-- The homotopy from the limit edge to the coefficient augmentation. -/
def homotopy : Homotopy (limitEdge M) (augEdge M) where
  hom i j := if h : j+1 = i then eqToHom (congrArg (Z M).X h.symm) ≫ diagonal M j else 0
  zero i j h := dite_eq_right h
  comm i := by
    rw [dNext_eq _ (show (upN).Rel i (i+1) from rfl), dite_eq_left rfl,
      eqToHom_refl, Category.id_comp]
    cases i with
    | zero =>
      rw [prevD_eq_zero _ _ (by change ¬ _ + 1 = (0 : ℕ); omega), add_zero]
      exact comm_zero M
    | succ k =>
      rw [prevD_eq _ (show (upN).Rel k (k+1) from rfl), dite_eq_left rfl,
        eqToHom_refl, Category.id_comp]
      exact comm_succ M k

theorem homotopy_hom (k : ℕ) : (homotopy M).hom (k+1) k = diagonal M k := by
  change (if h : k+1 = k+1 then eqToHom (congrArg (Z M).X h.symm) ≫ diagonal M k else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp]

theorem homotopy_zero (k : ℕ) : (homotopy M).hom 0 k = 0 :=
  (homotopy M).zero _ _ (by change ¬ k+1 = 0; omega)

theorem homotopy_def (i j : ℕ) : (homotopy M).hom i j =
    if h : j+1 = i then eqToHom (congrArg (Z M).X h.symm) ≫ diagonal M j else 0 := by rfl

section Projections

/-- Read the summand in bidegree `(q,n)` of the total complex. -/
@[expose] def proj (q n k : ℕ) (_h : q+n = k) : (T).X k ⟶ (Z (C M q)).X n :=
  (B).totalDesc (c₁₂ := upN) (i₁₂ := k) (A := ((B).X q).X n) fun a b _ =>
    if e : (a,b) = (q,n) then
      eqToHom (congrArg (fun p : ℕ × ℕ => ((B).X p.1).X p.2) e)
    else 0

theorem incl_proj (q n k : ℕ) (h : q+n = k) :
    incl M q n k h ≫ proj M q n k h = 𝟙 _ := by
  unfold incl proj
  erw [ι_totalDesc, dite_eq_left rfl, eqToHom_refl]
  rfl

theorem incl_proj_ne (a b q n k : ℕ) (h : a+b = k) (e : q+n = k)
    (hne : (a,b) ≠ (q,n)) :
    incl M a b k h ≫ proj M q n k e = 0 := by
  unfold incl proj
  erw [ι_totalDesc, dite_eq_right hne]
  rfl

theorem limitEdge_proj (q : ℕ) :
    (limitEdge M).f q ≫ proj M q 0 q rfl = cone M q := by
  rw [limitEdge_f, Category.assoc, incl_proj, Category.comp_id]

theorem augEdge_proj (n : ℕ) :
    (augEdge M).f n ≫ proj M 0 n n (zero_add n) = aug M n := by
  rw [augEdge_f, Category.assoc, incl_proj, Category.comp_id]

/-- The limit edge is the inverse limit identification followed by the
degreewise projection to the vertex of the prefix. -/
theorem limitEdge_limit (q : ℕ) (z : Cochains M q) (σ : Fin 1 ⥤ E) :
    ((limitEdge M).f q ≫ proj M q 0 q rfl).hom z σ =
      ((limCobarIso M).inv.f q ≫ limit.π (C M q) (σ.obj (Fin.last 0))).hom z := by
  rw [limitEdge_proj, cone_limit]

/-- The augmentation edge uses the actual degree-zero map of the resolution. -/
theorem augEdge_cobarι (n : ℕ) :
    (augEdge M).f n ≫ proj M 0 n n (zero_add n) =
      (complexFunctor.map ((cobarι M).f 0)).f n := by
  rw [augEdge_proj, aug_cobarι]

theorem limitEdge_apply (q : ℕ) (z : Cochains M q) (σ : Fin 1 ⥤ E)
    (τ : Fin (q+1) ⥤ E) (g : σ.obj (Fin.last 0) ⟶ τ.obj 0) :
    cbEv M τ g (((limitEdge M).f q ≫ proj M q 0 q rfl).hom z σ) = z τ := by
  rw [limitEdge_proj, cone_apply, cbEv_limπₗ]

theorem augEdge_apply (n : ℕ) (z : Cochains M n) (σ : Fin (n+1) ⥤ E)
    (τ : Fin 1 ⥤ E) (g : σ.obj (Fin.last n) ⟶ τ.obj 0) :
    cbEv M τ g (((augEdge M).f n ≫ proj M 0 n n (zero_add n)).hom z σ) =
      (M.map g).hom (z σ) := by
  rw [augEdge_proj, aug_apply]

theorem homotopy_proj (k q n : ℕ) (h : q+n = k) :
    (homotopy M).hom (k+1) k ≫ proj M q n k h = component M k q n h := by
  rw [homotopy_hom, diagonal_def, sum_comp, Finset.sum_eq_single_of_mem (q,n)
    (Finset.mem_antidiagonal.mpr h)]
  · rw [dite_eq_left h, Category.assoc, incl_proj, Category.comp_id]
  · rintro ⟨a,b⟩ hp hne
    rw [dite_eq_left (Finset.mem_antidiagonal.mp hp), Category.assoc,
      incl_proj_ne M a b q n k _ h hne, comp_zero]

end Projections

end Masullo.Roos.CobarHomotopy
