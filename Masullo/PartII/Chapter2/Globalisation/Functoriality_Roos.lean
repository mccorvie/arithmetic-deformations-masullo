module

public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram

/-! # Chains with lifts at the first vertex

The coefficients are evaluated at the last vertex. The initial tuple
moves forward when the first vertex is omitted. The other differential
deletes entries of the tuple, with the last deletion having positive sign.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve.Chains
open CategoryTheory AlgebraicTopology
open scoped Simplicial
universe u

variable {B : Type u} [CommRing B] {C : Type (u+1)} [Category.{u} C]
variable (F : C ⥤ CommAlgCat.{u} B) (L : C ⥤ Type u)

local notation "Ar" n:arg => ComposableArrows C n
variable {a b c : SimplexCategory}

/-- The restricted string. -/
@[expose] def cut (θ : a ⟶ b) (σ : Ar b.len) : Ar a.len :=
  σ.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor

/-- Move lifts to the first vertex of the restricted string. -/
@[expose] def start (θ : a ⟶ b) (σ : Ar b.len) : σ.obj 0 ⟶ (cut θ σ).obj 0 :=
  σ.map (homOfLE (Fin.zero_le _))

/-- Map from the last vertex of the restriction to the original last vertex. -/
@[expose] def finish (θ : a ⟶ b) (σ : Ar b.len) :
    (cut θ σ).obj (Fin.last a.len) ⟶ σ.obj (Fin.last b.len) :=
  σ.map (homOfLE (Fin.le_last _))

/-- Cochains on strings with a tuple of length `n` at the first vertex. -/
@[expose] def space (n q : ℕ) : ModuleCat.{u+1} B := ModuleCat.of B (∀ σ : Ar q, (Fin n → L.obj (σ.obj 0)) → F.obj (σ.obj (Fin.last q)))

/-- Action of a simplex map on strings with a tuple. -/
@[expose] def pull (n : ℕ) (θ : a ⟶ b) : space F L n a.len ⟶ space F L n b.len :=
  ModuleCat.ofHom {
    toFun := fun x σ t => (F.map (finish θ σ)).hom
      (x (cut θ σ) (fun i => L.map (start θ σ) (t i)))
    map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }

/-- The vertical cosimplicial object. -/
@[expose] def strings (n : ℕ) : CosimplicialObject (ModuleCat.{u+1} B) where
  obj a := space F L n a.len
  map θ := pull F L n θ
  map_id a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun t => ?_)
    have hs : start (𝟙 a) σ = 𝟙 (σ.obj 0) := σ.map_id _
    have he : finish (𝟙 a) σ = 𝟙 (σ.obj (Fin.last a.len)) := σ.map_id _
    change (F.map (finish (𝟙 a) σ)).hom (x σ
      (fun i => L.map (start (𝟙 a) σ) (t i))) = x σ t
    erw [hs, he, F.map_id, L.map_id]
    rfl
  map_comp {a b c} θ η := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun t => ?_)
    have hs : start (θ ≫ η) σ = start η σ ≫ start θ (cut η σ) :=
      σ.map_comp (homOfLE _) (homOfLE _)
    have he : finish (θ ≫ η) σ = finish θ (cut η σ) ≫ finish η σ :=
      σ.map_comp (homOfLE _) (homOfLE _)
    change (F.map (finish (θ ≫ η) σ)).hom (x (cut (θ ≫ η) σ)
      (fun i => L.map (start (θ ≫ η) σ) (t i))) = _
    erw [hs, he, F.map_comp, L.map_comp]
    rfl

/-- The alternating complex of strings with a tuple. -/
@[expose] def column (n : ℕ) : CochainComplex (ModuleCat.{u+1} B) ℕ :=
  (alternatingCofaceMapComplex _).obj (strings F L n)

/-- The vertical differential, evaluated on a string. -/
theorem d_apply (n q : ℕ) (x : (column F L n).X q)
    (σ : Ar (q+1)) (t : Fin n → L.obj (σ.obj 0)) :
    ((column F L n).d q (q+1)) x σ t = ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
      (F.map (finish (SimplexCategory.δ i) σ)).hom
        (x (cut (SimplexCategory.δ i) σ)
          (fun j => L.map (start (SimplexCategory.δ i) σ) (t j))) := by
  have hd : (column F L n).d q (q+1) =
      AlternatingCofaceMapComplex.objD (strings F L n) q :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (strings F L n)) q
  rw [hd]
  change (∑ i : Fin (q+2), (-1 : ℤ)^i.val • (strings F L n).δ i).hom x σ t = _
  erw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ i : Fin (q+2), ((-1 : ℤ)^i.val • (strings F L n).δ i).hom x : ∀ τ : Ar (q+1), (Fin n → L.obj (τ.obj 0)) → F.obj (τ.obj (Fin.last (q+1)))) σ t = _
  erw [Finset.sum_apply, Finset.sum_apply]
  rfl


section Tuples
variable {n : ℕ} {T M : Type u} [AddCommGroup M]

private def append (t : Fin n → T) (x : T) : Fin (n+1) → T := Fin.snoc t x

private theorem take_append (t : Fin n → T) (x : T) :
    append t x ∘ Fin.castSucc = t := by
  funext j
  simp only [Function.comp_apply, append, Fin.snoc_castSucc]

private theorem skip_append (t : Fin (n+1) → T) (x : T) (i : Fin (n+1)) :
    append t x ∘ i.castSucc.succAbove = append (t ∘ i.succAbove) x := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [append, Function.comp_apply, Fin.succAbove_ne_last_last
      (Fin.castSucc_ne_last i), Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.castSucc_succAbove_castSucc, append, Fin.snoc_castSucc]

private def row (n : ℕ) (x : (Fin n → T) → M) (t : Fin (n+1) → T) : M :=
  (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • x (t ∘ i.succAbove)

private theorem sign_cancel (n : ℕ) (x : M) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem row_zero (x : (Fin 0 → T) → M) (t : Fin 1 → T) :
    row 0 x t = x Fin.elim0 := by
  rw [row, Fin.sum_univ_one, pow_zero, one_zsmul, Fin.val_zero, pow_zero, one_zsmul]
  exact congrArg x (Subsingleton.elim _ _)

private theorem row_append (n : ℕ) (x : (Fin (n+1) → T) → M) (z : T) (t : Fin (n+1) → T) :
    row (n+1) x (append t z) = x t - row n (fun s => x (append s z)) t := by
  rw [row, Fin.sum_univ_castSucc, Fin.val_last, Fin.succAbove_last, take_append, smul_add,
    sign_cancel]
  simp only [skip_append, Fin.val_castSucc]
  rw [pow_succ, mul_neg_one, neg_smul, row, sub_eq_add_neg]
  exact add_comm _ _

private theorem row_sq (n : ℕ) (x : (Fin n → T) → M) (t : Fin (n+2) → T) :
    row (n+1) (row n x) t = 0 := by
  induction n with
  | zero =>
    rw [row, Fin.sum_univ_succ, Fin.sum_univ_one, row_zero, row_zero]
    simp
  | succ n ih =>
    let s := t ∘ Fin.castSucc
    let z := t (Fin.last _)
    have he : t = append s z := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [append, z, Fin.snoc_last]
      · simp only [append, s, Function.comp_apply, Fin.snoc_castSucc]
    rw [he, row_append]
    have hr : (fun b => row (n+1) x (append b z)) =
        x - row n (fun b => x (append b z)) := funext (row_append _ _ _)
    rw [hr]
    have sub (a b : (Fin (n+1) → T) → M) :
        row (n+1) (a-b) s = row (n+1) a s - row (n+1) b s := by
      simp only [row, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [sub, ih, sub_zero, sub_self]

end Tuples


local notation "M" n:arg => column F L n

/-- Alternating deletion with positive sign on the last summand. -/
def horizontal (n q : ℕ) : (M n).X q →ₗ[B] (M (n+1)).X q where
  toFun x σ := row n (x σ)
  map_add' x y := by
    funext σ t
    change row n (x σ + y σ) t = row n (x σ) t + row n (y σ) t
    simp only [row, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext σ t
    change row n (c • x σ) t = c • row n (x σ) t
    simp only [row, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

theorem horizontal_apply (n q : ℕ) (x : (M n).X q) (σ : Ar q)
    (t : Fin (n+1) → L.obj (σ.obj 0)) :
    horizontal F L n q x σ t =
      (-1 : ℤ)^n • ∑ i : Fin (n+1), (-1 : ℤ)^i.val • x σ (t ∘ i.succAbove) := by rfl

theorem horizontal_sq (n q : ℕ) (x : (M n).X q) :
    horizontal F L (n+1) q (horizontal F L n q x) = 0 :=
  funext fun σ => funext fun t => row_sq n (x σ) t

theorem commute (n q : ℕ) (x : (M n).X q) :
    ((M (n+1)).d q (q+1)).hom (horizontal F L n q x) =
      horizontal F L n (q+1) (((M n).d q (q+1)).hom x) := by
  funext σ t
  change ((M (n+1)).d q (q+1)) (horizontal F L n q x) σ t =
    horizontal F L n (q+1) (((M n).d q (q+1)) x) σ t
  simp only [horizontal_apply, d_apply, map_zsmul, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm ((-1 : ℤ)^j.val) ((-1 : ℤ)^n),
    smul_comm ((-1 : ℤ)^j.val) ((-1 : ℤ)^i.val)]
  rfl

/-- Inserting a lift at the end of a tuple contracts the rows. -/
def contract (pick : ∀ T, L.obj T) (n q : ℕ) : (M (n+1)).X q →ₗ[B] (M n).X q where
  toFun x σ t := x σ (append t (pick _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contract_closed (pick : ∀ T, L.obj T) (n q : ℕ) (x : (M (n+1)).X q)
    (hx : horizontal F L (n+1) q x = 0) :
    horizontal F L n q (contract F L pick n q x) = x := by
  funext σ t
  have eq : row (n+1) (x σ) (append t (pick _)) = 0 :=
    congrFun (congrFun hx σ) _
  rw [row_append, sub_eq_zero] at eq
  exact eq.symm

theorem horizontal_inj (pick : ∀ T, L.obj T) (q : ℕ) : Function.Injective (horizontal F L 0 q) := by
  intro x y h
  funext σ t
  rw [Subsingleton.elim t (Fin.elim0 : Fin 0 → L.obj (σ.obj 0))]
  let z := fun _ : Fin 1 => pick (σ.obj 0)
  exact (row_zero (x σ) z).symm.trans
    ((congrFun (congrFun h σ) z).trans (row_zero (y σ) z))

end Masullo.PartII.Chapter2.FactorialNerve.Chains
