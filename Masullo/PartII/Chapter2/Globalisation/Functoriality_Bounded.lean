module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Roos

/-! # Contracting cochains within a bound

At each bound the tuple is represented by a universal tuple. Insertion
of its classifying map at the start of a string contracts the positive
degree cochains within the bound.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve.Chains
open CategoryTheory
open scoped Simplicial
universe u

variable {B : Type u} [CommRing B] {C : Type (u+1)} [Category.{u} C]
variable {F : C ⥤ CommAlgCat.{u} B} {L : C ⥤ Type u} {n q : ℕ}
local notation "Ar" n:arg => ComposableArrows C n
local notation "M" => column F L n
open SimplexCategory (δ)

private def addStart (θ : ⦋q⦌ ⟶ ⦋q+1⦌) : ⦋q+1⦌ ⟶ ⦋q+2⦌ :=
  SimplexCategory.mkHom ⟨Fin.cases 0 (fun i => (θ.toOrderHom i).succ), by
    intro i j
    induction i using Fin.cases with
    | zero => exact fun _ => Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun h => (Nat.not_succ_le_zero i.val h).elim
      | succ j => exact fun h => Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private theorem addStart_δ (i : Fin (q+2)) : δ i.succ = addStart (δ i) := by
  ext j
  induction j using Fin.cases with
  | zero => exact congrArg Fin.val (Fin.succ_succAbove_zero i)
  | succ j => exact congrArg Fin.val (Fin.succ_succAbove_succ i j)

private theorem pre_first (σ : Ar q) {X : C} (f : X ⟶ σ.obj 0) (i : Fin (q+1)) :
    (σ.precomp f).map (homOfLE (Fin.zero_le i.succ)) =
      f ≫ σ.map (homOfLE (Fin.zero_le i)) := by
  induction i using Fin.cases with
  | zero =>
    change f = f ≫ σ.map (𝟙 (0 : Fin (q+1)))
    rw [σ.map_id, Category.comp_id]
  | succ i => rfl

private theorem cut_pre (σ : Ar (q+1)) {X : C} (f : X ⟶ σ.obj 0)
    (θ : ⦋q⦌ ⟶ ⦋q+1⦌) :
    cut (addStart θ) (σ.precomp f) = (cut θ σ).precomp (f ≫ start θ σ) := by
  refine ComposableArrows.ext_succ rfl rfl ?_
  change _ = 𝟙 X ≫ (f ≫ start θ σ) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact pre_first σ f (θ.toOrderHom 0)

private theorem pull_pre (x : (M).X (q+1)) (σ : Ar (q+1)) {X : C} (f : X ⟶ σ.obj 0)
    (t : Fin n → L.obj X) (i : Fin (q+2)) :
    pull F L n (δ i.succ) x (σ.precomp f) t =
      (F.map (finish (δ i) σ)).hom
        (x ((cut (δ i) σ).precomp (f ≫ start (δ i) σ)) t) := by
  rw [addStart_δ]
  have hs : start (addStart (δ i)) (σ.precomp f) = 𝟙 X := rfl
  change (F.map (finish (δ i) σ)).hom
    (x (cut (addStart (δ i)) (σ.precomp f))
      (fun j => L.map (start (addStart (δ i)) (σ.precomp f)) (t j))) = _
  erw [hs, L.map_id]
  apply congrArg (F.map (finish (δ i) σ)).hom
  have h := cut_pre σ f (δ i)
  congr 2

private theorem pull_first (x : (M).X (q+1)) (σ : Ar (q+1)) {X : C} (f : X ⟶ σ.obj 0)
    (t : Fin n → L.obj X) :
    pull F L n (δ (0 : Fin (q+3))) x (σ.precomp f) t =
      x σ (fun j => L.map f (t j)) := by
  change (F.map (σ.map (𝟙 (Fin.last (q+1))))).hom (x σ (fun j => L.map f (t j))) = _
  rw [σ.map_id, F.map_id]
  rfl


/-- Pro-representation of tuples. A universal object suffices at each
bound. The natural classifying map is only needed within that bound. -/
structure Stages (L : C ⥤ Type u) (n : ℕ) where
  ok : ℕ → C → Prop
  mono : ∀ {N N' : ℕ} {T : C}, N ≤ N' → ok N T → ok N' T
  covers : ∀ T, ∃ N, ok N T
  obj : ℕ → C
  bounded : ∀ N, ok N (obj N)
  labels : ∀ N, Fin n → L.obj (obj N)
  lift : ∀ N {T}, ok N T → (Fin n → L.obj T) → (obj N ⟶ T)
  recovers : ∀ N {T} (h : ok N T) t j, L.map (lift N h t) (labels N j) = t j
  natural : ∀ N {T T'} (h : ok N T) (h' : ok N T') (t : Fin n → L.obj T) (f : T ⟶ T'),
    lift N h t ≫ f = lift N h' (fun i => L.map f (t i))

namespace Stages

variable (P : Stages L n)

/-- Every vertex is within the bound. -/
@[expose] def within (N : ℕ) (σ : Ar q) : Prop := ∀ i, P.ok N (σ.obj i)

theorem within_mono {N N' : ℕ} {σ : Ar q} (h : N ≤ N') (hs : P.within N σ) :
    P.within N' σ := fun i => P.mono h (hs i)

theorem within_cut {a b : SimplexCategory} {N : ℕ} {σ : Ar b.len} (hs : P.within N σ) (θ : a ⟶ b) :
    P.within N (cut θ σ) := fun i => hs (θ.toOrderHom i)

private theorem within_pre {N : ℕ} {σ : Ar q} (hs : P.within N σ)
    (f : P.obj N ⟶ σ.obj 0) : P.within N (σ.precomp f) := by
  intro i
  induction i using Fin.cases with
  | zero => exact P.bounded N
  | succ i => exact hs i

private def insert (N : ℕ) (x : (M).X (q+1)) : (M).X q := by
  classical
  exact fun σ t => if h : P.ok N (σ.obj 0) then
    x (σ.precomp (P.lift N h t)) (P.labels N) else 0

private theorem insert_apply (N : ℕ) (x : (M).X (q+1)) (σ : Ar q)
    (h : P.ok N (σ.obj 0)) (t : Fin n → L.obj (σ.obj 0)) :
    P.insert N x σ t = x (σ.precomp (P.lift N h t)) (P.labels N) := by
  exact dite_eq_left h

private theorem d_eq (q : ℕ) (x : (M).X q) (σ : Ar (q+1)) (t : Fin n → L.obj (σ.obj 0)) :
    ((M).d q (q+1)) x σ t =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val • pull F L n (δ i) x σ t := d_apply _ _ _ _ _ _ _


private theorem pull_insert (N : ℕ) (x : (M).X (q+1)) (σ : Ar (q+1)) (hs : P.within N σ)
    (t : Fin n → L.obj (σ.obj 0)) (i : Fin (q+2)) :
    pull F L n (δ i) (P.insert N x) σ t =
      pull F L n (δ i.succ) x (σ.precomp (P.lift N (hs 0) t)) (P.labels N) := by
  erw [pull_pre x σ _ (P.labels N) i, P.natural N (hs 0) (P.within_cut hs (δ i) 0)]
  exact congrArg (F.map (finish (δ i) σ)).hom
    (P.insert_apply N x (cut (δ i) σ) (P.within_cut hs (δ i) 0) _)

/-- In positive degrees, a cocycle on the bounded subcategory has a primitive
on that subcategory obtained by inserting the universal tuple. -/
theorem primitive (N : ℕ) (x : (M).X (q+1))
    (hx : ∀ σ : Ar (q+2), P.within N σ → ((M).d (q+1) (q+2)) x σ = 0) :
    ∃ y : (M).X q, ∀ σ : Ar (q+1), P.within N σ → ((M).d q (q+1)) y σ = x σ := by
  refine ⟨P.insert N x, fun σ hs => funext fun t => ?_⟩
  let f := P.lift N (hs 0) t
  have hz : ((M).d (q+1) (q+2)) x (σ.precomp f) (P.labels N) = 0 :=
    congrFun (hx _ (P.within_pre hs f)) _
  erw [d_eq (q+1) x, Fin.sum_univ_succ, pull_first x σ f (P.labels N), Fin.val_zero, pow_zero, one_zsmul] at hz
  have he : (fun j => L.map f (P.labels N j)) = t := funext (P.recovers N _ _)
  rw [he] at hz
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hz
  erw [d_eq q (P.insert N x)]
  exact (Finset.sum_congr rfl (fun i _ => congrArg ((-1 : ℤ)^i.val • ·)
    (P.pull_insert N x σ hs t i))).trans hz.symm


open ComposableArrows

/-- Degree zero cocycles are exactly the compatible assignments to tuples. -/
theorem d_zero (x : (M).X 0) {T T' : C} (f : T ⟶ T') (t : Fin n → L.obj T) :
    (M).d 0 1 x (mk₁ f) t =
      @Sub.sub (F.obj T') _ (x (mk₀ T') (fun j => L.map f (t j))) ((F.map f).hom (x (mk₀ T) t)) := by
  erw [d_eq 0 x, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, ← sub_eq_add_neg]
  have h₀ : cut (δ (0 : Fin 2)) (mk₁ f) = mk₀ T' := ext₀ rfl
  have h₁ : cut (δ (1 : Fin 2)) (mk₁ f) = mk₀ T := ext₀ rfl
  have h₂ : pull F L n (δ (0 : Fin 2)) x (mk₁ f) t =
      x (mk₀ T') (fun j => L.map f (t j)) := by
    change (F.map (𝟙 T')).hom (x (cut (δ (0 : Fin 2)) (mk₁ f))
      (fun j => L.map f (t j))) = _
    rw [F.map_id]
    change x (cut (δ (0 : Fin 2)) (mk₁ f)) _ = _
    congr 2
  have h₃ : pull F L n (δ (1 : Fin 2)) x (mk₁ f) t = (F.map f).hom (x (mk₀ T) t) := by
    change (F.map f).hom (x (cut (δ (1 : Fin 2)) (mk₁ f))
      (fun j => L.map (𝟙 T) (t j))) = _
    rw [L.map_id]
    apply congrArg (F.map f).hom
    congr 2
  exact congrArg₂ (@Sub.sub (F.obj T') _) h₂ h₃

theorem natural_zero (x : (M).X 0) (hx : (M).d 0 1 x = 0)
    {T T' : C} (f : T ⟶ T') (t : Fin n → L.obj T) :
    x (mk₀ T') (fun j => L.map f (t j)) = (F.map f).hom (x (mk₀ T) t) :=
  sub_eq_zero.mp ((d_zero x f t).symm.trans (congrFun (congrFun hx _) _))

theorem eval_zero (N : ℕ) (x : (M).X 0)
    (hx : ∀ σ : Ar 1, P.within N σ → (M).d 0 1 x σ = 0) {T : C}
    (hs : P.ok N T) (t : Fin n → L.obj T) :
    x (mk₀ T) t = (F.map (P.lift N hs t)).hom (x (mk₀ (P.obj N)) (P.labels N)) := by
  let f := P.lift N hs t
  have hm : P.within N (mk₁ f) := by
    intro i
    fin_cases i
    · exact P.bounded N
    · exact hs
  have h := sub_eq_zero.mp ((d_zero x f (P.labels N)).symm.trans
    (congrFun (hx _ hm) _))
  have he : (fun j => L.map f (P.labels N j)) = t := funext (P.recovers N _ _)
  rw [he] at h
  exact h

/-- Global degree zero cocycles can take any value at a given universal tuple. -/
@[expose] def Onto (F : C ⥤ CommAlgCat.{u} B) : Prop :=
  ∀ N (y : F.obj (P.obj N)), ∃ x : (column F L n).X 0, (column F L n).d 0 1 x = 0 ∧
    x (mk₀ (P.obj N)) (P.labels N) = y

private theorem extend_closed (h : P.Onto F) (N : ℕ) (x : (M).X q)
    (hx : ∀ σ : Ar (q+1), P.within N σ → (M).d q (q+1) x σ = 0) :
    ∃ y : (M).X q, (M).d q (q+1) y = 0 ∧ ∀ σ : Ar q, P.within N σ → y σ = x σ := by
  cases q with
  | zero =>
    obtain ⟨y, hy, hv⟩ := h N (x (mk₀ (P.obj N)) (P.labels N))
    refine ⟨y, hy, fun σ hs => ?_⟩
    obtain ⟨T, rfl⟩ := mk₀_surjective σ
    funext t
    have hT : P.ok N T := hs 0
    exact (P.eval_zero N y (fun τ _ => congrFun hy τ) hT t).trans
      ((congrArg (F.map (P.lift N hT t)).hom hv).trans (P.eval_zero N x hx hT t).symm)
  | succ q =>
    obtain ⟨z,hz⟩ := P.primitive N x hx
    exact ⟨_, ConcreteCategory.congr_hom ((M).d_comp_d q (q+1) (q+2)) z, hz⟩


theorem exists_within (σ : Ar q) : ∃ N, P.within N σ := by
  choose b hb using fun i => P.covers (σ.obj i)
  exact ⟨Finset.univ.sup b, fun i => P.mono (Finset.le_sup (Finset.mem_univ i)) (hb i)⟩

/-- Glue compatible primitives on bounded full subcategories. -/
theorem positive (h : P.Onto F) (q : ℕ) (x : (M).X (q+1)) (hx : (M).d (q+1) (q+2) x = 0) :
    ∃ y, (M).d q (q+1) y = x := by
  let Good := fun N (y : (M).X q) =>
    ∀ σ : Ar (q+1), P.within N σ → (M).d q (q+1) y σ = x σ
  have init (N : ℕ) : ∃ y, Good N y := P.primitive N x (fun σ _ => congrFun hx σ)
  have step (N : ℕ) (y : {y // Good N y}) :
      ∃ z : {z // Good (N+1) z}, ∀ σ : Ar q, P.within N σ → z.val σ = y.val σ := by
    obtain ⟨w, hw⟩ := init (N+1)
    have hw' : ∀ σ : Ar (q+1), P.within N σ → (M).d q (q+1) (w-y.val) σ = 0 := by
      intro σ hs
      rw [map_sub]
      exact sub_eq_zero.mpr ((hw σ (P.within_mono (Nat.le_succ _) hs)).trans (y.property σ hs).symm)
    obtain ⟨u, hu, he⟩ := P.extend_closed h N (w-y.val) hw'
    refine ⟨⟨w-u, ?_⟩, ?_⟩
    · intro σ hs
      rw [map_sub, hu, sub_zero]
      exact hw σ hs
    · intro σ hs
      change w σ - u σ = y.val σ
      rw [he σ hs]
      exact sub_sub_cancel _ _
  let z : ∀ N, {y // Good N y} :=
    Nat.rec ⟨(init 0).choose, (init 0).choose_spec⟩ fun N y => (step N y).choose
  have compat {m N : ℕ} (hm : m ≤ N) (σ : Ar q) (hs : P.within m σ) :
      (z N).val σ = (z m).val σ := by
    induction hm with
    | refl => rfl
    | @step N hN ih =>
      exact ((step N (z N)).choose_spec σ (P.within_mono hN hs)).trans ih
  let y : (M).X q := fun σ => (z (P.exists_within σ).choose).val σ
  have stable (N : ℕ) (σ : Ar q) (hs : P.within N σ) : y σ = (z N).val σ := by
    let H := P.exists_within σ
    exact (compat (le_max_left H.choose N) σ H.choose_spec).symm.trans
      (compat (le_max_right H.choose N) σ hs)
  refine ⟨y, ?_⟩
  funext σ t
  obtain ⟨N, hs⟩ := P.exists_within σ
  refine Eq.trans ?_ (congrFun ((z N).property σ hs) t)
  erw [d_apply, d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stable N _ (P.within_cut hs (δ i))]

end Stages
end Masullo.PartII.Chapter2.FactorialNerve.Chains
