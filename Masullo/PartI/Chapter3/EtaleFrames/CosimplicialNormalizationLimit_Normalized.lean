module

public import Masullo.Foundations.ChartSite.Cohomology
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Normalization
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Exact

/-!
# Normalized cochains and the total complex of a cosimplicial module

For a cosimplicial module `F` the last vertices of a string of simplices define a map from the
normalized cochains of `F` to the total complex of the diagram `F` on the simplex category. It is
a quasi-isomorphism. The proof is by dimension shifting: `F` embeds in a cosimplicial module of
functions on simplices, on which both sides have a compatible extra codegeneracy.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset
open Masullo.Foundations.ChartSite
open scoped Simplicial

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R]

section Shift

variable {A B : CosimplicialObject (ModuleCat.{0} R)}

private theorem natural (f : A ⟶ B) {a b : SimplexCategory} (g : a ⟶ b) (x : A.obj a) :
    (f.app b).hom ((A.map g).hom x) = (B.map g).hom ((f.app a).hom x) :=
  ConcreteCategory.congr_hom (f.naturality g) x

private theorem map_map (A : CosimplicialObject (ModuleCat.{0} R)) {a b c : SimplexCategory}
    (g : a ⟶ b) (h : b ⟶ c) (x : A.obj a) :
    (A.map h).hom ((A.map g).hom x) = (A.map (g ≫ h)).hom x :=
  (ConcreteCategory.congr_hom (A.map_comp g h) x).symm

private theorem map_id' (A : CosimplicialObject (ModuleCat.{0} R)) {a : SimplexCategory}
    (g : a ⟶ a) (h : g = 𝟙 a) (x : A.obj a) : (A.map g).hom x = x := by
  subst h
  exact ConcreteCategory.congr_hom (A.map_id a) x

private theorem coface_apply (A : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : A.obj ⦋n⦌) :
    cosimplicialCofaceSum A n x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (A.map (SimplexCategory.δ i)).hom x := by
  simp only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem collapse_eq {n : ℕ} (s i : Fin (n + 1)) (h : i.val < s.val) :
    (SimplexCategory.σ s ≫ SimplexCategory.δ s.succ ≫ SimplexCategory.σ i).toOrderHom i.castSucc =
      (SimplexCategory.σ s ≫ SimplexCategory.δ s.succ ≫ SimplexCategory.σ i).toOrderHom i.succ := by
  have h₁ (x : Fin (n + 2)) (hx : x.val ≤ s.val) :
      ((SimplexCategory.σ s ≫ SimplexCategory.δ s.succ).toOrderHom x) = x := by
    change s.succ.succAbove (s.predAbove x) = x
    rw [Fin.predAbove_of_le_castSucc s x (Fin.le_def.2 hx), Fin.succAbove_of_castSucc_lt]
    · exact Fin.castSucc_castPred _ _
    · rw [Fin.castSucc_castPred]
      exact Fin.lt_def.2 (Nat.lt_succ_of_le hx)
  rw [← Category.assoc]
  change (SimplexCategory.σ i).toOrderHom
      ((SimplexCategory.σ s ≫ SimplexCategory.δ s.succ).toOrderHom i.castSucc) =
    (SimplexCategory.σ i).toOrderHom
      ((SimplexCategory.σ s ≫ SimplexCategory.δ s.succ).toOrderHom i.succ)
  rw [h₁ i.castSucc h.le, h₁ i.succ h]
  exact (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm

/-- A surjection of cosimplicial modules is surjective on normalized cochains. -/
private theorem exists_norm (f : A ⟶ B) {n : ℕ} (z : A.obj ⦋n⦌)
    (hz : (f.app ⦋n⦌).hom z ∈ cosimplicialNormSubmodule B n) :
    ∃ z' ∈ cosimplicialNormSubmodule A n, (f.app ⦋n⦌).hom z' = (f.app ⦋n⦌).hom z := by
  cases n with
  | zero => exact ⟨z, Submodule.mem_top, rfl⟩
  | succ n =>
    have key (r : ℕ) (hr : r ≤ n + 1) : ∃ z', (f.app ⦋n + 1⦌).hom z' = (f.app ⦋n + 1⦌).hom z ∧
        ∀ i : Fin (n + 1), i.val < r → (A.map (SimplexCategory.σ i)).hom z' = 0 := by
      induction r with
      | zero => exact ⟨z, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ r ih =>
        obtain ⟨w, hw, hi⟩ := ih (by omega)
        let s : Fin (n + 1) := ⟨r, by omega⟩
        refine ⟨w - (A.map (SimplexCategory.δ s.succ)).hom
          ((A.map (SimplexCategory.σ s)).hom w), ?_, fun i hir ↦ ?_⟩
        · rw [map_sub, natural, natural, hw,
            (mem_cosimplicialNormSubmodule_succ B n _).1 hz s, map_zero, sub_zero]
        · rw [map_sub]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hir with h | h
          · obtain ⟨g, hg⟩ := SimplexCategory.eq_σ_comp_of_not_injective'
              (SimplexCategory.σ s ≫ SimplexCategory.δ s.succ ≫ SimplexCategory.σ i) i
              (collapse_eq s i h)
            rw [map_map, map_map, hg, ← map_map, hi i h, map_zero, sub_zero]
          · obtain rfl : i = s := Fin.ext h
            rw [map_map _ (SimplexCategory.δ s.succ), SimplexCategory.δ_comp_σ_succ,
              map_id' A _ rfl, sub_self]
    obtain ⟨z', h, h'⟩ := key (n + 1) le_rfl
    exact ⟨z', (mem_cosimplicialNormSubmodule_succ A n _).2 fun i ↦ h' i i.isLt, h⟩

/-- A levelwise exact sequence of cosimplicial modules. -/
private structure ExactRow {C : CosimplicialObject (ModuleCat.{0} R)} (i : A ⟶ B) (p : B ⟶ C) :
    Prop where
  inj (n : SimplexCategory) : Function.Injective (i.app n).hom
  surj (n : SimplexCategory) : Function.Surjective (p.app n).hom
  zero (n : SimplexCategory) (x : A.obj n) : (p.app n).hom ((i.app n).hom x) = 0
  lift (n : SimplexCategory) (x : B.obj n) (h : (p.app n).hom x = 0) : ∃ y, (i.app n).hom y = x

private theorem ExactRow.norm_lift {C : CosimplicialObject (ModuleCat.{0} R)} {i : A ⟶ B}
    {p : B ⟶ C} (h : ExactRow i p) {n : ℕ} (x : B.obj ⦋n⦌) (hx : x ∈ cosimplicialNormSubmodule B n)
    (h0 : (p.app _).hom x = 0) :
    ∃ y ∈ cosimplicialNormSubmodule A n, (i.app _).hom y = x := by
  obtain ⟨y, rfl⟩ := h.lift _ x h0
  refine ⟨y, ?_, rfl⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine (mem_cosimplicialNormSubmodule_succ A n _).2 fun j ↦ h.inj _ ?_
    rw [natural, (mem_cosimplicialNormSubmodule_succ B n _).1 hx j, map_zero]

private theorem ExactRow.norm_surj {C : CosimplicialObject (ModuleCat.{0} R)} {i : A ⟶ B}
    {p : B ⟶ C} (h : ExactRow i p) {n : ℕ} (x : C.obj ⦋n⦌)
    (hx : x ∈ cosimplicialNormSubmodule C n) :
    ∃ y ∈ cosimplicialNormSubmodule B n, (p.app _).hom y = x := by
  obtain ⟨y, rfl⟩ := h.surj _ x
  exact exists_norm p y hx

/-- Normalized coboundaries. -/
private def Cob (B : CosimplicialObject (ModuleCat.{0} R)) : (m : ℕ) → B.obj ⦋m⦌ → Prop
  | 0, b => b = 0
  | m + 1, b => ∃ y ∈ cosimplicialNormSubmodule B m, cosimplicialCofaceSum B m y = b

private theorem Cob.coface {m : ℕ} {b : B.obj ⦋m⦌} (h : Cob B m b) :
    cosimplicialCofaceSum B m b = 0 := by
  cases m with
  | zero => exact (congrArg _ h).trans (map_zero _)
  | succ m =>
    obtain ⟨y, -, rfl⟩ := h
    exact cofaceSum_cofaceSum B m y

private theorem Cob.mem {m : ℕ} {b : B.obj ⦋m⦌} (h : Cob B m b) :
    b ∈ cosimplicialNormSubmodule B m := by
  cases m with
  | zero => exact Submodule.mem_top
  | succ m =>
    obtain ⟨y, hy, rfl⟩ := h
    exact cofaceSum_mem B m y hy

private theorem ExactRow.cob_surj {C : CosimplicialObject (ModuleCat.{0} R)} {i : A ⟶ B}
    {p : B ⟶ C} (h : ExactRow i p) {n : ℕ} (x : C.obj ⦋n⦌) (hx : Cob C n x) :
    ∃ y, Cob B n y ∧ (p.app _).hom y = x := by
  cases n with
  | zero => exact ⟨0, rfl, (map_zero _).trans hx.symm⟩
  | succ n =>
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := h.norm_surj y hy
    exact ⟨cosimplicialCofaceSum B n z, ⟨z, hz, rfl⟩, normMap_cofaceSum p n z⟩

/-- The mapping cone of normalized cochains is exact in degree `m`, in elements. -/
private def Lifts (f : A ⟶ B) (m : ℕ) : Prop :=
  ∀ x ∈ cosimplicialNormSubmodule A (m + 1), ∀ y ∈ cosimplicialNormSubmodule B m,
    cosimplicialCofaceSum A (m + 1) x = 0 →
      (f.app ⦋m + 1⦌).hom x = cosimplicialCofaceSum B m y →
        ∃ x' ∈ cosimplicialNormSubmodule A m, cosimplicialCofaceSum A m x' = x ∧
          ∃ b, Cob B m b ∧ (f.app ⦋m⦌).hom x' = y + b

section

variable {A₁ A₂ A₃ B₁ B₂ B₃ : CosimplicialObject (ModuleCat.{0} R)}
  {i : A₁ ⟶ A₂} {p : A₂ ⟶ A₃} {j : B₁ ⟶ B₂} {q : B₂ ⟶ B₃}

private theorem lifts_zero (hA : ExactRow i p) (hB : ExactRow j q) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (f₃ : A₃ ⟶ B₃) (h₁ : i ≫ f₂ = f₁ ≫ j) (h₂ : p ≫ f₃ = f₂ ≫ q)
    (hf : Function.Injective (f₃.app ⦋0⦌).hom) (h : Lifts f₂ 0) : Lifts f₁ 0 := by
  intro x hx y hy hdx hxy
  have c₁ (n : SimplexCategory) (z : A₁.obj n) :
      (f₂.app n).hom ((i.app n).hom z) = (j.app n).hom ((f₁.app n).hom z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) z
  have c₂ (n : SimplexCategory) (z : A₂.obj n) :
      (f₃.app n).hom ((p.app n).hom z) = (q.app n).hom ((f₂.app n).hom z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) z
  obtain ⟨x', hx', hdx', b, hb, hxb⟩ := h ((i.app _).hom x) (normMap_mem i _ x hx)
    ((j.app _).hom y) (normMap_mem j _ y hy) (by rw [← normMap_cofaceSum, hdx, map_zero])
    (by rw [c₁, hxy, normMap_cofaceSum])
  obtain rfl : b = 0 := hb
  rw [add_zero] at hxb
  obtain ⟨z, hz, rfl⟩ := hA.norm_lift x' hx' (hf (by rw [c₂, hxb, hB.zero, map_zero]))
  refine ⟨z, hz, hA.inj _ ?_, 0, rfl, hB.inj _ ?_⟩
  · rw [normMap_cofaceSum, hdx']
  · rw [← c₁, hxb, add_zero]

private theorem lifts_succ (hA : ExactRow i p) (hB : ExactRow j q) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (f₃ : A₃ ⟶ B₃) (h₁ : i ≫ f₂ = f₁ ≫ j) (h₂ : p ≫ f₃ = f₂ ≫ q) (m : ℕ)
    (hf : Lifts f₃ m) (h : Lifts f₂ (m + 1)) : Lifts f₁ (m + 1) := by
  intro x hx y hy hdx hxy
  have c₁ (n : SimplexCategory) (z : A₁.obj n) :
      (f₂.app n).hom ((i.app n).hom z) = (j.app n).hom ((f₁.app n).hom z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) z
  have c₂ (n : SimplexCategory) (z : A₂.obj n) :
      (f₃.app n).hom ((p.app n).hom z) = (q.app n).hom ((f₂.app n).hom z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) z
  obtain ⟨x', hx', hdx', _, ⟨y₁, hy₁, rfl⟩, hxb⟩ := h ((i.app _).hom x) (normMap_mem i _ x hx)
    ((j.app _).hom y) (normMap_mem j _ y hy) (by rw [← normMap_cofaceSum, hdx, map_zero])
    (by rw [c₁, hxy, normMap_cofaceSum])
  obtain ⟨u, hu, hdu, b, hb, hub⟩ := hf ((p.app _).hom x') (normMap_mem p _ x' hx')
    ((q.app _).hom y₁) (normMap_mem q _ y₁ hy₁) (by rw [← normMap_cofaceSum, hdx', hA.zero])
    (by rw [c₂, hxb, map_add, hB.zero, zero_add, normMap_cofaceSum])
  obtain ⟨u, hu', rfl⟩ := hA.norm_surj u hu
  obtain ⟨b, hb', rfl⟩ := hB.cob_surj b hb
  obtain ⟨z, hz, hz'⟩ := hA.norm_lift (x' - cosimplicialCofaceSum A₂ m u)
    (sub_mem hx' (cofaceSum_mem A₂ m u hu')) (by rw [map_sub, normMap_cofaceSum, hdu, sub_self])
  obtain ⟨w, hw, hw'⟩ := hB.norm_lift (y₁ - (f₂.app _).hom u + b)
    (add_mem (sub_mem hy₁ (normMap_mem f₂ _ u hu')) hb'.mem)
    (by rw [map_add, map_sub, ← c₂, hub]; abel)
  refine ⟨z, hz, hA.inj _ ?_, cosimplicialCofaceSum B₁ m w, ⟨w, hw, rfl⟩, hB.inj _ ?_⟩
  · rw [normMap_cofaceSum, hz', map_sub, hdx', cofaceSum_cofaceSum, sub_zero]
  · rw [← c₁, hz', map_add, normMap_cofaceSum, hw', map_sub, hxb, map_add, map_sub, hb'.coface,
      normMap_cofaceSum]
    abel

end

end Shift

section Extra

/-- A map of simplices, extended by the last vertices. -/
private def conLast {l k : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌) : ⦋l + 1⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (k + 1)) fun i ↦ (α.toOrderHom i).castSucc
      monotone' := fun i j h ↦ by
        cases j using Fin.lastCases with
        | last =>
          beta_reduce
          rw [Fin.lastCases_last (motive := fun _ ↦ Fin (k + 2))]
          exact Fin.le_last _
        | cast j => cases i using Fin.lastCases with
          | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            beta_reduce
            rw [Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k + 2)),
              Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k + 2))]
            exact Fin.castSucc_le_castSucc_iff.2
              (α.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)) }

private theorem conLast_last {l k : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌) :
    (conLast α).toOrderHom (Fin.last (l + 1)) = Fin.last (k + 1) :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (k + 2))

private theorem conLast_castSucc {l k : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌) (i : Fin (l + 1)) :
    (conLast α).toOrderHom i.castSucc = (α.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k + 2)) i

private theorem hom_ext_last {l : ℕ} {k : SimplexCategory} {f g : ⦋l + 1⦌ ⟶ k}
    (h : f.toOrderHom (Fin.last (l + 1)) = g.toOrderHom (Fin.last (l + 1)))
    (h' : ∀ i : Fin (l + 1), f.toOrderHom i.castSucc = g.toOrderHom i.castSucc) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => exact h
    | cast i => exact h' i))

private theorem conLast_δ {n : ℕ} (i : Fin (n + 2)) :
    conLast (SimplexCategory.δ i) = SimplexCategory.δ i.castSucc := by
  refine hom_ext_last ((conLast_last _).trans ?_) fun x ↦ (conLast_castSucc _ x).trans ?_
  · exact ((Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))).trans (Fin.succ_last _)).symm
  · exact Fin.castSucc_succAbove_castSucc.symm

private theorem conLast_σ {n : ℕ} (i : Fin (n + 1)) :
    conLast (SimplexCategory.σ i) = SimplexCategory.σ i.castSucc := by
  refine hom_ext_last ((conLast_last _).trans ?_) fun x ↦ (conLast_castSucc _ x).trans ?_
  · exact (Fin.predAbove_right_last).symm
  · exact (Fin.castSucc_predAbove_castSucc _ _).symm

/-- An extra codegeneracy at the last vertex. -/
private structure Extra (A : CosimplicialObject (ModuleCat.{0} R)) where
  /-- The extra codegeneracy. -/
  h (n : ℕ) : A.obj ⦋n + 1⦌ →ₗ[R] A.obj ⦋n⦌
  /-- Compatibility with the maps of simplices. -/
  nat {l k : ℕ} (α : ⦋l⦌ ⟶ ⦋k⦌) (x : A.obj ⦋l + 1⦌) :
    h k ((A.map (conLast α)).hom x) = (A.map α).hom (h l x)
  /-- It is a section for the last coface. -/
  last (n : ℕ) (x : A.obj ⦋n⦌) :
    h n ((A.map (SimplexCategory.δ (Fin.last (n + 1)))).hom x) = x

variable {A B : CosimplicialObject (ModuleCat.{0} R)}

private theorem Extra.mem (E : Extra A) {n : ℕ} {x : A.obj ⦋n + 1⦌}
    (hx : x ∈ cosimplicialNormSubmodule A (n + 1)) : E.h n x ∈ cosimplicialNormSubmodule A n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine (mem_cosimplicialNormSubmodule_succ A n _).2 fun i ↦ ?_
    rw [← E.nat, conLast_σ, (mem_cosimplicialNormSubmodule_succ A (n + 1) _).1 hx, map_zero]

private theorem Extra.coface (E : Extra A) (n : ℕ) (x : A.obj ⦋n + 1⦌) :
    E.h (n + 1) (cosimplicialCofaceSum A (n + 1) x) =
      cosimplicialCofaceSum A n (E.h n x) + (-1 : ℤ) ^ (n + 2) • x := by
  rw [coface_apply, coface_apply, map_sum, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, ← conLast_δ, E.nat]
    rfl
  · rw [map_zsmul, E.last]
    rfl

private theorem Extra.coface_zero (E : Extra A) (x : A.obj ⦋0⦌) :
    E.h 0 (cosimplicialCofaceSum A 0 x) =
      E.h 0 ((A.map (SimplexCategory.δ 0)).hom x) - x := by
  rw [coface_apply, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_one, map_zsmul, map_zsmul,
    E.last]
  simp [sub_eq_add_neg]

/-- Compatible extra codegeneracies make the mapping cone exact. -/
private theorem Extra.lifts (E : Extra A) (E' : Extra B) (f : A ⟶ B)
    (hf : ∀ (n : ℕ) (x : A.obj ⦋n + 1⦌), (f.app _).hom (E.h n x) = E'.h n ((f.app _).hom x))
    (h0 : ∀ y : B.obj ⦋0⦌, ∃ w : A.obj ⦋0⦌, cosimplicialCofaceSum A 0 w = 0 ∧
      (f.app _).hom w = E'.h 0 ((B.map (SimplexCategory.δ 0)).hom y)) (m : ℕ) :
    Lifts f m := by
  intro x hx y hy hdx hxy
  have h₁ := E.coface m x
  rw [hdx, map_zero] at h₁
  have hs : (-1 : ℤ) ^ (m + 2) = (-1) ^ m := by rw [pow_add]; simp
  have hm : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  rw [hs] at h₁
  have h₂ : cosimplicialCofaceSum A m (-((-1 : ℤ) ^ m • E.h m x)) = x := by
    rw [map_neg, map_zsmul, eq_neg_of_add_eq_zero_left h₁.symm, smul_neg, neg_neg, smul_smul, hm,
      one_smul]
  cases m with
  | zero =>
    obtain ⟨w, hw, hw'⟩ := h0 y
    refine ⟨w - E.h 0 x, Submodule.mem_top, ?_, 0, rfl, ?_⟩
    · rw [pow_zero, one_smul, map_neg] at h₂
      rw [map_sub, hw, zero_sub, h₂]
    · rw [map_sub, hf, hxy, hw', E'.coface_zero, sub_sub_cancel, add_zero]
  | succ m =>
    refine ⟨_, neg_mem (zsmul_mem (E.mem hx) _), h₂,
      cosimplicialCofaceSum B m (-((-1 : ℤ) ^ (m + 1) • E'.h m y)),
      ⟨_, neg_mem (zsmul_mem (E'.mem hy) _), rfl⟩, ?_⟩
    rw [map_neg, map_zsmul, hf, hxy, E'.coface, map_neg, map_zsmul, smul_add, smul_smul,
      show (-1 : ℤ) ^ (m + 1) * (-1) ^ (m + 2) = -1 by
        rw [← pow_add, Odd.neg_one_pow ⟨m + 1, by ring⟩]]
    simp

end Extra

section Strings

variable {J : Type} [Category.{0} J]

/-- The cosimplicial module of functions on the strings of `J` with values at the last object. Its
normalized cochains are the cochains of the simplicial replacement. -/
@[expose] def strings (G : J ⥤ ModuleCat.{0} R) : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (∀ κ : ComposableArrows J n.len, G.obj (κ.obj (Fin.last n.len)))
  map {a b} α := ModuleCat.ofHom
    { toFun := fun g κ ↦ (G.map (κ.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last _)))))).hom
        (g (pull κ α.toOrderHom))
      map_add' := fun g g' ↦ funext fun κ ↦ map_add _ _ _
      map_smul' := fun r g ↦ funext fun κ ↦ map_smul _ _ _ }
  map_id a := by
    ext g κ
    exact (ConcreteCategory.congr_hom ((congrArg G.map (κ.map_id _)).trans (G.map_id _)) _)
  map_comp {a b c} α β := by
    ext g κ
    have h : κ.map (homOfLE (Fin.le_last ((α ≫ β).toOrderHom (Fin.last _)))) =
        κ.map (homOfLE (β.toOrderHom.monotone (Fin.le_last (α.toOrderHom (Fin.last _))))) ≫
          κ.map (homOfLE (Fin.le_last (β.toOrderHom (Fin.last _)))) := by
      rw [← κ.map_comp]
      rfl
    exact (ConcreteCategory.congr_hom ((congrArg G.map h).trans (G.map_comp _ _)) _)

theorem strings_map_apply (G : J ⥤ ModuleCat.{0} R) {a b : SimplexCategory} (α : a ⟶ b)
    (g : (strings G).obj a) (κ : ComposableArrows J b.len) :
    ((strings G).map α).hom g κ =
      (G.map (κ.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last _)))))).hom
        (g (pull κ α.toOrderHom)) := rfl

/-- Functions on strings are functorial in the values. -/
@[expose] def stringsMap {G G' : J ⥤ ModuleCat.{0} R} (f : G ⟶ G') : strings G ⟶ strings G' where
  app n := ModuleCat.ofHom
    { toFun := fun g κ ↦ (f.app _).hom (g κ)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  naturality a b α := by
    ext g
    exact funext fun κ ↦ ConcreteCategory.congr_hom (f.naturality _) _

private theorem ExactRow.strings {F G H : CosimplicialObject (ModuleCat.{0} R)} {i : F ⟶ G}
    {p : G ⟶ H} (h : ExactRow i p) : ExactRow (stringsMap i) (stringsMap p) where
  inj _ _ _ e := funext fun κ ↦ h.inj _ (congrFun e κ)
  surj _ g := ⟨fun κ ↦ (h.surj _ (g κ)).choose, funext fun κ ↦ (h.surj _ (g κ)).choose_spec⟩
  zero _ g := funext fun κ ↦ h.zero _ (g κ)
  lift _ g e := ⟨fun κ ↦ (h.lift _ (g κ) (congrFun e κ)).choose,
    funext fun κ ↦ (h.lift _ (g κ) (congrFun e κ)).choose_spec⟩

/-- The map from the vertices of a string of simplices to its last simplex, which takes a vertex
to the image of the last vertex of the simplex at that place. -/
@[expose] def lastVertices {n : SimplexCategory} (κ : ComposableArrows SimplexCategory n.len) :
    n ⟶ κ.obj (Fin.last n.len) :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ (κ.map (homOfLE (Fin.le_last i))).toOrderHom (Fin.last _)
      monotone' := fun i j h ↦ by
        have e : κ.map (homOfLE (Fin.le_last i)) =
            κ.map (homOfLE h) ≫ κ.map (homOfLE (Fin.le_last j)) := by
          rw [← κ.map_comp]
          rfl
        beta_reduce
        rw [e]
        exact (κ.map (homOfLE (Fin.le_last j))).toOrderHom.monotone (Fin.le_last _) }

/-- A cosimplicial module maps to the functions on strings by the last vertices. -/
@[expose] def toStrings (F : CosimplicialObject (ModuleCat.{0} R)) : F ⟶ strings F where
  app n := ModuleCat.ofHom
    { toFun := fun x κ ↦ (F.map (lastVertices κ)).hom x
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  naturality a b α := by
    ext x
    refine funext fun κ ↦ ?_
    have h : α ≫ lastVertices κ = lastVertices (n := a) (pull κ α.toOrderHom) ≫
        κ.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last _)))) := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
      have e : κ.map (homOfLE (Fin.le_last (α.toOrderHom i))) =
          κ.map (homOfLE (α.toOrderHom.monotone (Fin.le_last i))) ≫
            κ.map (homOfLE (Fin.le_last (α.toOrderHom (Fin.last _)))) := by
        rw [← κ.map_comp]
        rfl
      exact congrArg (fun f ↦ f.toOrderHom (Fin.last _)) e
    refine (map_map F _ _ x).trans ((congrArg (fun f ↦ (F.map f).hom x) h).trans ?_)
    exact (map_map F _ _ x).symm

theorem toStrings_apply (F : CosimplicialObject (ModuleCat.{0} R)) (n : SimplexCategory)
    (x : F.obj n) (κ : ComposableArrows SimplexCategory n.len) :
    ((toStrings F).app n).hom x κ = (F.map (lastVertices κ)).hom x := rfl

theorem toStrings_natural {F G : CosimplicialObject (ModuleCat.{0} R)} (f : F ⟶ G) :
    f ≫ toStrings G = toStrings F ≫ stringsMap f := by
  ext n x
  exact funext fun κ ↦ (natural f (lastVertices κ) x).symm

end Strings

section Coinduced

variable (F : CosimplicialObject (ModuleCat.{0} R))

/-- Functions on simplices with values in a cosimplicial module. -/
private def coind : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (∀ k : SimplexCategory, (n ⟶ k) → F.obj k)
  map α := ModuleCat.ofHom
    { toFun := fun φ k u ↦ φ k (α ≫ u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id a := by
    ext φ
    exact congrArg (φ _) (Category.id_comp _)
  map_comp α β := by
    ext φ
    exact congrArg (φ _) (Category.assoc α β _)

/-- A cosimplicial module embeds in the functions on simplices. -/
private def toCoind : F ⟶ coind F where
  app n := ModuleCat.ofHom
    { toFun := fun x _ u ↦ (F.map u).hom x
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ map_smul _ _ _ }
  naturality a b α := by
    ext x
    exact funext fun k ↦ funext fun u ↦ map_map F α u x

private theorem toCoind_injective (n : SimplexCategory) :
    Function.Injective ((toCoind F).app n).hom := fun x y h ↦ by
  have h := congrFun (congrFun h n) (𝟙 n)
  exact (map_id' F (𝟙 n) rfl x).symm.trans (h.trans (map_id' F (𝟙 n) rfl y))

/-- The quotient of the functions on simplices. -/
private def coker : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R ((coind F).obj n ⧸ LinearMap.range ((toCoind F).app n).hom)
  map {a b} α := ModuleCat.ofHom (Submodule.mapQ _ _ ((coind F).map α).hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨(F.map α).hom x, natural (toCoind F) α x⟩))
  map_id a := by
    ext x
    exact congrArg (Submodule.Quotient.mk) (map_id' (coind F) (𝟙 a) rfl x)
  map_comp α β := by
    ext x
    exact congrArg (Submodule.Quotient.mk) (map_map (coind F) α β x).symm

private def toCoker : coind F ⟶ coker F where
  app _ := ModuleCat.ofHom (Submodule.mkQ _)
  naturality _ _ _ := rfl

private theorem exactRow : ExactRow (toCoind F) (toCoker F) where
  inj := toCoind_injective F
  surj _ := Submodule.mkQ_surjective _
  zero _ x := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  lift _ _ h := (Submodule.Quotient.mk_eq_zero _).1 h

/-- A map of simplices, extended to a new last vertex by the last vertex. -/
private def appLast {n : ℕ} {k : SimplexCategory} (u : ⦋n⦌ ⟶ k) : ⦋n + 1⦌ ⟶ k :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last k.len) u.toOrderHom
      monotone' := fun i j h ↦ by
        cases j using Fin.lastCases with
        | last =>
          beta_reduce
          rw [Fin.lastCases_last (motive := fun _ ↦ Fin (k.len + 1))]
          exact Fin.le_last _
        | cast j => cases i using Fin.lastCases with
          | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            beta_reduce
            rw [Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k.len + 1)),
              Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k.len + 1))]
            exact u.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h) }

private theorem appLast_last {n : ℕ} {k : SimplexCategory} (u : ⦋n⦌ ⟶ k) :
    (appLast u).toOrderHom (Fin.last (n + 1)) = Fin.last k.len :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (k.len + 1))

private theorem appLast_castSucc {n : ℕ} {k : SimplexCategory} (u : ⦋n⦌ ⟶ k) (i : Fin (n + 1)) :
    (appLast u).toOrderHom i.castSucc = u.toOrderHom i :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (k.len + 1)) i

private def coindExtra : Extra (coind F) where
  h _ :=
    { toFun := fun φ k u ↦ φ k (appLast u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  nat α φ := funext fun k ↦ funext fun u ↦ congrArg (φ k) (hom_ext_last
    ((congrArg (appLast u).toOrderHom (conLast_last α)).trans
      ((appLast_last u).trans (appLast_last (α ≫ u)).symm)) fun i ↦
    (congrArg (appLast u).toOrderHom (conLast_castSucc α i)).trans
      ((appLast_castSucc u _).trans (appLast_castSucc (α ≫ u) i).symm))
  last _ φ := funext fun k ↦ funext fun u ↦ congrArg (φ k)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      (congrArg (appLast u).toOrderHom (Fin.succAbove_last_apply i)).trans
        (appLast_castSucc u i))))

end Coinduced

section OverStrings

variable {E : Type} [Category.{0} E] {t : E} (ht : Limits.IsTerminal t)

private def capObj {n : ℕ} (K : ComposableArrows E n) (t : E) : WithTop (Fin (n + 1)) → E
  | ⊤ => t
  | (i : Fin (n + 1)) => K.obj i

/-- A string, extended by a terminal object at the end. -/
private def cap {n : ℕ} (K : ComposableArrows E n) : WithTop (Fin (n + 1)) ⥤ E where
  obj := capObj K t
  map {a b} f := match a, b, f with
    | _, ⊤, _ => ht.from _
    | ⊤, (j : Fin (n + 1)), f => absurd (leOfHom f) (WithTop.not_top_le_coe j)
    | (i : Fin (n + 1)), (j : Fin (n + 1)), f => K.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f)))
  map_id a := by
    cases a with
    | top => exact ht.hom_ext _ _
    | coe i => exact K.map_id i
  map_comp {a b c} f g := by
    cases c with
    | top => exact ht.hom_ext _ _
    | coe c => cases b with
      | top => exact absurd (leOfHom g) (WithTop.not_top_le_coe c)
      | coe b => cases a with
        | top => exact absurd (leOfHom f) (WithTop.not_top_le_coe b)
        | coe a =>
          exact K.map_comp (homOfLE (WithTop.coe_le_coe.1 (leOfHom f)))
            (homOfLE (WithTop.coe_le_coe.1 (leOfHom g)))

/-- The vertices of an extended string. -/
private def capVertices (n : ℕ) : Fin (n + 2) →o WithTop (Fin (n + 1)) where
  toFun := Fin.lastCases ⊤ fun i ↦ (i : WithTop (Fin (n + 1)))
  monotone' i j h := by
    cases j using Fin.lastCases with
    | last =>
      beta_reduce
      rw [Fin.lastCases_last (motive := fun _ ↦ WithTop (Fin (n + 1)))]
      exact le_top
    | cast j => cases i using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        beta_reduce
        rw [Fin.lastCases_castSucc (motive := fun _ ↦ WithTop (Fin (n + 1))),
          Fin.lastCases_castSucc (motive := fun _ ↦ WithTop (Fin (n + 1)))]
        exact WithTop.coe_le_coe.2 (Fin.castSucc_le_castSucc_iff.1 h)

private theorem capVertices_last (n : ℕ) : capVertices n (Fin.last (n + 1)) = ⊤ :=
  Fin.lastCases_last (motive := fun _ ↦ WithTop (Fin (n + 1)))

private theorem capVertices_castSucc (n : ℕ) (i : Fin (n + 1)) :
    capVertices n i.castSucc = (i : WithTop (Fin (n + 1))) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ WithTop (Fin (n + 1))) i

/-- A functor on a preorder, reindexed along a monotone map. -/
private abbrev along {X : Type} [Preorder X] (K : X ⥤ E) {n : ℕ} (a : Fin (n + 1) →o X) :
    ComposableArrows E n where
  obj i := K.obj (a i)
  map f := K.map (homOfLE (a.monotone (leOfHom f)))
  map_id i := K.map_id (a i)
  map_comp f g := K.map_comp (homOfLE (a.monotone (leOfHom f))) (homOfLE (a.monotone (leOfHom g)))

/-- A string with a terminal object put at the end. -/
private def append {n : ℕ} (K : ComposableArrows E n) : ComposableArrows E (n + 1) :=
  along (cap ht K) (capVertices n)

private theorem pull_append_last {n : ℕ} (K : ComposableArrows E n) :
    pull (append ht K) (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom = K := by
  have h : (capVertices n).comp (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom =
      ⟨fun i ↦ (i : WithTop (Fin (n + 1))), fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩ :=
    OrderHom.ext _ _ (funext fun i ↦ (congrArg (capVertices n) (Fin.succAbove_last_apply i)).trans
      (capVertices_castSucc n i))
  exact congrArg (along (cap ht K)) h

private theorem pull_append {l k : ℕ} (K : ComposableArrows E k) (α : ⦋l⦌ ⟶ ⦋k⦌) :
    pull (append ht K) (conLast α).toOrderHom = append ht (pull K α.toOrderHom) := by
  let m : WithTop (Fin (l + 1)) →o WithTop (Fin (k + 1)) :=
    ⟨WithTop.map α.toOrderHom, α.toOrderHom.monotone.withTop_map⟩
  have h : (capVertices k).comp (conLast α).toOrderHom = m.comp (capVertices l) :=
    OrderHom.ext _ _ (funext fun i ↦ by
      change capVertices k ((conLast α).toOrderHom i) = WithTop.map _ (capVertices l i)
      cases i using Fin.lastCases with
      | last => exact (congrArg _ (conLast_last α)).trans ((capVertices_last k).trans
          (congrArg (WithTop.map α.toOrderHom) (capVertices_last l)).symm)
      | cast i => exact (congrArg _ (conLast_castSucc α i)).trans ((capVertices_castSucc k _).trans
          (congrArg (WithTop.map α.toOrderHom) (capVertices_castSucc l i)).symm))
  have h' : m.monotone.functor ⋙ cap ht K = cap ht (pull K α.toOrderHom) := by
    refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b f ↦ ?_
    · cases a <;> rfl
    · cases b with
      | top => cases a <;> exact heq_of_eq (ht.hom_ext _ _)
      | coe b => cases a with
        | top => exact absurd (leOfHom f) (WithTop.not_top_le_coe b)
        | coe a => exact HEq.rfl
  exact (congrArg (along (cap ht K)) h).trans
    (congrArg (fun K' ↦ along K' (capVertices l)) h')

end OverStrings

section StringsExtra

variable {k : SimplexCategory}

/-- A string of simplices over a simplex, given by a compatible family of maps. -/
private abbrev over {n : ℕ} (κ : ComposableArrows SimplexCategory n)
    (h : ∀ i, κ.obj i ⟶ k) (w : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), κ.map f ≫ h j = h i) :
    ComposableArrows (Over k) n where
  obj i := Over.mk (h i)
  map f := Over.homMk (κ.map f) (w f)
  map_id i := Over.OverMorphism.ext (κ.map_id i)
  map_comp f g := Over.OverMorphism.ext (κ.map_comp f g)

private theorem over_congr {n : ℕ} (κ : ComposableArrows SimplexCategory n)
    {h h' : ∀ i, κ.obj i ⟶ k} {w : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), κ.map f ≫ h j = h i}
    {w' : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), κ.map f ≫ h' j = h' i} (e : h = h') :
    over κ h w = over κ h' w' := by
  subst e
  rfl

private theorem toOver_w {n : ℕ} (κ : ComposableArrows SimplexCategory n)
    (u : κ.obj (Fin.last n) ⟶ k) {i j : Fin (n + 1)} (f : i ⟶ j) :
    κ.map f ≫ κ.map (homOfLE (Fin.le_last j)) ≫ u = κ.map (homOfLE (Fin.le_last i)) ≫ u := by
  rw [← Category.assoc, ← κ.map_comp]
  rfl

/-- A string of simplices over a simplex, given by a map from the last object. -/
private abbrev toOver {n : ℕ} (κ : ComposableArrows SimplexCategory n)
    (u : κ.obj (Fin.last n) ⟶ k) : ComposableArrows (Over k) n :=
  over κ (fun i ↦ κ.map (homOfLE (Fin.le_last i)) ≫ u) (toOver_w κ u)

private theorem pull_toOver {l n : ℕ} (κ : ComposableArrows SimplexCategory n)
    (u : κ.obj (Fin.last n) ⟶ k) (α : Fin (l + 1) →o Fin (n + 1)) :
    pull (toOver κ u) α = toOver (pull κ α)
      (κ.map (homOfLE (Fin.le_last (α (Fin.last l)))) ≫ u) := by
  refine over_congr (pull κ α) (w := fun f ↦ toOver_w κ u (homOfLE (α.monotone (leOfHom f))))
    (w' := toOver_w (pull κ α) _) (funext fun i ↦ ?_)
  exact (toOver_w κ u (homOfLE (α.monotone (Fin.le_last i)))).symm

variable (F : CosimplicialObject (ModuleCat.{0} R))

/-- A function on strings and maps from their last object, on strings over a simplex. -/
private def onOver {n : ℕ} (g : (strings (coind F)).obj ⦋n⦌) (K : ComposableArrows (Over k) n) :
    F.obj k :=
  g (K ⋙ Over.forget k) k (K.obj (Fin.last n)).hom

private theorem onOver_map {l n : ℕ} (α : ⦋l⦌ ⟶ ⦋n⦌) (g : (strings (coind F)).obj ⦋l⦌)
    (K : ComposableArrows (Over k) n) :
    onOver F (((strings (coind F)).map α).hom g) K = onOver F g (pull K α.toOrderHom) :=
  congrArg (g (pull (K ⋙ Over.forget k) α.toOrderHom) k) (Over.w (K.map _))

private theorem onOver_toOver {n : ℕ} (g : (strings (coind F)).obj ⦋n⦌)
    (κ : ComposableArrows SimplexCategory n) (u : κ.obj (Fin.last n) ⟶ k) :
    onOver F g (toOver κ u) = g κ k u :=
  congrArg (g κ k) ((congrArg (· ≫ u) (κ.map_id _)).trans (Category.id_comp u))

private def stringsExtra : Extra (strings (coind F)) where
  h _ :=
    { toFun := fun g κ _ u ↦ onOver F g (append Over.mkIdTerminal (toOver κ u))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  nat α g := funext fun κ ↦ funext fun k ↦ funext fun u ↦ by
    refine (onOver_map F _ g _).trans ?_
    rw [pull_append, pull_toOver]
    rfl
  last n g := funext fun κ ↦ funext fun k ↦ funext fun u ↦ by
    refine (onOver_map F _ g _).trans ?_
    rw [pull_append_last]
    exact onOver_toOver F g κ u

private theorem extra_natural (n : ℕ) (φ : (coind F).obj ⦋n + 1⦌) :
    ((toStrings (coind F)).app _).hom ((coindExtra F).h n φ) =
      (stringsExtra F).h n (((toStrings (coind F)).app _).hom φ) := by
  refine funext fun κ ↦ funext fun k ↦ funext fun u ↦ congrArg (φ k) ?_
  have key (z : WithTop (Fin (n + 1))) (i : Fin (n + 2)) (hi : capVertices n i = z) :
      (lastVertices (n := ⦋n + 1⦌) (append Over.mkIdTerminal (toOver κ u) ⋙ Over.forget k) ≫
        ((append Over.mkIdTerminal (toOver κ u)).obj (Fin.last (n + 1))).hom).toOrderHom i =
      ((cap Over.mkIdTerminal (toOver κ u)).obj z).hom.toOrderHom (Fin.last _) := by
    subst hi
    exact congrArg (fun f ↦ f.toOrderHom (Fin.last _))
      (Over.w ((append Over.mkIdTerminal (toOver κ u)).map (homOfLE (Fin.le_last i))))
  refine hom_ext_last ((appLast_last _).trans ?_) fun i ↦ (appLast_castSucc _ i).trans ?_
  · exact (key ⊤ _ (capVertices_last n)).symm
  · exact (key i _ (capVertices_castSucc n i)).symm

private theorem lifts_coind (m : ℕ) : Lifts (toStrings (coind F)) m := by
  refine (coindExtra F).lifts (stringsExtra F) _ (extra_natural F) (fun y ↦ ?_) m
  let w : (coind F).obj ⦋0⦌ := fun k _ ↦ onOver F y (ComposableArrows.mk₀ (Over.mk (𝟙 k)))
  refine ⟨w, ?_, funext fun κ ↦ funext fun k ↦ funext fun u ↦ ?_⟩
  · have h : ((coind F).map (SimplexCategory.δ (0 : Fin 2))).hom w =
        ((coind F).map (SimplexCategory.δ (1 : Fin 2))).hom w := rfl
    rw [coface_apply, Fin.sum_univ_two, h]
    simp
  · refine Eq.trans ?_ (onOver_map F _ y _).symm
    exact congrArg (onOver F y) (ComposableArrows.ext₀
      (congrArg (cap Over.mkIdTerminal (toOver κ u)).obj (capVertices_last 0))).symm

private theorem toStrings_injective_zero (F : CosimplicialObject (ModuleCat.{0} R)) :
    Function.Injective ((toStrings F).app ⦋0⦌).hom := fun x y h ↦ by
  have h := congrFun h (ComposableArrows.mk₀ ⦋0⦌)
  have e : lastVertices (n := ⦋0⦌) (ComposableArrows.mk₀ ⦋0⦌) = 𝟙 ⦋0⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))
  exact (map_id' F _ e x).symm.trans (h.trans (map_id' F _ e y))

/-- The mapping cone of the map from normalized cochains to normalized functions on strings is
exact in nonnegative degrees. -/
private theorem lifts_toStrings (m : ℕ) (F : CosimplicialObject (ModuleCat.{0} R)) :
    Lifts (toStrings F) m := by
  induction m generalizing F with
  | zero =>
    refine lifts_zero (exactRow F) (exactRow F).strings _ (toStrings (coind F))
      (toStrings (coker F)) (toStrings_natural _) (toStrings_natural _) ?_ (lifts_coind F 0)
    exact toStrings_injective_zero _
  | succ m ih =>
    exact lifts_succ (exactRow F) (exactRow F).strings _ (toStrings (coind F))
      (toStrings (coker F)) (toStrings_natural _) (toStrings_natural _) m (ih _) (lifts_coind F _)

end StringsExtra

section Single

/-- A module in degree zero. -/
abbrev inZero (R : Type) [CommRing R] :
    ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0

/-- An element of a module, in a given degree of the complex concentrated in degree zero. -/
def zeroAt (M : ModuleCat.{0} R) (d : ℤ) : M →ₗ[R] ((inZero R).obj M).X d :=
  if h : d = 0 then
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M d h).inv.hom
  else 0

private theorem subsingleton_zero (M : ModuleCat.{0} R) {d : ℤ} (h : d ≠ 0) :
    Subsingleton (((inZero R).obj M).X d) :=
  ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ 0 M d h)

theorem zeroAt_zero (M : ModuleCat.{0} R) (x : M) : zeroAt M 0 x =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom x :=
  LinearMap.congr_fun (dite_eq_left rfl) x

private theorem zeroAt_bijective (M : ModuleCat.{0} R) : Function.Bijective (zeroAt M 0) := by
  have h : (zeroAt M 0 : M → _) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom :=
    funext (zeroAt_zero M)
  rw [h]
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv

/-- Degreewise naturality of the inclusion of a module in degree zero. -/
theorem zeroAt_natural {M N : ModuleCat.{0} R} (f : M ⟶ N) (d : ℤ) (x : M) :
    (((inZero R).map f).f d).hom (zeroAt M d x) = zeroAt N d (f.hom x) := by
  by_cases h : d = 0
  · subst h
    rw [zeroAt_zero, zeroAt_zero, HomologicalComplex.single_map_f_self]
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv.hom (f.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom x))) = _
    congr 2
  · exact (subsingleton_zero N h).elim _ _

variable {J : Type} [Category.{0} J] (G : J ⥤ ModuleCat.{0} R)

/-- A diagram of modules in degree zero, as a coherent system. -/
abbrev zeroSystem : System R J := System.ofFunctor (G ⋙ inZero R)

private theorem transport_injective {k : ℕ} (κ : ComposableArrows J k) {a b : Fin (k + 1)}
    (e : a = b) (h : a ≤ b) : Function.Injective (G.map (κ.map (homOfLE h))).hom := by
  subst e
  have h' : G.map (κ.map (homOfLE h)) = 𝟙 _ :=
    (congrArg G.map (κ.map_id a)).trans (G.map_id _)
  rw [h']
  exact Function.injective_id

private theorem degenerate {m k : ℕ} {g : (strings G).obj ⦋m⦌}
    (hg : g ∈ cosimplicialNormSubmodule (strings G) m) (κ : ComposableArrows J k)
    (α : Fin (m + 1) →o Fin (k + 1)) (hα : ¬ Function.Injective α) : g (pull κ α) = 0 := by
  cases m with
  | zero => exact absurd (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b) hα
  | succ m =>
    obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), α i.castSucc = α i.succ := by
      by_contra h
      push Not at h
      exact hα (Fin.strictMono_iff_lt_succ.2 fun i ↦
        lt_of_le_of_ne (α.monotone i.castSucc_lt_succ.le) (h i)).injective
    obtain ⟨β, hβ⟩ := SimplexCategory.eq_σ_comp_of_not_injective'
      (Δ' := ⦋k⦌) (SimplexCategory.Hom.mk α) i hi
    have h := congrFun ((mem_cosimplicialNormSubmodule_succ _ m g).1 hg i) (pull κ β.toOrderHom)
    have e : α = β.toOrderHom.comp (SimplexCategory.σ i).toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom hβ
    rw [e]
    exact transport_injective G κ (congrArg β.toOrderHom (Fin.predAbove_right_last (i := i)))
      (β.toOrderHom.monotone (Fin.le_last _)) (h.trans (map_zero _).symm)

/-- The function on strings of all lengths which extends one on strings of a fixed length. -/
private def spreadLength {m : ℕ} (g : (strings G).obj ⦋m⦌) (n : ℕ) (κ : ComposableArrows J n) :
    G.obj (κ.obj (Fin.last n)) :=
  if h : m = n then (h ▸ (g : ∀ κ : ComposableArrows J m, G.obj (κ.obj (Fin.last m))) :
    ∀ κ : ComposableArrows J n, G.obj (κ.obj (Fin.last n))) κ else 0

private theorem spreadLength_self {m : ℕ} (g : (strings G).obj ⦋m⦌) (κ : ComposableArrows J m) :
    spreadLength G g m κ = g κ := dite_eq_left rfl

private theorem spreadLength_ne {m n : ℕ} (g : (strings G).obj ⦋m⦌) (κ : ComposableArrows J n)
    (h : m ≠ n) : spreadLength G g n κ = 0 := dite_eq_right h

/-- The family of a normalized function on strings, before the proof of compatibility. -/
private def values {m : ℕ} (g : (strings G).obj ⦋m⦌) (n : ℕ) (κ : ComposableArrows J n) :
    (((zeroSystem G).A (κ.obj (Fin.last n))).X (m - n)) :=
  (m : ℤ).negOnePow • zeroAt (G.obj (κ.obj (Fin.last n))) (m - n) (spreadLength G g n κ)

private theorem values_degenerate {m : ℕ} {g : (strings G).obj ⦋m⦌}
    (hg : g ∈ cosimplicialNormSubmodule (strings G) m) (l : ℕ) {k : ℕ}
    (κ : ComposableArrows J k) (α : Fin (l + 1) →o Fin (k + 1)) (hα : ¬ Function.Injective α) :
    values G g l (pull κ α) = 0 := by
  have h : spreadLength G g l (pull κ α) = 0 := by
    by_cases h : m = l
    · subst h
      exact (spreadLength_self G g _).trans (degenerate G hg κ α hα)
    · exact spreadLength_ne G g _ h
  rw [values, h, map_zero, smul_zero]
  rfl

/-- The total family of a normalized function on strings. -/
private def ofStrings (m : ℕ) (g : cosimplicialNormSubmodule (strings G) m) :
    (zeroSystem G).total m :=
  ⟨(zeroSystem G).build m (values G g.val),
    (zeroSystem G).build_mem m _ fun l _ κ α hα ↦ values_degenerate G g.property l κ α hα⟩

private theorem ofStrings_last {m : ℕ} (g : cosimplicialNormSubmodule (strings G) m) (n : ℕ)
    (κ : ComposableArrows J n) : (ofStrings G m g).val n κ (Fin.last n) (Iio (Fin.last n)) (m - n) =
      (m : ℤ).negOnePow • zeroAt (G.obj (κ.obj (Fin.last n))) (m - n)
        (spreadLength G g.val n κ) :=
  (zeroSystem G).build_last m _ n κ

private theorem unit_smul_self {M : Type} [AddCommGroup M] (ε : ℤˣ) (x : M) : ε • ε • x = x := by
  rw [smul_smul, Int.units_mul_self, one_smul]

private theorem unit_smul_comm {M : Type} [AddCommGroup M] [Module R M] (ε : ℤˣ) (r : R)
    (x : M) : ε • r • x = r • ε • x := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul, smul_neg]

private theorem unit_smul_zero {M : Type} [AddCommGroup M] (ε : ℤˣ) {x : M} (h : x = 0) :
    ε • x = 0 := by
  rw [h, smul_zero]

private theorem hom_zero {M N : ModuleCat.{0} R} (f : M ⟶ N) {x : M} (h : x = 0) :
    f.hom x = 0 := by
  rw [h, map_zero]

private theorem negOnePow_smul {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    (-1 : ℤ) ^ n • x = (n : ℤ).negOnePow • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ, Int.negOnePow_succ, mul_neg_one, neg_smul, ih, Units.neg_smul]

private theorem alternating {M : Type} [AddCommGroup M] (m : ℕ) (y : Fin (m + 2) → M)
    (z : M) (hz : z = 0) :
    ((m : ℤ) + 1).negOnePow • (z - ∑ i : Fin (m + 1), ((m : ℤ) + 1 - i.val).negOnePow •
      ((m : ℤ).negOnePow • y i.castSucc -
        if i = Fin.last m then (m : ℤ).negOnePow • y (Fin.last (m + 1)) else 0)) =
      ((m : ℤ) + 1).negOnePow • ∑ i, (-1 : ℤ) ^ i.val • y i := by
  subst hz
  congr 1
  have h (i : Fin (m + 1)) : ((m : ℤ) + 1 - i.val).negOnePow * (m : ℤ).negOnePow =
      -(i.val : ℤ).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
    exact ⟨m - i.val, by ring⟩
  rw [Fin.sum_univ_castSucc (fun i ↦ (-1 : ℤ) ^ i.val • y i), zero_sub]
  simp only [smul_sub, sum_sub_distrib, smul_smul, h, smul_ite, smul_zero, sum_ite_eq',
    mem_univ, ite_true, Units.neg_smul, sum_neg_distrib, negOnePow_smul, Fin.val_castSucc,
    Fin.val_last]
  push_cast
  rw [Int.negOnePow_succ, Units.neg_smul]
  abel

/-- A total cochain for a diagram in degree zero is detected by strings of its degree. -/
theorem zero_ext {m : ℕ} {a b : (zeroSystem G).total m}
    (h : ∀ κ : ComposableArrows J m, a.val m κ (Fin.last m) (Iio (Fin.last m)) 0 =
      b.val m κ (Fin.last m) (Iio (Fin.last m)) 0) : a = b := by
  refine (zeroSystem G).total_ext_last fun k κ ↦ ?_
  by_cases hk : k = m
  · subst hk
    obtain ⟨d, hd⟩ : ∃ d : ℤ, (k : ℤ) - k = d := ⟨_, rfl⟩
    rw [hd]
    obtain rfl : d = 0 := by omega
    exact h κ
  · exact (subsingleton_zero _ (by omega)).elim _ _

private theorem strictAct_zeroAt {k : ℕ} (κ : ComposableArrows J k) {i j : Fin (k + 1)}
    (hij : i ≤ j) {p : ℤ} (hp : p = 0) (ε : ℤˣ) (x : G.obj (κ.obj i)) :
    strictAct (G ⋙ inZero R) κ i j ∅ p 0 (ε • zeroAt _ p x) =
      ε • zeroAt _ 0 ((G.map (κ.map (homOfLE hij))).hom x) := by
  subst hp
  rw [strictAct_empty _ κ hij, map_zsmul_unit]
  exact congrArg _ (zeroAt_natural _ 0 x)

private theorem ofStrings_val {m : ℕ} (g : cosimplicialNormSubmodule (strings G) m) {k : ℕ}
    (κ : ComposableArrows J k) (e : Fin (m + 1) →o Fin (k + 1)) (he : StrictMono e)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (hj : e (Fin.last m) = j)
    (hS : (Iio (Fin.last m)).image e = S) :
    (ofStrings G m g).val k κ j S 0 = (m : ℤ).negOnePow •
      zeroAt _ 0 ((G.map (κ.map (homOfLE hj.le))).hom (g.val (pull κ e))) := by
  refine (System.build_eq (values G g.val) κ e he j S 0 hj hS (zero_add _)).trans ?_
  rw [values, spreadLength_self]
  exact strictAct_zeroAt G κ hj.le (sub_self _) _ _

private theorem ofStrings_top {m : ℕ} (g : cosimplicialNormSubmodule (strings G) m)
    (κ : ComposableArrows J m) : (ofStrings G m g).val m κ (Fin.last m) (Iio (Fin.last m)) 0 =
      (m : ℤ).negOnePow • zeroAt _ 0 (g.val κ) := by
  refine (ofStrings_val G g κ OrderHom.id strictMono_id _ _ rfl image_id).trans ?_
  congr 2
  exact ConcreteCategory.congr_hom ((congrArg G.map (κ.map_id _)).trans (G.map_id _)) _

private theorem ofStrings_injective (m : ℕ) : Function.Injective (ofStrings G m) := fun a b h ↦ by
  refine Subtype.ext (funext fun κ ↦ (zeroAt_bijective _).injective ?_)
  have h := congrArg (fun c : (zeroSystem G).total m ↦
    c.val m κ (Fin.last m) (Iio (Fin.last m)) 0) h
  exact MulAction.injective _ ((ofStrings_top G a κ).symm.trans (h.trans (ofStrings_top G b κ)))

private theorem ofStrings_surjective (m : ℕ) : Function.Surjective (ofStrings G m) := fun c ↦ by
  choose g hg using fun κ : ComposableArrows J m ↦ (zeroAt_bijective (G.obj (κ.obj (Fin.last m)))).2
    ((m : ℤ).negOnePow • c.val m κ (Fin.last m) (Iio (Fin.last m)) 0)
  have h : (g : (strings G).obj ⦋m⦌) ∈ cosimplicialNormSubmodule (strings G) m := by
    cases m with
    | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule R ((strings G).obj ⦋0⦌)))
    | succ m =>
      refine (mem_cosimplicialNormSubmodule_succ _ m _).2 fun i ↦ funext fun κ ↦ ?_
      have hz : g (pull κ (SimplexCategory.σ i).toOrderHom) = 0 := by
        refine (zeroAt_bijective _).injective ((hg _).trans ?_)
        have hn := (c.property.natural κ (SimplexCategory.σ i).toOrderHom (Fin.last _) _ 0
          subset_rfl).trans (ite_eq_right (mt keepsTo_last fun h ↦
            (Fin.castSucc_lt_succ (i := i)).ne (h ((Fin.predAbove_castSucc_self i).trans
              (Fin.predAbove_succ_self i).symm))))
        exact (unit_smul_zero _ hn).trans (map_zero _).symm
      exact hom_zero (G.map _) hz
  refine ⟨⟨g, h⟩, zero_ext G fun κ ↦ (ofStrings_top G _ κ).trans ?_⟩
  change (m : ℤ).negOnePow • zeroAt _ 0 (g κ) = _
  rw [hg κ]
  exact unit_smul_self _ _

private theorem ofStrings_coface (m : ℕ) (g : cosimplicialNormSubmodule (strings G) m) :
    (zeroSystem G).diffHom m (ofStrings G m g) =
      ofStrings G (m + 1) ⟨cosimplicialCofaceSum (strings G) m g.val,
        cofaceSum_mem _ m g.val g.property⟩ := by
  refine zero_ext G (m := m + 1) fun κ ↦ Eq.trans ?_ (ofStrings_top G _ κ).symm
  refine ((zeroSystem G).diff_apply m _ κ (Fin.last (m + 1)) (Iio (Fin.last (m + 1))) 0 subset_rfl
    (by rw [Fin.card_Iio, Fin.val_last]; push_cast; ring)).trans ?_
  let S : Finset (Fin (m + 2)) := Iio (Fin.last (m + 1))
  have hS : S = univ.map Fin.castSuccEmb := Fin.Iio_last_eq_map
  have hl (i : Fin (m + 1)) : (SimplexCategory.δ i.castSucc).toOrderHom (Fin.last m) =
      Fin.last (m + 1) := (Fin.succAbove_of_le_castSucc _ _
    (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))).trans (Fin.succ_last _)
  let y (i : Fin (m + 2)) : ((zeroSystem G).A (κ.obj (Fin.last (m + 1)))).X 0 :=
    zeroAt (G.obj (κ.obj (Fin.last (m + 1)))) 0
      ((G.map (κ.map (homOfLE (Fin.le_last ((SimplexCategory.δ i).toOrderHom (Fin.last _)))))).hom
        (g.val (pull κ (SimplexCategory.δ i).toOrderHom)))
  have h₁ (i : Fin (m + 1)) : (ofStrings G m g).val (m + 1) κ (Fin.last (m + 1))
      (S.erase i.castSucc) 0 = (m : ℤ).negOnePow • y i.castSucc := by
    refine ofStrings_val G g κ (SimplexCategory.δ i.castSucc).toOrderHom
      (Fin.strictMono_succAbove _) _ _ (hl i) ?_
    have hm := Fin.strictMono_succAbove i.castSucc
    ext s
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
      exact mem_erase.2 ⟨Fin.succAbove_ne _ _, mem_Iio.2 ((hm (mem_Iio.1 ha)).trans_eq (hl i))⟩
    · intro hs
      obtain ⟨hs, hs'⟩ := mem_erase.1 hs
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hs
      exact mem_image.2 ⟨a, mem_Iio.2 (hm.lt_iff_lt.1 ((mem_Iio.1 hs').trans_eq (hl i).symm)), rfl⟩
  have h₂ (i : Fin (m + 1)) : (zeroSystem G).act κ i.castSucc (Fin.last (m + 1))
      {s ∈ S | i.castSucc < s} (m - #{s ∈ S | s < i.castSucc}) 0
        ((ofStrings G m g).val (m + 1) κ i.castSucc {s ∈ S | s < i.castSucc}
          (m - #{s ∈ S | s < i.castSucc})) =
      if i = Fin.last m then (m : ℤ).negOnePow • y (Fin.last (m + 1)) else 0 := by
    split_ifs with hi
    · subst hi
      have e₁ : {s ∈ S | (Fin.last m).castSucc < s} = ∅ := filter_eq_empty_iff.2 fun s hs h ↦ by
        have h₁ := Fin.lt_def.1 (mem_Iio.1 hs)
        have h₂ := Fin.lt_def.1 h
        rw [Fin.val_last] at h₁
        rw [Fin.val_castSucc, Fin.val_last] at h₂
        omega
      have ht : (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom (Fin.last m) =
          (Fin.last m).castSucc := Fin.succAbove_last_apply _
      have e₂ : (Iio (Fin.last m)).image (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom =
          {s ∈ S | s < (Fin.last m).castSucc} := by
        ext s
        constructor
        · intro hs
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
          have h : (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom a = a.castSucc :=
            Fin.succAbove_last_apply _
          rw [h]
          exact mem_filter.2 ⟨mem_Iio.2 (Fin.castSucc_lt_last a),
            Fin.castSucc_lt_castSucc_iff.2 (mem_Iio.1 ha)⟩
        · intro hs
          obtain ⟨hs, hs'⟩ := mem_filter.1 hs
          obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (mem_Iio.1 hs).ne
          exact mem_image.2 ⟨a, mem_Iio.2 (Fin.castSucc_lt_castSucc_iff.1 hs'),
            Fin.succAbove_last_apply _⟩
      have e₃ : (m : ℤ) - #{s ∈ S | s < (Fin.last m).castSucc} = 0 := by
        have hc : #((Iio (Fin.last m)).image
            (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom) = m :=
          (card_image_of_injective _ (Fin.strictMono_succAbove (Fin.last (m + 1))).injective).trans
            (Fin.card_Iio _)
        rw [← e₂, hc, sub_self]
      rw [e₁, e₃]
      refine (congrArg ((zeroSystem G).act κ _ _ ∅ 0 0) (ofStrings_val G g κ _
        (Fin.strictMono_succAbove (Fin.last (m + 1))) _ _ ht e₂)).trans
        ((strictAct_zeroAt G κ (Fin.le_last _) rfl _ _).trans ?_)
      refine congrArg (fun z ↦ (m : ℤ).negOnePow • zeroAt _ 0 z) ?_
      refine (ConcreteCategory.congr_hom (G.map_comp _ _) _).symm.trans ?_
      rw [← κ.map_comp]
      rfl
    · refine LinearMap.congr_fun (strictAct_of_ne (G ⋙ inZero R) κ _ _ (ne_empty_of_mem
        (a := (Fin.last m).castSucc) (mem_filter.2 ⟨?_, ?_⟩)) _ _) _
      · exact mem_Iio.2 (Fin.castSucc_lt_last _)
      · exact Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last i) hi)
  have h₃ (i : Fin (m + 1)) : sg S i.castSucc = ((m : ℤ) + 1 - i.val).negOnePow := by
    have h : {s ∈ S | i.castSucc ≤ s} = Ico i.castSucc (Fin.last (m + 1)) := by
      ext s
      simp only [S, mem_filter, mem_Iio, mem_Ico]
      exact and_comm
    rw [sg, h, Fin.card_Ico, Fin.val_last, Fin.val_castSucc, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have h₄ : (#S : ℤ) = m + 1 := by
    rw [Fin.card_Iio, Fin.val_last]
    push_cast
    rfl
  have h₅ : zeroAt (G.obj (κ.obj (Fin.last (m + 1)))) 0
      (cosimplicialCofaceSum (strings G) m g.val κ) = ∑ i, (-1 : ℤ) ^ i.val • y i := by
    rw [coface_apply]
    refine (congrArg _ (Finset.sum_apply κ univ _)).trans ((map_sum _ _ _).trans
      (sum_congr rfl fun i _ ↦ ?_))
    exact map_zsmul _ _ _
  refine Eq.trans ?_ ((alternating m y _ rfl).trans (congrArg _ h₅.symm))
  rw [System.diffAt]
  change (#S : ℤ).negOnePow • (_ - ∑ t ∈ S, _) = _
  rw [h₄]
  refine congrArg (_ • ·) (congrArg (_ - ·) ?_)
  refine (sum_congr hS fun _ _ ↦ rfl).trans ((sum_map _ _ _).trans
    (sum_congr rfl fun i _ ↦ ?_))
  exact congrArg₂ (· • ·) (h₃ i) (congrArg₂ (· - ·) (h₁ i) (h₂ i))

/-- Normalized functions on strings are the total complex of a diagram of modules, in each
degree `m`. The value at a string of length `m` is multiplied by the sign of `m`. -/
def stringsTotal (m : ℕ) :
    cosimplicialNormSubmodule (strings G) m ≃ₗ[R] (zeroSystem G).total m :=
  LinearEquiv.ofBijective
    { toFun := ofStrings G m
      map_add' a b := zero_ext G fun κ ↦ (ofStrings_top G (a + b) κ).trans (by
        refine Eq.trans ?_ (congrArg₂ (· + ·) (ofStrings_top G a κ) (ofStrings_top G b κ)).symm
        exact (congrArg _ (map_add (zeroAt _ 0) (a.val κ) (b.val κ))).trans (smul_add _ _ _))
      map_smul' r a := zero_ext G fun κ ↦ (ofStrings_top G (r • a) κ).trans (by
        refine Eq.trans ?_ (congrArg (r • ·) (ofStrings_top G a κ)).symm
        exact (congrArg _ (map_smul (zeroAt _ 0) r (a.val κ))).trans (unit_smul_comm _ _ _)) }
    ⟨ofStrings_injective G m, ofStrings_surjective G m⟩

theorem stringsTotal_apply (m : ℕ) (g : cosimplicialNormSubmodule (strings G) m)
    (κ : ComposableArrows J m) :
    (stringsTotal G m g).val m κ (Fin.last m) (Iio (Fin.last m)) 0 =
      (m : ℤ).negOnePow • zeroAt (G.obj (κ.obj (Fin.last m))) 0 (g.val κ) :=
  ofStrings_top G g κ

theorem diffHom_stringsTotal (m : ℕ) (g : cosimplicialNormSubmodule (strings G) m) :
    (zeroSystem G).diffHom m (stringsTotal G m g) =
      stringsTotal G (m + 1) ⟨cosimplicialCofaceSum (strings G) m g.val,
        cofaceSum_mem _ m g.val g.property⟩ :=
  ofStrings_coface G m g

private theorem total_eq_zero {m : ℤ} (hm : m < 0) (c : (zeroSystem G).total m) : c = 0 :=
  (zeroSystem G).total_ext_last fun k _ ↦
    (subsingleton_zero _ (by omega : m - (k : ℤ) ≠ 0)).elim _ _

end Single

section Normalized

variable (F : CosimplicialObject (ModuleCat.{0} R))

/-- Normalized cochains of a cosimplicial module, in nonnegative degrees. -/
@[expose] def moduleNormalization : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (cosimplicialNormSubmodule F n))
    (fun n ↦ ModuleCat.ofHom ((cosimplicialCofaceSum F n).restrict (cofaceSum_mem F n)))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (cofaceSum_cofaceSum F n x.val)))

theorem moduleNormalization_d (n : ℕ) : (moduleNormalization F).d n (n + 1) =
    ModuleCat.ofHom ((cosimplicialCofaceSum F n).restrict (cofaceSum_mem F n)) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of R (cosimplicialNormSubmodule F n))
    (fun n ↦ ModuleCat.ofHom ((cosimplicialCofaceSum F n).restrict (cofaceSum_mem F n))) n

/-- Normalized cochains of a cosimplicial module, extended by zero to all integers. -/
@[expose] def moduleTotalization : CochainComplex (ModuleCat.{0} R) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} R)).obj (moduleNormalization F)

/-- A normalized cochain as an element of the complex extended by zero. -/
@[expose] def moduleCochain (n : ℕ) :
    cosimplicialNormSubmodule F n ≃ₗ[R] (moduleTotalization F).X n :=
  ((moduleNormalization F).extendXIso ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n)).symm.toLinearEquiv

theorem moduleCochain_d (n : ℕ) (x : cosimplicialNormSubmodule F n) :
    ((moduleTotalization F).d n (↑(n + 1 : ℕ) : ℤ)).hom (moduleCochain F n x) =
      moduleCochain F (n + 1) ⟨cosimplicialCofaceSum F n x.val,
        cofaceSum_mem F n x.val x.property⟩ := by
  have h := HomologicalComplex.extend_d_eq (moduleNormalization F) ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n) (ComplexShape.embeddingUpNat_f (n + 1))
  rw [moduleNormalization_d, ← Iso.inv_comp_eq] at h
  exact ConcreteCategory.congr_hom h x

/-- Extension by zero gives a zero module in every negative degree. -/
theorem moduleTotalization_subsingleton (n : ℕ) :
    Subsingleton ((moduleTotalization F).X (Int.negSucc n)) :=
  ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_extend_X _ _ _ fun i h ↦ by
    have h := (ComplexShape.embeddingUpNat_f i).symm.trans h
    omega)

/-- Restriction of a normalized cochain to the last vertices of strings. -/
private def restrictStrings (n : ℕ) :
    cosimplicialNormSubmodule F n →ₗ[R] cosimplicialNormSubmodule (strings F) n :=
  ((toStrings F).app ⦋n⦌).hom.restrict (normMap_mem (toStrings F) n)

/-- The components of the comparison map. -/
private def toLimAt : (m : ℤ) → (moduleTotalization F).X m →ₗ[R] (zeroSystem F).total m
  | Int.ofNat n => (stringsTotal F n).toLinearMap ∘ₗ restrictStrings F n ∘ₗ
      (moduleCochain F n).symm.toLinearMap
  | Int.negSucc _ => 0

private theorem toLimAt_cochain (n : ℕ) (x : cosimplicialNormSubmodule F n) :
    toLimAt F n (moduleCochain F n x) = stringsTotal F n (restrictStrings F n x) :=
  congrArg (fun z ↦ stringsTotal F n (restrictStrings F n z))
    ((moduleCochain F n).symm_apply_apply x)

private theorem toLimAt_d (m : ℤ) (x : (moduleTotalization F).X m) :
    (zeroSystem F).diffHom m (toLimAt F m x) =
      toLimAt F (m + 1) (((moduleTotalization F).d m (m + 1)).hom x) := by
  cases m with
  | ofNat n =>
    obtain ⟨x, rfl⟩ := (moduleCochain F n).surjective x
    refine (congrArg _ (toLimAt_cochain F n x)).trans ((diffHom_stringsTotal F n _).trans ?_)
    refine Eq.trans ?_ (congrArg (toLimAt F (n + 1 : ℕ)) (moduleCochain_d F n x)).symm
    refine Eq.trans ?_ (toLimAt_cochain F (n + 1) _).symm
    exact congrArg (stringsTotal F (n + 1)) (Subtype.ext (normMap_cofaceSum (toStrings F) n _).symm)
  | negSucc n =>
    rw [(moduleTotalization_subsingleton F n).elim x 0, map_zero, map_zero, map_zero, map_zero]

/-- Paper: Complete, I.1.6.4.3, p. 46. The map from the normalized cochains of a cosimplicial
module to the total complex of its diagram on the simplex category. A cochain `c` of degree `n`
goes to the family whose value at a string `κ` of length `n` is the image of `c` under the map of
last vertices, with the sign of `n`. -/
def normalizedToLim : moduleTotalization F ⟶ (System.ofFunctor (F ⋙ inZero R)).lim where
  f m := ModuleCat.ofHom (toLimAt F m)
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    rw [System.lim_d]
    ext x
    exact toLimAt_d F m x

theorem normalizedToLim_f (n : ℕ) (x : cosimplicialNormSubmodule F n) :
    ((normalizedToLim F).f n).hom (moduleCochain F n x) = stringsTotal F n
      ⟨((toStrings F).app ⦋n⦌).hom x.val, normMap_mem (toStrings F) n x.val x.property⟩ :=
  toLimAt_cochain F n x

/-- The value of the comparison map at a string of length equal to the degree. -/
theorem normalizedToLim_apply (n : ℕ) (x : cosimplicialNormSubmodule F n)
    (κ : ComposableArrows SimplexCategory n) :
    (show (zeroSystem F).total n from ((normalizedToLim F).f n).hom (moduleCochain F n x)).val n κ
        (Fin.last n) (Iio (Fin.last n)) 0 =
      (n : ℤ).negOnePow • zeroAt (F.obj (κ.obj (Fin.last n))) 0
        ((F.map (lastVertices (n := ⦋n⦌) κ)).hom x.val) :=
  (congrArg (fun c : (zeroSystem F).total n ↦ c.val n κ (Fin.last n) (Iio (Fin.last n)) 0)
    (normalizedToLim_f F n x)).trans (stringsTotal_apply F n _ κ)

/-- Paper: Complete, I.1.6.4.3, p. 46. Normalized cochains compute the total complex of a
cosimplicial module. -/
theorem quasiIso_normalizedToLim : QuasiIso (normalizedToLim F) := by
  refine (quasiIso_iff_exists _).2 fun m x y hx hy ↦ ?_
  change (zeroSystem F).total m at y
  rw [System.lim_d] at hy
  change toLimAt F (m + 1) x = (zeroSystem F).diffHom m y at hy
  match m, x, y, hx, hy with
  | Int.ofNat m, x, y, hx, hy =>
    obtain ⟨x, rfl⟩ := (moduleCochain F (m + 1)).surjective x
    obtain ⟨y, rfl⟩ := (stringsTotal F m).surjective y
    have hx := (moduleCochain F (m + 1 + 1)).injective
      ((moduleCochain_d F (m + 1) x).symm.trans (hx.trans (map_zero _).symm))
    have hy := (stringsTotal F (m + 1)).injective
      ((toLimAt_cochain F (m + 1) x).symm.trans (hy.trans (diffHom_stringsTotal F m y)))
    obtain ⟨x', hx', h₁, b, hb, h₂⟩ := lifts_toStrings m F x.val x.property y.val y.property
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
    have h₃ : ((moduleTotalization F).d m (m + 1 : ℕ)).hom (moduleCochain F m ⟨x', hx'⟩) =
        moduleCochain F (m + 1) x :=
      (moduleCochain_d F m _).trans (congrArg _ (Subtype.ext h₁))
    have h₄ : toLimAt F m (moduleCochain F m ⟨x', hx'⟩) =
        stringsTotal F m y + stringsTotal F m ⟨b, hb.mem⟩ :=
      (toLimAt_cochain F m _).trans ((congrArg _ (Subtype.ext h₂)).trans
        (map_add (stringsTotal F m) y ⟨b, hb.mem⟩))
    suffices h : ∃ y' : (zeroSystem F).lim.X ((m : ℤ) - 1),
        ((zeroSystem F).lim.d (m - 1) m).hom y' = stringsTotal F m ⟨b, hb.mem⟩ by
      obtain ⟨y', hy'⟩ := h
      exact ⟨_, y', h₃, h₄.trans (congrArg _ hy'.symm)⟩
    cases m with
    | zero =>
      refine ⟨0, (map_zero _).trans ((congrArg _ (Subtype.ext ?_)).trans (map_zero _)).symm⟩
      exact hb
    | succ m =>
      obtain ⟨z, hz, rfl⟩ := hb
      obtain ⟨l, hl⟩ : ∃ l : ℤ, ((m + 1 : ℕ) : ℤ) - 1 = l := ⟨_, rfl⟩
      rw [hl]
      obtain rfl : l = m := by omega
      refine ⟨stringsTotal F m ⟨z, hz⟩, ?_⟩
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((zeroSystem F).lim_d m)) _).trans
        (diffHom_stringsTotal F m ⟨z, hz⟩)
  | Int.negSucc 0, x, y, hx, hy =>
    obtain ⟨x, rfl⟩ := (moduleCochain F 0).surjective x
    obtain rfl := total_eq_zero F (by omega) y
    have h := (stringsTotal F 0).injective ((toLimAt_cochain F 0 x).symm.trans
      ((hy.trans (map_zero _)).trans (map_zero _).symm))
    have h : x = 0 := Subtype.ext (toStrings_injective_zero F
      ((congrArg Subtype.val h).trans (map_zero _).symm))
    refine ⟨0, 0, ?_, ?_⟩
    · rw [h, map_zero, map_zero]
    · exact (total_eq_zero F (by omega) _).trans (total_eq_zero F (by omega) _).symm
  | Int.negSucc (n + 1), x, y, hx, hy =>
    refine ⟨0, 0, (moduleTotalization_subsingleton F n).elim _ _, ?_⟩
    exact (total_eq_zero F (by omega) _).trans (total_eq_zero F (by omega) _).symm

/-- The evaluation of the comparison map at `⦋0⦌` is the projection to cochains of degree zero. -/
theorem normalizedToLim_evalAt_zero (x : cosimplicialNormSubmodule F 0) :
    ((normalizedToLim F ≫ (System.ofFunctor (F ⋙ inZero R)).evalAt ⦋0⦌).f 0).hom
        (moduleCochain F 0 x) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj ⦋0⦌)).inv.hom x.val := by
  have e : lastVertices (n := ⦋0⦌) (ComposableArrows.mk₀ ⦋0⦌) = 𝟙 ⦋0⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))
  refine (normalizedToLim_apply F 0 x (ComposableArrows.mk₀ ⦋0⦌)).trans ?_
  refine (one_smul ℤˣ _).trans ((zeroAt_zero _ _).trans ?_)
  exact congrArg _ (map_id' F _ e x.val)

/-- The normalized totalization of a cosimplicial algebra is the one of its underlying
cosimplicial module. -/
theorem moduleTotalization_modules (A : CosimplicialObject (CommAlgCat.{0} R)) :
    moduleTotalization (modules A) = (totalization R).obj A := rfl

/-- Paper: Complete, I.1.6.4.3, p. 46. The comparison map for a cosimplicial algebra. -/
@[expose] def algebraToLim (A : CosimplicialObject (CommAlgCat.{0} R)) :
    (totalization R).obj A ⟶ (System.ofFunctor (modules A ⋙ inZero R)).lim :=
  normalizedToLim (modules A)

theorem quasiIso_algebraToLim (A : CosimplicialObject (CommAlgCat.{0} R)) :
    QuasiIso (algebraToLim A) :=
  quasiIso_normalizedToLim (modules A)

end Normalized

end Masullo.Complete.EInfinity.Holim
