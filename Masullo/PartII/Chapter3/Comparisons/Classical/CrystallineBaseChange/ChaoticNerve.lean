module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Stacks, Tag 07JM, for diagrams of modules: in a small category with a weakly initial object
and its finite coproducts, the alternating complex of the coproducts resolves the limit of an
injective diagram. -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology

universe u

namespace Masullo.ADIV.PrimeComparison.ChaoticNerve

variable {C : Type (u + 1)} [SmallCategory C] {R : Type (u + 1)} [CommRing R]

/-- The vertex i of the simplex n. -/
@[expose] def vertex (n : SimplexCategory) (i : Fin (n.len + 1)) : ⦋0⦌ ⟶ n :=
  SimplexCategory.const ⦋0⦌ n i

/-- F(n) is the coproduct of n+1 copies of the weakly initial object F(0). -/
structure IsNerve (F : SimplexCategory ⥤ C) : Prop where
  weak (c : C) : Nonempty (F.obj ⦋0⦌ ⟶ c)
  glue (n : SimplexCategory) (c : C) (v : Fin (n.len + 1) → (F.obj ⦋0⦌ ⟶ c)) :
    ∃! g : F.obj n ⟶ c, ∀ i, F.map (vertex n i) ≫ g = v i

theorem vertex_comp {m n : SimplexCategory} (θ : m ⟶ n) (i : Fin (m.len + 1)) :
    vertex m i ≫ θ = vertex n (θ.toOrderHom i) := by
  ext j : 3
  rfl

theorem vertex_zero : vertex ⦋0⦌ 0 = 𝟙 _ := by
  ext j : 3
  exact Subsingleton.elim (α := Fin 1) _ _

variable {F : SimplexCategory ⥤ C}

namespace IsNerve

theorem hom_ext (hF : IsNerve F) {n : SimplexCategory} {c : C} {f g : F.obj n ⟶ c}
    (h : ∀ i, F.map (vertex n i) ≫ f = F.map (vertex n i) ≫ g) : f = g :=
  (hF.glue n c fun i => F.map (vertex n i) ≫ g).unique h fun _ => rfl

/-- Add one vertex in front. -/
theorem exists_cons (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n⦌ ⟶ c) :
    ∃ g : F.obj ⦋n + 1⦌ ⟶ c, F.map (vertex ⦋n + 1⦌ (0 : Fin (n + 2))) ≫ g = s ∧
      ∀ i : Fin (n + 1), F.map (vertex ⦋n + 1⦌ i.succ) ≫ g = F.map (vertex ⦋n⦌ i) ≫ f := by
  obtain ⟨g, hg, -⟩ := hF.glue ⦋n + 1⦌ c
    (Fin.cons (α := fun _ : Fin (n + 2) => F.obj ⦋0⦌ ⟶ c) s fun i => F.map (vertex ⦋n⦌ i) ≫ f)
  exact ⟨g, (hg (0 : Fin (n + 2))).trans (Fin.cons_zero _ _),
    fun i => (hg i.succ).trans (Fin.cons_succ _ _ i)⟩

def cons (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n⦌ ⟶ c) : F.obj ⦋n + 1⦌ ⟶ c :=
  (hF.exists_cons s f).choose

theorem cons_zero (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n⦌ ⟶ c) :
    F.map (vertex ⦋n + 1⦌ (0 : Fin (n + 2))) ≫ hF.cons s f = s :=
  (hF.exists_cons s f).choose_spec.1

theorem cons_succ (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n⦌ ⟶ c) (i : Fin (n + 1)) :
    F.map (vertex ⦋n + 1⦌ i.succ) ≫ hF.cons s f = F.map (vertex ⦋n⦌ i) ≫ f :=
  (hF.exists_cons s f).choose_spec.2 i

theorem vertex_face {n : ℕ} {c : C} (j : Fin (n + 2)) (i : Fin (n + 1)) (g : F.obj ⦋n + 1⦌ ⟶ c) :
    F.map (vertex ⦋n⦌ i) ≫ F.map (SimplexCategory.δ j) ≫ g =
      F.map (vertex ⦋n + 1⦌ (j.succAbove i)) ≫ g := by
  rw [← Category.assoc, ← F.map_comp, vertex_comp]
  rfl

theorem face_zero_cons (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n⦌ ⟶ c) :
    F.map (SimplexCategory.δ 0) ≫ hF.cons s f = f :=
  hF.hom_ext fun i => (vertex_face 0 i _).trans (hF.cons_succ s f i)

theorem face_succ_cons (hF : IsNerve F) {n : ℕ} {c : C} (s : F.obj ⦋0⦌ ⟶ c) (f : F.obj ⦋n + 1⦌ ⟶ c)
    (j : Fin (n + 2)) :
    F.map (SimplexCategory.δ j.succ) ≫ hF.cons s f =
      hF.cons s (F.map (SimplexCategory.δ j) ≫ f) := by
  refine hF.hom_ext fun i => (vertex_face j.succ i _).trans ?_
  induction i using Fin.cases with
  | zero =>
    rw [Fin.succ_succAbove_zero]
    exact (hF.cons_zero s f).trans (hF.cons_zero s _).symm
  | succ i =>
    rw [Fin.succ_succAbove_succ]
    exact (hF.cons_succ s f _).trans ((vertex_face j i f).symm.trans (hF.cons_succ s _ i).symm)

end IsNerve

/-- The coinduced diagram on the values of M. -/
def coinduced (M : C ⥤ ModuleCat.{u + 1} R) : C ⥤ ModuleCat.{u + 1} R where
  obj x := ModuleCat.of R (∀ (c : C) (_ : x ⟶ c), M.obj c)
  map g := ModuleCat.ofHom
    { toFun := fun φ c f => φ c (g ≫ f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id x := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun c => funext fun f => ?_)
    exact congrArg (φ c) (Category.id_comp f)
  map_comp g h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun c => funext fun f => ?_)
    exact congrArg (φ c) (Category.assoc g h f)

/-- Every diagram embeds into its coinduced diagram. -/
def toCoinduced (M : C ⥤ ModuleCat.{u + 1} R) : M ⟶ coinduced M where
  app x := ModuleCat.ofHom
    { toFun := fun m c f => (M.map f).hom m
      map_add' := fun _ _ => funext fun _ => funext fun f => map_add (M.map f).hom _ _
      map_smul' := fun _ _ => funext fun _ => funext fun f => map_smul (M.map f).hom _ _ }
  naturality x y g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => funext fun c => funext fun f => ?_)
    exact (ConcreteCategory.congr_hom (M.map_comp g f) m).symm

instance mono_toCoinduced (M : C ⥤ ModuleCat.{u + 1} R) : Mono (toCoinduced M) := by
  have (x : C) : Mono ((toCoinduced M).app x) := by
    refine (ModuleCat.mono_iff_injective _).mpr fun m m' h => ?_
    have h' := congrFun (congrFun h x) (𝟙 x)
    change (M.map (𝟙 x)).hom m = (M.map (𝟙 x)).hom m' at h'
    rwa [M.map_id] at h'
  exact NatTrans.mono_of_mono_app _

/-- Evaluation of a coinduced value at a map. -/
private def evalAt (M : C ⥤ ModuleCat.{u + 1} R) {x c : C} (f : x ⟶ c) :
    (coinduced M).obj x →ₗ[R] M.obj c where
  toFun φ := φ c f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalAt_objD (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ)
    (w : (coinduced M).obj (F.obj ⦋n⦌)) {c : C} (f : F.obj ⦋n + 1⦌ ⟶ c)
    (h : (AlternatingCofaceMapComplex.objD (F ⋙ coinduced M) n).hom w =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((coinduced M).map (F.map (SimplexCategory.δ i))).hom w) :
    evalAt M f ((AlternatingCofaceMapComplex.objD (F ⋙ coinduced M) n).hom w) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        evalAt M (F.map (SimplexCategory.δ i) ≫ f) w := by
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul (evalAt M f) _ _

theorem objD_apply (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ) (x : M.obj (F.obj ⦋n⦌)) :
    (AlternatingCofaceMapComplex.objD (F ⋙ M) n).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (M.map (F.map (SimplexCategory.δ i))).hom x := by
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

theorem objD_natural {M N : C ⥤ ModuleCat.{u + 1} R} (t : M ⟶ N) (n : ℕ)
    (x : M.obj (F.obj ⦋n⦌)) :
    (AlternatingCofaceMapComplex.objD (F ⋙ N) n).hom ((t.app _).hom x) =
      (t.app _).hom ((AlternatingCofaceMapComplex.objD (F ⋙ M) n).hom x) := by
  rw [objD_apply, objD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg _ (ConcreteCategory.congr_hom (t.naturality _) x).symm

/-- The extra vertex contracts the coinduced cochains. -/
private theorem contract (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} R) (n : ℕ)
    (w : (coinduced M).obj (F.obj ⦋n + 1⦌))
    (hw : (AlternatingCofaceMapComplex.objD (F ⋙ coinduced M) (n + 1)).hom w = 0) :
    ∃ y : (coinduced M).obj (F.obj ⦋n⦌),
      (AlternatingCofaceMapComplex.objD (F ⋙ coinduced M) n).hom y = w := by
  let s (c : C) := (hF.weak c).some
  let y : (coinduced M).obj (F.obj ⦋n⦌) := fun c f => w c (hF.cons (s c) f)
  refine ⟨y, funext fun c => funext fun f => ?_⟩
  change evalAt M f _ = evalAt M f w
  have h := (evalAt_objD M (n + 1) w (hF.cons (s c) f) (objD_apply _ _ _)).symm.trans
    ((congrArg (evalAt M (hF.cons (s c) f)) hw).trans (map_zero _))
  refine (evalAt_objD M n y f (objD_apply _ _ _)).trans ?_
  rw [Fin.sum_univ_succ, hF.face_zero_cons, Fin.val_zero, pow_zero, one_zsmul] at h
  simp only [hF.face_succ_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib] at h
  exact (add_neg_eq_zero.mp h).symm

/-- The complex of an injective diagram on the nerve is exact in positive degrees. -/
theorem exact_succ (hF : IsNerve F) (J : C ⥤ ModuleCat.{u + 1} R) [Injective J] (n : ℕ)
    (z : J.obj (F.obj ⦋n + 1⦌))
    (hz : (AlternatingCofaceMapComplex.objD (F ⋙ J) (n + 1)).hom z = 0) :
    ∃ y : J.obj (F.obj ⦋n⦌), (AlternatingCofaceMapComplex.objD (F ⋙ J) n).hom y = z := by
  let r : coinduced J ⟶ J := Injective.factorThru (𝟙 J) (toCoinduced J)
  have hr : toCoinduced J ≫ r = 𝟙 J := Injective.comp_factorThru _ _
  obtain ⟨y, hy⟩ := contract hF J n (((toCoinduced J).app _).hom z)
    ((objD_natural (toCoinduced J) (n + 1) z).trans
      ((congrArg _ hz).trans (map_zero ((toCoinduced J).app _).hom)))
  refine ⟨(r.app _).hom y, (objD_natural r n y).trans ((congrArg _ hy).trans ?_)⟩
  exact ConcreteCategory.congr_hom (congr_app hr (F.obj ⦋n + 1⦌)) z

/-- An element equalized by the two faces has the same image under all maps from F(0). -/
theorem map_eq_of_faces (hF : IsNerve F) (M : C ⥤ ModuleCat.{u + 1} R) (x : M.obj (F.obj ⦋0⦌))
    (hx : (M.map (F.map (SimplexCategory.δ (0 : Fin 2)))).hom x =
      (M.map (F.map (SimplexCategory.δ (1 : Fin 2)))).hom x) {c : C} (s t : F.obj ⦋0⦌ ⟶ c) :
    (M.map s).hom x = (M.map t).hom x := by
  have h₀ : F.map (SimplexCategory.δ (0 : Fin 2)) ≫ hF.cons s t = t := hF.face_zero_cons s t
  have h₁ : F.map (SimplexCategory.δ (1 : Fin 2)) ≫ hF.cons s t = s := by
    refine hF.hom_ext fun i => (IsNerve.vertex_face (n := 0) 1 i _).trans ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (hF.cons_zero s t).trans
      ((Category.id_comp s).symm.trans (congrArg (· ≫ s) (by rw [vertex_zero, F.map_id])))
  have e (g : F.obj ⦋0⦌ ⟶ F.obj ⦋1⦌) : (M.map (g ≫ hF.cons s t)).hom x =
      (M.map (hF.cons s t)).hom ((M.map g).hom x) :=
    ConcreteCategory.congr_hom (M.map_comp _ _) x
  calc (M.map s).hom x = (M.map (hF.cons s t)).hom
        ((M.map (F.map (SimplexCategory.δ (1 : Fin 2)))).hom x) := by rw [← e, h₁]
    _ = (M.map t).hom x := by rw [← hx, ← e, h₀]

end Masullo.ADIV.PrimeComparison.ChaoticNerve
