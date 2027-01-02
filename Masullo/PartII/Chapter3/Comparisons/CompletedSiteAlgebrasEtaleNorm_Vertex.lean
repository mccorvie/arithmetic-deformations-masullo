module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Under
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Contraction

/-!
# Strings under a chart with values in a coinduced diagram

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). For a product of coinduced diagrams on
`C × Δ` the cochains on the strings under an object `c` have a contraction, which appends the index
of the coinduced diagram to a string. The cosimplicial module `[n] ↦ G(c, [n])` has the same
contraction. So both complexes have cohomology only in degree zero, where `toUnder` is bijective.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open StringCobar PrimewiseComparisonUncompleted
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]

/-! ### Objects between `c` and an index -/

section Mid
variable (c : C) (s : C × SimplexCategory) (m : c ⟶ s.1)

/-- The factorizations of `m : c ⟶ s` through an object of `C × Δ` with a map to `s`. -/
private structure Mid where
  pt : C × SimplexCategory
  fst : c ⟶ pt.1
  snd : pt ⟶ s
  w : fst ≫ snd.1 = m

variable {c s m}

private instance midCategory : Category (Mid c s m) where
  Hom x y := { f : x.pt ⟶ y.pt // x.fst ≫ f.1 = y.fst ∧ f ≫ y.snd = x.snd }
  id _ := ⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.1.1) f.2.1).trans g.2.1),
    (Category.assoc _ _ _).trans ((congrArg (f.1 ≫ ·) g.2.2).trans f.2.2)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

private def forgetMid : Mid c s m ⥤ C × SimplexCategory where
  obj x := x.pt
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

private def lastMid : Mid c s m := ⟨s, m, 𝟙 s, Category.comp_id _⟩

private def toLastMid (x : Mid c s m) : x ⟶ lastMid := ⟨x.snd, x.w, Category.comp_id _⟩

private theorem toLastMid_natural {x y : Mid c s m} (f : x ⟶ y) :
    f ≫ toLastMid y = toLastMid x := Subtype.ext f.2.2

/-- The string of factorizations with given maps. -/
private def mkMid {n : ℕ} (σ : Fin (n + 1) ⥤ C × SimplexCategory) (m : c ⟶ s.1)
    (g : ∀ i, c ⟶ (σ.obj i).1) (k : ∀ i, σ.obj i ⟶ s) (w : ∀ i, g i ≫ (k i).1 = m)
    (hg : ∀ {i j} (f : i ⟶ j), g i ≫ (σ.map f).1 = g j)
    (hk : ∀ {i j} (f : i ⟶ j), σ.map f ≫ k j = k i) : Fin (n + 1) ⥤ Mid c s m where
  obj i := ⟨σ.obj i, g i, k i, w i⟩
  map f := ⟨σ.map f, hg f, hk f⟩
  map_id i := Subtype.ext (σ.map_id i)
  map_comp f g := Subtype.ext (σ.map_comp f g)

private theorem mkMid_congr {n : ℕ} {σ : Fin (n + 1) ⥤ C × SimplexCategory} {Z : Sort*}
    (x : ∀ m : c ⟶ s.1, (Fin (n + 1) ⥤ Mid c s m) → Z) {m m' : c ⟶ s.1}
    {g g' : ∀ i, c ⟶ (σ.obj i).1} {k k' : ∀ i, σ.obj i ⟶ s} {w w' hg hg' hk hk'}
    (em : m = m') (eg : ∀ i, g i = g' i) (ek : ∀ i, k i = k' i) :
    x m (mkMid σ m g k w hg hk) = x m' (mkMid σ m' g' k' w' hg' hk') := by
  subst em
  obtain rfl : g = g' := funext eg
  obtain rfl : k = k' := funext ek
  rfl

end Mid

private theorem map_trans {n : ℕ} (σ : Fin (n + 1) ⥤ C × SimplexCategory) {i j l : Fin (n + 1)}
    (h₁ : i ≤ j) (h₂ : j ≤ l) : σ.map (homOfLE (h₁.trans h₂)) =
      σ.map (homOfLE h₁) ≫ σ.map (homOfLE h₂) :=
  (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)

section Coinduced
variable (M : C × SimplexCategory → ModuleCat.{u + 1} A) (c : C)

/-- The string of factorizations attached to a string under `c` with a map to `s`. -/
private def midString {n : ℕ} (σ : Fin (n + 1) ⥤ C × SimplexCategory) (g : c ⟶ (σ.obj 0).1)
    {s : C × SimplexCategory} (k : σ.obj (Fin.last n) ⟶ s) :
    Fin (n + 1) ⥤ Mid c s ((g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last n)))).1) ≫ k.1) :=
  mkMid σ _ (fun i => g ≫ (σ.map (homOfLE (Fin.zero_le i))).1)
    (fun i => σ.map (homOfLE (Fin.le_last i)) ≫ k)
    (fun i => by
      have h := congrArg Prod.fst (map_trans σ (Fin.zero_le i) (Fin.le_last i))
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (g ≫ ·) ?_)
        (Category.assoc _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k.1) h.symm))
    (fun {i j} f => by
      have h := congrArg Prod.fst (map_trans σ (Fin.zero_le i) (leOfHom f))
      exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) h.symm))
    (fun {i j} f => by
      have h := map_trans σ (leOfHom f) (Fin.le_last j)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) h.symm))

local notation "I" => coRep (S := C × SimplexCategory) (fun s => s) M

private def toMid {n : ℕ} (y : (underObj I n).obj c) (s : C × SimplexCategory) (m : c ⟶ s.1)
    (τ : Fin (n + 1) ⥤ Mid c s m) : M s :=
  evₗ (j := fun s : C × SimplexCategory => s) s (τ.obj (Fin.last n)).snd
    (underEv I (τ ⋙ forgetMid) (τ.obj 0).fst y)

private theorem toMid_map {n n' : ℕ} (θ : Fin (n + 1) →o Fin (n' + 1)) (y : (underObj I n).obj c)
    (s : C × SimplexCategory) (m : c ⟶ s.1) (τ : Fin (n' + 1) ⥤ Mid c s m) :
    toMid M c (underMapApp I θ c y) s m τ = toMid M c y s m (θ.monotone.functor ⋙ τ) := by
  have h₁ := (τ.map (homOfLE (Fin.zero_le (θ 0)))).2.1
  have h₂ := (τ.map (homOfLE (Fin.le_last (θ (Fin.last n))))).2.2
  exact congrArg₂ (fun g k => evₗ (j := fun s : C × SimplexCategory => s) s k
    (underEv I ((θ.monotone.functor ⋙ τ) ⋙ forgetMid) g y)) h₁ h₂

private def ofMid {n : ℕ} (z : ∀ s (m : c ⟶ s.1), (Fin (n + 1) ⥤ Mid c s m) → M s) :
    (underObj I n).obj c := fun σ g s k => z s _ (midString c σ g k)

private theorem ofMid_toMid {n : ℕ} (y : (underObj I n).obj c) : ofMid M c (toMid M c y) = y := by
  refine underObj_ext fun σ g => coRep_ext fun s k => ?_
  have h₁ : g ≫ (σ.map (𝟙 (0 : Fin (n + 1)))).1 = g := by
    rw [σ.map_id]
    exact Category.comp_id g
  have h₂ : σ.map (𝟙 (Fin.last n)) ≫ k = k := by
    rw [σ.map_id]
    exact Category.id_comp k
  exact congrArg₂ (fun g k => evₗ (j := fun s : C × SimplexCategory => s) s k
    (underEv I σ g y)) h₁ h₂

private theorem ofMid_map {n n' : ℕ} (θ : Fin (n + 1) →o Fin (n' + 1))
    (z : ∀ s (m : c ⟶ s.1), (Fin (n + 1) ⥤ Mid c s m) → M s) :
    underMapApp I θ c (ofMid M c z) =
      ofMid M c fun s m τ => z s m (θ.monotone.functor ⋙ τ) := by
  refine underObj_ext fun σ g => coRep_ext fun s k => ?_
  have a := congrArg Prod.fst
    (map_trans σ (Fin.zero_le (θ 0)) (θ.monotone (Fin.zero_le (Fin.last n))))
  have b := congrArg Prod.fst (map_trans σ (Fin.zero_le (θ (Fin.last n)))
    (Fin.le_last (θ (Fin.last n))))
  refine mkMid_congr (σ := θ.monotone.functor ⋙ σ) (z s)
    (hg' := fun f => ((midString c σ g k).map (θ.monotone.functor.map f)).2.1)
    (hk' := fun f => ((midString c σ g k).map (θ.monotone.functor.map f)).2.2)
    ?_ (fun i => ?_) (fun i => ?_)
  · have e₁ : (g ≫ (σ.map (homOfLE (Fin.zero_le (θ 0)))).1) ≫
        (σ.map (homOfLE (θ.monotone (Fin.zero_le (Fin.last n))))).1 =
          g ≫ (σ.map (homOfLE (Fin.zero_le (θ (Fin.last n))))).1 :=
      (Category.assoc _ _ _).trans (congrArg (g ≫ ·) a.symm)
    have e₂ : (g ≫ (σ.map (homOfLE (Fin.zero_le (θ (Fin.last n))))).1) ≫
        (σ.map (homOfLE (Fin.le_last (θ (Fin.last n))))).1 =
          g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last n')))).1 :=
      (Category.assoc _ _ _).trans (congrArg (g ≫ ·) b.symm)
    exact (congrArg (· ≫ _) e₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k.1) e₂))
  · have h := congrArg Prod.fst (map_trans σ (Fin.zero_le (θ 0)) (θ.monotone (Fin.zero_le i)))
    exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) h.symm)
  · have h := map_trans σ (θ.monotone (Fin.le_last i)) (Fin.le_last (θ (Fin.last n)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) h.symm)

local notation "𝕋" => underCosimp I ⋙ Functor.obj (evaluation C (ModuleCat A)) c

/-- Append the index of the coinduced diagram to a string. -/
private def contractUnder (n : ℕ) : (underObj I (n + 1)).obj c →ₗ[A] (underObj I n).obj c where
  toFun y := ofMid M c fun s m τ => toMid M c y s m (append toLastMid toLastMid_natural τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def appended {n : ℕ} (y : (underObj I (n + 1)).obj c) (s : C × SimplexCategory)
    (m : c ⟶ s.1) (τ : Fin (n + 1) ⥤ Mid c s m) : M s :=
  toMid M c y s m (append toLastMid toLastMid_natural τ)

private theorem contractUnder_apply (n : ℕ) (y : (underObj I (n + 1)).obj c) :
    contractUnder M c n y = ofMid M c (appended M c y) := rfl

private theorem contractUnder_last (n : ℕ) (y : (underObj I n).obj c) :
    contractUnder M c n
      (underMapApp I (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom c y) = y := by
  refine (contractUnder_apply M c n _).trans (Eq.trans ?_ (ofMid_toMid M c y))
  refine congrArg (ofMid M c) (funext fun s => funext fun m => funext fun τ => ?_)
  refine (toMid_map M c (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom y s m _).trans ?_
  exact congrArg (toMid M c y s m) (append_last toLastMid toLastMid_natural τ)

private theorem contractUnder_other (n : ℕ) (i : Fin (n + 2)) (y : (underObj I (n + 1)).obj c) :
    contractUnder M c (n + 1)
      (underMapApp I (SimplexCategory.δ i.castSucc).toOrderHom c y) =
        underMapApp I (SimplexCategory.δ i).toOrderHom c (contractUnder M c n y) := by
  refine (contractUnder_apply M c (n + 1) _).trans (Eq.trans ?_
    (ofMid_map M c (SimplexCategory.δ i).toOrderHom (appended M c y)).symm)
  refine congrArg (ofMid M c) (funext fun s => funext fun m => funext fun τ => ?_)
  refine (toMid_map M c (SimplexCategory.δ i.castSucc).toOrderHom y s m _).trans ?_
  exact congrArg (toMid M c y s m) (append_other toLastMid toLastMid_natural i τ)

/-- The contraction of the cochains on strings under `c`, for a coinduced diagram. -/
private def underContraction : LastContraction 𝕋 where
  map := contractUnder M c
  last := contractUnder_last M c
  other := contractUnder_other M c

local notation "𝕊" =>
  Functor.flip (Functor.obj Functor.curry I) ⋙ Functor.obj (evaluation C (ModuleCat A)) c

/-- A map from `[n]` extended to `[n + 1]` by the last vertex. -/
private def snocLast {n : ℕ} {a : SimplexCategory} (τ : ⦋n⦌ ⟶ a) : ⦋n + 1⦌ ⟶ a :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (motive := fun _ => Fin (a.len + 1)) (Fin.last a.len) τ.toOrderHom
      monotone' := fun i j h => by
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last]
          exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd (lt_of_le_of_lt h (Fin.castSucc_lt_last j)) (lt_irrefl _)
          | cast i =>
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact τ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h) }

private theorem snocLast_top {n : ℕ} {a : SimplexCategory} (τ : ⦋n⦌ ⟶ a) :
    (snocLast τ).toOrderHom (Fin.last (n + 1)) = Fin.last a.len :=
  Fin.lastCases_last (motive := fun _ => Fin (a.len + 1))

private theorem snocLast_castSucc {n : ℕ} {a : SimplexCategory} (τ : ⦋n⦌ ⟶ a) (i : Fin (n + 1)) :
    (snocLast τ).toOrderHom i.castSucc = τ.toOrderHom i :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (a.len + 1)) i

private theorem snocLast_last {n : ℕ} {a : SimplexCategory} (τ : ⦋n⦌ ⟶ a) :
    SimplexCategory.δ (Fin.last (n + 1)) ≫ snocLast τ = τ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have e : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i = i.castSucc :=
    Fin.succAbove_last_apply i
  exact (congrArg (snocLast τ).toOrderHom e).trans (snocLast_castSucc τ i)

private theorem snocLast_other {n : ℕ} {a : SimplexCategory} (i : Fin (n + 2)) (τ : ⦋n + 1⦌ ⟶ a) :
    SimplexCategory.δ i.castSucc ≫ snocLast τ = snocLast (SimplexCategory.δ i ≫ τ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  change (snocLast τ).toOrderHom (i.castSucc.succAbove j) =
    (snocLast (SimplexCategory.δ i ≫ τ)).toOrderHom j
  have h (j : Fin (n + 1)) : i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc :=
    Fin.castSucc_succAbove_castSucc
  have h' : i.castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) :=
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)
  induction j using Fin.lastCases with
  | last =>
    refine (congrArg (snocLast τ).toOrderHom h').trans ?_
    exact (snocLast_top τ).trans (snocLast_top (SimplexCategory.δ i ≫ τ)).symm
  | cast j =>
    refine (congrArg (snocLast τ).toOrderHom (h j)).trans ?_
    exact (snocLast_castSucc τ _).trans (snocLast_castSucc (SimplexCategory.δ i ≫ τ) j).symm

private theorem flat_apply {n n' : ℕ} (θ : (⦋n⦌ : SimplexCategory) ⟶ ⦋n'⦌) (x : (𝕊).obj ⦋n⦌)
    (s : C × SimplexCategory) (h : (c, (⦋n'⦌ : SimplexCategory)) ⟶ s) :
    evₗ (j := fun s : C × SimplexCategory => s) (M := M) s h (((𝕊).map θ).hom x) =
      evₗ (j := fun s : C × SimplexCategory => s) (M := M) (k := (c, ⦋n⦌)) s (h.1, θ ≫ h.2) x :=
  congrArg (fun t : (c, (⦋n⦌ : SimplexCategory)) ⟶ s =>
    evₗ (j := fun s : C × SimplexCategory => s) (M := M) s t x)
    (Prod.ext (Category.id_comp h.1) rfl)

private def contractFlat (n : ℕ) : (I).obj (c, (⦋n + 1⦌ : SimplexCategory)) →ₗ[A]
    (I).obj (c, (⦋n⦌ : SimplexCategory)) where
  toFun x s h := evₗ (j := fun s : C × SimplexCategory => s) (M := M)
    (k := (c, ⦋n + 1⦌)) s (h.1, snocLast h.2) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The contraction of `[n] ↦ G(c, [n])`, for a coinduced diagram. -/
private def flatContraction : LastContraction 𝕊 where
  map := contractFlat M c
  last n x := by
    refine coRep_ext (k := (c, (⦋n⦌ : SimplexCategory))) fun s h => ?_
    let h' : (c, (⦋n + 1⦌ : SimplexCategory)) ⟶ s := (h.1, snocLast (n := n) h.2)
    refine (flat_apply M c (n := n) (n' := n + 1) _ x s h').trans ?_
    exact congrArg (fun t : ⦋n⦌ ⟶ s.2 => evₗ (j := fun s : C × SimplexCategory => s) (M := M)
      (k := (c, ⦋n⦌)) s (h.1, t) x) (snocLast_last (n := n) h.2)
  other n i x := by
    refine coRep_ext (k := (c, (⦋n + 1⦌ : SimplexCategory))) fun s h => ?_
    let h' : (c, (⦋n + 2⦌ : SimplexCategory)) ⟶ s := (h.1, snocLast (n := n + 1) h.2)
    refine (flat_apply M c (n := n + 1) (n' := n + 2) _ x s h').trans ?_
    refine Eq.trans ?_ (flat_apply M c (n := n) (n' := n + 1) (SimplexCategory.δ i)
      (contractFlat M c n x) s h).symm
    exact congrArg (fun t : ⦋n + 1⦌ ⟶ s.2 => evₗ (j := fun s : C × SimplexCategory => s) (M := M)
      (k := (c, ⦋n + 1⦌)) s (h.1, t) x) (snocLast_other (n := n) i h.2)

end Coinduced

/-! ### The comparison at one object -/

section Map
variable (G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A) (c : C)

/-- The comparison `toUnder` at the object `c`, on alternating cochains. -/
@[expose] def vertexComparison :
    (alternatingCofaceMapComplex _).obj ((Functor.curry.obj G).flip ⋙ (evaluation C _).obj c) ⟶
      (alternatingCofaceMapComplex _).obj (underCosimp G ⋙ (evaluation C _).obj c) :=
  (alternatingCofaceMapComplex _).map (Functor.whiskerRight (toUnder G) ((evaluation C _).obj c))

private theorem injective_zero (x : G.obj (c, (⦋0⦌ : SimplexCategory)))
    (hx : toUnderApp G 0 c x = 0) : x = 0 := by
  let σ : Fin 1 ⥤ C × SimplexCategory := ComposableArrows.mk₀ (c, (⦋0⦌ : SimplexCategory))
  have h := congrArg (underEv G (n := 0) (c := c) σ (𝟙 c)) hx
  have e : (show ((c, ⦋0⦌) : C × SimplexCategory) ⟶ (c, ⦋0⦌) from
      (𝟙 c ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last 0)))).1, lastVertices σ)) = 𝟙 _ :=
    Prod.ext (Category.comp_id _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  have h' := (congrArg (fun t => (G.map t).hom x) e).symm.trans (h.trans (map_zero _))
  exact (ConcreteCategory.congr_hom (G.map_id _) x).symm.trans h'

variable (M : C × SimplexCategory → ModuleCat.{u + 1} A)

local notation "I" => coRep (S := C × SimplexCategory) (fun s => s) M

private theorem surjective_zero (y : (underObj I 0).obj c)
    (hy : (((alternatingCofaceMapComplex _).obj (underCosimp I ⋙
      (evaluation C (ModuleCat.{u + 1} A)).obj c)).d 0 1).hom y = 0) :
    ∃ x : (I).obj (c, (⦋0⦌ : SimplexCategory)),
      (((alternatingCofaceMapComplex _).obj (Functor.flip (Functor.obj Functor.curry I) ⋙
        (evaluation C (ModuleCat.{u + 1} A)).obj c)).d 0 1).hom x = 0 ∧
          toUnderApp I 0 c x = y := by
  let ev (s : C × SimplexCategory) (m : c ⟶ s.1) : M s :=
    evₗ (j := fun s : C × SimplexCategory => s) (k := s) s (𝟙 s)
      (underEv I (n := 0) (ComposableArrows.mk₀ s) m y)
  let x : (I).obj (c, (⦋0⦌ : SimplexCategory)) := fun s h => ev s h.1
  have key (σ : Fin 1 ⥤ C × SimplexCategory) (g : c ⟶ (σ.obj 0).1) (s : C × SimplexCategory)
      (k : σ.obj (Fin.last 0) ⟶ s) :
      evₗ (j := fun s : C × SimplexCategory => s) s k (underEv I σ g y) =
        ev s ((g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last 0)))).1) ≫ k.1) := by
    have h := (underContraction M c).degree_zero y hy
    have h₁ := congrArg (fun y' : (underObj I 0).obj c =>
      evₗ (j := fun s : C × SimplexCategory => s) s k (underEv I σ g y')) h
    refine h₁.symm.trans ?_
    let τ := append toLastMid toLastMid_natural (midString c σ g k)
    refine (toMid_map M c (SimplexCategory.δ (n := 0) 0).toOrderHom y s _ τ).trans ?_
    have e : (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙ τ =
        ComposableArrows.mk₀ lastMid :=
      ComposableArrows.ext₀ (append_obj_last toLastMid toLastMid_natural (midString c σ g k))
    exact congrArg (toMid M c (n := 0) y s _) e
  refine ⟨x, ?_, underObj_ext fun σ g => coRep_ext fun s k => (key σ g s k).symm⟩
  refine (alternating_d_apply (Functor.flip (Functor.obj Functor.curry I) ⋙
    (evaluation C (ModuleCat.{u + 1} A)).obj c) 0 x).trans ?_
  rw [Fin.sum_univ_two]
  have h : (((Functor.flip (Functor.obj Functor.curry I) ⋙
      (evaluation C (ModuleCat.{u + 1} A)).obj c)).map (SimplexCategory.δ (n := 0) 0)).hom x =
      (((Functor.flip (Functor.obj Functor.curry I) ⋙
        (evaluation C (ModuleCat.{u + 1} A)).obj c)).map (SimplexCategory.δ (n := 0) 1)).hom
          x := rfl
  rw [h]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  exact add_neg_cancel _

/-- For a coinduced diagram the comparison is bijective on cohomology. -/
theorem coinduced_at (n : ℕ) : InjectiveAt (vertexComparison (I) c) n ∧
    SurjectiveAt (vertexComparison (I) c) n := by
  cases n with
  | zero =>
    refine ⟨fun x _ h => injective_zero (I) c x h, fun y hy => ?_⟩
    obtain ⟨x, hx, h⟩ := surjective_zero c M y hy
    exact ⟨x, hx, sub_eq_zero.mpr h.symm⟩
  | succ n =>
    refine ⟨fun x hx _ => (flatContraction M c).boundary n x hx, fun y hy => ?_⟩
    refine ⟨0, map_zero _, ?_⟩
    have h := (underContraction M c).boundary n y hy
    exact h.sub (IsBoundary.map (vertexComparison (I) c) (IsBoundary.zero_mem (n + 1)))

end Map

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
