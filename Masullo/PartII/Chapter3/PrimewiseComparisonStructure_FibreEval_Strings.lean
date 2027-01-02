module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.IsConnected
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Pulling back string cochains

Restriction of Roos cochains along a functor, and its homotopy invariance under natural
transformations. If the identity of an index category is joined to a constant functor by a
zigzag of natural transformations, the cochains with constant coefficients are exact in
positive degrees, and a cocycle in degree zero is constant.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory Masullo.Roos

universe u

section Pull

variable {B : Type u} [CommRing B] {J J' : Type u} [Category.{u} J] [Category.{u} J']

/-- Restrict string cochains along a functor, then apply a natural map of coefficients. -/
@[expose] def pull {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) : Cochains G n →ₗ[B] Cochains G' n where
  toFun x σ := (e.app (σ.obj (Fin.last n))).hom (x (σ ⋙ F))
  map_add' x y := by funext σ; exact map_add _ _ _
  map_smul' c x := by funext σ; exact map_smul _ _ _

theorem pull_apply {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) (x : Cochains G n) (σ : Fin (n + 1) ⥤ J') :
    pull F e n x σ = (e.app (σ.obj (Fin.last n))).hom (x (σ ⋙ F)) := rfl

theorem pull_comp_cmap {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    (pull F e n).comp (cmapₗ G θ) = (cmapₗ G' θ).comp (pull F e m) := by
  ext x τ
  simp only [LinearMap.comp_apply, cmapₗ_apply, pull_apply]
  exact ConcreteCategory.congr_hom
    (e.naturality (τ.map (homOfLE (Fin.le_last (θ (Fin.last m))))))
    (x (θ.monotone.functor ⋙ τ ⋙ F))

/-- Restriction of cosimplicial string cochains. -/
@[expose] def pullCosimp {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') : cosimp G ⟶ cosimp G' where
  app m := ModuleCat.ofHom (pull F e m.len)
  naturality _ _ θ := by ext1; exact pull_comp_cmap F e θ.toOrderHom

/-- Restriction of the complex of string cochains. -/
@[expose] def pullComplex {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') : complexFunctor.obj G ⟶ complexFunctor.obj G' :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map (pullCosimp F e)

theorem pullComplex_f_apply {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) (x : Cochains G n) :
    ((pullComplex F e).f n).hom x = pull F e n x := rfl

theorem d_pull {G : J ⥤ ModuleCat.{u} B} {G' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (n : ℕ) (x : Cochains G n) :
    dₗ G' n (pull F e n x) = pull F e (n + 1) (dₗ G n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((pullComplex F e).comm n (n + 1))) x

theorem pull_nat {G H : J ⥤ ModuleCat.{u} B} {G' H' : J' ⥤ ModuleCat.{u} B}
    (F : J' ⥤ J) (e : F ⋙ G ⟶ G') (e' : F ⋙ H ⟶ H') (g : G ⟶ H) (g' : G' ⟶ H')
    (h : Functor.whiskerLeft F g ≫ e' = e ≫ g') (n : ℕ) (x : Cochains G n) :
    pull F e' n (natₗ g n x) = natₗ g' n (pull F e n x) := by
  funext σ
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (σ.obj (Fin.last n))) (x (σ ⋙ F))

end Pull

section Homotopy

open SSet Opposite
open scoped Simplicial

variable {B : Type u} [CommRing B] {J J' : Type u} [Category.{u} J] [Category.{u} J']
  (G : J ⥤ ModuleCat.{u} B) {F₀ F₁ : J' ⥤ J} (τ : F₀ ⟶ F₁)

-- A simplex of the interval specifies where the string passes from F₀ to F₁.
private def mixed {n : ℕ} (s : Fin (n+1) ⥤ J') (z : Fin (n+1) →o Fin 2) : Fin (n+1) ⥤ J :=
  (z.monotone.functor.prod' s) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ)

private def toEnd (i : Fin 2) : (ComposableArrows.mk₁ τ).obj i ⟶ F₁ :=
  (ComposableArrows.mk₁ τ).map (homOfLE (Fin.le_last i))

private theorem mixed_toEnd {n : ℕ} (s : Fin (n+1) ⥤ J') (z : Fin (n+1) →o Fin 2)
    {i j : Fin (n+1)} (h : i ⟶ j) :
    (mixed τ s z).map h ≫ (toEnd τ (z j)).app (s.obj j) =
      (toEnd τ (z i)).app (s.obj i) ≫ F₁.map (s.map h) := by
  let K := ComposableArrows.mk₁ τ
  change ((K.map (z.monotone.functor.map h)).app _ ≫ (K.obj (z j)).map (s.map h)) ≫ _ = _
  rw [Category.assoc, (toEnd τ (z j)).naturality, ← Category.assoc]
  have hh : K.map (z.monotone.functor.map h) ≫ toEnd τ (z j) = toEnd τ (z i) :=
    (K.map_comp (z.monotone.functor.map h) (homOfLE (Fin.le_last (z j)))).symm
  exact congrArg (· ≫ F₁.map (s.map h)) (NatTrans.congr_app hh _)

private theorem mixed_const {n : ℕ} (s : Fin (n+1) ⥤ J') (i : Fin 2) :
    mixed τ s (OrderHom.const _ i) = s ⋙ (ComposableArrows.mk₁ τ).obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro j k h
  let K := ComposableArrows.mk₁ τ
  change (K.map (𝟙 i)).app _ ≫ (K.obj i).map (s.map h) =
    𝟙 _ ≫ (K.obj i).map (s.map h) ≫ 𝟙 _
  rw [K.map_id, NatTrans.id_app, Category.comp_id]

private def slide (a : SimplexCategory) (z : Fin (a.len+1) →o Fin 2) :
    (cosimp G).obj a ⟶ (cosimp (F₁ ⋙ G)).obj a :=
  ModuleCat.ofHom
    { toFun := fun x s => (G.map ((toEnd τ (z (Fin.last a.len))).app
        (s.obj (Fin.last a.len)))).hom (x (mixed τ s z))
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }

private theorem slide_naturality {a b : SimplexCategory} (θ : a ⟶ b)
    (z : Fin (b.len+1) →o Fin 2) :
    (cosimp G).map θ ≫ slide G τ b z =
      slide G τ a (z.comp θ.toOrderHom) ≫ (cosimp (F₁ ⋙ G)).map θ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
  let i := θ.toOrderHom (Fin.last a.len)
  let j := Fin.last b.len
  let h : i ⟶ j := homOfLE (Fin.le_last i)
  let t := mixed τ s z
  let y := x (θ.toOrderHom.monotone.functor ⋙ t)
  have hm := (G.map_comp (t.map h) ((toEnd τ (z j)).app (s.obj j))).symm.trans
    ((congrArg G.map (mixed_toEnd τ s z h)).trans
      (G.map_comp ((toEnd τ (z i)).app (s.obj i)) (F₁.map (s.map h))))
  exact congrArg (fun f : G.obj (t.obj i) ⟶ G.obj (F₁.obj (s.obj j)) => f.hom y) hm

private theorem slide_const (a : SimplexCategory) (i : Fin 2)
    (x : (cosimp G).obj a) (s : Fin (a.len+1) ⥤ J') :
    (slide G τ a (OrderHom.const _ i)).hom x s =
      (G.map ((toEnd τ i).app (s.obj (Fin.last a.len)))).hom
        ((x : Cochains G a.len) (s ⋙ (ComposableArrows.mk₁ τ).obj i)) := by
  have hx : ∀ t t' : Fin (a.len+1) ⥤ J, t = t' → HEq ((x : Cochains G a.len) t)
      ((x : Cochains G a.len) t') := by
    rintro t _ rfl
    rfl
  exact congrArg (G.map ((toEnd τ i).app (s.obj (Fin.last a.len)))).hom
    (eq_of_heq (hx _ _ (mixed_const τ s i)))

/-- A natural transformation gives a homotopy between the two restrictions of string cochains.
On the source functor, the restriction is followed by the map of coefficients. -/
theorem pullComplex_homotopy :
    Nonempty (Homotopy (pullComplex F₀ (Functor.whiskerRight τ G))
      (pullComplex F₁ (𝟙 (F₁ ⋙ G)))) := by
  refine AlgebraicTopology.homotopic_alternatingCofaceMapComplex_map (Relation.EqvGen.rel _ _
    ⟨fun a z => slide G τ a (stdSimplex.objEquiv z).toOrderHom, ?_, ?_, ?_⟩)
  · intro a b θ z
    exact slide_naturality G τ θ (stdSimplex.objEquiv z).toOrderHom
  · intro a
    exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => slide_const G τ a 0 x s)
  · intro a
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s =>
      (slide_const G τ a 1 x s).trans ?_)
    exact congrArg (fun f : G.obj (F₁.obj (s.obj (Fin.last a.len))) ⟶ _ => f.hom
      ((x : Cochains G a.len) (s ⋙ F₁))) (G.map_id _)

end Homotopy

section Contractible

variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J]

/-- An index category is contractible through natural transformations if its identity functor
is joined to a constant functor by a zigzag. -/
@[expose] def Contracts (J : Type u) [Category.{u} J] : Prop :=
  ∃ k : J, Zigzag (𝟭 J) ((Functor.const J).obj k)

variable (M : ModuleCat.{u} B)

local notation "𝒞" => Functor.obj (Functor.const J) M

private theorem homotopic_of_zigzag {F₀ F₁ : J ⥤ J} (h : Zigzag F₀ F₁) :
    Nonempty (Homotopy (pullComplex (G := 𝒞) (G' := 𝒞) F₀ (𝟙 _))
      (pullComplex (G := 𝒞) (G' := 𝒞) F₁ (𝟙 _))) := by
  have key {F F' : J ⥤ J} (τ : F ⟶ F') :
      Nonempty (Homotopy (pullComplex (G := 𝒞) (G' := 𝒞) F (𝟙 _))
        (pullComplex (G := 𝒞) (G' := 𝒞) F' (𝟙 _))) := pullComplex_homotopy 𝒞 τ
  induction h with
  | refl => exact ⟨Homotopy.refl _⟩
  | tail _ h ih =>
    obtain ⟨a⟩ := ih
    rcases h with ⟨⟨τ⟩⟩ | ⟨⟨τ⟩⟩
    · obtain ⟨b⟩ := key τ
      exact ⟨a.trans b⟩
    · obtain ⟨b⟩ := key τ
      exact ⟨a.trans b.symm⟩

private theorem d_constant (n : ℕ) (m : M) :
    dₗ 𝒞 n (fun _ => m) = fun _ => if Even n then 0 else m := by
  funext σ
  rw [dₗ_apply]
  change ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • m = _
  rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i),
    neg_one_geom_sum]
  by_cases h : Even n
  · rw [ite_eq_left h, ite_eq_left (Nat.even_add.mpr (by simp [h])), zero_smul]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((Nat.even_add.mp h').mpr (by decide))), one_smul]

/-- On a contractible index category, a cocycle in positive degree with constant coefficients
is a coboundary. -/
theorem Contracts.exact (hJ : Contracts J) (n : ℕ) (y : Cochains 𝒞 (n+1))
    (hy : dₗ 𝒞 (n+1) y = 0) : ∃ x : Cochains 𝒞 n, dₗ 𝒞 n x = y := by
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨h⟩ := homotopic_of_zigzag M hk
  let c : M := y ((Functor.const _).obj k)
  have hc : pull (G := 𝒞) (G' := 𝒞) ((Functor.const J).obj k) (𝟙 _) (n+1) y = fun _ => c := by
    funext σ
    rfl
  have h0 : ∃ x : Cochains 𝒞 n, dₗ 𝒞 n x = fun _ => c := by
    have hd := d_pull (G := 𝒞) (G' := 𝒞) ((Functor.const J).obj k) (𝟙 _) (n+1) y
    rw [hy, map_zero, hc, d_constant] at hd
    by_cases he : Even n
    · have ho : ¬ Even (n+1) := Nat.not_even_iff_odd.mpr he.add_one
      rw [ite_eq_right ho] at hd
      have hz : c = 0 := congrFun hd ((Functor.const _).obj k)
      exact ⟨0, by rw [map_zero, hz]; rfl⟩
    · exact ⟨fun _ => c, by rw [d_constant, ite_eq_right he]⟩
  obtain ⟨x, hx⟩ := h0
  have e := ConcreteCategory.congr_hom (h.comm (n+1)) y
  rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)] at e
  let w : Cochains 𝒞 n := (h.hom (n+1) n).hom y
  let k' : Cochains 𝒞 (n+2) →ₗ[B] Cochains 𝒞 (n+1) := (h.hom (n+2) (n+1)).hom
  have e' : y = k' (dₗ 𝒞 (n+1) y) + dₗ 𝒞 n w +
      pull (G := 𝒞) (G' := 𝒞) ((Functor.const J).obj k) (𝟙 _) (n+1) y := e
  refine ⟨w + x, ?_⟩
  rw [map_add, hx]
  conv_rhs => rw [e', hy, hc, map_zero, zero_add]

/-- On a contractible index category a cocycle in degree zero with constant coefficients is
constant. -/
theorem Contracts.constant (hJ : Contracts J) (y : Cochains 𝒞 0) (hy : dₗ 𝒞 0 y = 0) :
    ∃ m : M, ∀ σ, y σ = m := by
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨h⟩ := homotopic_of_zigzag M hk
  refine ⟨y ((Functor.const _).obj k), fun σ => ?_⟩
  have e := ConcreteCategory.congr_hom (h.comm 0) y
  rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl)] at e
  have hp : prevD 0 h.hom = 0 := by simp [prevD]
  rw [hp] at e
  let k' : Cochains 𝒞 1 →ₗ[B] Cochains 𝒞 0 := (h.hom 1 0).hom
  have e' : y = k' (dₗ 𝒞 0 y) + 0 +
      pull (G := 𝒞) (G' := 𝒞) ((Functor.const J).obj k) (𝟙 _) 0 y := e
  rw [hy, map_zero] at e'
  exact (congrFun e' σ).trans ((congrArg (· + _) (add_zero (0 : M))).trans (zero_add _))

theorem Contracts.nonempty (hJ : Contracts J) : Nonempty J := ⟨hJ.choose⟩

end Contractible

end Masullo.ADIV.FibreEval
