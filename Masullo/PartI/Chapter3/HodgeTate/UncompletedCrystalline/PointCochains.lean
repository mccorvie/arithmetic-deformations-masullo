module

public import Masullo.GeneralBases.Sec5
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # Derived sections over the points of a functor (Complete §I.3.1.1, pp. 73–74)

The statement of Theorem I.3.1.1.1 is natural in the smooth scheme `X`. To state this in the derived
category we use cochain models of crystalline and of de Rham cohomology which are strictly
functorial in `X`.

Let `T` be a category of affine objects, with arrows in the direction of rings, `h : T ⥤ Type` the
functor of points of `X` on `T`, and `F` a nonnegative complex of diagrams of `ℤ`-modules on `T`. The
derived maps `R Hom(ℤ[h], F)` of diagrams are computed by the bar resolution of `ℤ[h]`: a cochain of
degree `n` with values in `F` is a function which to a chain `T₀ → ⋯ → Tₙ` and a point
`x ∈ h(T₀)` assigns an element of `F(Tₙ)`. If the terms of `F` are sheaves for the Zariski topology
without higher cohomology on the affine objects, these are the derived sections `RΓ(X, F)`.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns


/-! ### Chains -/

section Chains

variable {T : Type 1} [Category.{0} T]

/-- The restriction of a chain `T₀ → ⋯ → T_b` along a map of simplices. -/
@[expose] def chainMap {a b : SimplexCategory} (θ : a ⟶ b) (σ : ComposableArrows T b.len) :
    ComposableArrows T a.len :=
  σ.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor

/-- The arrow from the first term of a chain to the first term of its restriction. -/
@[expose] def chainFirst {a b : SimplexCategory} (θ : a ⟶ b) (σ : ComposableArrows T b.len) :
    σ.obj 0 ⟶ (chainMap θ σ).obj 0 :=
  σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))

/-- The arrow from the last term of the restriction of a chain to the last term of the chain. -/
@[expose] def chainLast {a b : SimplexCategory} (θ : a ⟶ b) (σ : ComposableArrows T b.len) :
    (chainMap θ σ).obj (Fin.last a.len) ⟶ σ.obj (Fin.last b.len) :=
  σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len))))

theorem chainFirst_id (a : SimplexCategory) (σ : ComposableArrows T a.len) :
    chainFirst (𝟙 a) σ = 𝟙 (σ.obj 0) := σ.map_id _

theorem chainLast_id (a : SimplexCategory) (σ : ComposableArrows T a.len) :
    chainLast (𝟙 a) σ = 𝟙 (σ.obj (Fin.last a.len)) := σ.map_id _

theorem chainFirst_comp {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
    (σ : ComposableArrows T c.len) :
    chainFirst (θ ≫ η) σ = chainFirst η σ ≫ chainFirst θ (chainMap η σ) :=
  σ.map_comp (homOfLE _) (homOfLE _)

theorem chainLast_comp {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
    (σ : ComposableArrows T c.len) :
    chainLast (θ ≫ η) σ = chainLast θ (chainMap η σ) ≫ chainLast η σ :=
  σ.map_comp (homOfLE _) (homOfLE _)

end Chains

/-! ### Cochains on points -/

section Cochains

variable {T : Type 1} [Category.{0} T]

/-- The module of cochains of degree `a` on the points of `h` with values in `F`: to a chain
`T₀ → ⋯ → T_a` and a point `x ∈ h(T₀)` they assign an element of `F(T_a)`. -/
@[expose] def PointCochain (h : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ) (a : SimplexCategory) : Type 1 :=
  ∀ σ : ComposableArrows T a.len, h.obj (σ.obj 0) → F.obj (σ.obj (Fin.last a.len))

instance instAddCommGroupPointCochain (h : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ)
    (a : SimplexCategory) : AddCommGroup (PointCochain h F a) :=
  inferInstanceAs (AddCommGroup (∀ σ : ComposableArrows T a.len,
    h.obj (σ.obj 0) → F.obj (σ.obj (Fin.last a.len))))

/-- The cosimplicial module of cochains on the points of `h` with values in `F`. The map `θ^*` of
`θ : a ⟶ b` sends `x` to the function whose value on `(T₀ → ⋯ → T_b, p)` is the image in `F(T_b)` of
the value of `x` on the restricted chain and the image of `p`. -/
@[expose] def pointCochains (h : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ) :
    CosimplicialObject (ModuleCat.{1} ℤ) where
  obj a := ModuleCat.of ℤ (PointCochain h F a)
  map {a b} θ := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun (x : PointCochain h F a) σ p =>
        F.map (chainLast θ σ) (x (chainMap θ σ) (h.map (chainFirst θ σ) p))
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ })
  map_id a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : PointCochain h F a) => ?_)
    refine funext fun σ => funext fun p => ?_
    have h₁ : F.map (chainLast (𝟙 a) σ) = 𝟙 (F.obj (σ.obj (Fin.last a.len))) :=
      (congrArg F.map (chainLast_id a σ)).trans (F.map_id _)
    have h₂ : h.map (chainFirst (𝟙 a) σ) = 𝟙 (h.obj (σ.obj 0)) :=
      (congrArg h.map (chainFirst_id a σ)).trans (h.map_id _)
    exact (congrArg (fun t : F.obj (σ.obj (Fin.last a.len)) ⟶ F.obj (σ.obj (Fin.last a.len)) =>
      t (x σ (h.map (chainFirst (𝟙 a) σ) p))) h₁).trans
        (congrArg (fun t : h.obj (σ.obj 0) ⟶ h.obj (σ.obj 0) => x σ (t p)) h₂)
  map_comp {a b c} θ η := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : PointCochain h F a) => ?_)
    refine funext fun σ => funext fun p => ?_
    let τ := chainMap θ (chainMap η σ)
    have h₁ : F.map (chainLast (θ ≫ η) σ) =
        F.map (chainLast θ (chainMap η σ)) ≫ F.map (chainLast η σ) :=
      (congrArg F.map (chainLast_comp θ η σ)).trans (F.map_comp _ _)
    have h₂ : h.map (chainFirst (θ ≫ η) σ) =
        h.map (chainFirst η σ) ≫ h.map (chainFirst θ (chainMap η σ)) :=
      (congrArg h.map (chainFirst_comp θ η σ)).trans (h.map_comp _ _)
    exact (congrArg (fun t : F.obj (τ.obj (Fin.last a.len)) ⟶ F.obj (σ.obj (Fin.last c.len)) =>
      t (x τ (h.map (chainFirst (θ ≫ η) σ) p))) h₁).trans
        (congrArg (fun t : h.obj (σ.obj 0) ⟶ h.obj (τ.obj 0) =>
          (F.map (chainLast θ (chainMap η σ)) ≫ F.map (chainLast η σ)) (x τ (t p))) h₂)

/-- Characterizing formula for the maps of `pointCochains`. -/
theorem pointCochains_map_apply (h : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ) {a b : SimplexCategory}
    (θ : a ⟶ b) (x : PointCochain h F a) (σ : ComposableArrows T b.len) (p : h.obj (σ.obj 0)) :
    (show PointCochain h F b from ((pointCochains h F).map θ).hom x) σ p =
      F.map (chainLast θ σ) (x (chainMap θ σ) (h.map (chainFirst θ σ) p)) := by rfl

/-- Functoriality of `pointCochains h F` in the coefficients `F`. -/
@[expose] def pointCochainsMap (h : T ⥤ Type) {F F' : T ⥤ ModuleCat.{0} ℤ} (t : F ⟶ F') :
    pointCochains h F ⟶ pointCochains h F' where
  app a := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun (x : PointCochain h F a) σ p => t.app _ (x σ p)
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ })
  naturality {a b} θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : PointCochain h F a) => ?_)
    refine funext fun σ => funext fun p => ?_
    exact ConcreteCategory.congr_hom (t.naturality (chainLast θ σ))
      (x (chainMap θ σ) (h.map (chainFirst θ σ) p))

/-- Pullback of cochains along a map `u : h' ⟶ h` of functors of points. -/
@[expose] def pointCochainsPullback {h h' : T ⥤ Type} (u : h' ⟶ h) (F : T ⥤ ModuleCat.{0} ℤ) :
    pointCochains h F ⟶ pointCochains h' F where
  app a := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun (x : PointCochain h F a) σ p => x σ (u.app _ p)
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  naturality {a b} θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : PointCochain h F a) => ?_)
    refine funext fun σ => funext fun p => ?_
    exact congrArg (fun q => F.map (chainLast θ σ) (x (chainMap θ σ) q))
      (ConcreteCategory.congr_hom (u.naturality (chainFirst θ σ)) p).symm

/-- The functor `F ↦ pointCochains h F`. -/
@[expose] def pointCochainsFunctor (h : T ⥤ Type) :
    (T ⥤ ModuleCat.{0} ℤ) ⥤ CosimplicialObject (ModuleCat.{1} ℤ) where
  obj := pointCochains h
  map := pointCochainsMap h
  map_id _ := rfl
  map_comp _ _ := rfl

instance instAdditivePointCochainsFunctor (h : T ⥤ Type) : (pointCochainsFunctor h).Additive where
  map_add {_ _ _ _} := rfl

/-- The complexes of cochains of a diagram of modules, with differential the alternating sum of the
cofaces. -/
@[expose] def pointComplex (h : T ⥤ Type) :
    (T ⥤ ModuleCat.{0} ℤ) ⥤ CochainComplex (ModuleCat.{1} ℤ) ℕ :=
  pointCochainsFunctor h ⋙ alternatingCofaceMapComplex (ModuleCat.{1} ℤ)

end Cochains

end Masullo.Complete.UncompletedCrystalline
