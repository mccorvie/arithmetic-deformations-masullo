module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Reduction

/-!
# Derived reduction commutes with taking the fibre

For the Frobenius fibre in ADIV v1, (5.5.1), p. 32, we need compatibility
both with changing the complex and with changing the coefficients. We
prove both using a square between the scalar maps whose two vertical
maps are equivariant, but need not coincide.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CochainComplex
attribute [local implicit_reducible] mappingCocone

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ}

section

-- Transport the exchange isomorphism along equalities of cone maps.
-- This keeps the intended endpoints visible without dependent rewrites.
private def exchangeAlong (f a : K ⟶ K) (h : f ≫ a = a ≫ f)
    (s : mappingCone f ⟶ mappingCone f) (t : mappingCone a ⟶ mappingCone a)
    (hs : s = mappingCone.map f f a a h) (ht : t = mappingCone.map a a f f h.symm) :
    mappingCone s ≅ mappingCone t := by
  subst s t
  exact exchangeIso f f a a h

private theorem exchangeAlong_naturality (f a : K ⟶ K) (h : f ≫ a = a ≫ f)
    (s : mappingCone f ⟶ mappingCone f) (t : mappingCone a ⟶ mappingCone a)
    (hs : s = mappingCone.map f f a a h) (ht : t = mappingCone.map a a f f h.symm)
    (g b : L ⟶ L) (h' : g ≫ b = b ≫ g)
    (s' : mappingCone g ⟶ mappingCone g) (t' : mappingCone b ⟶ mappingCone b)
    (hs' : s' = mappingCone.map g g b b h') (ht' : t' = mappingCone.map b b g g h'.symm)
    (x y : K ⟶ L) (e : f ≫ y = x ≫ g) (ex : a ≫ x = x ≫ b) (ey : a ≫ y = y ≫ b)
    (es : s ≫ mappingCone.map f g x y e = mappingCone.map f g x y e ≫ s')
    (et : t ≫ mappingCone.map a b y y ey = mappingCone.map a b x x ex ≫ t') :
    mappingCone.map _ _ _ _ es ≫ (exchangeAlong g b h' s' t' hs' ht').hom =
      (exchangeAlong f a h s t hs ht).hom ≫ mappingCone.map _ _ _ _ et := by
  subst s t s' t'
  exact exchangeIso_naturality f f a a g g b b x y x y h h' e e ex ey

private theorem scalar_cone (f : K ⟶ K) (m : ℕ) :
    m • 𝟙 (mappingCone f) = mappingCone.map f f (m • 𝟙 _) (m • 𝟙 _) (by simp) := by
  ext i
  simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]

private theorem sub_reduction (φ : K ⟶ K) (m : ℕ) :
    𝟙 _ - (reduction m).map φ =
      mappingCone.map (m • 𝟙 K) (m • 𝟙 K) (𝟙 K - φ) (𝟙 K - φ) (by simp [smul_sub]) := by
  change _ = (reduction m).map (𝟙 K - φ)
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]

private def shiftAlong (f : K ⟶ K) (g : K⟦(-1 : ℤ)⟧ ⟶ K⟦(-1 : ℤ)⟧)
    (e : g = f⟦(-1 : ℤ)⟧') : (mappingCone f)⟦(-1 : ℤ)⟧ ≅ mappingCone g := by
  subst g
  exact mappingCone.shiftIso f _

private theorem shiftAlong_naturality (f : K ⟶ K) (g : K⟦(-1 : ℤ)⟧ ⟶ K⟦(-1 : ℤ)⟧)
    (e : g = f⟦(-1 : ℤ)⟧') (f' : L ⟶ L) (g' : L⟦(-1 : ℤ)⟧ ⟶ L⟦(-1 : ℤ)⟧)
    (e' : g' = f'⟦(-1 : ℤ)⟧') (x y : K ⟶ L) (h : f ≫ y = x ≫ f')
    (h' : g ≫ y⟦(-1 : ℤ)⟧' = x⟦(-1 : ℤ)⟧' ≫ g') :
    (mappingCone.map f f' x y h)⟦(-1 : ℤ)⟧' ≫ (shiftAlong f' g' e').hom =
      (shiftAlong f g e).hom ≫ mappingCone.map _ _ _ _ h' := by
  subst g g'
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact (shiftIso_inv_naturality f f' x y h (-1)).symm

end

variable (φ : K ⟶ K) (ψ : L ⟶ L)

/-- Equivariance for the endomorphism defining the fibre. -/
theorem sub_comm (x : K ⟶ L) (hx : φ ≫ x = x ≫ ψ) :
    (𝟙 _ - φ) ≫ x = x ≫ (𝟙 _ - ψ) := by
  rw [Preadditive.sub_comp, Category.id_comp, hx, Preadditive.comp_sub, Category.comp_id]

/-- The map of Frobenius fibres induced by an equivariant map. -/
@[expose, implicit_reducible] def fibreMap (x : K ⟶ L) (hx : φ ≫ x = x ≫ ψ) :
    mappingCocone (𝟙 K - φ) ⟶ mappingCocone (𝟙 L - ψ) :=
  (mappingCone.map _ _ x x (sub_comm φ ψ x hx))⟦(-1 : ℤ)⟧'

/-- Derived reduction of the Frobenius fibre equals the fibre on derived
reduction, by a signed chain isomorphism. -/
def fibreIso (m : ℕ) :
    mappingCocone (𝟙 _ - (reduction m).map φ) ≅
      (reduction m).obj (mappingCocone (𝟙 _ - φ)) :=
  (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
    (exchangeAlong (m • 𝟙 K) (𝟙 K - φ) (by simp [smul_sub]) _ _ (sub_reduction φ m)
      (scalar_cone _ m)) ≪≫
    shiftAlong (m • 𝟙 (mappingCone (𝟙 K - φ))) (m • 𝟙 _)
      (by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl)

variable (m n : ℕ) (x y : K ⟶ L)

/-- A square on the two-term resolutions gives an equivariant map
on the reductions if both of its sides commute with Frobenius. -/
theorem reduction_comm (e : (m • 𝟙 K) ≫ y = x ≫ (n • 𝟙 L))
    (hx : φ ≫ x = x ≫ ψ) (hy : φ ≫ y = y ≫ ψ) :
    (reduction m).map φ ≫ mappingCone.map _ _ x y e =
      mappingCone.map _ _ x y e ≫ (reduction n).map ψ :=
  map_square _ _ _ _ _ _ _ _ x y x y (by simp) (by simp) e e hx hy

section

private theorem cone_comm (e : (m • 𝟙 K) ≫ y = x ≫ (n • 𝟙 L))
    (hx : φ ≫ x = x ≫ ψ) (hy : φ ≫ y = y ≫ ψ) :
    (m • 𝟙 _) ≫ mappingCone.map _ _ y y (sub_comm φ ψ y hy) =
      mappingCone.map _ _ x x (sub_comm φ ψ x hx) ≫ (n • 𝟙 _) := by
  rw [scalar_cone, scalar_cone]
  exact map_square _ _ _ _ _ _ _ _ x x y y _ _ _ _ e e

private theorem comp_squares {A B D A' B' D' : CochainComplex C ℤ}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    {i : A ⟶ B} {j : B ⟶ D} {i' : A' ⟶ B'} {j' : B' ⟶ D'}
    (h : a ≫ i' = i ≫ b) (h' : b ≫ j' = j ≫ d) :
    a ≫ (i' ≫ j') = (i ≫ j) ≫ d := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

end

/-- The induced integral fibre maps form the same scalar square. -/
theorem fibre_comm (e : (m • 𝟙 K) ≫ y = x ≫ (n • 𝟙 L))
    (hx : φ ≫ x = x ≫ ψ) (hy : φ ≫ y = y ≫ ψ) :
    (m • 𝟙 _) ≫ fibreMap φ ψ y hy = fibreMap φ ψ x hx ≫ (n • 𝟙 _) := by
  have h := congrArg (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map
    (cone_comm φ ψ m n x y e hx hy)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_nsmul, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- Simultaneous naturality of the comparison with respect to the complex
and the two-term coefficient resolution. -/
theorem fibreIso_naturality (e : (m • 𝟙 K) ≫ y = x ≫ (n • 𝟙 L))
    (hx : φ ≫ x = x ≫ ψ) (hy : φ ≫ y = y ≫ ψ) :
    fibreMap _ _ _ (reduction_comm φ ψ m n x y e hx hy) ≫ (fibreIso ψ n).hom =
      (fibreIso φ m).hom ≫ mappingCone.map _ _ _ _ (fibre_comm φ ψ m n x y e hx hy) := by
  have es := sub_comm _ _ _ (reduction_comm φ ψ m n x y e hx hy)
  have et := cone_comm φ ψ m n x y e hx hy
  have eh := exchangeAlong_naturality _ _ (by simp [smul_sub]) _ _ (sub_reduction φ m)
    (scalar_cone _ m) _ _ (by simp [smul_sub]) _ _ (sub_reduction ψ n) (scalar_cone _ n)
    x y e (sub_comm φ ψ x hx) (sub_comm φ ψ y hy) es et
  have eq := congrArg (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map eh
  rw [Functor.map_comp, Functor.map_comp] at eq
  have eq' := shiftAlong_naturality _ (m • 𝟙 _)
    (by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl) _ (n • 𝟙 _)
    (by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl) _ _ et
    (fibre_comm φ ψ m n x y e hx hy)
  exact comp_squares eq eq'

section

open HomComplex

private theorem cone_fst_comm (f : K ⟶ K) (g : L ⟶ L) (e : f ≫ x = x ≫ g) :
    mappingCocone.fst f ≫ x =
      (mappingCone.map f g x x e)⟦(-1 : ℤ)⟧' ≫ mappingCocone.fst g := by
  ext i
  change (mappingCocone.fst f).f i ≫ x.f i =
    (mappingCone.map f g x x e).f (i + -1) ≫ (mappingCocone.fst g).f i
  rw [mappingCone.ext_from_iff f i (i + -1) (by omega)]
  simp [mappingCocone.fst, Cochain.leftShift_v (n := 1) _ _ _ _ _ i _ (i + -1)
    (by omega), mappingCone.map]

private theorem cone_inr_comm (f : K ⟶ K) (g : L ⟶ L) (e : f ≫ x = x ≫ g) :
    (mappingCocone.triangle f).mor₃ ≫
        ((mappingCone.map f g x x e)⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' =
      x ≫ (mappingCocone.triangle g).mor₃ := by
  let u := shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) 1 (by decide)
  have h := u.inv.naturality (mappingCone.map f g x x e)
  have hx := (mappingCone.triangleMap f g x x e).comm₂
  change mappingCone.inr f ≫ mappingCone.map f g x x e = x ≫ mappingCone.inr g at hx
  dsimp only [Functor.id_map, Functor.comp_map] at h
  dsimp only [mappingCocone.triangle, Pretriangulated.Triangle.mk_mor₃, mappingCone.triangle_mor₂]
  rw [Category.assoc, ← h, ← Category.assoc, hx, Category.assoc]

end

/-- The actual morphism of fibre triangles. The first component is the
shifted map of cones and the other two components are the input map. -/
@[expose] def fibreTriangleMap (hx : φ ≫ x = x ≫ ψ) :
    mappingCocone.triangle (𝟙 K - φ) ⟶ mappingCocone.triangle (𝟙 L - ψ) where
  hom₁ := fibreMap φ ψ x hx
  hom₂ := x
  hom₃ := x
  comm₁ := by exact cone_fst_comm x _ _ (sub_comm φ ψ x hx)
  comm₂ := sub_comm φ ψ x hx
  comm₃ := by exact cone_inr_comm x _ _ (sub_comm φ ψ x hx)

/-- The identity induces the identity on the fibre. -/
theorem fibreMap_id : fibreMap φ φ (𝟙 K) (by simp) = 𝟙 _ := by
  dsimp only [fibreMap]
  rw [mappingCone.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Composition law on Frobenius fibres. -/
theorem fibreMap_comp {P : CochainComplex C ℤ} (χ : P ⟶ P) (z : L ⟶ P)
    (hx : φ ≫ x = x ≫ ψ) (hz : ψ ≫ z = z ≫ χ) :
    fibreMap φ χ (x ≫ z) (by rw [← Category.assoc, hx, Category.assoc, hz, Category.assoc]) =
      fibreMap φ ψ x hx ≫ fibreMap ψ χ z hz := by
  dsimp only [fibreMap]
  rw [mappingCone.map_comp _ _ _ _ _ (sub_comm φ ψ x hx) _ _ (sub_comm ψ χ z hz),
    Functor.map_comp]

/-- A scalar acts on the fibre by the same scalar. -/
theorem fibreMap_nsmul : fibreMap φ φ (m • 𝟙 K) (by simp) = m • 𝟙 _ := by
  dsimp only [fibreMap]
  rw [← scalar_cone, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- On the two summands of the scalar cone in the first fibre column
the signed interchange and the shift cancel each other's signs. -/
theorem fibreIso_inclusions (q : ℤ) :
    let f := m • 𝟙 K
    let a := 𝟙 K - φ
    let s := 𝟙 _ - (reduction m).map φ
    let u := m • 𝟙 (mappingCocone a)
    ((mappingCone.inl f).v (q+1) q (by omega) ≫ (mappingCocone.inl s).v q q (add_zero q) ≫
        (fibreIso φ m).hom.f q =
      (mappingCocone.inl a).v (q+1) (q+1) (add_zero _) ≫ (mappingCone.inl u).v (q+1) q (by omega)) ∧
    ((mappingCone.inr f).f q ≫ (mappingCocone.inl s).v q q (add_zero q) ≫
        (fibreIso φ m).hom.f q =
      (mappingCocone.inl a).v q q (add_zero q) ≫ (mappingCone.inr u).f q) := by
  intro f a s u
  have aux (h : f ≫ a = a ≫ f) (s : mappingCone f ⟶ mappingCone f)
      (t : mappingCone a ⟶ mappingCone a) (u : mappingCocone a ⟶ mappingCocone a)
      (hs : s = mappingCone.map f f a a h) (ht : t = mappingCone.map a a f f h.symm)
      (hu : u = t⟦(-1 : ℤ)⟧') :
      let i := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (exchangeAlong f a h s t hs ht) ≪≫
        shiftAlong t u hu
      ((mappingCone.inl f).v (q+1) q (by omega) ≫ (mappingCocone.inl s).v q q (add_zero q) ≫
          i.hom.f q =
        (mappingCocone.inl a).v (q+1) (q+1) (add_zero _) ≫ (mappingCone.inl u).v (q+1) q (by omega)) ∧
      ((mappingCone.inr f).f q ≫ (mappingCocone.inl s).v q q (add_zero q) ≫ i.hom.f q =
        (mappingCocone.inl a).v q q (add_zero q) ≫ (mappingCone.inr u).f q) := by
    subst s u t
    intro i
    let j := mappingCone.shiftIso (mappingCone.map a a f f h.symm) (-1)
    have hj : j.hom.f q ≫ j.inv.f q = 𝟙 _ := HomologicalComplex.congr_hom j.hom_inv_id q
    have hi : i.hom.f q = (exchangeIso f f a a h).hom.f (q + -1) ≫ j.hom.f q := rfl
    constructor
    · rw [hi, ← cancel_mono (j.inv.f q)]
      simp only [Category.assoc, hj]
      simp [j, mappingCocone.inl, mappingCone.shiftIso,
        HomComplex.Cochain.shift_v', HomComplex.Cochain.rightShift_v (n := -1) _ _ _ _ q _ _ (q + -1) rfl,
        HomComplex.Cochain.rightShift_v (n := -1) _ _ _ _ (q+1) _ _ (q+1 + -1) rfl]
      exact exchangeIso_inl_inl f f a a h q _ (by omega)
    · rw [hi, ← cancel_mono (j.inv.f q)]
      simp only [Category.assoc, hj]
      simp [j, mappingCocone.inl, mappingCone.shiftIso,
        HomComplex.Cochain.rightShift_v (n := -1) _ _ _ _ q _ _ (q + -1) rfl]
      exact exchangeIso_inr_inl f f a a h q
  exact aux (by simp [f, a, smul_sub]) s _ u (sub_reduction φ m) (scalar_cone _ m)
    (by rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl)

end Masullo.ADIV.PrimeComparison.FiniteFixed
