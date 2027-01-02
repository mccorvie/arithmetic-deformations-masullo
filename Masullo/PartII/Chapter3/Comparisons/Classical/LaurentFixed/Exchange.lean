module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Interchanging the two cones of a square

The double complex in the affine formula of ADIV v1, Theorem 5.5.1,
p. 32, has a scalar direction and a Frobenius direction. Interchanging
these directions negates the component shifted twice. We use an actual
chain isomorphism, natural for maps of squares.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.FiniteFixed

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CochainComplex.mappingCone

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {A B D E : CochainComplex C ℤ} (f : A ⟶ B) (g : D ⟶ E)
  (a : A ⟶ D) (b : B ⟶ E)

section

private def exchange (h : f ≫ b = a ≫ g) : mappingCone (mappingCone.map f g a b h) ⟶
    mappingCone (mappingCone.map a b f g h.symm) :=
  let v := mappingCone.map a b f g h.symm
  desc _ (descCochain f (-((inl a).comp (inl v) (show -1 + -1 = -2 by decide)))
    ((inl b).comp (Cochain.ofHom (inr v)) (add_zero _)) (by decide))
    (mappingCone.map g v (inr a) (inr b) (by
      exact (mappingCone.triangleMap a b f g h.symm).comm₂.symm)) (by
      rw [δ_descCochain _ _ _ _ _ (neg_add_cancel 1), δ_neg,
        δ_comp _ _ _ 0 0 (-1) (by decide) (by decide) (by decide),
        δ_comp_zero_cochain _ _ _ (neg_add_cancel 1)]
      ext p
      simp [v, mappingCone.map, ext_from_iff _ (p + 1) p rfl,
        Cochain.comp_v _ _ (add_neg_cancel 1) p (p + 1) p rfl (by omega)])

private theorem exchange_exchange (h : f ≫ b = a ≫ g) :
    exchange f g a b h ≫ exchange a b f g h.symm = 𝟙 _ := by
  ext n
  rw [ext_from_iff _ (n + 1) n rfl, ext_from_iff _ (n + 1 + 1) (n + 1) rfl,
    ext_from_iff _ (n + 1) n rfl]
  simp [exchange, mappingCone.map,
    Cochain.comp_v _ _ (show -1 + -1 = -2 by decide) (n + 1 + 1) (n + 1) n
      (by omega) (by omega)]

end

/-- The canonical signed interchange of the cones of a commutative square. -/
def exchangeIso (h : f ≫ b = a ≫ g) : mappingCone (mappingCone.map f g a b h) ≅
    mappingCone (mappingCone.map a b f g h.symm) where
  hom := exchange f g a b h
  inv := exchange a b f g h.symm
  hom_inv_id := exchange_exchange f g a b h
  inv_hom_id := exchange_exchange a b f g h.symm

variable {A' B' D' E' : CochainComplex C ℤ}
  (f' : A' ⟶ B') (g' : D' ⟶ E') (a' : A' ⟶ D') (b' : B' ⟶ E')
  (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D') (w : E ⟶ E')

/-- A commutative cube induces a commutative square on its four parallel cones. -/
theorem map_square (h : f ≫ b = a ≫ g) (h' : f' ≫ b' = a' ≫ g')
    (hf : f ≫ y = x ≫ f') (hg : g ≫ w = z ≫ g')
    (ha : a ≫ z = x ≫ a') (hb : b ≫ w = y ≫ b') :
    mappingCone.map f g a b h ≫ mappingCone.map g g' z w hg =
      mappingCone.map f f' x y hf ≫ mappingCone.map f' g' a' b' h' := by
  have ha' (n : ℤ) : a.f n ≫ z.f n = x.f n ≫ a'.f n := by
    rw [← HomologicalComplex.comp_f, ha, HomologicalComplex.comp_f]
  have hb' (n : ℤ) : b.f n ≫ w.f n = y.f n ≫ b'.f n := by
    rw [← HomologicalComplex.comp_f, hb, HomologicalComplex.comp_f]
  ext n
  simp [ext_from_iff _ (n + 1) n rfl, mappingCone.map, reassoc_of% ha', reassoc_of% hb']

/-- Interchanging cones commutes with every map of commutative squares. -/
theorem exchangeIso_naturality (h : f ≫ b = a ≫ g) (h' : f' ≫ b' = a' ≫ g')
    (hf : f ≫ y = x ≫ f') (hg : g ≫ w = z ≫ g')
    (ha : a ≫ z = x ≫ a') (hb : b ≫ w = y ≫ b') :
    mappingCone.map _ _ _ _ (map_square f g a b f' g' a' b' x y z w h h' hf hg ha hb) ≫
        (exchangeIso f' g' a' b' h').hom =
      (exchangeIso f g a b h).hom ≫
        mappingCone.map _ _ _ _ (map_square a b f g a' b' f' g' x z y w h.symm h'.symm
          ha hb hf hg) := by
  ext n
  rw [ext_from_iff _ (n + 1) n rfl, ext_from_iff _ (n + 1 + 1) (n + 1) rfl,
    ext_from_iff _ (n + 1) n rfl]
  simp [exchangeIso, exchange, mappingCone.map,
    Cochain.comp_v _ _ (show -1 + -1 = -2 by decide) (n + 1 + 1) (n + 1) n
      (by omega) (by omega)]

/-- Naturality of the shift isomorphism of cones for a strict square. -/
theorem shiftIso_inv_naturality (h : f ≫ b = a ≫ g) (t : ℤ) :
    mappingCone.map (f⟦t⟧') (g⟦t⟧') (a⟦t⟧') (b⟦t⟧')
        (by rw [← Functor.map_comp, h, Functor.map_comp]) ≫
      (shiftIso g t).inv =
    (shiftIso f t).inv ≫ (mappingCone.map f g a b h)⟦t⟧' := by
  ext n
  simp [ext_from_iff _ (n + 1) n rfl, mappingCone.map, shiftIso,
    Cochain.shift_v', shiftFunctor_map_f', Linear.units_smul_comp, Linear.comp_units_smul]

/-- Interchanging the directions acts by minus one on the twice shifted term. -/
theorem exchangeIso_inl_inl (h : f ≫ b = a ≫ g) (q k : ℤ) (hk : q = k) :
    (inl f).v (q+1) q (by omega) ≫ (inl (mappingCone.map f g a b h)).v q (q + -1) rfl ≫
      (exchangeIso f g a b h).hom.f (q + -1) =
    -((inl a).v (q+1) k (by omega) ≫ (inl (mappingCone.map a b f g h.symm)).v k (q + -1) (by omega)) := by
  subst k
  simp [exchangeIso, exchange,
    Cochain.comp_v _ _ (show -1 + -1 = -2 by decide) (q+1) q (q + -1)
      (by omega) rfl]

/-- Interchanging the directions preserves the sign on a singly shifted term. -/
theorem exchangeIso_inr_inl (h : f ≫ b = a ≫ g) (q : ℤ) :
    (inr f).f q ≫ (inl (mappingCone.map f g a b h)).v q (q + -1) rfl ≫
      (exchangeIso f g a b h).hom.f (q + -1) =
    (inl b).v q (q + -1) rfl ≫ (inr (mappingCone.map a b f g h.symm)).f (q + -1) := by
  simp [exchangeIso, exchange]

end Masullo.ADIV.PrimeComparison.FiniteFixed
