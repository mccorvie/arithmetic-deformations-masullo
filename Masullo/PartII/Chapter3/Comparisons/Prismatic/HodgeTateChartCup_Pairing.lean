module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Bilinear maps of presheaves of modules, on a dense family of objects

Used for Complete, Theorem II.3.8.3.1, pp. 209–210. A bilinear map `F × G → H` of presheaves of
modules over a fixed ring is a map from the presheaf `V ↦ F(V) ⊗ G(V)` to `H`. If `H` is a sheaf,
such a map is the same as a natural family of bilinear maps on a cover-dense and locally full family
of objects.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory Opposite
open scoped TensorProduct

universe u v

variable {D D' : Type*} [Category* D] [Category* D'] {R : Type u} [CommRing R]
  (F G H : Dᵒᵖ ⥤ ModuleCat.{v} R)

/-- The presheaf `V ↦ F(V) ⊗ G(V)`. It is not sheafified. -/
@[expose] def pairs : Dᵒᵖ ⥤ ModuleCat.{v} R where
  obj V := ModuleCat.of R (F.obj V ⊗[R] G.obj V)
  map r := ModuleCat.ofHom (TensorProduct.map (F.map r).hom (G.map r).hom)
  map_id V := by
    apply ModuleCat.hom_ext
    rw [F.map_id, G.map_id]
    exact TensorProduct.map_id
  map_comp r s := by
    apply ModuleCat.hom_ext
    rw [F.map_comp, G.map_comp]
    exact TensorProduct.map_comp _ _ _ _

variable {F G H}

/-- The bilinear map on sections over `V` of a map from the presheaf of pairs. -/
@[expose] def pairing (b : pairs F G ⟶ H) (V : D) :
    F.obj (op V) →ₗ[R] G.obj (op V) →ₗ[R] H.obj (op V) :=
  TensorProduct.curry (b.app (op V)).hom

theorem pairing_apply (b : pairs F G ⟶ H) (V : D) (x : F.obj (op V)) (y : G.obj (op V)) :
    pairing b V x y = b.app (op V) (x ⊗ₜ[R] y) := by rfl

/-- Bilinear maps of presheaves respect restriction. -/
theorem pairing_restrict (b : pairs F G ⟶ H) {V W : D} (r : V ⟶ W) (x : F.obj (op W))
    (y : G.obj (op W)) :
    H.map r.op (pairing b W x y) = pairing b V (F.map r.op x) (G.map r.op y) :=
  (ConcreteCategory.congr_hom (b.naturality r.op) (x ⊗ₜ[R] y)).symm

/-- A natural family of bilinear maps, as a map from the presheaf of pairs. -/
@[expose] def ofBilinear (b : (V : D) → F.obj (op V) →ₗ[R] G.obj (op V) →ₗ[R] H.obj (op V))
    (hb : ∀ ⦃V W : D⦄ (r : V ⟶ W) (x : F.obj (op W)) (y : G.obj (op W)),
      H.map r.op (b W x y) = b V (F.map r.op x) (G.map r.op y)) : pairs F G ⟶ H where
  app V := ModuleCat.ofHom (TensorProduct.lift (b V.unop))
  naturality V W r := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact (hb r.unop x y).symm

theorem pairing_ofBilinear (b : (V : D) → F.obj (op V) →ₗ[R] G.obj (op V) →ₗ[R] H.obj (op V))
    (hb : ∀ ⦃V W : D⦄ (r : V ⟶ W) (x : F.obj (op W)) (y : G.obj (op W)),
      H.map r.op (b W x y) = b V (F.map r.op x) (G.map r.op y)) (V : D) :
    pairing (ofBilinear b hb) V = b V := by rfl

/-- Bilinear maps of presheaves are determined by their values. -/
theorem pairing_ext {b b' : pairs F G ⟶ H} (h : ∀ V x y, pairing b V x y = pairing b' V x y) :
    b = b' :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (TensorProduct.ext' fun x y => h V.unop x y))

/-- The functor of pairs, on maps. -/
@[expose] def pairsMap {F' G' : Dᵒᵖ ⥤ ModuleCat.{v} R} (a : F ⟶ F') (c : G ⟶ G') :
    pairs F G ⟶ pairs F' G' where
  app V := ModuleCat.ofHom (TensorProduct.map (a.app V).hom (c.app V).hom)
  naturality V W r := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact congrArg₂ (· ⊗ₜ[R] ·) (ConcreteCategory.congr_hom (a.naturality r) x)
      (ConcreteCategory.congr_hom (c.naturality r) y)

theorem pairing_pairsMap {F' G' : Dᵒᵖ ⥤ ModuleCat.{v} R} (a : F ⟶ F') (c : G ⟶ G')
    (b : pairs F' G' ⟶ H) (V : D) (x : F.obj (op V)) (y : G.obj (op V)) :
    pairing (pairsMap a c ≫ b) V x y = pairing b V (a.app (op V) x) (c.app (op V) y) := by rfl

theorem pairing_comp {H' : Dᵒᵖ ⥤ ModuleCat.{v} R} (b : pairs F G ⟶ H) (k : H ⟶ H') (V : D)
    (x : F.obj (op V)) (y : G.obj (op V)) :
    pairing (b ≫ k) V x y = k.app (op V) (pairing b V x y) := by rfl

section Dense

variable {K : GrothendieckTopology D} (Z : D' ⥤ D) [Z.IsCoverDense K] [Z.IsLocallyFull K]
  (S : Sheaf K (ModuleCat.{v} R))

include K in
/-- Two bilinear maps to a sheaf agree if they agree on a dense family of objects. -/
theorem dense_pairing_ext {b b' : pairs F G ⟶ S.obj}
    (h : ∀ U x y, pairing b (Z.obj U) x y = pairing b' (Z.obj U) x y) : b = b' := by
  refine (Z.whiskerLeft_obj_map_bijective_of_isCoverDense (K := K) _ _ S.property).injective ?_
  exact NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (TensorProduct.ext' fun x y => h U.unop x y))

/-- A natural family of bilinear maps on a dense family of objects, with values in a sheaf, extends
uniquely to all objects. -/
theorem dense_pairing
    (b : (U : D') → F.obj (op (Z.obj U)) →ₗ[R] G.obj (op (Z.obj U)) →ₗ[R] S.obj.obj (op (Z.obj U)))
    (hb : ∀ ⦃U V : D'⦄ (r : U ⟶ V) (x : F.obj (op (Z.obj V))) (y : G.obj (op (Z.obj V))),
      S.obj.map (Z.map r).op (b V x y) = b U (F.map (Z.map r).op x) (G.map (Z.map r).op y)) :
    ∃! β : pairs F G ⟶ S.obj, ∀ U x y, pairing β (Z.obj U) x y = b U x y := by
  let b' : pairs (Z.op ⋙ F) (Z.op ⋙ G) ⟶ Z.op ⋙ S.obj := ofBilinear b hb
  obtain ⟨β, hβ⟩ := (Z.whiskerLeft_obj_map_bijective_of_isCoverDense (K := K) (pairs F G) _
    S.property).surjective b'
  have h (U x y) : pairing β (Z.obj U) x y = b U x y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op U)) (x ⊗ₜ[R] y)
  exact ⟨β, h, fun γ hγ => dense_pairing_ext Z S fun U x y => (hγ U x y).trans (h U x y).symm⟩

end Dense

end Masullo.ADIV.PrimeComparison.HodgeTateChart
