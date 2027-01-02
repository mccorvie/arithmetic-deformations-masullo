module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Reduction

/-!
# The second arrow of a reduced triangle

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The cone exchange is needed as a map under the second vertex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

section

-- Use the signed interchange formula of LaurentFixed/Exchange.
-- Here the component on the inclusion of the second summand is essential.
open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CochainComplex.mappingCone

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {A B D E : CochainComplex C ℤ} (f : A ⟶ B) (g : D ⟶ E)
  (a : A ⟶ D) (b : B ⟶ E)

private def interchange (h : f ≫ b = a ≫ g) : mappingCone (mappingCone.map f g a b h) ⟶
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

private theorem interchange_interchange (h : f ≫ b = a ≫ g) :
    interchange f g a b h ≫ interchange a b f g h.symm = 𝟙 _ := by
  ext n
  rw [ext_from_iff _ (n + 1) n rfl, ext_from_iff _ (n + 1 + 1) (n + 1) rfl,
    ext_from_iff _ (n + 1) n rfl]
  simp [interchange, mappingCone.map,
    Cochain.comp_v _ _ (show -1 + -1 = -2 by decide) (n + 1 + 1) (n + 1) n
      (by omega) (by omega)]


private theorem exchange_inr (h : f ≫ b = a ≫ g) :
    inr (mappingCone.map f g a b h) ≫ interchange f g a b h =
      mappingCone.map g (mappingCone.map a b f g h.symm) (inr a) (inr b)
        (mappingCone.triangleMap a b f g h.symm).comm₂.symm := by
  simp only [interchange, inr_desc]

end

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory CochainComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (q : ℕ)
local notation "ρ" => (Masullo.ADIV.PrimeComparison.FiniteFixed.reduction (C := C) q)
local notation "D" => (derivedReduction (C := C) q)


private theorem pCone_map {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    mappingCone.map f f (q • 𝟙 K) (q • 𝟙 L) (by simp) = q • 𝟙 (mappingCone f) := by
  ext i
  simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]

private theorem coneAtComplex {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ∃ e : (ρ).obj (mappingCone f) ≅ mappingCone ((ρ).map f),
      (ρ).map (mappingCone.inr f) ≫ e.hom = mappingCone.inr ((ρ).map f) := by
  have he := pCone_map q f
  let a := q • 𝟙 K
  let b := q • 𝟙 L
  have h : f ≫ b = a ≫ f := by simp [a,b]
  have h₁ : b ≫ mappingCone.inr f = mappingCone.inr f ≫ (q • 𝟙 (mappingCone f)) := by
    simp [b]
  change ∃ e : mappingCone (q • 𝟙 (mappingCone f)) ≅ mappingCone (mappingCone.map a b f f h.symm),
    mappingCone.map b _ (mappingCone.inr f) (mappingCone.inr f) h₁ ≫ e.hom =
      mappingCone.inr (mappingCone.map a b f f h.symm)
  have aeq : ∀ (t : mappingCone f ⟶ mappingCone f)
      (w : b ≫ mappingCone.inr f = mappingCone.inr f ≫ t), mappingCone.map f f a b h = t →
      ∃ e : mappingCone t ≅ mappingCone (mappingCone.map a b f f h.symm),
        mappingCone.map b t (mappingCone.inr f) (mappingCone.inr f) w ≫ e.hom =
          mappingCone.inr (mappingCone.map a b f f h.symm) := by
    intro t w ht
    subst t
    let e : mappingCone (mappingCone.map a b f f h.symm) ≅ mappingCone (mappingCone.map f f a b h) :=
      ⟨interchange a b f f h.symm, interchange f f a b h, interchange_interchange a b f f h.symm,
        interchange_interchange f f a b h⟩
    refine ⟨e.symm, ?_⟩
    rw [Iso.symm_hom, Iso.comp_inv_eq]
    exact (exchange_inr a b f f h.symm).symm

  exact aeq _ h₁ he


/-- Reduction interchanges with the mapping cone preserving the
inclusion from the second vertex of the triangle. -/
theorem reducedCone_inrIso {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ∃ e : (D).obj (Q.obj (mappingCone f)) ≅ Q.obj (mappingCone ((ρ).map f)),
      (D).map (Q.map (mappingCone.inr f)) ≫ e.hom =
        (derivedReductionIso q).hom.app L ≫ Q.map (mappingCone.inr ((ρ).map f)) := by
  obtain ⟨e,he⟩ := coneAtComplex q f
  refine ⟨(derivedReductionIso q).app _ ≪≫ Q.mapIso e, ?_⟩
  have hn := (derivedReductionIso q).hom.naturality (mappingCone.inr f)
  simp only [Functor.comp_map] at hn
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Category.assoc, hn, Category.assoc,
    ← Functor.map_comp, he]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
