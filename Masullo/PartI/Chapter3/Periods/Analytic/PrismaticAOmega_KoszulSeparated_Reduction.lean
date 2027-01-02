module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General

/-!
# Detection on the derived reduction, over a coefficient ring in any universe

Paper: BMS Lemma 9.13, pp. 76–77, used for Complete Theorem I.3.5.3.1, pp. 102–103. Let `K` be a complex
of modules in nonnegative degrees on which `f` is regular. The class of a closed pair in the derived
reduction of `K` modulo `f` is zero if and only if its first component is a boundary modulo `f`. This
reduces two statements on the cohomology of the reduction to statements on cochains.

* `reduction_injective`: joint injectivity of a family of maps of complexes.
* `reduction_separated`: there is no nonzero element killed by the squares of a given family of scalars.

Both hold in all degrees, including degree zero. The period complexes on principal opens have
coefficients in a ring in `Type 1`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory CategoryTheory.Limits DerivedCategory CochainComplex AOmega
open Masullo.ADI.Scholze AOmega.ModMuBypass

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] (f : A)

/-- The element `x` is the sum of a boundary and a multiple of `f`. -/
@[expose] def BoundaryMod {X Y : ModuleCat.{u} A} (d : X ⟶ Y) (x : Y) : Prop :=
  ∃ (b : X) (y : Y), x = d b + f • y

local notation "emb" => ComplexShape.embeddingUpNat

section Integral

variable (K : CochainComplex (ModuleCat.{u} A) ℤ)

private theorem pairTest (i : ℤ) (hr : IsSMulRegular (K.X (i + 1 + 1)) f)
    (z : etaTerm f K (i + 1)) :
    reductionClass f K (i + 1) z = 0 ↔ BoundaryMod f (K.d i (i + 1)) z.val.1 := by
  rw [reductionClass_zero]
  constructor
  · rintro ⟨a, b, h, _⟩
    exact ⟨a, -b, by rw [smul_neg, ← sub_eq_add_neg]; exact h.symm⟩
  rintro ⟨a, b, h⟩
  refine ⟨a, -b, by rw [smul_neg, sub_neg_eq_add]; exact h.symm, ?_⟩
  apply hr
  dsimp only
  rw [map_neg, neg_neg, ← map_smul, ← z.property.1, h, map_add, K.d_comp_d_apply, zero_add]

end Integral

section Extension

private theorem transportBoundary {X Y X' Y' : ModuleCat.{u} A} (d : X ⟶ Y)
    (e : X' ≅ X) (g : Y' ≅ Y) (y : Y') :
    BoundaryMod f (e.hom ≫ d ≫ g.inv) y ↔ BoundaryMod f d (g.hom y) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨e.hom a, g.hom b, ?_⟩
    rw [map_add, map_smul]
    exact congrArg (· + f • g.hom b)
      (ConcreteCategory.congr_hom (show (e.hom ≫ d ≫ g.inv) ≫ g.hom = e.hom ≫ d by simp) a)
  rintro ⟨a, b, h⟩
  refine ⟨e.inv a, g.inv b, ?_⟩
  have hh := congrArg g.inv h
  rw [← ModuleCat.comp_apply, g.hom_inv_id, ModuleCat.id_apply, map_add, map_smul] at hh
  change y = (e.hom ≫ d ≫ g.inv) (e.inv a) + f • g.inv b
  rw [← ModuleCat.comp_apply, e.inv_hom_id_assoc]
  exact hh

variable (K : CochainComplex (ModuleCat.{u} A) ℕ)

local notation "L" => K.extend emb

private theorem extendRegular (hr : ∀ i, IsSMulRegular (K.X i) f) (j : ℤ) :
    IsSMulRegular ((L).X j) f := by
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = j
  · obtain ⟨m, hm⟩ := h
    let g := (K.extendXIso emb hm).toLinearEquiv
    intro x y he
    exact g.injective (hr m ((map_smul g f x).symm.trans
      ((congrArg g he).trans (map_smul g f y))))
  · have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb j (not_exists.mp h))
    exact fun _ _ _ => Subsingleton.elim _ _

section Detection

variable {ι : Type} (Y : ι → CochainComplex (ModuleCat.{u} A) ℕ)

private theorem detectExtended (g : ∀ z, K ⟶ Y z)
    (hf : ∀ i (x : K.X i), (∀ z, ∃ y, f • y = (g z).f i x) → ∃ y, f • y = x)
    (hb : ∀ i (x : K.X (i + 1)),
      (∀ z, BoundaryMod f ((Y z).d i (i + 1)) ((g z).f (i + 1) x)) →
        BoundaryMod f (K.d i (i + 1)) x) (i : ℤ) (x : (L).X (i + 1))
    (hx : ∀ z, BoundaryMod f (((Y z).extend emb).d i (i + 1))
      ((HomologicalComplex.extendMap (g z) emb).f (i + 1) x)) :
    BoundaryMod f ((L).d i (i + 1)) x := by
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = i
  · obtain ⟨m, hm⟩ := h
    have hm' : ComplexShape.embeddingUpNat.f (m + 1) = i + 1 := by simp [← hm]
    rw [K.extend_d_eq emb hm hm']
    apply (transportBoundary f _ _ _ _).mpr
    apply hb
    intro z
    specialize hx z
    rw [(Y z).extend_d_eq emb hm hm', HomologicalComplex.extendMap_f _ emb hm',
      transportBoundary] at hx
    rw [← ModuleCat.comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at hx
    exact hx
  by_cases h' : ∃ m, ComplexShape.embeddingUpNat.f m = i + 1
  · obtain ⟨m, hm⟩ := h'
    let e := (K.extendXIso emb hm).toLinearEquiv
    obtain ⟨y, hy⟩ := hf m (e x) (fun z => by
      have := ModuleCat.isZero_iff_subsingleton.mp
        ((Y z).isZero_extend_X emb i (not_exists.mp h))
      obtain ⟨a, b, hb'⟩ := hx z
      rw [Subsingleton.elim a 0, map_zero, zero_add, HomologicalComplex.extendMap_f _ emb hm] at hb'
      let v := (Y z).extendXIso emb hm
      refine ⟨v.hom b, ?_⟩
      dsimp only [v]
      rw [← map_smul, ← hb', ← ModuleCat.comp_apply, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl)
    exact ⟨0, e.symm y, by rw [map_zero, zero_add, ← map_smul, hy, e.symm_apply_apply]⟩
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb (i + 1) (not_exists.mp h'))
  exact ⟨0, 0, Subsingleton.elim _ _⟩

/-- Paper: BMS Lemma 9.13, pp. 76–77. A family of maps of complexes in nonnegative degrees is jointly
injective on the cohomology of the derived reduction modulo `f`, in every degree including degree zero,
if it detects divisibility by `f` and boundaries modulo `f`. The coefficient ring may be in any
universe. -/
theorem reduction_injective (g : ∀ z, K ⟶ Y z) (hr : ∀ i, IsSMulRegular (K.X i) f)
    (hf : ∀ i (x : K.X i), (∀ z, ∃ y, f • y = (g z).f i x) → ∃ y, f • y = x)
    (hb : ∀ i (x : K.X (i + 1)),
      (∀ z, BoundaryMod f ((Y z).d i (i + 1)) ((g z).f (i + 1) x)) →
        BoundaryMod f (K.d i (i + 1)) x) (j : ℤ) (x : (koszulModObj f (L)).homology j)
    (hx : ∀ z, HomologicalComplex.homologyMap
      ((koszulModComplex f).map (HomologicalComplex.extendMap (g z) emb)) j x = 0) : x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨v, rfl⟩ := reductionClass_surj f (L) (i + 1) x
  apply (pairTest f (L) i (extendRegular f K hr _) v).mpr
  apply detectExtended f K Y g hf hb
  intro z
  have hz := hx z
  rw [reductionClass_map] at hz
  obtain ⟨a, b, ha, _⟩ := (reductionClass_zero f _ i _).mp hz
  exact ⟨a, -b, by rw [smul_neg, ← sub_eq_add_neg]; exact ha.symm⟩

end Detection

/-- Paper: BMS Lemma 9.13, p. 77. The cohomology of the derived reduction modulo `f` of a complex in
nonnegative degrees has no nonzero element killed by the squares of all `s n`, if divisibility by `f` and
boundaries modulo `f` have this property. Degree zero is included. -/
theorem reduction_separated (s : ℕ → A) (hr : ∀ i, IsSMulRegular (K.X i) f)
    (hf : ∀ i (x : K.X i), (∀ n, ∃ y, f • y = (s n) ^ 2 • x) → ∃ y, f • y = x)
    (hb : ∀ i (x : K.X (i + 1)), (∀ n, BoundaryMod f (K.d i (i + 1)) ((s n) ^ 2 • x)) →
      BoundaryMod f (K.d i (i + 1)) x) (j : ℤ) :
    Coefficient.Separated s ((koszulModObj f (L)).homology j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have reg := extendRegular f K hr
  intro z hz
  obtain ⟨w, rfl⟩ := reductionClass_surj f (L) (i + 1) z
  have hw (n : ℕ) : BoundaryMod f ((L).d i (i + 1)) ((s n) ^ 2 • w.val.1) :=
    (pairTest f (L) i (reg _) ((s n) ^ 2 • w)).mp ((map_smul _ _ _).trans (hz n))
  apply (pairTest f (L) i (reg _) w).mpr
  by_cases h : ∃ m, ComplexShape.embeddingUpNat.f m = i
  · obtain ⟨m, hm⟩ := h
    have hm' : ComplexShape.embeddingUpNat.f (m + 1) = i + 1 := by simp [← hm]
    rw [K.extend_d_eq emb hm hm'] at hw ⊢
    apply (transportBoundary f _ _ _ _).mpr
    apply hb m
    intro n
    rw [← map_smul]
    exact (transportBoundary f _ _ _ _).mp (hw n)
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb i (not_exists.mp h))
  by_cases h' : ∃ m, ComplexShape.embeddingUpNat.f m = i + 1
  · obtain ⟨m, hm⟩ := h'
    let e := (K.extendXIso emb hm).toLinearEquiv
    obtain ⟨y, hy⟩ := hf m (e w.val.1) (fun n => by
      obtain ⟨a, b, hb'⟩ := hw n
      rw [Subsingleton.elim a 0, map_zero, zero_add] at hb'
      exact ⟨e b, by rw [← map_smul, ← hb', map_smul]⟩)
    exact ⟨0, e.symm y, by rw [map_zero, zero_add, ← map_smul, hy, e.symm_apply_apply]⟩
  have := ModuleCat.isZero_iff_subsingleton.mp (K.isZero_extend_X emb (i + 1) (not_exists.mp h'))
  exact ⟨0, 0, Subsingleton.elim _ _⟩

end Extension

end Masullo.Foundations.PrismaticSite.LocalizedWeights
