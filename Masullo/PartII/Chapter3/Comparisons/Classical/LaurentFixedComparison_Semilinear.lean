module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Localization
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Inversion

/-!
# Frobenius after reduction and inversion of `e`

Complete, Theorem II.3.8.4.1 and Equations (II.3.8.4.3)–(II.3.8.4.4), p. 211 (`2:thm:p-etale`,
lines 17484–17523).

Let `φ` be an endomorphism of `S` with `φ e ≡ e ^ n` modulo `p`. A `φ`-semilinear map `a` on an
object `X` of the derived category induces one on the derived reduction of `X` modulo `p ^ r`. There
`φ e` is invertible as soon as `e` is, so the semilinear map extends uniquely to the localization
`(X ⊗ᴸ ℤ/p ^ r)[1/e]`. This is the action of Frobenius in the proof of the theorem. Inversion of `e`
is carried out after the reduction, and no Frobenius on the localization of `X` itself is used.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ElementInversion

open CategoryTheory CategoryTheory.Limits SemilinearBaseChange FiniteFixed
attribute [local instance] HasDerivedCategory.standard

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation "Fgt(" S ")" => forget₂ (ModuleCat S) AddCommGrpCat

section Nilpotent

variable {S : Type u} [CommRing S] {e f : S} {p n : ℕ}

/-- If `e` is invertible on an object annihilated by a power of `p`, then so is every element
congruent to a power of `e` modulo `p`. -/
theorem inverts_of_congruent (h : (p : S) ∣ f - e ^ n) {X : DerivedCategory (ModuleCat.{u} S)}
    (hX : IsIso (e • 𝟙 X)) (k : ℕ) (hk : (p ^ k) • 𝟙 X = 0) : IsIso (f • 𝟙 X) := by
  obtain ⟨c, hc⟩ := h
  let α := algebraMap S (End X)
  have ha (s : S) : α s = End.of (s • 𝟙 X) := rfl
  have h₁ : IsUnit (α e) := (isUnit_iff_isIso _).mpr hX
  have h₂ : IsNilpotent (α (p * c)) := by
    refine ⟨k, ?_⟩
    have hp : α ((p ^ k : ℕ) : S) = 0 := by
      rw [ha, Nat.cast_smul_eq_nsmul, hk]
      rfl
    rw [← map_pow, mul_pow, map_mul, ← Nat.cast_pow, hp, zero_mul]
  have h₃ : f = e ^ n + p * c := by rw [← hc, add_sub_cancel]
  have h₄ : IsUnit (α f) := by
    rw [h₃, map_add, map_pow]
    exact h₂.isUnit_add_left_of_commute (h₁.pow n) (by
      rw [← map_pow]
      exact (Algebra.commutes _ _).symm)
  exact (isUnit_iff_isIso _).mp h₄

end Nilpotent

section Semilinear

variable {S : Type u} [CommRing S] (φ : S →+* S)

/-- A semilinear map on derived reductions modulo `m`. -/
@[expose] def reducedSemilinear (m : ℕ) {X X' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X') :
    (FiniteFixed.derivedReduction m).obj X ⟶
      (res φ).obj ((FiniteFixed.derivedReduction m).obj X') :=
  (FiniteFixed.derivedReduction m).map a ≫ (mapReduction (U φ) m).hom.app X'

/-- A square of semilinear maps gives a square of semilinear maps on derived reductions. -/
theorem reducedSemilinear_square (m : ℕ) {X X' Y Y' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X') (b : Y ⟶ (res φ).obj Y') (g : X ⟶ Y) (g' : X' ⟶ Y')
    (h : a ≫ (res φ).map g' = g ≫ b) :
    reducedSemilinear φ m a ≫ (res φ).map ((FiniteFixed.derivedReduction m).map g') =
      (FiniteFixed.derivedReduction m).map g ≫ reducedSemilinear φ m b := by
  have hn := (mapReduction (U φ) m).hom.naturality g'
  simp only [Functor.comp_map] at hn
  rw [reducedSemilinear, reducedSemilinear, Category.assoc, ← hn, ← Functor.map_comp_assoc, h,
    Functor.map_comp, Category.assoc]

variable {φ} {e : S}

/-- A semilinear map extends uniquely along inversions of `e`, provided `φ e` is invertible on the
target. -/
theorem IsInversion.semilinear_existsUnique {X X' Y Y' : DerivedCategory (ModuleCat.{u} S)}
    {f : X ⟶ Y} (hf : IsInversion e f) (f' : X' ⟶ Y') (h : IsIso (φ e • 𝟙 Y'))
    (a : X ⟶ (res φ).obj X') :
    ∃! F : Y ⟶ (res φ).obj Y', f ≫ F = a ≫ (res φ).map f' :=
  (hf.bijective (restrict_inverts φ e h)).existsUnique _

/-- Derived reduction modulo `m` followed by inversion of `e`: the functor `(X ⊗ᴸ ℤ/m)[1/e]`. -/
@[expose] def reduceInvert (e : S) (m : ℕ) :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  FiniteFixed.derivedReduction m ⋙ invert e

/-- The map from the derived reduction to its localization. -/
@[expose] def reduceToInvert (e : S) (m : ℕ) :
    FiniteFixed.derivedReduction (C := ModuleCat.{u} S) m ⟶ reduceInvert e m :=
  Functor.whiskerLeft (FiniteFixed.derivedReduction m) (toInvert e)

/-- The map from the derived reduction to its localization is an inversion of `e`. -/
theorem reduceToInvert_isInversion (m : ℕ) (X : DerivedCategory (ModuleCat.{u} S)) :
    IsInversion e ((reduceToInvert e m).app X) :=
  toInvert_isInversion e _

/-- A multiple of the identity which vanishes on an object vanishes on its localization. -/
theorem IsInversion.nsmul_eq_zero {X Y : DerivedCategory (ModuleCat.{u} S)} {f : X ⟶ Y}
    (hf : IsInversion e f) {n : ℕ} (h : n • 𝟙 X = 0) : n • 𝟙 Y = 0 := by
  apply (hf.bijective hf.inverts).injective
  change f ≫ (n • 𝟙 Y) = f ≫ 0
  rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← Category.id_comp f,
    ← Preadditive.nsmul_comp, h, zero_comp]

variable {p n : ℕ}

/-- Paper: Complete Theorem II.3.8.4.1 (proof), p. 211. The image `φ e` is invertible on every
localization at `e` of a derived reduction modulo `p ^ r`. -/
theorem IsInversion.frobenius_inverts (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X Y : DerivedCategory (ModuleCat.{u} S)} {f : (FiniteFixed.derivedReduction (p ^ r)).obj X ⟶ Y}
    (hf : IsInversion e f) : IsIso (φ e • 𝟙 Y) :=
  inverts_of_congruent hφ hf.inverts (r + r) (hf.nsmul_eq_zero (by
    rw [pow_add]
    exact nsmul_derivedReduction _ X))

/-- Paper: Complete Theorem II.3.8.4.1 (proof), p. 211. The semilinear map on the reduction modulo
`p ^ r` extends uniquely to the localization at `e`. -/
theorem invertedSemilinear_existsUnique (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X') :
    ∃! F : (reduceInvert e (p ^ r)).obj X ⟶ (res φ).obj ((reduceInvert e (p ^ r)).obj X'),
      (reduceToInvert e (p ^ r)).app X ≫ F =
        reducedSemilinear φ (p ^ r) a ≫ (res φ).map ((reduceToInvert e (p ^ r)).app X') :=
  (reduceToInvert_isInversion _ X).semilinear_existsUnique _
    ((reduceToInvert_isInversion _ X').frobenius_inverts hφ r) _

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The semilinear map on `(X ⊗ᴸ ℤ/p ^ r)[1/e]`
induced by a semilinear map on `X`. -/
def invertedSemilinear (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X') :
    (reduceInvert e (p ^ r)).obj X ⟶ (res φ).obj ((reduceInvert e (p ^ r)).obj X') :=
  (invertedSemilinear_existsUnique hφ r a).exists.choose

/-- The semilinear map on the localization extends the one on the reduction. -/
theorem reduceToInvert_semilinear (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X') :
    (reduceToInvert e (p ^ r)).app X ≫ invertedSemilinear hφ r a =
      reducedSemilinear φ (p ^ r) a ≫ (res φ).map ((reduceToInvert e (p ^ r)).app X') :=
  (invertedSemilinear_existsUnique hφ r a).exists.choose_spec

/-- The semilinear map on the localization is characterized by its restriction to the reduction. -/
theorem invertedSemilinear_unique (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X')
    (F : (reduceInvert e (p ^ r)).obj X ⟶ (res φ).obj ((reduceInvert e (p ^ r)).obj X')) :
    F = invertedSemilinear hφ r a ↔ (reduceToInvert e (p ^ r)).app X ≫ F =
      reducedSemilinear φ (p ^ r) a ≫ (res φ).map ((reduceToInvert e (p ^ r)).app X') :=
  ⟨fun h => h ▸ reduceToInvert_semilinear hφ r a, fun h =>
    (invertedSemilinear_existsUnique hφ r a).unique h (reduceToInvert_semilinear hφ r a)⟩

/-- Let `g : X ⟶ Y` be a map which becomes an inversion of `e` modulo `p ^ r`. The induced
isomorphism `(X ⊗ᴸ ℤ/p ^ r)[1/e] ≅ Y ⊗ᴸ ℤ/p ^ r` intertwines the semilinear maps if `g` does. -/
theorem invertedSemilinear_iso (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' Y Y' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X')
    (b : Y ⟶ (res φ).obj Y') {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (hg : IsInversion e ((FiniteFixed.derivedReduction (p ^ r)).map g))
    (hg' : IsInversion e ((FiniteFixed.derivedReduction (p ^ r)).map g'))
    (h : a ≫ (res φ).map g' = g ≫ b) :
    invertedSemilinear hφ r a ≫ (res φ).map hg'.iso.hom =
      hg.iso.hom ≫ reducedSemilinear φ (p ^ r) b := by
  have h₁ : (reduceToInvert e (p ^ r)).app X ≫ hg.iso.hom = _ := hg.toInvert_iso
  have h₂ : (reduceToInvert e (p ^ r)).app X' ≫ hg'.iso.hom = _ := hg'.toInvert_iso
  apply ((reduceToInvert_isInversion (p ^ r) X).bijective
    (restrict_inverts φ e (hg'.frobenius_inverts hφ r))).injective
  change (reduceToInvert e (p ^ r)).app X ≫ _ ≫ _ = (reduceToInvert e (p ^ r)).app X ≫ _ ≫ _
  have h₃ := ((res φ).map_comp ((reduceToInvert e (p ^ r)).app X') hg'.iso.hom).symm.trans
    (congrArg (res φ).map h₂)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (res φ).map hg'.iso.hom)
    (reduceToInvert_semilinear hφ r a)).trans ((Category.assoc _ _ _).trans
      ((congrArg (reducedSemilinear φ (p ^ r) a ≫ ·) h₃).trans ?_)))
  exact (reducedSemilinear_square φ _ a b g g' h).trans
    ((congrArg (· ≫ reducedSemilinear φ (p ^ r) b) h₁).symm.trans (Category.assoc _ _ _))

/-- Functoriality of the semilinear map on the localization. -/
theorem invertedSemilinear_square (hφ : (p : S) ∣ φ e - e ^ n) (r : ℕ)
    {X X' Y Y' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X')
    (b : Y ⟶ (res φ).obj Y') (g : X ⟶ Y) (g' : X' ⟶ Y')
    (h : a ≫ (res φ).map g' = g ≫ b) :
    invertedSemilinear hφ r a ≫ (res φ).map ((reduceInvert e (p ^ r)).map g') =
      (reduceInvert e (p ^ r)).map g ≫ invertedSemilinear hφ r b := by
  apply ((reduceToInvert_isInversion (p ^ r) X).bijective (restrict_inverts φ e
    ((reduceToInvert_isInversion (p ^ r) Y').frobenius_inverts hφ r))).injective
  change (reduceToInvert e (p ^ r)).app X ≫ _ ≫ _ = (reduceToInvert e (p ^ r)).app X ≫ _ ≫ _
  have h₁ := (reduceToInvert e (p ^ r)).naturality g
  have h₂ := (reduceToInvert e (p ^ r)).naturality g'
  rw [← Category.assoc, reduceToInvert_semilinear, Category.assoc, ← Functor.map_comp, ← h₂,
    ← Category.assoc, ← h₁, Category.assoc, reduceToInvert_semilinear, Functor.map_comp,
    ← Category.assoc, reducedSemilinear_square φ _ a b g g' h, Category.assoc]

end Semilinear

section Underlying

variable {S : Type u} [CommRing S] (φ : S →+* S)

/-- The underlying map of abelian groups of a semilinear map. -/
@[expose] def underlying {X X' : DerivedCategory (ModuleCat.{u} S)} (a : X ⟶ (res φ).obj X') :
    (Fgt(S)).mapDerivedCategory.obj X ⟶ (Fgt(S)).mapDerivedCategory.obj X' :=
  (Fgt(S)).mapDerivedCategory.map a ≫ (derivedForget φ).hom.app X'

/-- A square of semilinear maps gives a square of underlying maps. -/
theorem underlying_square {X X' Y Y' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X') (b : Y ⟶ (res φ).obj Y') (g : X ⟶ Y) (g' : X' ⟶ Y')
    (h : a ≫ (res φ).map g' = g ≫ b) :
    underlying φ a ≫ (Fgt(S)).mapDerivedCategory.map g' =
      (Fgt(S)).mapDerivedCategory.map g ≫ underlying φ b := by
  have hn := (derivedForget φ).hom.naturality g'
  simp only [Functor.comp_map] at hn
  rw [underlying, underlying, Category.assoc, ← hn, ← Functor.map_comp_assoc, h, Functor.map_comp,
    Category.assoc]

/-- The underlying map of the semilinear map on reductions is the reduction of the underlying
map. -/
theorem underlying_reducedSemilinear (m : ℕ) {X X' : DerivedCategory (ModuleCat.{u} S)}
    (a : X ⟶ (res φ).obj X') :
    (mapReduction (Fgt(S)) m).hom.app X ≫ underlying φ (reducedSemilinear φ m a) =
      (FiniteFixed.derivedReduction m).map (underlying φ a) ≫
        (mapReduction (Fgt(S)) m).hom.app X' := by
  have hn := (mapReduction (Fgt(S)) m).hom.naturality a
  have hc := mapReduction_comp (U φ) m (Fgt(S)) (Fgt(S)) (restrictForget φ) X'
  simp only [Functor.comp_map] at hn
  rw [underlying, underlying, reducedSemilinear, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, ← reassoc_of% hn]
  exact congrArg _ hc

end Underlying

end Masullo.ADIV.PrimeComparison.ElementInversion
