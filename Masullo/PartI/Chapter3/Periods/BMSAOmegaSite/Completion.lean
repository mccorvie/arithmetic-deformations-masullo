module

public import Masullo.Foundations.ChartSite.Cohomology
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Products

/-!
# Derived p-completion of a sheaf

BMS1 Definition 5.4(vi) and Remark 5.5, pp. 46–47. Work in the category
of towers of sheaves, so the derived limit sees the derived products in
the sheaf category. No exactness of countable products is needed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] HasDerivedCategory.standard

section Towers
variable {C : Type*} [Category* C] [Abelian C] (p : ℕ) (M : C)

/-- The degree −1 term of the Koszul tower. The map from level n to
level m is multiplication by p^(n-m). -/
@[expose] def pPowerTower : ℕᵒᵖ ⥤ C where
  obj _ := M
  map {n m} _ := (p ^ (n.unop - m.unop)) • 𝟙 M
  map_id n := by simp only [Nat.sub_self, pow_zero, one_smul]
  map_comp {n m k} f g := by
    have h : m.unop ≤ n.unop := leOfHom f.unop
    have h' : k.unop ≤ m.unop := leOfHom g.unop
    rw [show n.unop - k.unop = (n.unop - m.unop) + (m.unop - k.unop) by omega,
      pow_add, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, mul_smul]

/-- Multiplication by p^n as a single arrow of towers. -/
@[expose] def pPowerDifferential : pPowerTower p M ⟶ (Functor.const ℕᵒᵖ).obj M where
  app n := p ^ n.unop • 𝟙 M
  naturality n m f := by
    have h : m.unop ≤ n.unop := leOfHom f.unop
    change (p ^ (n.unop - m.unop) • 𝟙 M) ≫ (p ^ m.unop • 𝟙 M) = (p ^ n.unop • 𝟙 M) ≫ 𝟙 M
    rw [Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, ← pow_add,
      Nat.sub_add_cancel h, Category.comp_id]

/-- Coherent system of derived reductions M ⊗ᴸ ℤ/pⁿ in degrees −1 and 0. -/
@[expose] def pKoszulTower : CochainComplex.Plus (ℕᵒᵖ ⥤ C) :=
  let d := (CochainComplex.singleFunctor _ 0).map (pPowerDifferential p M)
  ⟨CochainComplex.mappingCone d, -1, CochainComplex.isStrictlyGE_mappingCone d 0 0 (-1)⟩

end Towers

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {A : Type 1} [CommRing A]

theorem enoughTowerInjectives (J : GrothendieckTopology C) (A : Type 1) [CommRing A] :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) := by
  let : HasProducts.{0} (Sheaf J (ModuleCat.{1} A)) :=
    has_smallest_products_of_hasProducts
  exact Masullo.ADIV.CoefficientReduction.enoughDiagrams

/-- Paper: BMS1 Definition 5.4(vi), p. 46. Derived inverse limit of the
two-term Koszul tower, taken in sheaves of modules. -/
@[expose] def derivedPCompletion (p : ℕ) (M : Sheaf J (ModuleCat.{1} A)) :
    DerivedCategory.Plus (Sheaf J (ModuleCat.{1} A)) := by
  letI : HasLimitsOfShape ℕᵒᵖ (Sheaf J (ModuleCat.{1} A)) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  letI := enoughTowerInjectives J A
  letI : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact lim.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (pKoszulTower p M))

end Masullo.Foundations.PrismaticSite
