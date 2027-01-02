module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly

/-!
# The first projection of a divided Koszul map

Paper: Complete I.3.5.3.1, p. 102. Keep track of the powers of μ before localization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange

open CategoryTheory DerivedCategory Masullo.ADI.Scholze FixedAssembly
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (μ : R)
local notation "j₀" => ComplexShape.embeddingUpNat
local notation "J" => ComplexShape.Embedding.extendFunctor j₀ (ModuleCat R)

theorem extend_negative (A : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℤ) (hi : i < 0) :
    Subsingleton (((J).obj A).X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply A.isZero_extend_X j₀ i
  intro n hn
  apply hi.not_ge
  rw [← hn]
  exact Int.natCast_nonneg n

variable {A B C D : CochainComplex (ModuleCat.{0} R) ℕ}

theorem weighted (a : A ⟶ B) (d : (J).obj B ⟶ (etaComplex μ).obj ((J).obj C))
    (g : B ⟶ C) (r : C ⟶ D)
    (hd : ∀ (i : ℤ) (y : ((J).obj B).X i),
      μ ^ i.toNat • ((d.f i).hom y).val.1 = (((J).map g).f i).hom y)
    (i : ℤ) (z : ((J).obj A).X i) :
    μ ^ i.toNat • ((((J).map a ≫ d ≫ (etaComplex μ).map ((J).map r)).f i).hom z).val.1 =
      (((J).map (a ≫ g ≫ r)).f i).hom z := by
  rw [(J).map_comp, (J).map_comp]
  let y := (((J).map a).f i).hom z
  let t := (((J).map r).f i).hom
  exact (map_smul t (μ ^ i.toNat) ((d.f i).hom y).val.1).symm.trans (congrArg t (hd i y))

local notation "ρ" => (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ)

theorem representative (a : A ⟶ B) (d : (J).obj B ⟶ (etaComplex μ).obj ((J).obj C))
    (r : C ⟶ D) :
    ((Q.map ((J).map a) ≫ Q.map d ≫ (ρ).inv.app ((J).obj C)) ≫
      Q.map ((leta μ).map ((J).map r))) ≫ (ρ).hom.app ((J).obj D) =
    Q.map ((J).map a ≫ d ≫ (etaComplex μ).map ((J).map r)) := by
  have h : Q.map ((leta μ).map ((J).map r)) ≫ (ρ).hom.app ((J).obj D) =
      (ρ).hom.app ((J).obj C) ≫ Q.map ((etaComplex μ).map ((J).map r)) :=
    (ρ).hom.naturality _
  rw [Category.assoc, h, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    Q.map_comp, Q.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.UniverseChange
