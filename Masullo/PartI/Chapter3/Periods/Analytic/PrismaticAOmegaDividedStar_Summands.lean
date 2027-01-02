module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTotal

/-!
# Divisibility on a total complex

Paper: Complete I.3.5.3.1, pp. 102–103. The quotient map detects the factor. The argument applies to every summand without choosing a concrete coproduct.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open Masullo.ADII Masullo.ADII.Affine ToricPresentation MvPolynomial

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

theorem total_mem {m : ℕ} (P : Submodule S (U.affineTotal.X m))
    (hi : ∀ (b a : ℕ) (hm : b+a = m) (x : (U.column b).X a),
      U.bicomplex.ιTotal π b a m hm x ∈ P) (x : U.affineTotal.X m) : x ∈ P := by
  let q : U.affineTotal.X m ⟶ ModuleCat.of S ((U.affineTotal.X m) ⧸ P) :=
    ModuleCat.ofHom P.mkQ
  have hq : q = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro b a hm
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hi b a hm y)
  exact (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom hq x)

theorem total_divisible {m : ℕ} {Y : ModuleCat.{0} S} (f : U.affineTotal.X m ⟶ Y) (d : S)
    (hi : ∀ (b a : ℕ) (hm : b+a = m) (x : (U.column b).X a),
      ∃ y : Y, f (U.bicomplex.ιTotal π b a m hm x) = d • y)
    (x : U.affineTotal.X m) : ∃ y : Y, f x = d • y := by
  let P : Submodule S (U.affineTotal.X m) :=
    (LinearMap.range (d • LinearMap.id : Y →ₗ[S] Y)).comap f.hom
  have hx := total_mem U P (fun b a hm u => by
    obtain ⟨y,hy⟩ := hi b a hm u
    exact ⟨y,hy.symm⟩) x
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,hy.symm⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
