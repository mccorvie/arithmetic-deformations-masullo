module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorFunctor

/-!
# Recovery from the tower on a complete simplex

Paper: Complete I.3.5.5.1, p. 107. On each cosimplicial term, reconstruct an
actual compatible tuple of residues over the original ground ring.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct


open RelativeTower PrincipalTower

variable {B K : Type} [CommRing B] [CommRing K]
  (X : SimplexCategory ⥤ CommAlgCat.{0} B) (a : SimplexCategory) (b : B)

local notation "M" => (X.obj a)

/-- The sequence of powers of one element, starting at 1. -/
@[expose] def powerPrecision (b : B) : Precision B where
  step n := b ^ n
  dvd h := pow_dvd_pow b h

local notation "T" => (powerPrecision b)
local notation "QT" => stages T X
local notation "Y" => (Functor.obj (complete T) X)
local notation "u" => NatTrans.app (completionMap T X) a
local notation "q" n:max => NatTrans.app (projectAt T X n) a
local notation "π" n:max => NatTrans.app (limit.π QT (op n)) a

theorem component_fac (n : ℕ) (x : M) : (π n) ((u) x) = (q n) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (completionMap_π T X (op n)) a) x

private theorem component_ext (x y : (Y).obj a)
    (h : ∀ n : ℕ, (π n) x = (π n) y) : x = y := by
  let V := (evaluation SimplexCategory (CommAlgCat.{0} B)).obj a
  have : PreservesLimits (forget (CommAlgCat.{0} B)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of B)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  exact Concrete.isLimit_ext _ (isLimitOfPreserves V (limit.isLimit QT)) x y (fun i => h i.unop)

private theorem component_le {m n : ℕ} (h : m ≤ n) (x y : (Y).obj a)
    (e : (π n) x = (π n) y) : (π m) x = (π m) y := by
  let f := (homOfLE h).op
  have eq (z : (Y).obj a) : (((QT).map f).app a) ((π n) z) = (π m) z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (limit.w QT f) a) z
  exact (eq x).symm.trans ((congrArg (((QT).map f).app a) e).trans (eq y))

variable (r : K) [Module K (X.obj a)]

private theorem smul_pow (h : ∀ x : M, b • x = r • x) (n : ℕ) (x : M) :
    b ^ n • x = r ^ n • x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, h]

private theorem congruence (h : ∀ x : M, b • x = r • x) (n : ℕ) (x y : M) :
    (q n) x = (q n) y ↔ x ≡ y [SMOD ((Ideal.span {r}) ^ n • ⊤ : Submodule K M)] := by
  change (project (b^n) 1 M).hom x = (project (b^n) 1 M).hom y ↔ _
  rw [← sub_eq_zero, ← map_sub, project_zero, pow_one, SModEq.sub_mem,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, Submodule.mem_top, (smul_pow X a b r h n z).symm.trans hz⟩,
    fun ⟨z, _, hz⟩ => ⟨z, (smul_pow X a b r h n z).trans hz⟩⟩

/-- Recognize completion at a scalar b using completeness for another scalar
whose action agrees with b. This applies to ℋ and R⟦h⟧ simultaneously. -/
theorem simplex_iso (h : ∀ x : M, b • x = r • x)
    (hc : IsAdicComplete (Ideal.span {r}) M) : IsIso u := by
  have e : Function.Bijective (u).hom := by
    constructor
    · intro x y hxy
      apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {r})).mpr
      intro n
      apply (congruence X a b r h n x y).mp
      exact (component_fac X a b n x).symm.trans
        ((congrArg (π n) hxy).trans (component_fac X a b n y))
    · intro y
      have lift (n : ℕ) : ∃ x : M, (π n) ((u) x) = (π n) y := by
        obtain ⟨x, hx⟩ := project_surj (b^n) 1 M ((π n) y)
        exact ⟨x, (component_fac X a b n x).trans hx⟩
      choose x hx using lift
      have hh {m n : ℕ} (hmn : m ≤ n) :
          x m ≡ x n [SMOD ((Ideal.span {r}) ^ m • ⊤ : Submodule K M)] := by
        apply (congruence X a b r h m _ _).mp
        rw [← component_fac, ← component_fac, hx m, component_le X a b hmn _ _ (hx n)]
      obtain ⟨z, hz⟩ := hc.prec' x hh
      refine ⟨z, component_ext X a b _ _ (fun n => ?_)⟩
      exact (component_fac X a b n z).trans (((congruence X a b r h n _ _).mpr (hz n)).symm.trans
        ((component_fac X a b n (x n)).symm.trans (hx n)))
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective (u).hom e)).isIso_hom

end Masullo.Complete.EInfinity.RelativeTaylor
