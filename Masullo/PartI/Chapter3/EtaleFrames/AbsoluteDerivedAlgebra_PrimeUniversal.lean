module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Frobenius
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Family
import StacksFrontier.Homology.DerivedComplete.CompleteIdeal
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-!
# The p-power unit has the derived universal property

Paper: Complete I.3.5.2.2, p. 101. The alternating cochains of the algebra limit compute the same
completion as the normalized cochains of the (p,h)-adic model.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
local notation "C" => Affine.commonFunctor
local notation "U" => AbsoluteTaylor.universal
local notation "res" g:max => homMk (arrow g)
local notation "wh" => Functor.whiskeringRight SimplexCategory (CommAlgCat Sh) (CommAlgCat Sh)

open PrincipalTower
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "pt" p:max => ((p : ℕ) : Sh)


open Pretriangulated CochainComplex

section
variable {R : Type} [CommRing R] (r : R)
local notation "D" => DerivedCategory (ModuleCat R : Type 1)

private theorem orthogonal {M X : D}
    (hM : IsIso (r • 𝟙 M)) (hX : IsDerivedCompleteAt X r) (φ : M ⟶ X) : φ = 0 := by
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hX _ φ
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv (r • 𝟙 M) ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩

private theorem universal_of_cone {K L : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : K ⟶ L) (hi : IsIso (r • 𝟙 (Q.obj (mappingCone f))))
    {X : D} (hX : IsDerivedCompleteAt X r) :
    Function.Bijective (fun g : Q.obj L ⟶ X => Q.map f ≫ g) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  constructor
  · intro φ ψ h
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ hT (φ - ψ) (by
      change Q.map f ≫ (φ - ψ) = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    apply sub_eq_zero.mp
    rw [hχ, orthogonal r hi hX χ, comp_zero]
  · intro ψ
    have hs := (CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isIso (r • 𝟙 (Q.obj (mappingCone f)))
    rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hs
    obtain ⟨χ, hχ⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ
      (orthogonal r hs hX _)
    exact ⟨χ, hχ.symm⟩

theorem completion_unique {X L Z T : D} (u : X ⟶ L) (q : Z ⟶ T) (e : X ≅ Z) (f : L ⟶ T)
    (h : u ≫ f = e.hom ≫ q) (hL : IsDerivedCompleteAt L r)
    (hT : IsDerivedComplete (Ideal.span {r}) T)
    (hu : ∀ K : D, IsDerivedCompleteAt K r → Function.Bijective (fun g : L ⟶ K => u ≫ g))
    (hq : ∀ K : D, IsDerivedComplete (Ideal.span {r}) K →
      Function.Bijective (fun g : T ⟶ K => q ≫ g)) :
    IsIso f := by
  have hL' : IsDerivedComplete (Ideal.span {r}) L := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [mul_comm]
    exact isDerivedCompleteAt_smul y hL
  obtain ⟨g, hg⟩ := (hq L hL').surjective (e.inv ≫ u)
  change q ≫ g = e.inv ≫ u at hg
  refine ⟨⟨g, (hu L hL).injective ?_, (hq T hT).injective ?_⟩⟩
  · change u ≫ f ≫ g = u ≫ 𝟙 _
    rw [← Category.assoc, h, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · change q ≫ g ≫ f = q ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, h, Iso.inv_hom_id_assoc, Category.comp_id]

end

variable (p : Nat.Primes) (Y : SmoothZ)
local notation "X" => Affine.commonFunctor.obj Y

theorem prime_universal (K : DerivedCategory (ModuleCat.{0} Sh))
    (hK : IsDerivedCompleteAt K (pt p)) :
    Function.Bijective (fun g : Q.obj (A (completed (pt p) X)) ⟶ K =>
      Q.map (Amap (unit (pt p) X)) ≫ g) :=
  universal_of_cone (pt p) _ (completion_test (pt p) X (common_p Y p)).2 hK

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
