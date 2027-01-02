module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Cochains
import StacksFrontier.Homology.DerivedComplete.CompleteIdeal
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal

/-!
# Scalar powers on cosimplicial Taylor algebras

Paper: Complete I.3.5.1.1 and I.3.5.2.2, pp. 98–100.
Use one construction for powers of h and of p. In the complete case
the original algebra maps equivalently to the resulting limit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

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
open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "hs" => algebraMap S Sh h
local notation "U" => universal


@[expose] def algebra (X : Nerve) : (DSh).obj _⦋0⦌ :=
  (U).functor.app (.op ⦋0⦌) (nerveEquiv.symm X)

@[expose] def arrow {X Y : Nerve} (f : X ⟶ Y) : Edge (algebra X) (algebra Y) :=
  (nerve.edgeMk f).map (U).functor


section

open Pretriangulated CochainComplex
variable {R : Type} [CommRing R] {t : R}
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Q₀" => DerivedCategory.Q (C := (ModuleCat R : Type 1))

private theorem complete_ideal {K : DerivedCategory (ModuleCat.{0} R)} (hK : IsDerivedCompleteAt K t) :
    IsDerivedComplete (Ideal.span {t}) K := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [mul_comm]
  exact isDerivedCompleteAt_smul a hK

private theorem iso_of_cone {K L : Cx} (f : K ⟶ L)
    (hK : IsDerivedCompleteAt ((Q₀).obj K) t) (hL : IsDerivedCompleteAt ((Q₀).obj L) t)
    (hf : IsIso (t • 𝟙 ((Q₀).obj (mappingCone f)))) : QuasiIso f := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  have ht : t ∈ Ideal.span {t} := Ideal.mem_span_singleton_self _
  have hc : IsDerivedCompleteAt ((Q₀).obj (mappingCone f)) t :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
      (isDerivedComplete_shift _ (complete_ideal hK) 1 t ht)
      (isDerivedComplete_shift _ (complete_ideal hL) 1 t ht)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  change IsZero ((Q₀).obj (mappingCone f))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc _ (𝟙 _)
  let m := t • 𝟙 ((Q₀).obj (mappingCone f))
  exact Function.bijective_iff_has_inverse.mpr ⟨fun g => inv m ≫ g,
    fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩


end

variable (t : Sh) (X : Nerve)

local notation "T" => tower t X

/-- The diagram of cosimplicial algebras reduced modulo scalar powers. -/
@[expose] def completed : Nerve := limit T

/-- Reduction of the cochains at every power. -/
@[expose] def unit : X ⟶ completed t X := limit.lift T (reductions t X)

theorem unit_proj (n : ℕᵒᵖ) :
    unit t X ≫ limit.π T n = (reductions t X).π.app n :=
  limit.lift_π _ _

theorem completion_test (hX : ∀ a, IsSMulRegular (X.obj a) t) :
    IsDerivedCompleteAt (Q.obj (A (completed t X))) t ∧
      IsIso (t • 𝟙 (Q.obj (CochainComplex.mappingCone (Amap (unit t X))))) := by
  have := preserveAC (J := ℕᵒᵖ)
  refine TaylorQuotients.strictCompletion ((AC).mapCone (limit.cone T))
    (isLimitOfPreserves (AC) (limit.isLimit _)) (Amap (unit t X))
    (regular t X hX) ?_
  intro n i
  have e : Amap (unit t X) ≫ Amap (limit.π T (op n)) =
      Amap ((reductions t X).π.app (op n)) :=
    ((AC).map_comp _ _).symm.trans (congrArg (AC).map (unit_proj t X (op n)))
  change Function.Surjective ((Amap (unit t X) ≫ Amap (limit.π T (op n))).f i) ∧
    ∀ x, (Amap (unit t X) ≫ Amap (limit.π T (op n))).f i x = 0 ↔ ∃ y, t^n • y = x
  rw [e]
  exact cochain_quotient t X n i

theorem unit_quasiIso (hX : ∀ a, IsSMulRegular (X.obj a) t)
    (hc : IsDerivedCompleteAt (Q.obj (A X)) t) : QuasiIso (Amap (unit t X)) :=
  iso_of_cone _ hc (completion_test t X hX).1 (completion_test t X hX).2

end Masullo.Complete.EInfinity.AbsoluteTaylor
