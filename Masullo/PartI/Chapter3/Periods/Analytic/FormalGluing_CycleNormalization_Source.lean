module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective

/-!
# Representatives on the punctured algebraic source

Paper: Complete I.3.5.3.2–3, pp. 103–104. Transport the classes of big cycles back
along the kernel identification and identify their small-site coefficient map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
open CategoryTheory Limits Abelian HomologicalComplex Support Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic TorsionTotal
open Stacks.ConstantSheaf
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))
local notation "Zm(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : (AddCommGrpCat : Type 2))
variable (m : ℕ) [NeZero m] (X : Scheme.{0})
local notation "B" => (big m : CochainComplex (Sheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁) ℕ)
local notation "G" => atScheme (op X)

/-- The section of first cohomology induced by reduction of integers. -/
@[expose] def smallUnit : Zm(m) ⟶ ((B).homology 1).obj.obj (op X) :=
  constantSheafSection _ _ Zm(m) X ≫ (bigFirst m).inv.hom.app (op X)

instance smallUnitIso :
    IsIso (fromConstant X ((B).homology 1) Zm(m) (smallUnit m X)) := by
  have : IsIso (fromConstant X (coefficients m) Zm(m)
      (constantSheafSection _ _ Zm(m) X)) := fromConstant_constant (X := X) Zm(m)
  unfold smallUnit
  erw [← fromConstant_comp _ _ (bigFirst m).inv]
  infer_instance

/-- The actual classes of sections of big cycles in the punctured complex. -/
@[expose] def cyclesRepresentative (n : ℕ) :
    (G).obj ((B).cycles (n+1)) ⟶ ((ProperPunctured.sections m).obj (op X)).homology (n+1) :=
  cyclesClass G m integers.cocomplex (n+1) ≫
    homologyMap ((part m _).map (valueIso integers.cocomplex (op X)).inv) (n+1)

/-- Every class has a representative, including for the modulus one. -/
theorem cyclesRepresentative_surjective (n : ℕ) :
    Function.Surjective (cyclesRepresentative m X n) := by
  let e := (part m _).mapIso (valueIso integers.cocomplex (op X))
  exact (homologyMapIso e (n+1)).addCommGroupIsoToAddEquiv.symm.surjective.comp
    (cyclesClass_surjective m integers.cocomplex G (n+1))

section
private theorem smallAcyclic : TermsAcyclic.{2} (restrictSmall X)
    ((constantSheaf X.smallEtaleTopology Ab₁).obj ℤ₁) B := by
  intro i j
  have := restrictSmall_injective X
  let C := constantSheaf X.smallEtaleTopology Ab₁
  have : PreservesFiniteLimits C :=
    comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have hm : Mono (m • 𝟙 ℤ₁) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y h
    exact ULift.down_injective (nsmul_right_injective (NeZero.ne m)
      (show m • x.down = m • y.down from congrArg ULift.down h))
  have hc : Mono (C.map (m • 𝟙 ℤ₁)) := inferInstance
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hc
  refine torsion_acyclic.{2} (restrictSmall X) _ hc (J := integers.cocomplex.X i) ?_ j
  apply (sheafToPresheaf _ _).epi_of_epi_map
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro U
  exact epi_sections.{_,_,1} _ m (NeZero.ne m) (integers.cocomplex.X i) U.unop
end

/-- The same big cycles exhaust the small-site classes. -/
theorem smallUnit_surjective (n : ℕ) :
    Function.Surjective (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)) :=
  sectionClass_surjective.{2} (smallUnit m) n (big_onlyFirst m) (smallAcyclic m X)

/-- The two projections kill exactly the same big cycles. -/
theorem smallUnit_kernel (n : ℕ) :
    (cyclesClass G m integers.cocomplex (n+1)).hom.ker =
      (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)).ker := by
  ext z
  exact (cyclesClass_eq_zero m integers.cocomplex G n z).trans
    (sectionClass_eq_zero (smallUnit m) n (big_onlyFirst m) (smallAcyclic m X) z).symm

end Masullo.Complete.BettiLattices.FormalGluing.ShiftedResolution
