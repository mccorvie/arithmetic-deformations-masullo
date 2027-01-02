module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodDividedAlgebra_Projection
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Localization

/-!
# Testing the integral lattice degree by degree

Paper: Complete I.3.5.3.1, pp. 102–103. For arbitrary complexes, including the negative degrees of the realization, keep the signed weight on the first coordinate of décalage.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex BarrattEccles Equiv External BEOperations

variable {R : CommRingCat.{0}} {r n : ℕ}
local notation "Op" r => Homogeneous (DGOperad.obj (BE R) r)
local notation "El" K => (Σ i : ℤ, ModuleCat.carrier (HomologicalComplex.X K i))

open Masullo.ADI.Scholze
namespace Integral
variable {A B : BEAlgebra R} {μ : R}

local notation "U" => etaObj μ B.X

theorem localize_injective (h : Regular μ B) (i : ℤ) : Function.Injective ((localize μ B h).map.f i).hom := by
  have := localize_isLocalizedModule μ B h i
  apply (IsLocalizedModule.injective_iff_isRegular (Submonoid.powers μ) _).mpr
  rintro ⟨_, n, rfl⟩
  exact (h i).pow n

theorem cancelPower (h : Regular μ B) (i : ℤ) (m : ℕ) :
    IsSMulRegular ((localized μ B h).X.X i) (μ^m) := by
  have := localize_isLocalizedModule μ B h i
  exact IsLocalizedModule.smul_injective ((localize μ B h).map.f i).hom
    (⟨μ^m,m,rfl⟩ : Submonoid.powers μ)

theorem balance (h : Regular μ B) (i : ℤ) (x : (U).X i) :
    μ^(-i).toNat • (toLocalized h).map.f i x =
      μ^i.toNat • (localize μ B h).map.f i (first μ B.X i x) :=
  toLocalized_apply h i x (-i).toNat i.toNat (by omega)

theorem eta_injective (h : Regular μ B) (i : ℤ) : Function.Injective ((toLocalized h).map.f i).hom := by
  intro x y he
  apply first_injective μ B.X h i
  apply localize_injective h i
  apply cancelPower h i i.toNat
  exact (balance h i x).symm.trans ((congrArg (μ^(-i).toNat • ·) he).trans (balance h i y))

theorem lift_iff (h : Regular μ B) (i : ℤ) (x : (U).X i) (y : B.X.X i) :
    (toLocalized h).map.f i x = (localize μ B h).map.f i y ↔
      μ^i.toNat • first μ B.X i x = μ^(-i).toNat • y := by
  constructor
  · intro he
    apply localize_injective h i
    rw [map_smul, map_smul, ← balance, he]
  · intro he
    apply cancelPower h i (-i).toNat
    refine (balance h i x).trans ?_
    exact (map_smul ((localize μ B h).map.f i).hom _ _).symm.trans
      ((congrArg ((localize μ B h).map.f i).hom he).trans (map_smul ((localize μ B h).map.f i).hom _ _))

/-- Inverse image of décalage along the specified cochain map. -/
@[expose] def source (h : Regular μ B) (f : A ⟶ B) : BEAlgebra R := Preimage.algebra (f ≫ localize μ B h) (toLocalized h)

@[expose] def forget (h : Regular μ B) (f : A ⟶ B) : source h f ⟶ A := Preimage.fst (f ≫ localize μ B h) (toLocalized h)

@[expose] def lift (h : Regular μ B) (f : A ⟶ B) : source h f ⟶ etaBE μ B h :=
  Preimage.snd (f ≫ localize μ B h) (toLocalized h) (eta_injective h)

theorem recovery (h : Regular μ B) (f : A ⟶ B) : lift h f ≫ toLocalized h = forget h f ≫ f ≫ localize μ B h :=
  Preimage.square (f ≫ localize μ B h) (toLocalized h) (eta_injective h)

end Integral

end Masullo.Complete.EInfinity.BEDecalage
