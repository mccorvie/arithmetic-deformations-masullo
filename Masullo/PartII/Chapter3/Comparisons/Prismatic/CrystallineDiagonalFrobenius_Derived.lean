module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Tower

/-!
# Frobenius and the derived inverse limit

Complete II.3.8.2.1, pp. 208–209. Resolve the entire positive tower, including
the target with scalars restricted along Frobenius. Pass the resulting square
in the derived category of towers through the derived inverse limit functor.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline TauCeti
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

attribute [local instance] crystallineBaseFactPrime

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "Index" => DiagonalChart f × SimplexCategory

open Opposite Coherent
attribute [local instance] HasDerivedCategory.standard

variable [Smooth f]
local notation "U" => ModuleCat.restrictScalars (basePhi p N)
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)

open DerivedCategory

section Functoriality

variable {V : Type u} [CommRing V] {C : Type u} [SmallCategory C]
  {T₁ T₂ T₃ T₄ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}

private theorem plus_square (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₄) (c : T₁ ⟶ T₃) (d : T₃ ⟶ T₄)
    (h : a ≫ b = c ≫ d) (I : InjectiveResolution T₁) (J : InjectiveResolution T₂)
    (K : InjectiveResolution T₃) (L : InjectiveResolution T₄) :
    towerValuePlusMap (largeLimit C V) a I J ≫ towerValuePlusMap (largeLimit C V) b J L =
      towerValuePlusMap (largeLimit C V) c I K ≫ towerValuePlusMap (largeLimit C V) d K L := by
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, towerValuePlusMap_eq, towerValuePlusMap_eq,
    towerValuePlusMap_eq, towerValuePlusMap_eq]
  let F := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (largeLimit C V)
  exact (resolvedMap_comp F a b I J L).trans ((congrArg (fun t => resolvedMap F t I L) h).trans
    (resolvedMap_comp F c d I K L).symm)

private theorem limit_square (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₄) (c : T₁ ⟶ T₃) (d : T₃ ⟶ T₄)
    (h : a ≫ b = c ≫ d) (I : InjectiveResolution T₁) (J : InjectiveResolution T₂)
    (K : InjectiveResolution T₃) (L : InjectiveResolution T₄) :
    coherentLimitMap a I J ≫ coherentLimitMap b J L =
      coherentLimitMap c I K ≫ coherentLimitMap d K L := by
  let F := towerLimit (ModuleCat.{u+1} V) ⋙ Plus.ι
  exact (F.map_comp _ _).symm.trans ((congrArg (fun t => F.map t)
    (plus_square a b c d h I J K L)).trans (F.map_comp _ _))

end Functoriality

local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "L" => largeLimit Index S

variable (f) in
/-- Frobenius on the positive PD tower. -/
@[expose] def pdPositivePhi : T ⟶ T ⋙ W :=
  Functor.whiskerLeft positive (pdTowerPhi p N f)

variable (f) in
/-- Paper: Complete II.3.8.2.1, p. 208. Derived limit of the actual PD action,
with scalar restriction made on the input diagram. -/
@[expose] def pdLimitPhi (K : InjectiveResolution (T)) (H : InjectiveResolution (T ⋙ W)) :
    coherentLimit K ⟶ coherentLimit H :=
  coherentLimitMap (pdPositivePhi p N f) K H

namespace MarkedFamily

variable {p N} (M : MarkedFamily p N f)

/-- The marked action restricted to the positive tower. -/
@[expose] def markedPositivePhi : M.precision.positiveTower ⟶ M.precision.positiveTower ⋙ W :=
  Functor.whiskerLeft positive M.markedTowerPhi

/-- The comparison after restricting coefficients, still over all precisions. -/
@[expose] def twistedIso : M.precision.positiveTower ⋙ W ≅ T ⋙ W :=
  Functor.isoWhiskerRight M.positiveIso (W)

theorem positiveIso_phi :
    M.markedPositivePhi ≫ M.twistedIso.hom = M.positiveIso.hom ≫ pdPositivePhi p N f :=
  congrArg (Functor.whiskerLeft positive) M.towerIso_phi

/-- The comparison square in the bounded below derived category of towers. -/
theorem coherentIso_phi
    (I : InjectiveResolution M.precision.positiveTower)
    (J : InjectiveResolution (M.precision.positiveTower ⋙ W))
    (K : InjectiveResolution (T)) (H : InjectiveResolution (T ⋙ W)) :
    towerValuePlusMap (L) M.markedPositivePhi I J ≫ (towerValuePlusIso (L) M.twistedIso J H).hom =
      (towerValuePlusIso (L) M.positiveIso I K).hom ≫ towerValuePlusMap (L) (pdPositivePhi p N f) K H :=
  plus_square _ _ _ _ M.positiveIso_phi I J K H

/-- The comparison of derived limits of the restricted diagrams. -/
@[expose] def twistedLimitIso
    (J : InjectiveResolution (M.precision.positiveTower ⋙ W))
    (H : InjectiveResolution (T ⋙ W)) : coherentLimit J ≅ coherentLimit H :=
  Plus.ι.mapIso ((towerLimit (ModuleCat.{u+1} S)).mapIso (towerValuePlusIso (L) M.twistedIso J H))

/-- Paper: Complete II.3.8.2.1, p. 208. The canonical comparison intertwines
the derived limits of the two independently constructed Frobenius actions. -/
theorem limitIso_phi
    (I : InjectiveResolution M.precision.positiveTower)
    (J : InjectiveResolution (M.precision.positiveTower ⋙ W))
    (K : InjectiveResolution (T)) (H : InjectiveResolution (T ⋙ W)) :
    coherentLimitMap M.markedPositivePhi I J ≫ (M.twistedLimitIso J H).hom =
      (M.limitIso I K).hom ≫ pdLimitPhi p N f K H :=
  limit_square _ _ _ _ M.positiveIso_phi I J K H

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
