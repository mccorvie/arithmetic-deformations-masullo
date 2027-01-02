module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections

/-! Complete II.3.8.2.1, p. 208. The map from the marked affine cochains to the
completed PD cochains is equivariant over the quotient of coefficient rings. -/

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

open SemilinearBaseChange
attribute [local instance] HasDerivedCategory.standard

variable [Smooth f]
local notation "U" => ModuleCat.restrictScalars (basePhi p N)

namespace MarkedFamily

variable (f) in
/-- Semilinear action on all completed PD modules. -/
@[expose] def completedPhi : completedModules p N f ⟶ completedModules p N f ⋙ U where
  app i := ModuleCat.ofHom (X := ↑((completedModules p N f).obj i))
    (Y := ↑((U).obj ((completedModules p N f).obj i)))
    { toFun := diagonalPhi p N i.1 i.2.len
      map_add' := map_add _
      map_smul' := fun s x => by
        let T := completedPD p N i.1 i.2.len
        let k := diagonalPhi p N i.1 i.2.len
        exact (congrArg k (Algebra.smul_def (A := T) s x)).trans
          ((map_mul k _ _).trans ((congrArg (· * k x) (diagonalPhi_scalar p N i.1 i.2.len s)).trans
            (Algebra.smul_def (A := T) _ _).symm)) }
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x => (diagonalPhi_natural p N g x).symm)

variable {p N} (M : MarkedFamily p N f) (C : DiagonalChart f)
local notation "π" => Ideal.Quotient.mk IB
local notation "D" => M.diagram C
local notation "F" => Prod.sectR C SimplexCategory
local notation "φB" => completedFrobenius p N
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)

/-- Specialization of the marked terms along the ordinary projection. -/
@[expose] def chartProjection : KpBMarked.underlying (D).algebras ⟶
    (F ⋙ M.fibreModules) ⋙ ModuleCat.restrictScalars (π) where
  app a := ModuleCat.ofHom (X := ↑((D).algebras.obj a))
    (Y := ↑((ModuleCat.restrictScalars (π)).obj (M.fibreModules.obj (C, a))))
    { toFun := markedClass (D) a
      map_add' := map_add _
      map_smul' := fun b x => by
        rw [Algebra.smul_def, map_mul, markedClass_scalar]
        exact (Algebra.smul_def (A := markedTerm (D) a) _ _).symm }
  naturality a b θ := by
    have h : M.algebras.map ((F).map θ) = (D).algebras.map θ := by
      change (M.charts.map (𝟙 C)).app a ≫ (M.charts.obj C).map θ = _
      rw [M.charts.map_id, NatTrans.id_app, Category.id_comp]
      rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun g => markedClass (D) b (CommAlgCat.Hom.hom g x)) h.symm

/-- The cosimplicial map to the ordinary completed envelopes on one chart. -/
@[expose] def affineReduction : KpBMarked.underlying (D).algebras ⟶
    (F ⋙ completedModules p N f) ⋙ ModuleCat.restrictScalars (π) :=
  M.chartProjection C ≫ Functor.whiskerRight (Functor.whiskerLeft (F) M.fibreModuleIso.hom)
    (ModuleCat.restrictScalars (π))

/-- Paper: Complete II.3.8.2.1, p. 208. The actual affine Frobenius commutes with
specialization to the completed PD complex. The scalar restrictions are exchanged
using the coefficient square. -/
theorem affineReduction_phi :
    let h : (basePhi p N).comp (π) = (π).comp φB := RingHom.ext (basePhi_mk p N)
    let g := derivedMap (π) (semilinearCochains (π) (M.affineReduction C))
    let a := derivedMap (basePhi p N) (semilinearCochains (basePhi p N)
      (Functor.whiskerLeft (F) (completedPhi p N f)))
    KpBMarked.markedFrobenius (D) ≫ (res φB).map g =
      g ≫ (res (π)).map a ≫ (derivedSwap h).hom.app _ := by
  intro h g a
  rw [KpBMarked.markedFrobenius_eq]
  exact derivedMap_square h _ _ _ _ (semilinearCochains_square h
    (D).cosimplicialFrobenius (M.affineReduction C) (Functor.whiskerLeft (F) (completedPhi p N f))
    fun b x => (congrArg (M.fibreIso.hom.app (C, b)).hom (markedPhi_class (D) b x)).symm.trans
      (M.fibreIso_phi (C, b) _))

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
