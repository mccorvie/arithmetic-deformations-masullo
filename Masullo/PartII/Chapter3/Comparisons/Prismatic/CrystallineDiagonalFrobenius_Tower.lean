module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Finite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower

/-!
# Semilinear Frobenius at all precisions

Complete II.3.8.2.1, p. 208. The target of each action is restriction of
scalars along the actual coefficient Frobenius. All levels, including zero,
are retained in one map of towers before taking derived sections.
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
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation "P" => pdQuotientTower p N f

section Ordinary

variable (f)

/-- The action on the ordinary PD diagram at a specified precision. -/
@[expose] def pdLevelPhi (m : ℕ) : (P).obj (op m) ⟶ (P).obj (op m) ⋙ U where
  app i := ModuleCat.ofHom (X := ↑(((P).obj (op m)).obj i))
    (Y := ↑((U).obj (((P).obj (op m)).obj i)))
    { toFun := finitePhi p N i.1 i.2.len m
      map_add' := map_add _
      map_smul' := fun s x => by
        let T := finitePDQuotient p N m (ordinaryPDAlgebra i.1 i.2.len)
        let k := finitePhi p N i.1 i.2.len m
        exact (map_mul k (algebraMap (R m) T (red m s)) x).trans
          (congrArg (· * k x) ((finitePhi_scalar p N i.1 i.2.len m (red m s)).trans
            (congrArg (algebraMap (R m) T) (reduceEnd_mk p m (basePhi p N) s)))) }
  naturality i j g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (finitePhi_natural p N m g x).symm)

/-- Paper: Complete II.3.8.2.1, p. 208. Frobenius of the strict tower of PD diagrams. -/
@[expose] def pdTowerPhi : P ⟶ P ⋙ W where
  app m := pdLevelPhi p N f m.unop
  naturality m n g := by
    let h := leOfHom g.unop
    refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact (congrArg (finitePhi p N i.1 i.2.len n.unop) (pdReduction_apply p f N h i x)).trans
      ((finitePhi_step p N h i x).symm.trans (pdReduction_apply p f N h i _).symm)

end Ordinary

namespace MarkedFamily

variable {p N} (M : MarkedFamily p N f)

theorem quotientPhi_natural (m : ℕ) {i j : Index} (g : i ⟶ j) (x : (M.quotients m).obj i) :
    M.quotientPhi m j (((M.quotients m).map g).hom x) =
      ((M.quotients m).map g).hom (M.quotientPhi m i x) := by
  apply (CommAlgCat.algEquivOfIso ((M.quotientIso m).app j)).injective
  exact (M.quotientIso_phi m j _).trans
    ((congrArg (finitePhi p N j.1 j.2.len m) (M.quotientIso_naturality m g x)).trans
      ((finitePhi_natural p N m g _).symm.trans
        ((congrArg (finiteArrow p N m g) (M.quotientIso_phi m i x)).symm.trans
          (M.quotientIso_naturality m g _).symm)))

theorem quotientPhi_scalar (m : ℕ) (i : Index) (s : S) :
    M.quotientPhi m i (algebraMap (R m) ((M.quotients m).obj i) (red m s)) =
      algebraMap (R m) ((M.quotients m).obj i) (red m (basePhi p N s)) :=
  (reduceEnd_mk p m (markedPhi (M.diagram i.1) i.2)
    (algebraMap S (markedTerm (M.diagram i.1) i.2) s)).trans
      (congrArg (primePowerClass p m _) (markedPhi_scalar (M.diagram i.1) i.2 s))

/-- The marked action at a fixed precision uses the δ-ring map on representatives. -/
@[expose] def markedLevelPhi (m : ℕ) : M.tower.obj (op m) ⟶ M.tower.obj (op m) ⋙ U where
  app i := ModuleCat.ofHom (X := ↑((M.tower.obj (op m)).obj i))
    (Y := ↑((U).obj ((M.tower.obj (op m)).obj i)))
    { toFun := M.quotientPhi m i
      map_add' := map_add _
      map_smul' := fun s x =>
        (map_mul (M.quotientPhi m i) (algebraMap (R m) ((M.quotients m).obj i) (red m s)) x).trans
          (congrArg (· * M.quotientPhi m i x) (M.quotientPhi_scalar m i s)) }
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (M.quotientPhi_natural m g))

theorem quotientPhi_step {m n : ℕ} (h : n ≤ m) (i : Index) (x : (M.quotients m).obj i) :
    M.quotientPhi n i (M.quotientStep h i x) = M.quotientStep h i (M.quotientPhi m i x) := by
  obtain ⟨y, rfl⟩ := M.quotientClass_surjective m i x
  erw [quotientStep_apply, quotientPhi_class, quotientPhi_class, quotientStep_apply]

/-- The marked Frobenius as a single semilinear arrow of towers. -/
@[expose] def markedTowerPhi : M.tower ⟶ M.tower ⋙ W where
  app m := M.markedLevelPhi m.unop
  naturality _ _ g := NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (M.quotientPhi_step (leOfHom g.unop) i)))

theorem towerIso_phi :
    M.markedTowerPhi ≫ Functor.whiskerRight M.towerIso.hom (W) =
      M.towerIso.hom ≫ pdTowerPhi p N f :=
  NatTrans.ext (funext fun m => NatTrans.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext (M.quotientIso_phi m.unop i))))

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
