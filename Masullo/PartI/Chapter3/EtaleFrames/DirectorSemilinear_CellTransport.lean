module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellCochains

/-!
# Semilinear transport of cellular totals
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

variable {R S : Type} [CommRing R] [CommRing S]
variable {I : Type} [Fintype I] (φ : R →+* S) (r : LinearOrder I)

local notation "Res" => (ModuleCat.restrictScalars φ : (ModuleCat S : Type 1) ⥤ (ModuleCat R : Type 1))
local notation "W" T:max => cellWeight T r

open CochainComplex.HomComplex

local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
variable {X : SimplexCategory ⥤ Ch R} {Y : SimplexCategory ⥤ Ch S}
variable (u : X ⟶ Y ⋙ UC φ)

theorem move_d (p : ℤ) (x : ((total (W R)).obj X).X p) :
    move φ r u (p+1) (((total (W R)).obj X).d p (p+1) x) =
      ((total (W S)).obj Y).d p (p+1) (move φ r u p x) := by
  apply ext φ r
  intro i j e b z
  obtain rfl : j = (i + p) + 1 := by omega
  rw [move_apply, projection_d_apply p x i (i+p) rfl b z,
    projection_d_apply p (move φ r u p x) i (i+p) rfl b ((incl φ r i).app b z),
    ← incl_d_apply, move_apply, move_apply]
  erw [map_add, Units.smul_def, map_zsmul]
  exact congrArg (· + _) (ConcreteCategory.congr_hom ((u.app b).comm (i+p) (i+p+1))
    (projection (W R) X p i (i+p) rfl b x z)).symm

/-- A semilinear transformation on diagrams induces the corresponding cochain
map on the whole unbounded cellular total. -/
@[expose] def transport : (total (W R)).obj X ⟶ (UC φ).obj ((total (W S)).obj Y) where
  f := term φ r u
  comm' i j h := by
    change i + 1 = j at h
    subst j
    exact ConcreteCategory.hom_ext _ _ (fun x => (move_d φ r u i x).symm)

theorem transport_apply (p : ℤ) (x : ((total (W R)).obj X).X p) :
    (transport φ r u).f p x = move φ r u p x := rfl

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
