module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightDiagrams
import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Precomposition through the cylinder
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted


open Limits

section Homotopy

variable {T : Type} [CommRing T]
local notation "Co" => CochainComplex (ModuleCat T : Type 1) ℤ
variable {C : Type*} [Category* C]
variable {K L : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} T) ℤ}
variable (X : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} T) ℤ)

/-- Homotopic maps of weights induce the same map after any functor
inverting quasi-isomorphisms of the total complexes. -/
theorem precomp_homotopy (F : Co ⥤ C)
    (hF : ∀ {A B} (f : A ⟶ B), QuasiIso f → IsIso (F.map f))
    {f g : K ⟶ L} (h : Homotopy f g) :
    F.map ((precomp f).app X) = F.map ((precomp g).app X) := by
  let e := cylinder.homotopyEquiv K (fun n => ⟨n-1, show n-1+1 = n by omega⟩)
  have hp : IsIso (F.map ((precomp (cylinder.π K)).app X)) :=
    hF _ (quasiIso_precomp_app X e)
  have hι : F.map ((precomp (cylinder.ι₀ K)).app X) =
      F.map ((precomp (cylinder.ι₁ K)).app X) := by
    apply (cancel_epi (F.map ((precomp (cylinder.π K)).app X))).mp
    rw [← F.map_comp, ← F.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← precomp_comp, ← precomp_comp, cylinder.ι₀_π, cylinder.ι₁_π]
  calc
    _ = F.map ((precomp (cylinder.desc f g h)).app X) ≫
          F.map ((precomp (cylinder.ι₀ K)).app X) := by
      rw [← F.map_comp, ← NatTrans.comp_app, ← precomp_comp, cylinder.ι₀_desc]
    _ = _ := by
      rw [hι, ← F.map_comp, ← NatTrans.comp_app, ← precomp_comp, cylinder.ι₁_desc]

end Homotopy

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
