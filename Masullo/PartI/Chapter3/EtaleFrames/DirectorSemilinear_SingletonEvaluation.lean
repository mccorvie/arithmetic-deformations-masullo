module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Alternating
public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellTransport

/-!
# The signed evaluation square on alternating cochains
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell

open AlgebraicTopology Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
open scoped Simplicial

local notation "Res" t:max => ModuleCat.restrictScalars t
local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Alt" T:max => alternatingCofaceMapComplex (ModuleCat T : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat
local notation "pt" => FintypeCat.of (Fin 1)
local notation "σ" T:max => single (ModuleCat T : Type 1) (ComplexShape.up ℤ) 0
local notation "Δ" => SimplexCategory

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable {X : Δ ⥤ ModuleCat.{0} R} {Y : Δ ⥤ ModuleCat.{0} S} (u : X ⟶ Y ⋙ Res φ)

variable {I : Type} [Fintype I] [Unique I] (r : LinearOrder I)

/-- Explicit evaluation using the simplex in the unique coordinate. -/
@[expose] def evaluate (Z : Δ ⥤ ModuleCat.{0} R) :
    (total (cellWeight R r)).obj (Z ⋙ σ R) ⟶ ((Alt R).obj Z).extend ι :=
  (precomp (fromSimplex R r)).app (Z ⋙ σ R) ≫ (singletonDiscreteIso R).inv.app Z

theorem evaluate_f (Z : Δ ⥤ ModuleCat.{0} R)
    (n : ℕ) (z : ((total (cellWeight R r)).obj (Z ⋙ σ R)).X n) :
    (((Alt R).obj Z).extendXIso ι (ComplexShape.embeddingUpNat_f n)).hom
        ((evaluate r Z).f n z) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) •
        projection (cellWeight R r) (Z ⋙ σ R) n (-n) 0 (neg_add_cancel _) ⦋n⦌ z
          (cellWeightGen R r (simpleCell I (𝟙 ⦋n⦌))) := by
  refine (singletonDiscreteIso_inv_f_apply Z n
    (((precomp (fromSimplex R r)).app (Z ⋙ σ R)).f n z)).trans ?_
  rw [projection_precomp, ModuleCat.comp_apply, fromSimplex_gen]

theorem evaluate_transport (v : X ⋙ σ R ⟶ (Y ⋙ σ S) ⋙ UC φ)
    (h : ∀ b, (v.app b).f 0 = u.app b) :
    transport φ r v ≫ (UC φ).map (evaluate r Y) = evaluate r X ≫ alternating φ u := by
  apply Hom.ext
  funext i
  by_cases hi : i < 0
  · exact ((Res φ).map_isZero (((Alt S).obj Y).isZero_extend_X ι i (fun n => by
      rw [ComplexShape.embeddingUpNat_f]
      omega))).eq_of_tgt _ _
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  change (evaluate r Y).f n (move φ r v n x) =
    (alternating φ u).f n ((evaluate r X).f n x)
  let e := ((Alt S).obj Y).extendXIso ι (ComplexShape.embeddingUpNat_f n)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  dsimp only [e]
  have hc : (incl φ r (-(n : ℤ))).app ⦋n⦌ (cellWeightGen R r (simpleCell I (𝟙 ⦋n⦌))) =
      cellWeightGen S r (simpleCell I (𝟙 ⦋n⦌)) := incl_gen φ r (simpleCell I (𝟙 ⦋n⦌))
  rw [evaluate_f, alternating_apply, evaluate_f, ← hc, move_apply, h]
  exact (map_zsmul (u.app ⦋n⦌).hom _ _).symm

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
