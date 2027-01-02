module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Global
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Reduction

/-!
# The crystalline tower for the uncompleted direct image
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open DiagramRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

open Pretriangulated

section

/-- In the Milnor triangle the specified projections form a compatible family. -/
theorem Milnor.compatible {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {X : ℕ → D} {d : ∀ n, X (n+1) ⟶ X n}
    {L : D} {p : ∀ n, L ⟶ X n} (h : Milnor X d L p) (n : ℕ) :
    p (n+1) ≫ d n = p n := by
  obtain ⟨P, π, a, b, δ, _, ha, hb, ht⟩ := h
  have hz : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
  have he : a ≫ b ≫ π n = 0 := by rw [← Category.assoc, hz, zero_comp]
  rw [hb, Preadditive.comp_sub, ← Category.assoc, ha, ha, sub_eq_zero] at he
  exact he.symm

end

variable (C a) (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

/-- Paper: Complete (II.3.5.2.4), pp. 188–189. The reduction of the
uncompleted relative complex is a homotopy inverse limit with specified
compatible projections. A single finite affine cover computes every term
as crystalline derived sections. The transition maps are those of the
polynomial presentations of the crystalline structure sheaf. -/
theorem uncompleted_crystalline (hG : G.IsICrystalline) :
    let K := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor.obj
      (res(algebraMap A (baseRing N k C a)).obj (relativeComplex f N k C a).obj)
    let X := fun n ↦ res(specialScalars f C a).obj (restrictedNerve f C a n)
    let d : ∀ n, X (n+1) ⟶ X n := fun n ↦ res(specialScalars f C a).map (nerveStep f C a n)
    let p : ∀ n, K ⟶ X n := fun n ↦ reductionComparison f N k C a ≫
      res(specialScalars f C a).map
        ((rowReduction f C a n.succPNat).hom ≫ (nerveIso f C a n).hom)
    Milnor X d K p ∧ (∀ n, p (n+1) ≫ d n = p n) ∧
      ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens),
        (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
        ∀ n : ℕ+, ComputesCrystalline f C a n U := by
  have h := uncompleted_milnor f C a N k hG
  exact ⟨h, h.compatible, crystalline_models f C a⟩

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
