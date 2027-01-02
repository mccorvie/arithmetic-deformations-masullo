module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Tower

/-!
# The actual uncompleted reduction and the inverse system of nerves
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
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open Pretriangulated
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

variable (C a)

local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "π(" n ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (ringProjection f C a (Nat.succPNat n)))
local notation "τ(" n ")" =>
  AlgHom.toRingHom (CommAlgCat.Hom.hom (levelMap C a (succ_le (Nat.le_succ n))))

section

private theorem step_square {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} (h : τ.comp σ = ρ)
    {X X₁ : Plus (ModuleCat.{u} S)} {Y Y₁ : Plus (ModuleCat.{u} T)}
    (i : X ≅ X₁) (j : Y ≅ Y₁)
    (v : X ⟶ (ModuleCat.restrictScalars τ).mapDerivedCategoryPlus.obj Y)
    (w : X₁ ⟶ (ModuleCat.restrictScalars τ).mapDerivedCategoryPlus.obj Y₁)
    (e : i.hom ≫ w = v ≫ (ModuleCat.restrictScalars τ).mapDerivedCategoryPlus.map j.hom) :
    (res(σ).map v.hom ≫ (restrictComp _ _ _ h).hom.app Y.obj) ≫ res(ρ).map j.hom.hom =
      res(σ).map i.hom.hom ≫ res(σ).map w.hom ≫ (restrictComp _ _ _ h).hom.app Y₁.obj := by
  have e₁ : i.hom.hom ≫ w.hom = v.hom ≫ res(τ).map j.hom.hom := congrArg (·.hom) e
  have e₂ : res(σ).map (res(τ).map j.hom.hom) ≫ (restrictComp _ _ _ h).hom.app Y₁.obj =
      (restrictComp _ _ _ h).hom.app Y.obj ≫ res(ρ).map j.hom.hom :=
    (restrictComp _ _ _ h).hom.naturality j.hom.hom
  erw [Category.assoc, ← e₂, ← Category.assoc, ← Functor.map_comp, ← e₁,
    Functor.map_comp, Category.assoc]
  rfl

end

theorem nerveIso_step (n : ℕ) :
    restrictedStep f C a n ≫ (nerveIso f C a n).hom =
      (nerveIso f C a (n+1)).hom ≫ nerveStep f C a n :=
  step_square (projection_comp f C a n) _ _ _ _
    (AlternatingRoof.rowIso_down f C a (succ_le (Nat.le_succ n)))

/-- Paper: Complete (II.3.5.2.7), p. 189. The derived limit uses the
chosen crystalline nerve at each order and its actual reduction maps. -/
theorem nerve_milnor : Milnor (restrictedNerve f C a) (nerveStep f C a) (specialComplex f C a).obj
    (fun n ↦ (rowReduction f C a n.succPNat).hom ≫ (nerveIso f C a n).hom) :=
  (special_milnor f C a).levels _ _ (nerveIso_step f C a)

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The uncompleted relative complex reduced over the diagonal coefficient ring. -/
theorem reduction_milnor (hG : G.IsICrystalline) :
    Milnor (restrictedNerve f C a) (nerveStep f C a)
      ((totalDerivedExtensionScalars.{u,u,0} (specialRingMap f N k C a).hom.toRingHom).functor.obj
        (relativeComplex f N k C a).obj)
      (fun n ↦ reductionTranspose f N k C a ≫
        (rowReduction f C a n.succPNat).hom ≫ (nerveIso f C a n).hom) :=
  (nerve_milnor f C a).source (@asIso _ _ _ _ _ (reductionTranspose_isIso f N k C a hG))

/-- Paper: Complete (II.3.5.2.4), pp. 188–189. Reduction over A is
the homotopy inverse limit of the derived sections of the crystalline
nerve diagrams, with the indicated projections over A₀. -/
theorem uncompleted_milnor (hG : G.IsICrystalline) :
    Milnor (fun n ↦ res(specialScalars f C a).obj (restrictedNerve f C a n))
      (fun n ↦ res(specialScalars f C a).map (nerveStep f C a n))
      ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor.obj
        (res(algebraMap A (baseRing N k C a)).obj (relativeComplex f N k C a).obj))
      (fun n ↦ reductionComparison f N k C a ≫ res(specialScalars f C a).map
        ((rowReduction f C a n.succPNat).hom ≫ (nerveIso f C a n).hom)) := by
  have : res(specialScalars f C a).IsRightAdjoint :=
    (totalDerivedExtensionScalars.{u,u,0} (specialScalars f C a)).adjunction.isRightAdjoint
  exact ((nerve_milnor f C a).map res(specialScalars f C a)).source
    (@asIso _ _ _ _ _ (reductionComparison_isIso f N k C a hG))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
