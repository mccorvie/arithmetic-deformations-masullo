module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Cohomology

/-!
# Ordinary specialization of higher direct images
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

open CoefficientIdentification EffectivityUncompleted
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

open Masullo.PartII.Chapter2 (EtaleChart)
open ADIV.CompletionBridge Opposite

local notation "O" => crystalCoefficientRings g N k

local notation "H(" R "," d ")" => DerivedCategory.homologyFunctor (ModuleCat R) d
local notation "E(" σ ")" => ModuleCat.extendScalars σ

/-- Paper: Complete Corollary II.3.5.2.4, pp. 191–192. The ordinary
augmentation of a completed cohomology module computes the corresponding
relative de Rham cohomology module. -/
@[expose] def cohomologyAugmentation (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (C : Chart g) (a : SimplexCategory) (d : ℤ) :
    E(towerAugmentation N k C a).obj (H(_,d).obj (completedComplex f N k C a)) ≅
      H(_,d).obj (Stacks.DeRhamSmooth.affineDeRhamModel (pullback.snd f C.U.hom)) :=
  @asIso _ _ _ _ _ (Cohomology.Split.cartesian _ d (completed_split f N k hG hp hs C a)
    _ (unit_isBaseChange (towerAugmentation N k C a) _)) ≪≫
    H(_,d).mapIso (augmentationIso f N k hG C a)

local notation "pr(" i ")" => siteProjection N k (Prod.fst (unop i)) (Prod.snd (unop i))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. The crystal value on
an affine étale object is ordinary scalar extension of the completed
cohomology at the underlying chart. -/
@[expose] def cohomologyOnSite (hG : G.IsICrystalline)
    (hp : FiniteReduction (g := g) f N k) (hs : SurjectiveReduction (g := g) f N k)
    (d : ℤ) (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :
    E(pr(i)).obj (H(_,d).obj (completedComplex f N k i.unop.1.index.1.1 i.unop.1.index.1.2)) ≅
      H(_,d).obj (siteValue f N k i) :=
  @asIso _ _ _ _ _ (Cohomology.Split.cartesian _ d (completed_split f N k hG hp hs _ _)
    _ (unit_isBaseChange (pr(i)) _))

/-- Semilinear projection from completed cohomology to the given site value. -/
@[expose] def specialize (d : ℤ) (i : (EtaleChart g N k × ℕ+)ᵒᵖ) :=
  Cohomology.change (pr(i)) d
    ((totalDerivedExtensionScalars.{u,u,0} (pr(i))).adjunction.unit.app
      (completedComplex f N k i.unop.1.index.1.1 i.unop.1.index.1.2))

/-- The projection respects the actual arrows on completed cohomology
and on the system underlying the higher direct image. -/
theorem specialize_natural (d : ℤ) {i j : (EtaleChart g N k × ℕ+)ᵒᵖ} (t : i ⟶ j)
    (x : H(_,d).obj (completedComplex f N k i.unop.1.index.1.1 i.unop.1.index.1.2)) :
    (system f N k d).map t (specialize f N k d i x) =
      specialize f N k d j (Cohomology.change _ d
        (completedBaseChange f N k t.unop.1.indices.1.1 t.unop.1.indices.1.2) x) := by
  let p := completedBaseChange f N k t.unop.1.indices.1.1 t.unop.1.indices.1.2
  let u := fun (i : (EtaleChart g N k × ℕ+)ᵒᵖ) ↦
    (totalDerivedExtensionScalars.{u,u,0} (pr(i))).adjunction.unit.app
      (completedComplex f N k i.unop.1.index.1.1 i.unop.1.index.1.2)
  refine (Cohomology.change_comp d (site_square N k t) (u i) (siteArrow f N k t) x).symm.trans ?_
  exact (congrArg (fun m ↦ Cohomology.change _ d m x) (transfer_unit (site_square N k t) p)).trans
    (Cohomology.change_comp d rfl p (u j) x)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
