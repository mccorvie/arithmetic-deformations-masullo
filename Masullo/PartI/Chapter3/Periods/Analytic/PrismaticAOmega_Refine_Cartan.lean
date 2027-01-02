module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Powers

/-!
# Single towers as Cartan covers

Paper: Complete I.3.5.3.1, pp. 102–103. Fix a collection of objects closed under finite étale towers. Every such projection is a cover, all its Čech powers exist in the actual site, and they belong to the same collection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

/-- Stability under all towers, including transfinite ones. -/
@[expose] def TowerStable (B : Set (objects S).FullSubcategory) : Prop :=
  ∀ {U V : Sites} (t : V ⟶ U), FiniteEtaleTower S t.hom → U ∈ B → V ∈ B

variable [HasFiniteLimits C]

attribute [local instance] finite_change

local instance tower_composition : (FiniteEtaleTower S).IsStableUnderComposition where
  comp_mem f g hf hg :=
    (Tower.blocks (Tower.step S.transition.op)).comp_mem g.unop f.unop hg hf

theorem tower_iso : isomorphisms _ ≤ FiniteEtaleTower S := by
  intro X Y f hf
  have : IsIso f := hf
  have : IsIso f.unop := by
    exact ⟨(inv f).unop, congrArg Quiver.Hom.unop (IsIso.inv_hom_id f),
      congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)⟩
  exact le_multiplicativeClosure _ f.unop
    (le_transfiniteCompositions _ _ (Tower.step_iso S.transition.op _))

theorem tower_products (G : FibreProducts S) {U V : Sites} (t : V ⟶ U)
    (ht : FiniteEtaleTower S t.hom) (n : ℕ) : HasProduct (fun _ : Fin (n+1) => Over.mk t) := by
  obtain ⟨c, ⟨hc⟩, -⟩ := product_in_site S G (FiniteEtaleTower S)
    (fun _ _ _ h => finite_pro S h) n (fun _ => Over.mk t) (fun _ => ht)
  exact HasLimit.mk ⟨c, hc⟩

/-- The singleton family of the actual arrow, with the powers in the site. -/
@[expose] def towerCartan (G : FibreProducts S)
  {B : Set (objects S).FullSubcategory} (hB : TowerStable S B)
  {U V : (objects S).FullSubcategory} (hu : U ∈ B)
  (t : V ⟶ U) (ht : FiniteEtaleTower S t.hom) : CartanCover (ProEtaleSite S) B U where
  family := PreZeroHypercover.singleton.{1} t
  products n _ := tower_products S G t ht n
  covers := tower_covers S G ht _ ((PreZeroHypercover.singleton.{1} t).sieve₀_f ⟨⟩)
  member _ := hB t ht hu
  mem n _ := by
    have := tower_products S G t ht n
    let E : Fin (n+1) → Over U := fun _ => Over.mk t
    exact hB (∏ᶜ E).hom (product_hom S G (FiniteEtaleTower S)
      (fun _ _ _ h => finite_pro S h) (tower_iso S) n E (fun _ => ht)) hu


theorem reached_tower {B : Set (objects S).FullSubcategory}
    {P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)} {U V : Sites} {R : Sieve U}
    (G : FibreProducts S) (hB : TowerStable S B) (hu : U ∈ B)
    (t : V ⟶ U) (ht : FiniteEtaleTower S t.hom)
    (hp : towerCartan S G hB hu t ht ∈ P U) (hr : R t) : Reached P U R := by
  refine .step _ hp ?_
  intro i
  change Reached P V (R.pullback t)
  rw [Sieve.pullback_eq_top_of_mem _ hr]
  exact .top _


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
