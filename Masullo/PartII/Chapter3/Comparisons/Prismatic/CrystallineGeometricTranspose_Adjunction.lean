module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_PrecisionLimit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Lift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# The diagonal adjunction on a resolved target

For Complete II.3.8.2.1, p. 208. The target of the adjunction can be a diagram
category. All homotopies below are homotopies in that category.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Representatives

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {X Y : CochainComplex A ℤ} [Y.IsKInjective]

private theorem representative (g : Q.obj X ⟶ Q.obj Y) : ∃ f : X ⟶ Y, Q.map f = g := by
  let e := quotientCompQhIso A
  obtain ⟨t, ht⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj X) Y).surjective (e.hom.app X ≫ g ≫ e.inv.app Y)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective t
  refine ⟨f, (cancel_epi (e.hom.app X)).mp ?_⟩
  rw [← quotientCompQhIso_hom_naturality, ht, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

private theorem homotopic {f g : X ⟶ Y} (h : Q.map f = Q.map g) : Nonempty (Homotopy f g) := by
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj X) Y).injective
  apply (cancel_mono ((quotientCompQhIso A).hom.app Y)).mp
  rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, h]

end Representatives

section Adjunction

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (a : F ⊣ G)
  {Y : CochainComplex B ℤ} {Z : DerivedCategory A}

/-- Transpose into a resolved target, before undoing the resolution. -/
@[expose] def adjointMap (f : Z ⟶ Q.obj ((mc G).obj Y)) :
    F.mapDerivedCategory.obj Z ⟶ Q.obj Y :=
  F.mapDerivedCategory.map f ≫ F.mapDerivedCategoryFactors.hom.app _ ≫
    Q.map ((NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app Y)

theorem adjointMap_strict {X : CochainComplex A ℤ} (f : X ⟶ (mc G).obj Y) :
    adjointMap a (Y := Y) (Q.map f) = F.mapDerivedCategoryFactors.hom.app X ≫
      Q.map ((mc F).map f ≫ (NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app Y) := by
  unfold adjointMap
  rw [Q.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (F.mapDerivedCategoryFactors.hom.naturality f)

private theorem triangle {X : CochainComplex A ℤ} (f : X ⟶ (mc G).obj Y) :
    (NatTrans.mapHomologicalComplex a.unit (.up ℤ)).app X ≫
      (mc G).map ((mc F).map f ≫ (NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app Y) = f := by
  ext i
  exact (congrArg (fun t => (a.homEquiv _ _) t) (a.homEquiv_counit _ _ (f.f i)).symm).trans
    (Equiv.apply_symm_apply _ _)

private theorem injectiveQ (X : CochainComplex A ℤ) [Y.IsKInjective]
    [CochainComplex.IsKInjective ((mc G).obj Y)] :
    Function.Injective (adjointMap a (Y := Y) (Z := Q.obj X)) := by
  intro g h e
  obtain ⟨f, rfl⟩ := representative g
  obtain ⟨k, rfl⟩ := representative h
  rw [adjointMap_strict, adjointMap_strict, cancel_epi] at e
  obtain ⟨r⟩ := homotopic (Y := Y) e
  exact (congrArg Q.map (triangle a f)).symm.trans
    ((Q_map_eq_of_homotopy _ ((G.mapHomotopy r).compLeft _)).trans (congrArg Q.map (triangle a k)))

/-- Detection for an arbitrary derived source. -/
theorem adjointMap_injective [Y.IsKInjective] [CochainComplex.IsKInjective ((mc G).obj Y)] :
    Function.Injective (adjointMap a (Y := Y) (Z := Z)) := by
  intro g h e
  let i := Q.objObjPreimageIso Z
  apply (cancel_epi i.hom).mp
  apply injectiveQ a
  unfold adjointMap at *
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e]

theorem adjointMap_post {W : CochainComplex B ℤ} (f : Z ⟶ Q.obj ((mc G).obj Y)) (k : Y ⟶ W) :
    adjointMap a (Y := W) (f ≫ Q.map ((mc G).map k)) = adjointMap a (Y := Y) f ≫ Q.map k := by
  have h : (mc F).map ((mc G).map k) ≫ (NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app W =
      (NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app Y ≫ k :=
    (NatTrans.mapHomologicalComplex a.counit (.up ℤ)).naturality k
  have e : F.mapDerivedCategory.map (Q.map ((mc G).map k)) ≫
      F.mapDerivedCategoryFactors.hom.app ((mc G).obj W) =
      F.mapDerivedCategoryFactors.hom.app ((mc G).obj Y) ≫ Q.map ((mc F).map ((mc G).map k)) :=
    F.mapDerivedCategoryFactors.hom.naturality _
  unfold adjointMap
  rw [Functor.map_comp, Category.assoc, reassoc_of% e, ← Q.map_comp, h, Q.map_comp,
    Category.assoc, Category.assoc]

end Adjunction

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
