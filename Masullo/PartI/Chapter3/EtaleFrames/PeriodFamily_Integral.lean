module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Cylinder
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Natural

/-!
# A varying division problem

Paper: Complete I.3.5.3.1, pp. 102–103. Both the inverse image of the divided subalgebra and the divided subalgebra itself form actual diagrams of positive chain algebras.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {R : CommRingCat.{0}} {U A B : C ⥤ ChainAlgebra R}

open Levels

variable (μ : R) (f : A ⟶ B)

/-- The inverse image diagram on the integral source. -/
@[expose] def preimage (hp : ∀ c, (source μ (f.app c)).Positive) : C ⥤ ChainAlgebra R where
  obj c := integral μ (f.app c) (hp c)
  map {c d} g := integralMap μ _ _ (A.map g) (B.map g) (f.naturality g).symm (hp c) (hp d)
  map_id c := by
    have he := (f.naturality (𝟙 c)).symm
    exact (show ∀ (a : A.obj c ⟶ A.obj c) (b : B.obj c ⟶ B.obj c) (e : f.app c ≫ b = a ≫ f.app c),
      a = 𝟙 _ → b = 𝟙 _ →
      integralMap μ _ _ a b e (hp c) (hp c) = 𝟙 _ from
      fun a b _ ha hb => by subst a; subst b; rfl) _ _ he (A.map_id c) (B.map_id c)
  map_comp {c d z} g k := by
    have he := (f.naturality (g ≫ k)).symm
    exact (show ∀ (a : A.obj c ⟶ A.obj z) (b : B.obj c ⟶ B.obj z) (e : f.app c ≫ b = a ≫ f.app z),
      a = A.map g ≫ A.map k → b = B.map g ≫ B.map k →
      integralMap μ _ _ a b e (hp c) (hp z) =
        integralMap μ _ _ (A.map g) (B.map g) (f.naturality g).symm (hp c) (hp d) ≫
        integralMap μ _ _ (A.map k) (B.map k) (f.naturality k).symm (hp d) (hp z) from
      fun a b _ ha hb => by subst a; subst b; rfl) _ _ he (A.map_comp g k) (B.map_comp g k)

/-- The divided diagram on the target. -/
@[expose] def divided (h : ∀ c, Ready μ (B.obj c)) : C ⥤ ChainAlgebra R where
  obj c := eta μ (h c)
  map {c d} g := etaMap μ (h c) (h d) (B.map g)
  map_id c := by rw [B.map_id, etaMap_id]
  map_comp g k := by rw [B.map_comp]; rfl

/-- The inclusion of the inverse image in the source. -/
@[expose] def left (hp : ∀ c, (source μ (f.app c)).Positive) : preimage μ f hp ⟶ A where
  app c := Levels.forget μ (f.app c) (hp c)
  naturality c d g := forget_natural μ _ _ (A.map g) (B.map g) (f.naturality g).symm (hp c) (hp d)

/-- The map from the inverse image to the divided target. -/
@[expose] def right (hp : ∀ c, (source μ (f.app c)).Positive) (h : ∀ c, Ready μ (B.obj c)) :
    preimage μ f hp ⟶ divided μ h where
  app c := lift μ (f.app c) (hp c) (h c)
  naturality c d g :=
    (lift_natural μ _ _ (A.map g) (B.map g) (f.naturality g).symm (hp c) (hp d) (h c) (h d)).symm

end Masullo.Complete.EInfinity.AlgebraRoof.Family
