module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryGroups

/-!
# Compatible families of short exact sequences

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A transition has the identity on the first term. Its coefficient on
the third term gives exactly the change in the connecting map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ConstantsArrow
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]


open CategoryTheory.Pretriangulated Stacks.DerivedIndexing

local notation "I" => DerivedCategory.Plus.singleFunctor C 0

variable {X Y : C} (a : ℕ → (X ⟶ Y)) (b t w : ℕ → (Y ⟶ Y))

local notation "J(" i ")" => (I ⋙ groups G (i))


/-- Boundary identities computed via the bounded below single functor. -/
theorem single_boundary (hz : ∀ n, a n ≫ b n = 0)
    (he : ∀ n, (ShortComplex.mk (a n) (b n) (hz n)).ShortExact)
    (ha : ∀ n m, a n ≫ w m = a (n + m))
    (hb : ∀ n m, b n ≫ t m = w m ≫ b (n + m)) :
    integralBoundary (X := fun i => ↥(J(i).obj X)) (Y := fun i => ↥(J(i).obj Y))
      (fun i n => J(i).map (a n)) (fun i n => J(i).map (b n)) (fun i m => J(i).map (t m)) := by
  have hg : ∀ i, (groups G i).IsHomological := groups_homological G
  let D (i : ℤ) (n : ℕ) := connecting _ _ (precedingIso G i) (he n)
  refine ⟨fun i n z => D i n z,?_,?_,?_,?_⟩
  · intro i n m z
    let B (k : ℕ) := ShortComplex.mk (a k) (b k) (hz k)
    let u : B n ⟶ B (n+m) := ShortComplex.homMk (𝟙 X) (w m) (t m)
      ((Category.id_comp _).trans (ha n m).symm) (hb n m).symm
    have h := connecting_natural _ _ (precedingIso G i) (he n) (he (n+m)) u
    change J(i-1).map (t m) ≫ D i (n+m) = D i n ≫ J(i).map (𝟙 X) at h
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact ConcreteCategory.congr_hom h z
  · intro i n z
    have := hg (i - 1)
    exact ConcreteCategory.congr_hom (connecting_zero _ _ (precedingIso G i) (he n)) z
  · intro i n x hx
    have := hg (i - 1)
    exact connecting_exact _ _ (precedingIso G i) (he n) x hx
  · intro i n y hy
    have := hg i
    exact (ShortComplex.moduleCat_exact_iff _).mp
      ((groups G i).map_distinguished_exact _ (singleTrianglePlus_distinguished (he n))) y hy

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
