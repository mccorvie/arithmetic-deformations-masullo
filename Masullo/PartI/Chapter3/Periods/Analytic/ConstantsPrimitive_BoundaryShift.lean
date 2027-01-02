module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_IntegralBoundary
public import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# Connecting morphisms and scalar transitions

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the bounded below triangle of a short exact sequence together
with the shift compatibility on cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory.Plus Stacks.DerivedIndexing

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {R : Type 1} [CommRing R] (H K : DerivedCategory.Plus C ⥤ ModuleCat.{1} R)
    (e : shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ H ≅ K)
    {S T : ShortComplex C}

local notation "I" => DerivedCategory.Plus.singleFunctor C 0
local notation "d" => singleDeltaFunctorStructure (C := C)
local notation "P" => (I ⋙ H)
local notation "L" => (I ⋙ K)


/-- Connecting morphism into the next cohomology group. -/
@[expose] def connecting (hS : S.ShortExact) : (P).obj S.X₃ ⟶ (L).obj S.X₁ :=
  H.map ((d).δ hS) ≫ e.hom.app ((I).obj S.X₁)

theorem connecting_natural (hS : S.ShortExact) (hT : T.ShortExact) (u : S ⟶ T) :
    (P).map u.τ₃ ≫ connecting H K e hT = connecting H K e hS ≫ (L).map u.τ₁ := by
  unfold connecting
  rw [Category.assoc, Functor.comp_map, Functor.comp_map, ← e.hom.naturality,
    Functor.comp_map, ← Category.assoc, ← Functor.map_comp, ← (d).δ_naturality hS hT u,
    Functor.map_comp, Category.assoc]

theorem connecting_zero [H.IsHomological] (hS : S.ShortExact) :
    (P).map S.g ≫ connecting H K e hS = 0 := by
  have hz : (P).map S.g ≫ H.map ((d).δ hS) = 0 :=
    ((shortComplexOfDistTriangle _ (rot_of_distTriang _ ((d).distinguished hS))).map H).zero
  rw [connecting, ← Category.assoc, hz, zero_comp]

theorem connecting_exact [H.IsHomological] (hS : S.ShortExact)
    (x : (L).obj S.X₁) (hx : (L).map S.f x = 0) :
    ∃ z, connecting H K e hS z = x := by
  let v := e.inv.app ((I).obj S.X₁) x
  have hz : H.map (-((I).map S.f)⟦(1 : ℤ)⟧') v = 0 := by
    have he := ConcreteCategory.congr_hom (e.inv.naturality ((I).map S.f)) x
    change e.inv.app _ ((L).map S.f x) = H.map _ v at he
    rw [hx, map_zero] at he
    rw [Functor.map_neg]
    change -(H.map _ v) = 0
    rw [← he, neg_zero]
  obtain ⟨z,hz'⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (H.map_distinguished_exact _ (rot_of_distTriang _ (rot_of_distTriang _
      ((d).distinguished hS)))) v hz
  change H.map ((d).δ hS) z = v at hz'
  refine ⟨z,?_⟩
  rw [connecting, ModuleCat.comp_apply, hz']
  exact ConcreteCategory.congr_hom (e.inv_hom_id_app _) x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
