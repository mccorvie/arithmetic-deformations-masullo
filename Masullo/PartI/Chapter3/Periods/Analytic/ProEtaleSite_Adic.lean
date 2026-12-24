module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Topology
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale

/-!
# Analytic input from adic spaces

Paper: Theorem I.3.5.3.1, p. 102 (BMS §5.2 and Sch1 §3).
The category over a locally noetherian analytic base uses the actual
local-factorization and finite étale predicates on adic spaces. The stability
laws are parameters on the chosen category over the base. We do not postulate
instances on the category of all adic spaces.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

open TauCeti

/-- The full subcategory of the slice consisting of étale adic spaces. -/
@[expose] def etaleOver (X : AdicSpace.{v}) : ObjectProperty (Over X) :=
  fun U => AdicSpace.IsEtaleLocalDescription U.hom

/-- Forget the structure morphism of an analytic étale object. -/
@[expose] def adicForget (X : AdicSpace.{v}) :
    (etaleOver X).FullSubcategory ⥤ AdicSpace.{v} :=
  (etaleOver X).ι ⋙ Over.forget X

variable {C : Type u} [Category.{v} C] (F : C ⥤ AdicSpace.{v})

/-- Underlying topological spaces, with the actual maps on points. -/
@[expose] def adicSpaces : C ⥤ TopCat.{v} :=
  F ⋙ PreAdicSpace.isAdic.ι ⋙ PreAdicSpace.forgetToTop

/-- The local analytic factorization condition on arrows over the base. -/
@[expose] def adicEtale : MorphismProperty C :=
  AdicSpace.IsEtaleLocalDescription.inverseImage F

/-- The finite étale condition on adic spaces, including the plus rings. -/
@[expose] def adicFiniteEtale : MorphismProperty C :=
  fun _ _ f => AdicSpace.IsFiniteEtale (F.map f)

variable [(adicEtale F).IsMultiplicative] [(adicEtale F).IsStableUnderBaseChange]
    [(adicFiniteEtale F).IsMultiplicative] [(adicFiniteEtale F).IsStableUnderBaseChange]

/-- Specialize the site construction to the forgetful functor from an analytic
étale category, for example `adicForget X`. -/
@[expose] def adicData : Data C where
  space := adicSpaces F
  etale := adicEtale F
  finiteEtale := adicFiniteEtale F
  covering := fun _ _ f => Function.Surjective ((adicSpaces F).map f)
  covering_iff _ := Iff.rfl
  finite_le _ _ _ h := AdicSpace.IsEtaleLocalDescription.of_isFiniteEtale h

/-- Constant systems over a jointly surjective open covering form a cover. -/
theorem adic_open_cover {ι : Type*} {X : C} (Y : ι → C) (f : ∀ i, Y i ⟶ X)
    (ho : ∀ i, PreAdicSpace.IsOpenImmersion (F.map (f i)).hom)
    (hs : ∀ x : (adicSpaces F).obj X, ∃ i, x ∈ Set.range ((adicSpaces F).map (f i))) :
    Sieve.generate ((Presieve.ofArrows Y f).map (ν (adicData F))) ∈
      ProEtaleSite (adicData F) ((ν (adicData F)).obj X) := by
  apply covers
  apply ν_families
  refine ⟨MorphismProperty.ofArrows_mem_precoverage.mpr ?_,
    (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff _).mpr hs⟩
  intro i
  have hx : AdicSpace.IsEtaleLocalDescription (F.map (𝟙 X)) := (adicEtale F).id_mem X
  have := ho i
  exact AdicSpace.IsEtaleLocalDescription.of_isOpenImmersion _ hx.isAnalytic_target

/-- A finite étale surjection gives a singleton covering after passage to constants. -/
theorem adic_finite_cover {X Y : C} (f : Y ⟶ X)
    (hf : AdicSpace.IsFiniteEtale (F.map f))
    (hs : Function.Surjective ((adicSpaces F).map f)) :
    Sieve.generate ((Presieve.singleton f).map (ν (adicData F))) ∈
      ProEtaleSite (adicData F) ((ν (adicData F)).obj X) := by
  apply covers
  apply ν_families
  rw [mem_families]
  refine ⟨?_, fun x => ⟨_, _, Presieve.singleton.mk, hs x⟩⟩
  rintro _ _ ⟨⟩
  exact AdicSpace.IsEtaleLocalDescription.of_isFiniteEtale hf

end Masullo.Foundations.PrismaticSite.ProEtale
