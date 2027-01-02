module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Cone
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Split
public import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso

/-!
# Comparing the reduced cones of rows

A row occupying a single column after transposition contributes a shifted
cone. A degreewise split extension adds the two annihilation exponents.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison.FiniteFixed
open StacksDraft.TotalComplexQuasiIso

attribute [local instance] HasDerivedCategory.standard

universe v
variable {R : Type v} [CommRing R] (p : ℕ) (a : ℕ → R)
open DerivedCategory (Q)

/-- Transport almost comparison through a commutative square of isomorphisms. -/
theorem almost_iso {X Y X' Y' : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ Y)
    (g : X' ⟶ Y') (e : X ≅ X') (i : Y ≅ Y')
    (comm : f ≫ i.hom = e.hom ≫ g) (ha : Almost p a f) : Almost p a g := by
  refine almost_of_square p a f g ((derivedReduction p).mapIso e)
    ((derivedReduction p).mapIso i) ?_ ha
  exact ((derivedReduction p).map_comp _ _).symm.trans
    ((congrArg (derivedReduction p).map comm).trans ((derivedReduction p).map_comp _ _))

private def shiftCone {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y) (n : ℤ) :
    (reducedCone p f)⟦n⟧ ≅ reducedCone p (f⟦n⟧') := by
  let e := mappingCone.shiftIso (p • 𝟙 (mappingCone f)) n
  have h : (p • 𝟙 (mappingCone f))⟦n⟧' = p • 𝟙 ((mappingCone f)⟦n⟧) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact e ≪≫ eqToIso (congrArg (fun u => mappingCone u) h) ≪≫
    (Masullo.ADIV.PrimeComparison.FiniteFixed.reduction p).mapIso (mappingCone.shiftIso f n)

/-- Shifting either complex and its arrow together preserves the criterion. -/
theorem almost_shift {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y) (n : ℤ)
    (ha : Almost p a (Q.map f)) : Almost p a (Q.map (f⟦n⟧')) := by
  rw [almost_map_iff] at ha ⊢
  intro i m x
  let e := (homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso n i (n+i) rfl
  let u := (homologyFunctor (ModuleCat.{v} R) (.up ℤ) i).mapIso (shiftCone p f n).symm ≪≫
    e.app (reducedCone p f)
  apply (ModuleCat.mono_iff_injective u.hom).mp inferInstance
  rw [map_smul, map_zero]
  exact ha (n+i) m _

/-- A single row contributes a shifted copy of its reduced cone. -/
theorem almost_single {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (f : X ⟶ Y) (j : ℤ)
    (ha : Almost p a (Q.map f))
    [(singleColumn X j).HasTotal (ComplexShape.up ℤ)]
    [(singleColumn Y j).HasTotal (ComplexShape.up ℤ)] :
    Almost p a (Q.map (HomologicalComplex₂.total.map
      ((single (CochainComplex (ModuleCat.{v} R) ℤ) (.up ℤ) j).map f) (.up ℤ))) := by
  have := isIso_totalSingleColumnUnit X j
  have := isIso_totalSingleColumnUnit Y j
  refine almost_iso p a (Q.map (f⟦-j⟧')) _ (Q.mapIso (asIso (totalSingleColumnUnit X j)))
    (Q.mapIso (asIso (totalSingleColumnUnit Y j))) ?_ (almost_shift p a f (-j) ha)
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (totalSingleColumnUnit_naturality f j)).trans
    (Q.map_comp _ _))

private theorem extension_step {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
    (hs : S.ShortExact) (i : ℤ) (x : R) (k : ℕ)
    (h₁ : ∀ m : S.X₁.homology i, x ^ k • m = 0)
    (h₃ : ∀ m : S.X₃.homology i, x • m = 0) (m : S.X₂.homology i) :
    x ^ (k+1) • m = 0 := by
  obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₂ i) (x • m)
    ((map_smul (homologyMap S.g i).hom _ m).trans (h₃ _))
  change homologyMap S.f i z = x • m at hz
  rw [pow_succ, mul_smul, ← hz, ← map_smul, h₁, map_zero]

local notation "E(" i ")" => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i

/-- Pass the bound on the reduced cone from the two ends of a morphism
of degreewise split short exact sequences to its middle. -/
theorem power_step {S T : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : S ⟶ T)
    (s : ∀ i : ℤ, (S.map E(i)).Splitting) (t : ∀ i : ℤ, (T.map E(i)).Splitting)
    (i : ℤ) (x : R) (k : ℕ)
    (h₁ : ∀ m : (reducedCone p f.τ₁).homology i, x ^ k • m = 0)
    (h₃ : ∀ m : (reducedCone p f.τ₃).homology i, x • m = 0) :
    ∀ m : (reducedCone p f.τ₂).homology i, x ^ (k+1) • m = 0 :=
  extension_step (SplitCone.reducedSequence_shortExact f p s t) i x k h₁ h₃

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
