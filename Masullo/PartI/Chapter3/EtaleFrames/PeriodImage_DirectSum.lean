module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Coordinates

/-!
# Detecting divisibility on direct sums

Paper: Complete I.3.5.3.1, pp. 102–103. The image of a direct sum and the image of the differential are tested on summands.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]
variable {I : Type} {X Y Z : I → ModuleCat.{0} R}
  {A B D : ModuleCat.{0} R}

theorem Detect.directSum {r : R} (a : A ≅ ∐ X) (b : B ≅ ∐ Y) (c : D ≅ ∐ Z)
    {f : A ⟶ B} {π : A ⟶ D} {g : ∀ i, X i ⟶ Y i} {q : ∀ i, X i ⟶ Z i}
    (hf : ∀ i, put a i ≫ f = g i ≫ put b i)
    (hp : ∀ i, put a i ≫ π = q i ≫ put c i)
    (hg : ∀ i, Detect r (g i) (q i)) : Detect r f π := by
  intro x
  obtain ⟨s,hs⟩ := sum_put_get a x
  constructor
  · intro hx
    have t (i : I) : (q i).hom ((get a i).hom x) = 0 := by
      refine (ConcreteCategory.congr_hom (get_natural a c hp i) x).trans ?_
      exact (congrArg (get c i).hom hx).trans (map_zero _)
    choose y hy using fun i => (hg i _).mp (t i)
    refine ⟨∑ i ∈ s, (put b i).hom (y i), ?_⟩
    rw [Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) ((map_sum f.hom _ _).symm.trans (congrArg f.hom hs))
    intro i _
    rw [← map_smul, hy]
    exact (ConcreteCategory.congr_hom (hf i) _).symm
  · rintro ⟨y,hy⟩
    have t (i : I) : (q i).hom ((get a i).hom x) = 0 := by
      refine (hg i _).mpr ⟨(get b i).hom y, ?_⟩
      rw [← map_smul, hy]
      exact (ConcreteCategory.congr_hom (get_natural a b hf i) x).symm
    rw [← hs, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (ConcreteCategory.congr_hom (hp i) _).trans ?_
    exact (congrArg (put c i).hom (t i)).trans (map_zero _)

/-- Primitive lifting needs equality only after applying the differential. -/
theorem LiftBoundaries.of_summands (c : D ≅ ∐ Z)
    {T : ModuleCat.{0} R} {π : A ⟶ D} {d : D ⟶ T}
    (h : ∀ (i : I) (z : Z i), ∃ x : A, d.hom (π.hom x) = d.hom ((put c i).hom z)) :
    LiftBoundaries π d := by
  intro t
  obtain ⟨s,hs⟩ := sum_put_get c t
  choose x hx using fun i => h i ((get c i).hom t)
  refine ⟨∑ i ∈ s, x i, ?_⟩
  rw [map_sum, map_sum]
  exact (Finset.sum_congr rfl fun i _ => hx i).trans ((map_sum d.hom _ _).symm.trans
    (congrArg d.hom hs))

theorem surjective_of_summands (c : D ≅ ∐ Z) {π : A ⟶ D}
    (h : ∀ (i : I) (z : Z i), ∃ x : A, π.hom x = (put c i).hom z) :
    Function.Surjective π.hom := by
  intro t
  obtain ⟨s,hs⟩ := sum_put_get c t
  choose x hx using fun i => h i ((get c i).hom t)
  exact ⟨∑ i ∈ s, x i, (map_sum π.hom _ _).trans
    ((Finset.sum_congr rfl fun i _ => hx i).trans hs)⟩

end Masullo.Complete.EInfinity.BEDecalage.Residue
