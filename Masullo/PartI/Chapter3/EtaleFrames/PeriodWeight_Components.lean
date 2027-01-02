module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Projective
public import Masullo.PartI.Chapter1.TaylorModel.Weights.SingletonDiscrete

/-!
# Divisibility on weighted discrete algebras

Paper: Complete I.3.5.3.1, pp. 102–103. The Hom cochain of degree n is a map from the weight in degree −n. Only projectivity in this one degree is needed.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted

variable {A B D L : SimplexCategory ⥤ ModuleCat.{0} R}

local notation "δ" => single (ModuleCat R) (ComplexShape.up ℤ) 0

variable (K : CochainComplex (SimplexCategory ⥤ ModuleCat.{0} R) ℤ)

theorem discrete_lift {π : A ⟶ D} (hπ : ∀ s, Function.Surjective (π.app s).hom)
    (n : ℤ) [Projective (K.X (-n))] :
    Function.Surjective (((total K).map (Functor.whiskerRight π δ)).f n).hom := by
  intro z
  obtain ⟨x,hx⟩ := hom_lift π hπ (singletonComponentEquiv D K n z)
  obtain ⟨y,hy⟩ := (singletonComponentEquiv A K n).surjective x
  refine ⟨y,(singletonComponentEquiv D K n).injective ?_⟩
  exact (singletonComponentEquiv_map K π n y).trans ((congrArg (· ≫ π) hy).trans hx)

theorem discrete_detect {r : R} {f : A ⟶ B} {π : A ⟶ D}
    (h : ∀ s, Detect r (f.app s) (π.app s)) (n : ℤ) [Projective (K.X (-n))] :
    Detect r (((total K).map (Functor.whiskerRight f δ)).f n)
      (((total K).map (Functor.whiskerRight π δ)).f n) := by
  intro z
  have e := singletonComponentEquiv_map K π n z
  have e' := singletonComponentEquiv_map K f n z
  constructor
  · intro hz
    have hz' := (congrArg (singletonComponentEquiv D K n) hz).trans (map_zero _)
    obtain ⟨x,hx⟩ := (hom_detect h (singletonComponentEquiv A K n z)).mp (e.symm.trans hz')
    obtain ⟨y,hy⟩ := (singletonComponentEquiv B K n).surjective x
    refine ⟨y,(singletonComponentEquiv B K n).injective ?_⟩
    rw [map_smul, hy, hx]
    exact e'.symm
  · rintro ⟨y,hy⟩
    have hv : r • singletonComponentEquiv B K n y = singletonComponentEquiv A K n z ≫ f :=
      (map_smul (singletonComponentEquiv B K n) r y).symm.trans <|
        (congrArg (singletonComponentEquiv B K n) hy).trans e'
    exact (singletonComponentEquiv D K n).injective <| e.trans <|
      ((hom_detect h (singletonComponentEquiv A K n z)).mpr ⟨_,hv⟩).trans (map_zero _).symm
end Masullo.Complete.EInfinity.BEDecalage.Residue
