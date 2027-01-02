module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodWeight_Components
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellProjective

/-!
# Cell weights including the empty indexing set

Paper: Complete I.3.5.3.1, pp. 102–103. On the empty set there are no cells in positive dimension. This suffices for lifting boundaries even at degree zero.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted

variable {A B D L : SimplexCategory ⥤ ModuleCat.{0} R}

local notation "δ" => single (ModuleCat R) (ComplexShape.up ℤ) 0

open Cell

variable {I : Type} [Fintype I] (o : LinearOrder I)

theorem empty_weight_hom [IsEmpty I] (n : ℤ) (hn : 0 < n)
    (f g : (cellWeight R o).X (-n) ⟶ A) : f = g := by
  lift n to ℕ using (le_of_lt hn)
  apply cellWeight_hom_ext R o
  intro b x
  have hx : 0 = n := by simpa using x.1.property
  omega

theorem weight_projective (n : ℤ) (hn : 0 < n) :
    Projective ((cellWeight R o).X (-n)) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    exact ⟨fun f e _ => ⟨0, empty_weight_hom o n hn _ f⟩⟩
  | inr _ => exact cellWeight_projective R o _

theorem cell_detect {r : R} {f : A ⟶ B} {π : A ⟶ D}
    (h : ∀ s, Detect r (f.app s) (π.app s)) (n : ℤ) (hn : 0 < n) :
    Detect r (((total (cellWeight R o)).map (Functor.whiskerRight f δ)).f n)
      (((total (cellWeight R o)).map (Functor.whiskerRight π δ)).f n) := by
  have := weight_projective (R := R) o n hn
  exact discrete_detect _ h n

theorem cell_onto {π : A ⟶ D} (hπ : ∀ s, Function.Surjective (π.app s).hom)
    (n : ℤ) (hn : 0 < n) :
    Function.Surjective (((total (cellWeight R o)).map (Functor.whiskerRight π δ)).f n).hom := by
  have := weight_projective (R := R) o n hn
  exact discrete_lift _ hπ n

theorem cell_lift {π : A ⟶ D} (hπ : ∀ s, Function.Surjective (π.app s).hom)
    (n : ℤ) (hn : 0 < n+1) :
    LiftBoundaries (((total (cellWeight R o)).map (Functor.whiskerRight π δ)).f n)
      (((total (cellWeight R o)).obj (D ⋙ δ)).d n (n+1)) := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    intro z
    refine ⟨0, (singletonComponentEquiv D (cellWeight R o) (n+1)).injective ?_⟩
    exact empty_weight_hom o (n+1) hn _ _
  | inr _ => exact of_surjective _ (discrete_lift _ hπ n)
end Masullo.Complete.EInfinity.BEDecalage.Residue
