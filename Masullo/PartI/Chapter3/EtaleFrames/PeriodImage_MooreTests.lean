module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Moore

/-!
# Tests on the Moore rows

Paper: Complete I.3.5.3.1, pp. 102–103. Divisibility, surjectivity and boundary lifting all pass to normalized rows.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]
open AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped Simplicial
local notation "Cx" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "M₀" => mooreRows R
local notation "upZ" => ComplexShape.up ℤ
local notation "down" => ComplexShape.embeddingDownNat

variable {X Y D : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)}

variable {f : X ⟶ Y} {π : X ⟶ D}

theorem row_positive_zero (X : SimplicialObject Cx) (i : ℤ) (hi : 0 < i) :
    IsZero (((M₀).obj X).X i) :=
  isZero_extend_X _ down _ (fun n => by rw [ComplexShape.embeddingDownNat_f]; omega)

theorem row_positive_zero_at (X : SimplicialObject Cx) (i q : ℤ) (hi : 0 < i) :
    Subsingleton ((((M₀).obj X).X i).X q) :=
  ModuleCat.isZero_iff_subsingleton.mp
    ((eval (ModuleCat.{0} R) upZ q).map_isZero (row_positive_zero X i hi))

theorem moore_detect {r : R} (i q : ℤ)
    (h : ∀ p : ℕ, Detect r ((f.app (op ⦋p⦌)).f q) ((π.app (op ⦋p⦌)).f q)) :
    Detect r ((((M₀).map f).f i).f q) ((((M₀).map π).f i).f q) := by
  by_cases hi : 0 < i
  · have := row_positive_zero_at X i q hi
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact ⟨fun _ => ⟨0, smul_zero _⟩, fun _ => rfl⟩
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, i = -↑p := ⟨(-i).toNat, by omega⟩
  exact (h p).retract ((intoRow X p).f q) ((intoRow Y p).f q) ((intoRow D p).f q)
    ((ontoRow X p).f q) ((ontoRow Y p).f q) ((ontoRow D p).f q)
    (congrArg (fun g => Hom.f g q) (into_onto X p))
    (congrArg (fun g => Hom.f g q) (into_onto D p))
    (congrArg (fun g => Hom.f g q) (intoRow_map f p))
    (congrArg (fun g => Hom.f g q) (intoRow_map π p))
    (congrArg (fun g => Hom.f g q) (ontoRow_map f p))

theorem moore_onto (i q : ℤ)
    (h : ∀ p : ℕ, Function.Surjective ((π.app (op ⦋p⦌)).f q).hom) :
    Function.Surjective ((((M₀).map π).f i).f q).hom := by
  by_cases hi : 0 < i
  · have := row_positive_zero_at D i q hi
    exact fun z => ⟨0, Subsingleton.elim ..⟩
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, i = -↑p := ⟨(-i).toNat, by omega⟩
  exact onto_retract ((ontoRow X p).f q) ((intoRow D p).f q) ((ontoRow D p).f q)
    (congrArg (fun g => Hom.f g q) (into_onto D p))
    (congrArg (fun g => Hom.f g q) (ontoRow_map π p)) (h p)

theorem moore_zero_lift (q : ℤ)
    (h : LiftBoundaries ((π.app (op ⦋0⦌)).f q) ((D _⦋0⦌).d q (q+1))) :
    LiftBoundaries ((((M₀).map π).f 0).f q) ((((M₀).obj D).X 0).d q (q+1)) :=
  lift_retract ((ontoRow X 0).f q) ((intoRow D 0).f q) ((ontoRow D 0).f q)
    ((ontoRow D 0).f (q+1)) (congrArg (fun g => Hom.f g q) (into_onto D 0))
    (congrArg (fun g => Hom.f g q) (ontoRow_map π 0))
    ((ontoRow D 0).comm _ _).symm h

end Masullo.Complete.EInfinity.BEDecalage.Residue
