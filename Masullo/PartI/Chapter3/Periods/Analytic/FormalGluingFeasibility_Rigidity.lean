module
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafVanishingTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.TorsionConstantSheaf
import StacksFrontier.Homology.DerivedComplete.PrincipalHenselianPair
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Henselian

/-!
# Rigidity for the completion of an affine

Paper: Complete Theorem I.3.5.3.2, p. 103. A `p`-adic completion and its reduction
modulo `p` have the same étale cohomology with coefficients in `ℤ/pᵏ`, by Gabber's
theorem on henselian pairs [SP, Tag 09ZI].
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
open IntegralEtale
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable (R : Type) [CommRing R] (p : ℕ)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The `p`-adic completion of a ring. -/
@[expose] public def completion : Type := AdicCompletion (Ideal.span {(p : R)}) R

/-- The ring structure on the `p`-adic completion. -/
public instance completionCommRing : CommRing (completion R p) :=
  inferInstanceAs (CommRing (AdicCompletion (Ideal.span {(p : R)}) R))

private theorem completion_pair :
    HenselianPair (completion R p) (Ideal.span {(p : completion R p)}) := by
  let I := Ideal.span {(p : R)}
  have h : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  have e : I.map (algebraMap R (AdicCompletion I R)) = Ideal.span {(p : AdicCompletion I R)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [e] at h
  exact henselianPair_of_henselianRing (AdicCompletion I R) (Ideal.span {(p : AdicCompletion I R)})

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction to the special fibre is bijective on
the degree-`q` étale cohomology of the `p`-adic completion of `R`, with constant coefficients
`ℤ/pᵏ`. -/
@[expose] public def SpecialFibreComparison [Fact p.Prime] (k q : ℕ) : Prop :=
  Function.Bijective (etaleCohomologyRestrictionMap.{0, 0, 1}
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : completion R p)}))))
    ((constantSheaf (Spec (.of (completion R p))).smallEtaleTopology AddCommGrpCat.{1}).obj
      (coefficients ⟨p, Fact.out⟩ k)) q)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison with the special fibre holds for
the completion of every ring and in every degree. This is a case of Gabber's theorem on henselian
pairs. -/
public theorem completion_rigidity [Fact p.Prime] (k q : ℕ) :
    SpecialFibreComparison R p k q := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (ULift.{1} (ZMod (p ^ k))) := inferInstance
  have ht : IsAddTorsion (coefficients ⟨p, Fact.out⟩ k) :=
    isAddTorsion_of_finite (G := ULift.{1} (ZMod (p ^ k)))
  exact etaleCohomologyRestrictionMap_bijective_of_henselianPair (completion R p)
    (Ideal.span {(p : completion R p)}) (completion_pair R p) _
    (Stacks.Torsion.torsionSheafProperty_constantSheaf_of_isAddTorsion _ _ ht) q

end Masullo.Complete.BettiLattices.FormalGluing
