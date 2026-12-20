module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ChangeOfEnvelope
public import Masullo.Bridges.Stacks.Envelope

/-! Complete, Part II, Chapter 1.

§§II.1.3.3–II.1.4.3, pp. 145–152. The divided power envelope of the special fibre and the
reduction interface `Presentation.Reduction` modulo `I`, split upstream of `PrimeReduction` and
`AffineLine` so `Presentation.exists_reduction` can be proved cleanly without import cycles.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}
namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
local notation "Pol" => MvPolynomial σ A
local notation "Pol₀" => MvPolynomial σ (A ⧸ G.I)

/-- Paper: Complete §II.1.3.3, p. 145. Evaluation of the reduced presentation P₀ = P/IP onto R. -/
@[expose] def baseEval : Pol₀ →+* R :=
  MvPolynomial.eval₂Hom (algebraMap (A ⧸ G.I) R) U.gen

/-- Paper: Complete §II.1.3.3, p. 145. The ideal K₀ = K/IP of equations on the special fibre. -/
@[expose] def baseKernel : Ideal Pol₀ := RingHom.ker U.baseEval

/-- Paper: Complete §II.1.3.3, p. 145. The zero divided power ideal of A₀ extends into K₀. -/
theorem bot_map_le_baseKernel :
    (botDPRing (A ⧸ G.I)).ideal.map (MvPolynomial.C (σ := σ)) ≤ U.baseKernel :=
  (Ideal.map_bot (f := (MvPolynomial.C (σ := σ) : (A ⧸ G.I) →+* Pol₀))).le.trans bot_le

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The ordinary divided power envelope D_{K₀}(P₀) of
the special fibre, over A₀ with the zero divided power ideal. -/
@[expose] def pdEnvelope : Crystalline.DividedPowerEnvelope (botDPRing (A ⧸ G.I))
    (MvPolynomial.C (σ := σ)) U.baseKernel U.bot_map_le_baseKernel :=
  Crystalline.dividedPowerEnvelope (botDPRing (A ⧸ G.I)) (MvPolynomial.C (σ := σ)) U.baseKernel
    U.bot_map_le_baseKernel

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The ideals r!𝒥^{[r]} of the divided power
envelope. -/
@[expose] def pdLevels : Masullo.System U.pdEnvelope.object :=
  pdSystem U.pdEnvelope.object.dividedPowers

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Level r is r! times the rth divided power
filtration step. -/
theorem pdLevels_level (r : ℕ) : U.pdLevels.level r =
    (r.factorial : U.pdEnvelope.object) •
      U.pdEnvelope.object.dividedPowers.pdFiltration r := by rfl

variable (N : Normalized G) (ch : Choice)
local notation "F" => adams N σ ch U.K

/-- Paper: Complete Equation (II.1.4.3.9), p. 151. Reduction modulo I of the Adams algebra onto
the divided power envelope of the special fibre: ρ : F → F/IF = D_{K₀}(P₀), with kernel IF
(the kernel is described in the prose preceding (II.1.4.3.9)).
Reconstruction: the printed identification is Lemma II.1.3.3.1 for this edition's
noncomplete base; the data are bundled here so that the affine-line proposition can be stated
and used before that lemma is available in Lean. -/
structure Reduction where
  hom : F →+* U.pdEnvelope.object
  base (x : Pol) : hom (algebraMap Pol F x) =
    U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) x)
  surjective : Function.Surjective hom
  ker : RingHom.ker hom = (G.I.map (algebraMap A F))

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. For every r ≥ 1 some s ≥ r has
s!𝒥^{[s]} ⊆ ρ(Gᵣ): the images of the Gᵣ are cofinal among the ideals r!𝒥^{[r]}. -/
@[expose] def Reduction.Dominates (ρ : U.Reduction N ch) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ s : ℕ, r ≤ s ∧ U.pdLevels.level s ≤ (U.weighted N ch r).map ρ.hom

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. The other half of cofinality:
ρ(Gᵣ) ⊆ r!𝒥^{[r]} for every r ≥ 1. -/
@[expose] def Reduction.Dominated (ρ : U.Reduction N ch) : Prop :=
  ∀ r : ℕ, 0 < r → (U.weighted N ch r).map ρ.hom ≤ U.pdLevels.level r

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. The ideals ρ(Gᵣ) are cofinal with the ideals
r!𝒥^{[r]} of the divided power envelope. -/
@[expose] def Reduction.Cofinal (ρ : U.Reduction N ch) : Prop :=
  ρ.Dominates ∧ ρ.Dominated


end Presentation

end Masullo.ADIV.AllOrders
