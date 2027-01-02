module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers

/-!
# The specialization of the Tate lines to the Hodge–Tate base

Complete, Theorem II.3.8.1.2, p. 207, equation (II.3.8.1.3), second isomorphism. Let `B` be the completed
base at `p`, let `C = B/J` and `L_J = J/J²`. We construct `C ⊗_Â A{n} ≅ L_Jⁿ` for every integer `n`.

In weight `-1` the isomorphism is the composite of the reduction of classes, of the edge map of the
Hodge–Tate filtration of the projective line and of `H¹(Y, Ω̂¹ ⊗ L_J^{-1}) ≅ L_J^{-1}`, which sends the
class of `dT / T` to the generator. The cohomology of forms on the formal projective line is the computed
one. The other weights are the signed tensor powers. The isomorphisms are the scalar map in weight zero,
and they respect products and the pairing of opposite weights.

The independence of this normalization from the construction, and the comparison of `B ⊗_Â A{n}` with the
twists of Breuil–Kisin modules, are separate statements. They are not used here.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits TensorProduct
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.LineCohomology
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.PartII.Chapter2
open Masullo.ADIV.CompletedSupplements (JointCompletion)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

variable (N p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The identification `L_J^{-1} ≅ H¹(Y, Ω̂¹ ⊗ L_J^{-1})` for
the formal projective line `Y` over `C`, by multiplication with the class of `dT / T`. -/
def lineFormsClass : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1 :=
  adamsLineTwistedDifferentials p J.normalization 0

theorem lineFormsClass_def :
    lineFormsClass N p J = adamsLineTwistedDifferentials p J.normalization 0 := by rfl

variable (N p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The groups `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{-j})` of the formal
projective line vanish for `(i, j)` different from `(0, 0)` and `(1, 1)`. -/
theorem lineForms_zero (i : ℤ) (j : ℕ) (h₀ : ¬(i = 0 ∧ j = 0)) (h₁ : ¬(i = 1 ∧ j = 1)) :
    IsZero (formsCohomology (formalLine N p J) j 0 i) :=
  adamsLineTwistedCohomology_zero p J.normalization 0 i j h₀ h₁

variable (k p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization in weight `-1`:
`C ⊗_Â A{-1} ≅ L_J^{-1}`, for the module `A{-1}` of the shifted cofibre of the unit. -/
def inverseTateSpecialization (hc : G.IsICrystalline) :
    reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1) :=
  inverseTateConormal N k p J hc (lineFormsClass N p J) (lineForms_zero N p J)

/-- The specialization in weight `-1` on a class: reduce the class to `H²(C ⊗ᴸ_B K_p(ℙ¹))`, apply the edge
map and divide by the class of `dT / T`. -/
theorem inverseTateSpecialization_tmul (hc : G.IsICrystalline) (c : Ā) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    inverseTateSpecialization k p J hc (c ⊗ₜ[Â] x) = linePowerCast L (zero_sub 1)
      ((lineFormsClass N p J).symm ((lineEdge N k p J (lineForms_zero N p J)).hom
        (c • inverseTateReduction N k p J x))) :=
  inverseTateConormal_tmul N k p J hc (lineFormsClass N p J) (lineForms_zero N p J) c x

variable (k p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization `C ⊗_Â A{n} ≅ (J/J²)ⁿ` of the Tate
line, for every integer `n`. -/
def tateSpecialization (hc : G.IsICrystalline) (n : ℤ) :
    reducedTate k (p := p) J n ≃ₗ[Ā] linePower L n :=
  tateConormalIso hc (lineFormsClass N p J) (lineForms_zero N p J) n

theorem tateSpecialization_def (hc : G.IsICrystalline) (n : ℤ) :
    tateSpecialization k p J hc n = tateConormal hc (inverseTateSpecialization k p J hc) n :=
  tateConormalIso_def hc (lineFormsClass N p J) (lineForms_zero N p J) n

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight zero the specialization is the scalar map
`Â → C`. -/
theorem tateSpecialization_zero (hc : G.IsICrystalline) (c : Ā) (a : Â) :
    letI := residueAlgebra N p J
    tateSpecialization k p J hc 0 (c ⊗ₜ[Â] tatePowerZero.symm a) =
      (linePowerZero L).symm (residueMap N p J a * c) := by
  rw [tateSpecialization_def]
  exact tateConormal_zero hc _ c a

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight zero the unit goes to the unit. -/
theorem tateSpecialization_unit (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    tateSpecialization k p J hc 0 ((1 : Ā) ⊗ₜ[Â] tatePowerZero.symm 1) = (linePowerZero L).symm 1 :=
  tateConormalIso_unit hc (lineFormsClass N p J) (lineForms_zero N p J)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization respects the products
`A{m} ⊗ A{n} ≅ A{m+n}` and `L_Jᵐ ⊗ L_Jⁿ ≅ L_Jᵐ⁺ⁿ`. -/
theorem tateSpecialization_mul (hc : G.IsICrystalline) (m n : ℤ) (c : Ā) (x : tatePower N k m)
    (y : tatePower N k n) :
    letI := residueAlgebra N p J
    tateSpecialization k p J hc (m + n) (c ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (tateSpecialization k p J hc m (c ⊗ₜ[Â] x) ⊗ₜ
        tateSpecialization k p J hc n (1 ⊗ₜ[Â] y)) := by
  rw [tateSpecialization_def, tateSpecialization_def, tateSpecialization_def]
  exact tateConormal_mul hc _ m n c x y

/-- The specialization respects equalities of weights. -/
theorem tateSpecialization_cast (hc : G.IsICrystalline) {m n : ℤ} (h : m = n) (c : Ā)
    (x : tatePower N k m) :
    letI := residueAlgebra N p J
    tateSpecialization k p J hc n (c ⊗ₜ[Â] tatePowerCast h x) =
      linePowerCast L h (tateSpecialization k p J hc m (c ⊗ₜ[Â] x)) := by
  rw [tateSpecialization_def, tateSpecialization_def]
  exact tateConormal_cast hc _ h c x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight `-1` the specialization is the one of the
shifted cofibre of the unit. -/
theorem tateSpecialization_negOne (hc : G.IsICrystalline) (c : Ā) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    tateSpecialization k p J hc (-1) (c ⊗ₜ[Â] x) = inverseTateSpecialization k p J hc
      (c ⊗ₜ[Â] (show (inverseTateLine N k : Type u) from tatePowerNegOne hc x)) := by
  rw [tateSpecialization_def]
  exact tateConormal_negOne hc _ c x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization respects duality: the pairing of
`A{-n}` with `A{n}` reduces to the pairing of `L_J^{-n}` with `L_Jⁿ`. -/
theorem tateSpecialization_pairing (hc : G.IsICrystalline) (n : ℤ) (c : Ā) (x : tatePower N k (-n))
    (y : tatePower N k n) :
    letI := residueAlgebra N p J
    linePairing L n (tateSpecialization k p J hc (-n) (c ⊗ₜ[Â] x) ⊗ₜ
        tateSpecialization k p J hc n (1 ⊗ₜ[Â] y)) =
      residueMap N p J (tatePairing hc n (x ⊗ₜ y)) * c := by
  let _ := residueAlgebra N p J
  rw [linePairing_apply, ← tateSpecialization_mul, ← tateSpecialization_cast, tatePairing_apply]
  refine (congrArg (linePowerZero L) ((congrArg (fun z => tateSpecialization k p J hc 0 (c ⊗ₜ[Â] z))
    (tatePowerZero.symm_apply_apply _).symm).trans (tateSpecialization_zero hc c _))).trans ?_
  exact (linePowerZero L).apply_symm_apply _

end Masullo.ADIV.TateTwist
