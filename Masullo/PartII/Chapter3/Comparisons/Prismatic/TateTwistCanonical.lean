module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Inverse
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Specialization

/-!
# The canonical specialization of the Tate lines

Complete, Theorem II.3.8.1.2, pp. 206–207, equation (II.3.8.1.3), second isomorphism. Let `B` be the completed
base at `p`, `C = B/J` and `L_J = J/J²`.

* `canonicalSpecialization`: isomorphisms `C ⊗_Â A{n} ≅ L_Jⁿ` for all integers `n`. They are the scalar map in
  weight zero, respect products and duality, and in weight `-1` are normalized by the class of `dT/T`.
* `existsUnique_canonicalFamily`: there is exactly one family of `C`-linear isomorphisms which respects
  products and the unit, and has the normalization by `dT/T` in weight `-1`.
* `existsUnique_tateSpecialization_unit`: the family `tateSpecialization` differs from the canonical family by
  the powers `vⁿ` of exactly one unit `v` of `C`.
* `tateSpecialization_eq_canonical_iff`: the two families agree in all weights if and only if they agree in
  weight `-1`, and if and only if `inverseTateSpecialization` has the normalization by `dT/T`.

These statements concern the base `C` at one prime `p`. The comparison of `B ⊗_Â A{n}` with the twists of
Breuil–Kisin modules is a separate statement. Nothing is asserted about it here.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits TensorProduct
open Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.Prismatic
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

section Canonical

variable (k p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, equation (II.3.8.1.3), second isomorphism. The canonical
isomorphism `C ⊗_Â A{n} ≅ (J/J²)ⁿ` for every integer `n`: the signed powers of the isomorphism in weight `-1`
normalized by `dT/T`. -/
def canonicalSpecialization (hc : G.IsICrystalline) (n : ℤ) :
    reducedTate k (p := p) J n ≃ₗ[Ā] linePower L n :=
  tateConormal hc (canonicalInverse N k p J hc) n

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight zero the canonical specialization is the scalar
map `Â → C`. -/
theorem canonicalSpecialization_zero (hc : G.IsICrystalline) (c : Ā) (a : Â) :
    letI := residueAlgebra N p J
    canonicalSpecialization k p J hc 0 (c ⊗ₜ[Â] tatePowerZero.symm a) =
      (linePowerZero L).symm (residueMap N p J a * c) :=
  tateConormal_zero hc _ c a

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight zero the unit goes to the unit. -/
theorem canonicalSpecialization_unit (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    canonicalSpecialization k p J hc 0 ((1 : Ā) ⊗ₜ[Â] tatePowerZero.symm 1) =
      (linePowerZero L).symm 1 := by
  refine (canonicalSpecialization_zero hc 1 1).trans ?_
  rw [map_one, mul_one]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical specialization respects the products
`A{m} ⊗ A{n} ≅ A{m+n}` and `L_Jᵐ ⊗ L_Jⁿ ≅ L_Jᵐ⁺ⁿ`. -/
theorem canonicalSpecialization_mul (hc : G.IsICrystalline) (m n : ℤ) (c : Ā) (x : tatePower N k m)
    (y : tatePower N k n) :
    letI := residueAlgebra N p J
    canonicalSpecialization k p J hc (m + n) (c ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (canonicalSpecialization k p J hc m (c ⊗ₜ[Â] x) ⊗ₜ
        canonicalSpecialization k p J hc n (1 ⊗ₜ[Â] y)) :=
  tateConormal_mul hc _ m n c x y

/-- The canonical specialization respects equalities of weights. -/
theorem canonicalSpecialization_cast (hc : G.IsICrystalline) {m n : ℤ} (h : m = n) (c : Ā)
    (x : tatePower N k m) :
    letI := residueAlgebra N p J
    canonicalSpecialization k p J hc n (c ⊗ₜ[Â] tatePowerCast h x) =
      linePowerCast L h (canonicalSpecialization k p J hc m (c ⊗ₜ[Â] x)) :=
  tateConormal_cast hc _ h c x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight `-1` the canonical specialization is the
isomorphism normalized by `dT/T`. -/
theorem canonicalSpecialization_negOne (hc : G.IsICrystalline) (c : Ā) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    canonicalSpecialization k p J hc (-1) (c ⊗ₜ[Â] x) = canonicalInverse N k p J hc
      (c ⊗ₜ[Â] (show (inverseTateLine N k : Type u) from tatePowerNegOne hc x)) :=
  tateConormal_negOne hc _ c x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical specialization respects duality: the pairing
of `A{-n}` with `A{n}` reduces to the pairing of `L_J^{-n}` with `L_Jⁿ`. -/
theorem canonicalSpecialization_pairing (hc : G.IsICrystalline) (n : ℤ) (c : Ā)
    (x : tatePower N k (-n)) (y : tatePower N k n) :
    letI := residueAlgebra N p J
    linePairing L n (canonicalSpecialization k p J hc (-n) (c ⊗ₜ[Â] x) ⊗ₜ
        canonicalSpecialization k p J hc n (1 ⊗ₜ[Â] y)) =
      residueMap N p J (tatePairing hc n (x ⊗ₜ y)) * c := by
  let _ := residueAlgebra N p J
  rw [linePairing_apply, ← canonicalSpecialization_mul, ← canonicalSpecialization_cast,
    tatePairing_apply]
  refine (congrArg (linePowerZero L) ((congrArg
    (fun z => canonicalSpecialization k p J hc 0 (c ⊗ₜ[Â] z))
    (tatePowerZero.symm_apply_apply _).symm).trans (canonicalSpecialization_zero hc c _))).trans ?_
  exact (linePowerZero L).apply_symm_apply _

end Canonical

section Families

variable (N k p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. A family of isomorphisms `C ⊗_Â A{n} ≅ (J/J²)ⁿ`, one for every
integer `n`. -/
@[expose] def SpecializationFamily : Type u := ∀ n : ℤ, reducedTate k (p := p) J n ≃ₗ[Ā] linePower L n

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The family `Φ` respects the products
`A{m} ⊗ A{n} ≅ A{m+n}` and `L_Jᵐ ⊗ L_Jⁿ ≅ L_Jᵐ⁺ⁿ`. -/
@[expose] def SpecializationFamily.IsMultiplicative (hc : G.IsICrystalline)
    (Φ : SpecializationFamily N k p J) : Prop :=
  letI := residueAlgebra N p J
  ∀ (m n : ℤ) (x : tatePower N k m) (y : tatePower N k n),
    Φ (m + n) ((1 : Ā) ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (Φ m ((1 : Ā) ⊗ₜ[Â] x) ⊗ₜ Φ n ((1 : Ā) ⊗ₜ[Â] y))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The family `Φ` is the unit in weight zero. -/
@[expose] def SpecializationFamily.IsUnital (Φ : SpecializationFamily N k p J) : Prop :=
  letI := residueAlgebra N p J
  Φ 0 ((1 : Ā) ⊗ₜ[Â] tatePowerZero.symm 1) = (linePowerZero L).symm 1

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight `-1` the family `Φ` has the normalization by the
class of `dT/T`. -/
@[expose] def SpecializationFamily.IsLogNormalized (hc : G.IsICrystalline)
    (Φ : SpecializationFamily N k p J) : Prop :=
  letI := residueAlgebra N p J
  LogNormalized (p := p) (J := J) hc fun x =>
    Φ (-1) ((1 : Ā) ⊗ₜ[Â] (tatePowerNegOne hc).symm x)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Every family which respects products is the unit in weight
zero. -/
theorem SpecializationFamily.IsMultiplicative.isUnital (hc : G.IsICrystalline) {Φ : SpecializationFamily N k p J}
    (h : Φ.IsMultiplicative hc) : Φ.IsUnital :=
  letI := residueAlgebra N p J
  have := tateLineOne_invertible N k hc
  (RespectsProducts.zero (S := Ā) (M := tateLineOne N k) (Λ := L) (Φ := Φ) h 1 1).trans
    (congrArg (linePowerZero L).symm (one_smul Â (1 : Ā)))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Two families which respect products differ by the powers of
exactly one unit of `C`. -/
theorem SpecializationFamily.IsMultiplicative.existsUnique_unit (hc : G.IsICrystalline)
    {Φ Ψ : SpecializationFamily N k p J}
    (h : Φ.IsMultiplicative hc) (h' : Ψ.IsMultiplicative hc) :
    ∃! v : Āˣ, ∀ n z, Ψ n z = ((v ^ n : Āˣ) : Ā) • Φ n z :=
  letI := residueAlgebra N p J
  have := tateLineOne_invertible N k hc
  RespectsProducts.exists_unit (S := Ā) (M := tateLineOne N k) (Λ := L) (Φ := Φ) (Ψ := Ψ) h h'

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. A family which respects products is determined by its member
in weight `-1`. -/
theorem SpecializationFamily.IsMultiplicative.ext (hc : G.IsICrystalline) {Φ Ψ : SpecializationFamily N k p J}
    (h : Φ.IsMultiplicative hc) (h' : Ψ.IsMultiplicative hc)
    (e : letI := residueAlgebra N p J
      ∀ x : tatePower N k (-1), Ψ (-1) ((1 : Ā) ⊗ₜ[Â] x) = Φ (-1) ((1 : Ā) ⊗ₜ[Â] x)) : Ψ = Φ :=
  letI := residueAlgebra N p J
  have := tateLineOne_invertible N k hc
  RespectsProducts.ext_negOne (S := Ā) (M := tateLineOne N k) (Λ := L) (Φ := Φ) (Ψ := Ψ) h h' e

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical specialization respects products. -/
theorem canonicalSpecialization_isMultiplicative (hc : G.IsICrystalline) :
    SpecializationFamily.IsMultiplicative (k := k) (p := p) (J := J) hc
      (canonicalSpecialization k p J hc) :=
  fun m n x y => canonicalSpecialization_mul hc m n 1 x y

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. In weight `-1` the canonical specialization has the
normalization by the class of `dT/T`. -/
theorem canonicalSpecialization_isLogNormalized (hc : G.IsICrystalline) :
    SpecializationFamily.IsLogNormalized (k := k) (p := p) (J := J) hc
      (canonicalSpecialization k p J hc) := by
  let _ := residueAlgebra N p J
  refine cast (congrArg (LogNormalized (p := p) (J := J) hc) (funext fun x => ?_))
    (canonicalInverse_logNormalized (N := N) (k := k) (p := p) (J := J) hc)
  refine Eq.trans ?_ (canonicalSpecialization_negOne hc 1 ((tatePowerNegOne hc).symm x)).symm
  exact congrArg (fun z : inverseTateLine N k => canonicalInverse N k p J hc ((1 : Ā) ⊗ₜ[Â] z))
    ((tatePowerNegOne hc).apply_symm_apply x).symm

/-- Two families which respect products and have the normalization by `dT/T` are equal. -/
theorem SpecializationFamily.IsLogNormalized.ext (hc : G.IsICrystalline) {Φ Ψ : SpecializationFamily N k p J}
    (h : Φ.IsMultiplicative hc) (h' : Ψ.IsMultiplicative hc) (hΦ : Φ.IsLogNormalized hc)
    (hΨ : Ψ.IsLogNormalized hc) : Ψ = Φ := by
  let _ := residueAlgebra N p J
  refine h.ext hc h' fun x => ?_
  have e := congrFun (LogNormalized.unique hΨ hΦ) (tatePowerNegOne hc x)
  have hx := (tatePowerNegOne hc).symm_apply_apply x
  exact (congrArg (fun y => Ψ (-1) ((1 : Ā) ⊗ₜ[Â] y)) hx).symm.trans
    (e.trans (congrArg (fun y => Φ (-1) ((1 : Ā) ⊗ₜ[Â] y)) hx))

/-- Paper: Complete, Theorem II.3.8.1.2, pp. 206–207, equation (II.3.8.1.3), second isomorphism. There is
exactly one family of `C`-linear isomorphisms `C ⊗_Â A{n} ≅ (J/J²)ⁿ`, for all integers `n`, which respects the
products `A{m} ⊗ A{n} ≅ A{m+n}`, sends the unit to the unit in weight zero, and in weight `-1` has the
normalization by the class of `dT/T` on the projective line. -/
theorem existsUnique_canonicalFamily (hc : G.IsICrystalline) :
    ∃! Φ : SpecializationFamily N k p J,
      Φ.IsMultiplicative hc ∧ Φ.IsUnital ∧ Φ.IsLogNormalized hc :=
  ⟨canonicalSpecialization k p J hc, ⟨canonicalSpecialization_isMultiplicative hc,
    canonicalSpecialization_unit hc, canonicalSpecialization_isLogNormalized hc⟩, fun _ h =>
      SpecializationFamily.IsLogNormalized.ext hc (canonicalSpecialization_isMultiplicative hc) h.1
        (canonicalSpecialization_isLogNormalized hc) h.2.2⟩

end Families

section Comparison

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The family `tateSpecialization` respects products. -/
theorem tateSpecialization_isMultiplicative (hc : G.IsICrystalline) :
    SpecializationFamily.IsMultiplicative (k := k) (p := p) (J := J) hc
      (tateSpecialization k p J hc) :=
  fun m n x y => tateSpecialization_mul hc m n 1 x y

variable (N k p J) in
/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization `tateSpecialization` differs from the
canonical specialization in weight `n` by the factor `vⁿ`, for exactly one unit `v` of `C`. -/
theorem existsUnique_tateSpecialization_unit (hc : G.IsICrystalline) :
    ∃! v : Āˣ, ∀ (n : ℤ) (z : reducedTate k (p := p) J n),
      tateSpecialization k p J hc n z = ((v ^ n : Āˣ) : Ā) • canonicalSpecialization k p J hc n z :=
  (canonicalSpecialization_isMultiplicative hc).existsUnique_unit hc (tateSpecialization_isMultiplicative hc)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization `tateSpecialization` is the canonical
specialization in all weights if and only if this holds in weight `-1`. -/
theorem tateSpecialization_eq_canonical_iff (hc : G.IsICrystalline) :
    (∀ n : ℤ, tateSpecialization k p J hc n = canonicalSpecialization k p J hc n) ↔
      inverseTateSpecialization k p J hc = canonicalInverse N k p J hc := by
  refine ⟨fun h => ?_, fun h n => ?_⟩
  · let _ := residueAlgebra N p J
    refine LinearEquiv.toLinearMap_injective (extension_ext fun x => ?_)
    obtain ⟨x, rfl⟩ := (tatePowerNegOne hc).surjective x
    exact (tateSpecialization_negOne hc 1 x).symm.trans
      ((LinearEquiv.congr_fun (h (-1)) _).trans (canonicalSpecialization_negOne hc 1 x))
  · rw [tateSpecialization_def, h]
    rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The specialization `tateSpecialization` is the canonical
specialization in all weights if and only if `inverseTateSpecialization` has the normalization by the class
of `dT/T`. -/
theorem tateSpecialization_eq_canonical_iff_logNormalized (hc : G.IsICrystalline) :
    (∀ n : ℤ, tateSpecialization k p J hc n = canonicalSpecialization k p J hc n) ↔
      (letI := residueAlgebra N p J
      LogNormalized (p := p) (J := J) hc fun x =>
        inverseTateSpecialization k p J hc ((1 : Ā) ⊗ₜ[Â] x)) := by
  rw [tateSpecialization_eq_canonical_iff]
  refine ⟨fun h => ?_, fun h => LinearEquiv.toLinearMap_injective
    (LogNormalized.eq_canonicalInverse (σ := (inverseTateSpecialization k p J hc).toLinearMap) h)⟩
  rw [h]
  exact canonicalInverse_logNormalized hc

end Comparison

end Masullo.ADIV.TateTwist
