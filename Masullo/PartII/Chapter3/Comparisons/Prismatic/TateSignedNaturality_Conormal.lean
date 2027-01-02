module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSignedNaturality_Fibre
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Joint
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Comparison

/-!
# Signed Tate specialization under changes of presentation

Complete II.3.8.1.2, p. 207. Transport the source over B through the second
cohomology of the Adams projective line and its signed dual powers. Over C
use scalar extension of this same transport. Neither transport uses the
specialization to the conormal line.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k l : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "π" => baseQuotient N p J
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Λ₀" => conormal (completedBP p (JointCompletion.normalization J))
local notation "H" => adamsSecond N p J

local notation "V" => dualLine (adamsSecond N p J)

section Coefficients

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  (q : S →+* T) {M : ModuleCat.{u} R} {P : ModuleCat.{u} S}

private def viaQuotient (e : S ⊗[R] M ≃ₗ[S] P) :
    extendAlong (q.comp (algebraMap R S)) M ≃ₗ[T] extendAlong q P :=
  letI := q.toAlgebra
  letI := (q.comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).symm.trans
    (e.baseChange S T _ _)

private theorem viaQuotient_tmul (e : S ⊗[R] M ≃ₗ[S] P) (t : T) (x : M) :
    letI := q.toAlgebra
    letI := (q.comp (algebraMap R S)).toAlgebra
    viaQuotient q e (t ⊗ₜ[R] x) = t ⊗ₜ[S] e (1 ⊗ₜ[R] x) := by rfl

private theorem viaQuotient_cancel (e : S ⊗[R] M ≃ₗ[S] P) (t : T) (y : S ⊗[R] M) :
    letI := q.toAlgebra
    letI := (q.comp (algebraMap R S)).toAlgebra
    haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    viaQuotient q e (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
      (t ⊗ₜ[S] y)) = t ⊗ₜ[S] e y := by
  let _ := q.toAlgebra
  let _ := (q.comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M
  exact congrArg (e.baseChange S T _ _) (c.symm_apply_apply (t ⊗ₜ[S] y))

end Coefficients

/-- Paper: Complete II.3.8.1.2, p. 207. Base change of the actual inverse
comparison through B to the residue ring C. -/
def inverseAdamsQuotient (hc : G.IsICrystalline) :
    reducedInverse k (p := p) J ≃ₗ[C] extendAlong π H :=
  viaQuotient π (M := inverseTateLine N k) (P := H) (inverseTateAdams N k p J hc)

/-- The inverse quotient comparison is the base change of the Adams map
after splitting the coefficient extension into two steps. -/
theorem inverseAdamsQuotient_apply (hc : G.IsICrystalline) (z : reducedInverse k (p := p) J) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    haveI : IsScalarTower Â B C := IsScalarTower.of_algebraMap_eq' rfl
    inverseAdamsQuotient N k p J hc z =
      (inverseTateAdams N k p J hc).baseChange B C _ _
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange Â B C C
          (inverseTateLine N k)).symm z) := by rfl

theorem inverseAdamsQuotient_tmul (hc : G.IsICrystalline) (c : C) (x : inverseTateLine N k) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    inverseAdamsQuotient N k p J hc (c ⊗ₜ[Â] x) =
      c ⊗ₜ[B] inverseTateAdams N k p J hc (1 ⊗ₜ[Â] x) :=
  viaQuotient_tmul π (M := inverseTateLine N k) (P := H) (inverseTateAdams N k p J hc) c x

/-- Paper: Complete II.3.8.1.2, p. 207. The completed inverse comparison
followed by derived reduction and the logarithmic edge is the specialization. -/
theorem inverseAdamsQuotient_log (hc : G.IsICrystalline) :
    (inverseAdamsQuotient N k p J hc).trans
      ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) =
        inverseTateSpecialization k p J hc := by
  let _ := (π).toAlgebra
  let _ := residueAlgebra N p J
  apply LinearEquiv.toLinearMap_injective
  refine extension_ext (R := Â) (S := C) fun x => ?_
  have h := adamsDerivedReduction_specialization N k p J hc 1 1 x
  rw [map_one, one_mul] at h
  exact (congrArg ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J))
    (inverseAdamsQuotient_tmul N k p J hc 1 x)).trans h

/-- The inverse specialization commutes with change of fractions, on the
quotient of every Adams class. -/
theorem inverseTateSpecialization_fraction (hc : G.IsICrystalline) (z : extendAlong π H) :
    inverseTateSpecialization k p J hc ((inverseAdamsQuotient N k p J hc).symm z) =
      inverseTateSpecialization l p J hc ((inverseAdamsQuotient N l p J hc).symm z) := by
  rw [← inverseAdamsQuotient_log, ← inverseAdamsQuotient_log, fibreLog_fraction N k l]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- Paper: Complete II.3.8.1.2, p. 207. Change fractions on the signed
completed lines, through the powers of the dual of Adams cohomology. -/
@[expose] def signedFractionChange (hc : G.IsICrystalline) (n : ℤ) :
    B ⊗[Â] tatePower N k n ≃ₗ[B] B ⊗[Â] tatePower N l n :=
  (tateAdams N k p J hc n).trans (tateAdams N l p J hc n).symm

/-- Paper: Complete II.3.8.1.2, p. 207. The quotient of the signed
comparison to the dual powers of the Adams line. -/
def signedAdamsQuotient (hc : G.IsICrystalline) (n : ℤ) :
    reducedTate k (p := p) J n ≃ₗ[C] extendAlong π (linePower V n) :=
  viaQuotient π (M := tatePower N k n) (P := linePower V n) (tateAdams N k p J hc n)

/-- The signed quotient comparison is induced by the signed Adams map
with coefficients extended along the quotient B → C. -/
theorem signedAdamsQuotient_apply (hc : G.IsICrystalline) (n : ℤ)
    (z : reducedTate k (p := p) J n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    haveI : IsScalarTower Â B C := IsScalarTower.of_algebraMap_eq' rfl
    signedAdamsQuotient N k p J hc n z =
      (tateAdams N k p J hc n).baseChange B C _ _
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange Â B C C
          (tatePower N k n)).symm z) := by rfl

theorem signedAdamsQuotient_tmul (hc : G.IsICrystalline) (n : ℤ) (c : C) (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    signedAdamsQuotient N k p J hc n (c ⊗ₜ[Â] x) =
      c ⊗ₜ[B] tateAdams N k p J hc n (1 ⊗ₜ[Â] x) :=
  viaQuotient_tmul π (M := tatePower N k n) (P := linePower V n) (tateAdams N k p J hc n) c x

section Propagation

private def logPowers (hc : G.IsICrystalline) (s : extendAlong π H ≃ₗ[C] linePower Λ₀ (-1))
    (n : ℤ) : extendAlong π (linePower V n) ≃ₗ[C] linePower Λ₀ n :=
  letI := (π).toAlgebra
  have := adamsSecond_invertible N p J hc
  reducePower (M := H) (Λ := Λ₀) s n

private def throughAdams (hc : G.IsICrystalline) : SpecializationFamily N k p J :=
  fun n => (signedAdamsQuotient N k p J hc n).trans
    (logPowers N p J hc ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) n)

private theorem throughAdams_tmul (hc : G.IsICrystalline) (n : ℤ) (x : tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    throughAdams N k p J hc n ((1 : C) ⊗ₜ[Â] x) =
      logPowers N p J hc ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) n
        ((1 : C) ⊗ₜ[B] tateAdams N k p J hc n (1 ⊗ₜ[Â] x)) :=
  congrArg (logPowers N p J hc ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) n)
    (signedAdamsQuotient_tmul N k p J hc n 1 x)

private theorem throughAdams_mul (hc : G.IsICrystalline) :
    SpecializationFamily.IsMultiplicative hc (throughAdams N k p J hc) := by
  let _ := (π).toAlgebra
  let _ := residueAlgebra N p J
  have := adamsSecond_invertible N p J hc
  have := dualLine_invertible H
  intro m n x y
  rw [throughAdams_tmul, throughAdams_tmul, throughAdams_tmul, tateAdams_mul]
  exact reducePower_mul (M := H) (Λ := Λ₀)
    ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) n 1 _ _

private theorem throughAdams_negOne (hc : G.IsICrystalline) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    throughAdams N k p J hc (-1) ((1 : C) ⊗ₜ[Â] x) =
      inverseTateSpecialization k p J hc ((1 : C) ⊗ₜ[Â] tatePowerNegOne hc x) := by
  let _ := (π).toAlgebra
  let _ := residueAlgebra N p J
  have := adamsSecond_invertible N p J hc
  rw [throughAdams_tmul, ← inverseAdamsQuotient_log]
  refine (reducePower_negOne (M := H) (Λ := Λ₀)
    ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) 1
      (tateAdams N k p J hc (-1) (1 ⊗ₜ[Â] x))).trans ?_
  refine congrArg ((adamsDerivedReduction N k p J hc).trans (fibreLog N k p J)) ?_
  refine Eq.trans ?_ (inverseAdamsQuotient_tmul N k p J hc 1 (tatePowerNegOne hc x)).symm
  rw [tateAdams_negOne, inverseTateAdams_tmul]

private theorem throughAdams_log (hc : G.IsICrystalline) :
    SpecializationFamily.IsLogNormalized hc (throughAdams N k p J hc) := by
  let _ := residueAlgebra N p J
  refine cast (congrArg (LogNormalized (p := p) (J := J) hc) (funext fun x => ?_))
    (inverseTateSpecialization_logNormalized N k p J hc)
  exact (congrArg (fun z : inverseTateLine N k =>
    inverseTateSpecialization k p J hc ((1 : C) ⊗ₜ[Â] z))
      ((tatePowerNegOne hc).apply_symm_apply x).symm).trans
        (throughAdams_negOne N k p J hc _).symm

private theorem throughAdams_eq (hc : G.IsICrystalline) :
    throughAdams N k p J hc = tateSpecialization k p J hc := by
  have hm := throughAdams_mul N k p J hc
  refine Eq.trans (b := canonicalSpecialization k p J hc) ?_
    (funext fun n => (tateSpecialization_eq_canonical N k p J hc n).symm)
  exact (existsUnique_canonicalFamily (N := N) (k := k) (p := p) (J := J) hc).unique
    ⟨hm, hm.isUnital hc, throughAdams_log N k p J hc⟩
    ⟨canonicalSpecialization_isMultiplicative hc, canonicalSpecialization_unit hc,
      canonicalSpecialization_isLogNormalized hc⟩

end Propagation

/-- Paper: Complete II.3.8.1.2, p. 207. The change of fractions on the
residue fibre is induced through the quotient of the signed Adams powers. -/
@[expose] def reducedFractionChange (hc : G.IsICrystalline) (n : ℤ) :
    reducedTate k (p := p) J n ≃ₗ[C] reducedTate l (p := p) J n :=
  (signedAdamsQuotient N k p J hc n).trans (signedAdamsQuotient N l p J hc n).symm

/-- Paper: Complete II.3.8.1.2, p. 207. The actual specialization is
independent of the fraction convention in every signed weight. -/
theorem tateSpecialization_fraction (hc : G.IsICrystalline) (n : ℤ)
    (z : reducedTate k (p := p) J n) :
    tateSpecialization l p J hc n (reducedFractionChange N k l p J hc n z) =
      tateSpecialization k p J hc n z := by
  rw [← throughAdams_eq N k, ← throughAdams_eq N l]
  exact (congrArg (logPowers N p J hc
    ((adamsDerivedReduction N l p J hc).trans (fibreLog N l p J)) n)
      ((signedAdamsQuotient N l p J hc n).apply_symm_apply
        (signedAdamsQuotient N k p J hc n z))).trans
    (congrArg (fun s => logPowers N p J hc s n (signedAdamsQuotient N k p J hc n z))
      (fibreLog_fraction N l k p J hc))

/-- Paper: Complete II.3.8.1.2, p. 207. Simultaneous change of fractions
and joint completion. Both source coefficients and conormal powers are
transported along the unique equality of joint completions. -/
theorem tateSpecialization_choices (J₁ : JointCompletion N) (hc : G.IsICrystalline)
    (n : ℤ) (z : reducedTate k (p := p) J n) :
    let h := jointCompletion_unique J J₁
    tateSpecialization l p J₁ hc n (h ▸ reducedFractionChange N k l p J hc n z) =
      h ▸ tateSpecialization k p J hc n z := by
  obtain rfl := jointCompletion_unique J J₁
  exact tateSpecialization_fraction N k l p J hc n z

section Quotient

private theorem quotient_specialization (hc : G.IsICrystalline) (n : ℤ) :
    (signedAdamsQuotient N k p J hc n).trans (adamsPowerReduction N k p J hc n) =
      tateSpecialization k p J hc n := by
  let _ := (π).toAlgebra
  let _ := residueAlgebra N p J
  apply LinearEquiv.toLinearMap_injective
  refine extension_ext (R := Â) (S := C) fun x => ?_
  have h := adamsPowerReduction_tmul N k p J hc n 1 1 x
  rw [map_one, one_mul] at h
  exact (congrArg (adamsPowerReduction N k p J hc n)
    (signedAdamsQuotient_tmul N k p J hc n 1 x)).trans h

end Quotient

/-- Paper: Complete II.3.8.1.2, p. 207. On the common signed Adams powers
the two maps to conormal powers agree as linear equivalences. -/
theorem adamsPowerReduction_fraction (hc : G.IsICrystalline) (n : ℤ) :
    adamsPowerReduction N k p J hc n = adamsPowerReduction N l p J hc n := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := (signedAdamsQuotient N k p J hc n).surjective y
  have h := tateSpecialization_fraction N k l p J hc n z
  rw [← quotient_specialization, ← quotient_specialization] at h
  exact h.symm.trans (congrArg (adamsPowerReduction N l p J hc n)
    ((signedAdamsQuotient N l p J hc n).apply_symm_apply _))

/-- Paper: Complete II.3.8.1.2, p. 207. The signed change on C is exactly
scalar extension of the change on B, with the two scalar extensions
identified by tensor associativity. -/
theorem reducedFractionChange_quotient (hc : G.IsICrystalline) (n : ℤ) (c : C)
    (y : B ⊗[Â] tatePower N k n) :
    letI := (π).toAlgebra
    letI := residueAlgebra N p J
    haveI : IsScalarTower Â B C := IsScalarTower.of_algebraMap_eq' rfl
    reducedFractionChange N k l p J hc n
      (TensorProduct.AlgebraTensorModule.cancelBaseChange Â B C C (tatePower N k n) (c ⊗ₜ[B] y)) =
    TensorProduct.AlgebraTensorModule.cancelBaseChange Â B C C (tatePower N l n)
      (c ⊗ₜ[B] signedFractionChange N k l p J hc n y) := by
  let _ := (π).toAlgebra
  apply (signedAdamsQuotient N l p J hc n).injective
  refine ((signedAdamsQuotient N l p J hc n).apply_symm_apply
    (signedAdamsQuotient N k p J hc n _)).trans ?_
  refine (viaQuotient_cancel π (M := tatePower N k n) (P := linePower V n)
    (tateAdams N k p J hc n) c y).trans ?_
  refine Eq.trans ?_ (viaQuotient_cancel π (M := tatePower N l n) (P := linePower V n)
    (tateAdams N l p J hc n) c (signedFractionChange N k l p J hc n y)).symm
  exact congrArg (fun z : linePower V n => c ⊗ₜ[B] z)
    ((tateAdams N l p J hc n).apply_symm_apply _).symm

section Inverse

private theorem adams_inverse (hc : G.IsICrystalline) (z : B ⊗[Â] tatePower N k (-1)) :
    haveI := adamsSecond_invertible N p J hc
    inverseTateAdams N k p J hc ((tatePowerNegOne hc).baseChange Â B _ _ z) =
      dualPowerNegOne H (tateAdams N k p J hc (-1) z) := by
  have := adamsSecond_invertible N p J hc
  let g := ((tatePowerNegOne (N := N) (k := k) hc).baseChange Â B _ _).trans
    (inverseTateAdams N k p J hc)
  let f := (tateAdams N k p J hc (-1)).trans (dualPowerNegOne H)
  have h : g.toLinearMap = f.toLinearMap := extension_ext (R := Â) (S := B) fun x =>
    (inverseTateAdams_tmul N k p J hc 1 (tatePowerNegOne hc x)).trans
      (tateAdams_negOne N k p J hc 1 x).symm
  exact LinearMap.congr_fun h z

end Inverse

/-- Paper: Complete II.3.8.1.2, p. 207. At weight minus one the signed
change is the change on the original shifted cofibre after extension to B. -/
theorem signedFractionChange_negOne (hc : G.IsICrystalline) (z : B ⊗[Â] tatePower N k (-1)) :
    (tatePowerNegOne hc).baseChange Â B _ _ (signedFractionChange N k l p J hc (-1) z) =
      inverseFractionChange N k l p J hc ((tatePowerNegOne hc).baseChange Â B _ _ z) := by
  have := adamsSecond_invertible N p J hc
  apply (inverseTateAdams N l p J hc).injective
  refine Eq.trans ?_ (inverseFractionChange_adams N k l p J hc _).symm
  refine (adams_inverse N l p J hc _).trans (Eq.trans ?_ (adams_inverse N k p J hc z).symm)
  exact congrArg (dualPowerNegOne H) ((tateAdams N l p J hc (-1)).apply_symm_apply _)

/-- Paper: Complete II.3.8.1.2, p. 207. Duality after changing fractions
still computes the residue of the original pairing, with its coefficient. -/
theorem tateSpecialization_fraction_pairing (hc : G.IsICrystalline) (n : ℤ) (c : C)
    (x : tatePower N k (-n)) (y : tatePower N k n) :
    letI := residueAlgebra N p J
    linePairing Λ₀ n
      (tateSpecialization l p J hc (-n) (reducedFractionChange N k l p J hc (-n) (c ⊗ₜ[Â] x)) ⊗ₜ
        tateSpecialization l p J hc n (reducedFractionChange N k l p J hc n (1 ⊗ₜ[Â] y))) =
      residueMap N p J (tatePairing hc n (x ⊗ₜ y)) * c := by
  let _ := residueAlgebra N p J
  exact (congrArg₂ (fun a b => linePairing Λ₀ n (a ⊗ₜ b))
    (tateSpecialization_fraction N k l p J hc (-n) (c ⊗ₜ[Â] x))
    (tateSpecialization_fraction N k l p J hc n (1 ⊗ₜ[Â] y))).trans
      (tateSpecialization_pairing hc n c x y)

end Masullo.ADIV.TateTwist
