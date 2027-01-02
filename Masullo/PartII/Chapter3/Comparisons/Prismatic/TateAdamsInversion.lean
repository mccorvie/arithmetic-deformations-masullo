module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSignedNaturality
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits_Reduction

/-!
# Inverting the logarithmically normalized class

Complete II.3.8.1.2, p. 207. Nakayama is used on the map defined by the
class itself. The reduction of the inverse is then forced. No lift of a
map on the fibre needs to be chosen.
-/

public section
noncomputable section
namespace Masullo.ADIV.TateTwist

open CategoryTheory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic TateBoundedLine TateDiagonalUnits
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M : ModuleCat.{u} R} [Module.Invertible R M] {Λ : ModuleCat.{u} S} [Module.Invertible S Λ]

/-- A multiplicative family of signed line equivalences is determined by weight one. -/
theorem RespectsProducts.ext_one {Φ Ψ : PowerFamily S M Λ} (hΦ : RespectsProducts Φ)
    (hΨ : RespectsProducts Ψ) (h : ∀ x, Ψ 1 (1 ⊗ₜ x) = Φ 1 (1 ⊗ₜ x)) : Ψ = Φ := by
  have := linePower_invertible Λ 1
  obtain ⟨v, hv, -⟩ := hΦ.exists_unit hΨ
  have he : (Ψ 1).toLinearMap = (Φ 1).toLinearMap := extension_ext h
  have hu : v ^ (1 : ℤ) = 1 := (existsUnique_unit (Φ 1) (Ψ 1)).unique (hv 1) fun z =>
    (LinearMap.congr_fun he z).trans (one_smul S _).symm
  rw [zpow_one] at hu
  refine funext fun n => LinearEquiv.ext fun z => (hv n z).trans ?_
  rw [hu, one_zpow, Units.val_one, one_smul]

private theorem family_eq {Φ : PowerFamily S M Λ} (hΦ : RespectsProducts Φ)
    (β : extendLine S M ≃ₗ[S] Λ)
    (h : ∀ x, linePowerOne Λ (Φ 1 (1 ⊗ₜ x)) = β (1 ⊗ₜ[R] linePowerOne M x)) :
    (fun n => (lineExtend S M n).trans (lineMap β n)) = Φ := by
  refine hΦ.ext_one (Ψ := fun n => (lineExtend S M n).trans (lineMap β n)) ?_ ?_
  · intro m n x y
    exact (congrArg (lineMap β _) (lineExtend_mul S M n 1 x y)).trans
      (lineMap_mul β n _ _)
  · intro x
    apply (linePowerOne Λ).injective
    exact (lineMap_one β _).trans ((congrArg β (lineExtend_one S M 1 x)).trans (h x).symm)

private theorem nakayama_class {V W : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Invertible R V] [Module.Invertible R W]
    (I : Ideal R) (hi : I ≤ Ring.jacobson R) (γ : V →ₗ[R] W)
    (δ : (R ⧸ I) ⊗[R] V ≃ₗ[R ⧸ I] (R ⧸ I) ⊗[R] W)
    (hδ : ∀ v, (1 : R ⧸ I) ⊗ₜ[R] γ v = δ (1 ⊗ₜ v)) : Function.Bijective γ := by
  apply Module.Invertible.bijective_of_surjective
  rw [← LinearMap.range_eq_top, ← top_le_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top) hi fun y _ => ?_
  let q := TensorProduct.mk R (R ⧸ I) W 1
  obtain ⟨x, hx⟩ := (δ.surjective.comp
    (TensorProduct.mk_surjective R V (R ⧸ I) Ideal.Quotient.mk_surjective)) (q y)
  have he : q (γ x) = q y := (hδ x).trans hx
  refine Submodule.mem_sup.mpr ⟨γ x, ⟨x, rfl⟩, y - γ x, ?_, add_sub_cancel _ _⟩
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, map_sub, he, sub_self]

end Algebra

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "C₀" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "π" => baseQuotient N p J
local notation "Λ₀" => conormal (completedBP p (JointCompletion.normalization J))
local notation "L₀" => ModuleCat.of B (CompletedLine J p)
local notation "β" => completedFibre N p J
local notation "H" => adamsSecond N p J

local instance instInversionLine : Module.Invertible B L₀ := completed_invertible J p

/-- The inverse conormal coefficient of the paired logarithmic cocycle is
the named fibre comparison in weight minus one. -/
theorem inverseFibre_completed (x : linePower L₀ (-1)) :
    letI := (π).toAlgebra
    @inverseFibre B C₀ _ _ (π).toAlgebra L₀ _ Λ₀ β x =
      conormalFibrePower N p J β (-1) ((1 : C₀) ⊗ₜ[B] x) := by
  let := (π).toAlgebra
  have he := family_eq (R := B) (S := C₀) (M := L₀) (Λ := Λ₀)
    (Φ := conormalFibrePower N p J β)
    (fun m n x y => conormalFibrePower_mul N p J β m n 1 x y)
    β (conormalFibrePower_one N p J β 1)
  exact DFunLike.congr_fun (congrFun he (-1)) ((1 : C₀) ⊗ₜ[B] x)

/-- The normalization of a specified integral map into projective cohomology. -/
@[expose] def ClassNormalization (hc : G.IsICrystalline) (γ : linePower L₀ (-1) →ₗ[B] H) : Prop :=
  letI := (π).toAlgebra
  ∀ x, fibreLog N k p J (adamsDerivedReduction N k p J hc ((1 : C₀) ⊗ₜ[B] γ x)) =
    conormalFibrePower N p J β (-1) ((1 : C₀) ⊗ₜ[B] x)

variable {N k p J}

/-- An identification of the reduced class by any linear isomorphism
to the inverse conormal line suffices for invertibility. -/
theorem adams_bijective_of_fibre (hc : G.IsICrystalline) (γ : linePower L₀ (-1) →ₗ[B] H)
    (σ : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C₀) 2).obj
      (lineFibre N k p J) ≃ₗ[C₀] linePower Λ₀ (-1))
    (h : letI := (π).toAlgebra
         ∀ x, σ (adamsDerivedReduction N k p J hc ((1 : C₀) ⊗ₜ[B] γ x)) =
           conormalFibrePower N p J β (-1) ((1 : C₀) ⊗ₜ[B] x)) :
    Function.Bijective γ := by
  have := adamsSecond_invertible N p J hc
  have := linePower_invertible L₀ (-1)
  let τ := (adamsDerivedReduction N k p J hc).trans σ
  let I : Ideal B := (Q).prism.ideal
  have hi : I ≤ Ring.jacobson B := (Q).prism.ideal_le_jacobson
  let e := (conormalFibrePower N p J β (-1)).trans τ.symm
  exact nakayama_class I hi γ e fun x => τ.eq_symm_apply.mpr (h x)

/-- Paper: Complete II.3.8.1.2, p. 207. Invert the given integral map by
checking its logarithmic normalization modulo the prism ideal. -/
theorem ClassNormalization.bijective {hc : G.IsICrystalline} {γ : linePower L₀ (-1) →ₗ[B] H}
    (h : ClassNormalization N k p J hc γ) : Function.Bijective γ := by
  exact adams_bijective_of_fibre hc γ (fibreLog N k p J) h

/-- The inverse of the normalized class, without a second lift. -/
@[expose] def ClassNormalization.inverse {hc : G.IsICrystalline} {γ : linePower L₀ (-1) →ₗ[B] H}
    (h : ClassNormalization N k p J hc γ) : H ≃ₗ[B] linePower L₀ (-1) :=
  (LinearEquiv.ofBijective γ h.bijective).symm

theorem ClassNormalization.lift {hc : G.IsICrystalline} {γ : linePower L₀ (-1) →ₗ[B] H}
    (h : ClassNormalization N k p J hc γ) : IsAdamsLift N k p J β hc h.inverse := by
  let := (π).toAlgebra
  intro y
  obtain ⟨x, rfl⟩ := h.bijective.surjective y
  have he : h.inverse (γ x) = x := (LinearEquiv.ofBijective γ h.bijective).symm_apply_apply _
  rw [he]
  exact (h x).symm

end Masullo.ADIV.TateTwist
