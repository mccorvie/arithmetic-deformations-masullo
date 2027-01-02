module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Classes
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistCanonical_Families
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_TateConormal

/-!
# The specialization in weight `-1` normalized by `dT/T`

Complete, Theorem II.3.8.1.2, pp. 206–207, equation (II.3.8.1.3), second isomorphism, for the base `C = B/J`
at one prime `p`. Let `A{-1} = H⁰(W[2])` for the cofibre `W` of the unit `Â → C_A(ℙ¹)`, and let `L_J = J/J²`.

* `cofiberClass`: the identification `A{-1} ≅ H²(W)` by the shift.
* `canonicalInverse`: the isomorphism `C ⊗_Â A{-1} ≅ L_J^{-1}`. It is the base change
  `C ⊗_Â H²(W) ≅ H²(C ⊗ᴸ W)` of classes, followed by the isomorphism `cofiberConormal` with the dual of `L_J`.
* `LogNormalized`: the normalization. A class `t ∈ H²(C_A(ℙ¹))` with image `x` in `A{-1}` has a reduction in
  `H²(C ⊗ᴸ C_A(ℙ¹)) = H²(RΓ(Y, K))`, where `K` is the Hodge–Tate complex on the Adams pullback `Y` of the
  projective line. The edge map sends it to `[dT/T] ⊗ σ(1 ⊗ x)` in `H¹(Y, Ω̂¹) ⊗ L_J^{-1}`.
* `canonicalInverse_logNormalized`, `LogNormalized.eq_canonicalInverse`: the isomorphism
  `canonicalInverse` is the only linear map with this property.

The coordinate is `T = X₁/X₀`, and the sign of `[dT/T]` is that of `logClass`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.CompletedSupplements (JointCompletion)
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.PrimeComparison.LineCohomology
open Masullo.ADIV.ProjectiveLineTate (inverseTate unitCofiber toUnitCofiber
  unitCofiber_distinguished cofiber_generator)
open Masullo.ADIV.LineConormal (extendRaise reducedHomology cohomologyAt tateCofibre cofiberConormal
  cofiberConormal_apply reducedConormal reducedConormal_apply reducedSections adamsLineEdge
  adamsLineConormal conormalDual twistedLogClass twistedLogClass_apply adamsLineEdge_symm)
open TauCeti
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "𝐏" => completedBP p (JointCompletion.normalization J)
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))
local notation "φ" => LineConormal.residueMap N p J
local notation "Y" => adamsOver p (JointCompletion.normalization J)
  (projectiveLineMap (AdicCompletion (AllOrders.Prism.I G) A ⧸
    GlobalPrism.I (JointCompletion.prism J)))

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. The module `A{-1} = H⁰(W[2])` is `H²(W)`, by the shift. Here
`W` is the cofibre of the unit `Â → C_A(ℙ¹)`. -/
def cofiberClass : inverseTateLine N k ≃ₗ[Â]
    (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (unitCofiber N k) :=
  (((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).shiftIso 2 0 2 (by norm_num)).app
    (unitCofiber N k)).toLinearEquiv

theorem cofiberClass_apply (x : inverseTateLine N k) : cofiberClass N k x =
    (((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 0).shiftIso 2 0 2 (by norm_num)).hom.app
      (unitCofiber N k)).hom x := by rfl

private theorem isZero_ring {i : ℤ} (h : 0 < i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) i).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of Â Â))) :=
  DerivedCategory.isZero_of_isLE _ 0 i h

/-- Paper: Complete, Definition II.3.8.1.1, p. 206. Every element of `A{-1}` comes from exactly one class in
`H²(C_A(ℙ¹))`. -/
theorem existsUnique_lineClass (x : inverseTateLine N k) :
    ∃! t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k),
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)).hom t =
        cofiberClass N k x := by
  have := LineConormal.isIso_homology_second (unitCofiber_distinguished N k)
    (show (2 : ℤ) + 1 = 3 by norm_num) (isZero_ring two_pos) (isZero_ring three_pos)
  exact ((ConcreteCategory.isIso_iff_bijective _).mp this).existsUnique _

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The base change of classes identifies `C ⊗_Â A{-1}` with
`H²(C ⊗ᴸ_Â W)`. -/
def cofiberFibre (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    extendLine Ā (inverseTateLine N k) ≃ₗ[Ā] (reducedHomology φ 2).obj (unitCofiber N k) :=
  letI := residueAlgebra N p J
  ((cofiberClass N k).baseChange Â Ā _ _).trans
    (baseChangeEquiv φ (residueAlgebra_map N p J).symm
      (cofiber_generator N k hc (unitCofiber_distinguished N k)).1 (by
        obtain ⟨-, _, -, ⟨x, hx⟩, h⟩ := cofiber_generator N k hc (unitCofiber_distinguished N k)
        exact ⟨x, h x hx⟩))

theorem cofiberFibre_tmul (hc : G.IsICrystalline) (c : Ā) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    cofiberFibre N k p J hc (c ⊗ₜ[Â] x) =
      c • baseChangeClass φ (unitCofiber N k) 2 (cofiberClass N k x) :=
  letI := residueAlgebra N p J
  baseChangeEquiv_tmul φ (residueAlgebra_map N p J).symm _ _ c (cofiberClass N k x)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, equation (II.3.8.1.3), second isomorphism in weight `-1`. The
isomorphism `C ⊗_Â A{-1} ≅ L_J^{-1}` given by the normalized isomorphism `cofiberConormal`. -/
def canonicalInverse (hc : G.IsICrystalline) :
    reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1) :=
  (cofiberFibre N k p J hc).trans ((cofiberConormal N p J (tateCofibre N k) hc).trans
    ((conormalDual p J.normalization).trans (linePowerCast L (zero_sub 1))))

/-- The canonical isomorphism on a class of `A{-1}`: take the base change of the class in `H²(W)`, apply
`cofiberConormal` and read a linear form on `L_J` as an element of `L_J^{-1}`. -/
theorem canonicalInverse_tmul (hc : G.IsICrystalline) (c : Ā) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    canonicalInverse N k p J hc (c ⊗ₜ[Â] x) = linePowerCast L (zero_sub 1)
      (conormalDual p J.normalization (cofiberConormal N p J (tateCofibre N k) hc
        (c • baseChangeClass φ (unitCofiber N k) 2 (cofiberClass N k x)))) :=
  congrArg (fun z => linePowerCast L (zero_sub 1) (conormalDual p J.normalization
    (cofiberConormal N p J (tateCofibre N k) hc z))) (cofiberFibre_tmul N k p J hc c x)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The class in `H¹(Y, Ω̂¹) ⊗ L_J^{-1}` of a class `t` in
`H²(C_A(ℙ¹))`: reduce `t` to `H²(C ⊗ᴸ C_A(ℙ¹)) = H²(RΓ(Y, K))` and apply the edge map of the Hodge–Tate
complex `K`. -/
def logSymbol (hc : G.IsICrystalline)
    (t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k)) :
    (tensorFunctor (linePower L (0 - (1 : ℕ)))).obj (globalCohomology Y (omegaHat Y 1) 1) :=
  (globalCohomologyTwist Y (omegaHat Y 1) (linePower L (0 - (1 : ℕ))) 1).hom
    ((adamsLineEdge p J.normalization).hom (((cohomologyAt Ā 2).map (reducedSections N k p J hc).hom).hom
      (baseChangeClass φ (lineCohomology N k) 2 t)))

theorem logSymbol_def (hc : G.IsICrystalline)
    (t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k)) :
    logSymbol N k p J hc t = (globalCohomologyTwist Y (omegaHat Y 1) (linePower L (0 - (1 : ℕ))) 1).hom
      ((adamsLineEdge p J.normalization).hom (((cohomologyAt Ā 2).map (reducedSections N k p J hc).hom).hom
        (baseChangeClass φ (lineCohomology N k) 2 t))) := by rfl

variable {N k p J}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The normalization by `dT/T` of a map
`σ : A{-1} → L_J^{-1}`: a class `t ∈ H²(C_A(ℙ¹))` with image `x` in `A{-1}` has the symbol `[dT/T] ⊗ σ(x)`. -/
@[expose] def LogNormalized (hc : G.IsICrystalline) (σ : inverseTateLine N k → linePower L (-1)) : Prop :=
  letI := adamsAlgebra p J.normalization
  ∀ (x : inverseTateLine N k)
    (t : (DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).obj (lineCohomology N k)),
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} Â) 2).map (toUnitCofiber N k)).hom t =
        cofiberClass N k x →
      logSymbol N k p J hc t =
        logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[Ā] (linePowerCast L (zero_sub 1)).symm (σ x)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The canonical isomorphism in weight `-1` is normalized by
`dT/T`. -/
theorem canonicalInverse_logNormalized (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    LogNormalized (p := p) (J := J) hc fun x => canonicalInverse N k p J hc ((1 : Ā) ⊗ₜ[Â] x) := by
  let _ := adamsAlgebra p J.normalization
  let _ := residueAlgebra N p J
  intro x t h
  let z := baseChangeClass φ (lineCohomology N k) 2 t
  have h₁ : baseChangeClass φ (unitCofiber N k) 2 (cofiberClass N k x) =
      ((reducedHomology φ 2).map (toUnitCofiber N k)).hom z := by
    rw [← h]
    exact baseChangeClass_natural φ 2 (toUnitCofiber N k) t
  have h₂ : (linePowerCast L (zero_sub 1)).symm (canonicalInverse N k p J hc ((1 : Ā) ⊗ₜ[Â] x)) =
      conormalDual p J.normalization (reducedConormal N k p J hc z) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ((canonicalInverse_tmul N k p J hc 1 x).trans ?_)
    refine congrArg (fun w => linePowerCast L (zero_sub 1) (conormalDual p J.normalization w)) ?_
    refine (congrArg _ ((one_smul Ā _).trans h₁)).trans ?_
    exact cofiberConormal_apply N p J (tateCofibre N k) hc z
  have h₃ := LineConormal.adamsLineConormal_logClass p J.normalization (reducedConormal N k p J hc z)
  have h₄ : (adamsLineConormal p J.normalization).symm (reducedConormal N k p J hc z) =
      ((cohomologyAt Ā 2).map (reducedSections N k p J hc).hom).hom z :=
    (LinearEquiv.symm_apply_eq _).mpr (reducedConormal_apply N k p J hc z)
  rw [h₄] at h₃
  exact h₃.trans (congrArg (fun w => logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[Ā] w) h₂.symm)

/-- An element of `L_J^{-1}` is determined by its product with the class of `dT/T`. -/
private theorem logClass_injective {l l' : linePower L (0 - 1)} :
    letI := adamsAlgebra p J.normalization
    (logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[Ā] l : (tensorFunctor (linePower L (0 - (1 : ℕ)))).obj
      (globalCohomology Y (omegaHat Y 1) 1)) = logClass 𝐏 (Â ⧸ J.prism.I) ⊗ₜ[Ā] l' → l = l' := by
  intro h
  refine (twistedLogClass p J.normalization).injective ?_
  refine (globalCohomologyTwist Y (omegaHat Y 1) (linePower L (0 - (1 : ℕ))) 1).toLinearEquiv.injective ?_
  exact (twistedLogClass_apply p J.normalization l).trans
    (h.trans (twistedLogClass_apply p J.normalization l').symm)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. There is at most one map with the normalization by
`dT/T`. -/
theorem LogNormalized.unique {hc : G.IsICrystalline} {σ σ' : inverseTateLine N k → linePower L (-1)}
    (h : LogNormalized (p := p) (J := J) hc σ) (h' : LogNormalized (p := p) (J := J) hc σ') : σ = σ' := by
  refine funext fun x => ?_
  obtain ⟨t, ht, -⟩ := existsUnique_lineClass N k x
  exact (linePowerCast L (zero_sub 1)).symm.injective
    (logClass_injective ((h x t ht).symm.trans (h' x t ht)))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. A linear map `C ⊗_Â A{-1} → L_J^{-1}` with the normalization
by `dT/T` is the canonical isomorphism. -/
theorem LogNormalized.eq_canonicalInverse {hc : G.IsICrystalline}
    {σ : reducedInverse k (p := p) J →ₗ[Ā] linePower L (-1)}
    (h : letI := residueAlgebra N p J
      LogNormalized (p := p) (J := J) hc fun x => σ ((1 : Ā) ⊗ₜ[Â] x)) :
    σ = (canonicalInverse N k p J hc).toLinearMap := by
  let _ := residueAlgebra N p J
  have h₁ := h.unique (canonicalInverse_logNormalized (N := N) (k := k) (p := p) (J := J) hc)
  exact extension_ext fun x => congrFun h₁ x

end Masullo.ADIV.TateTwist
