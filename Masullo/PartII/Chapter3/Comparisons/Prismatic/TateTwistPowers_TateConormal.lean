module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_TateReduction

/-!
# The conormal reduction in every weight and the twisted sequence

Complete, Proposition II.3.8.3.2, p. 210, second assertion. An isomorphism `σ : C ⊗_Â A{-1} ≅ L_J^{-1}`
extends to isomorphisms `C ⊗_Â A{n} ≅ L_Jⁿ` for all integers `n`. In weight zero they are the scalar
map, and they respect products. With `σ` from the cohomology of the projective line the twisted
Hodge–Tate sequence has the abutment `H^{i+j}((C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n}))`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Derived

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] {F F' : C ⥤ D} [F.Additive] [F'.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

/-- Isomorphic exact functors have isomorphic extensions to derived categories. -/
def derivedCongr (e : F ≅ F') : F.mapDerivedCategory ≅ F'.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) (F'.mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    _ _ (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) _)

end Derived

section Congruence

variable {R : Type u} [CommRing R]

/-- Tensor products with isomorphic modules are isomorphic. -/
def tensorCongr {M M' : ModuleCat.{u} R} (e : M ≃ₗ[R] M') : tensorFunctor M ≅ tensorFunctor M' :=
  NatIso.ofComponents (fun X => (TensorProduct.congr (.refl R X) e).toModuleIso)
    fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

theorem tensorCongr_tmul {M M' : ModuleCat.{u} R} (e : M ≃ₗ[R] M') (X : ModuleCat.{u + 1} R) (x : X)
    (m : M) : (tensorCongr e).hom.app X (x ⊗ₜ[R] m) = x ⊗ₜ[R] e m := by rfl

end Congruence

section Tate

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

variable (k J) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduced line `C ⊗_Â A{-1}`, for the module
`A{-1}` of the shifted cofibre. -/
@[expose] def reducedInverse : ModuleCat.{u} Ā :=
  letI := residueAlgebra N p J
  extendLine Ā (inverseTateLine N k)

variable (k J) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduced Tate line `C ⊗_Â A{n}`. -/
@[expose] def reducedTate (n : ℤ) : ModuleCat.{u} Ā :=
  letI := residueAlgebra N p J
  ModuleCat.of Ā (Ā ⊗[Â] tatePower N k n)

variable (k J) in
theorem reducedTate_invertible (hc : G.IsICrystalline) (n : ℤ) :
    Module.Invertible Ā (reducedTate k (p := p) J n) :=
  letI := residueAlgebra N p J
  have := tatePower_invertible (N := N) (k := k) hc n
  inferInstanceAs (Module.Invertible Ā (Ā ⊗[Â] tatePower N k n))

variable (k J) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The twist by `C ⊗_Â A{n}` of a complex of modules
over `C`. -/
@[expose] def reducedTateTwist (hc : G.IsICrystalline) (n : ℤ) :
    DerivedCategory (ModuleCat.{u + 1} Ā) ⥤ DerivedCategory (ModuleCat.{u + 1} Ā) :=
  have := reducedTate_invertible k (p := p) J hc n
  have := tensorFunctor_isEquivalence (reducedTate k (p := p) J n)
  (tensorFunctor (reducedTate k (p := p) J n)).mapDerivedCategory

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The conormal reduction `C ⊗_Â A{n} ≅ L_Jⁿ` in every
weight, for a reduction `σ` in weight `-1`. In the application `σ` is `inverseTateConormal`. -/
def tateConormal (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1)) (n : ℤ) : letI := residueAlgebra N p J
    Ā ⊗[Â] tatePower N k n ≃ₗ[Ā] linePower L n :=
  letI := residueAlgebra N p J
  have := inverseTateLine_invertible N k hc
  reducePower σ n

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. In weight zero the conormal reduction is the
scalar map `Â → C`. In particular it preserves the unit. -/
theorem tateConormal_zero (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1))
    (c : Ā) (a : Â) : letI := residueAlgebra N p J
    tateConormal hc σ 0 (c ⊗ₜ[Â] tatePowerZero.symm a) =
      (linePowerZero L).symm (residueMap N p J a * c) :=
  letI := residueAlgebra N p J
  have := inverseTateLine_invertible N k hc
  (reducePower_zero σ c a).trans (congrArg (linePowerZero L).symm (Algebra.smul_def a c))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The conormal reduction respects products. -/
theorem tateConormal_mul (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1))
    (m n : ℤ) (c : Ā) (x : tatePower N k m) (y : tatePower N k n) :
    letI := residueAlgebra N p J
    tateConormal hc σ (m + n) (c ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul L m n (tateConormal hc σ m (c ⊗ₜ[Â] x) ⊗ₜ tateConormal hc σ n (1 ⊗ₜ[Â] y)) :=
  letI := residueAlgebra N p J
  have := inverseTateLine_invertible N k hc
  reducePower_mul σ n c x y

theorem tateConormal_cast (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1))
    {m n : ℤ} (h : m = n) (c : Ā) (x : tatePower N k m) :
    letI := residueAlgebra N p J
    tateConormal hc σ n (c ⊗ₜ[Â] tatePowerCast h x) =
      linePowerCast L h (tateConormal hc σ m (c ⊗ₜ[Â] x)) :=
  letI := residueAlgebra N p J
  have := inverseTateLine_invertible N k hc
  reducePower_cast σ h c x

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. In weight `-1` the conormal reduction is `σ`. -/
theorem tateConormal_negOne (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1))
    (c : Ā) (x : tatePower N k (-1)) :
    letI := residueAlgebra N p J
    tateConormal hc σ (-1) (c ⊗ₜ[Â] x) =
      σ (c ⊗ₜ[Â] (show (inverseTateLine N k : Type u) from tatePowerNegOne hc x)) :=
  letI := residueAlgebra N p J
  have := inverseTateLine_invertible N k hc
  reducePower_negOne σ c x


/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The twist by `C ⊗_Â A{n}` is the twist by `L_Jⁿ`. -/
def reducedTateTwistIso (hc : G.IsICrystalline)
    (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1)) (n : ℤ) :
    reducedTateTwist k (p := p) J hc n ≅ conormalTwist (completedBP p J.normalization) n :=
  have := reducedTate_invertible k (p := p) J hc n
  have := tensorFunctor_isEquivalence (reducedTate k (p := p) J n)
  have := tensorFunctor_isEquivalence (linePower L n)
  derivedCongr (tensorCongr (M := reducedTate k (p := p) J n) (tateConormal hc σ n))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The twisted Hodge–Tate sequence of
a smooth scheme `X` over `A/I`: the second page is `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and the abutment is
`H^{i+j}((C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n}))`. -/
theorem tate_twisted_sequence {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (hc : G.IsICrystalline) (σ : reducedInverse k (p := p) J ≃ₗ[Ā] linePower L (-1)) (n : ℤ) :
    let Y := adamsOver p J.normalization (J.structureMap f)
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))
      (chartSections Y Ā (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      ((reducedTateTwist k (p := p) J hc n).obj (hodgeTateFibre f N k p J)) := by
  intro Y
  have := structureMap_smooth f N J
  exact twisted_chartSequence_of_iso (FormalEt.whole Y) n
    (adamsHodgeTateSheaf p J.normalization (J.structureMap f))
    (adams_connective p J.normalization (J.structureMap f))
    (adamsHodgeTateIso p J.normalization (J.structureMap f)) _ _ (primewiseHodgeTate f N k p J)
    ((reducedTateTwistIso hc σ n).app _)

end Tate

end Masullo.ADIV.TateTwist
