module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Abutment
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Realization
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Specialization

/-!
# The Hodge–Tate spectral sequence with coefficients in `𝒪{n}`

Complete, Theorem II.3.8.1.2, p. 207, second isomorphism of (II.3.8.1.3), and Proposition II.3.8.3.2,
p. 210, second assertion. Let `G` be an `I`-crystalline prism with a normalization, over the uncompleted
base `A`. Let `X` be a smooth scheme over `A/I`, let `p` be a prime, `B` the completed base at `p`, `C = B/J`,
`L_J = J/J²`, and let `Y` be the Adams pullback of `X`, a formal scheme over `C`. For every integer `n`
there is a spectral sequence with second page `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})`. Its abutment is the cohomology in
degree `i + j` of each of the following complexes:

* `(C ⊗ᴸ_B K_p(X)) ⊗_C L_Jⁿ`, the printed abutment (II.3.8.3.4);
* `(C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})`, by the specialization `C ⊗_Â A{n} ≅ L_Jⁿ` of the Tate line;
* `C ⊗ᴸ_B K_p(X, 𝒪̂{n})`, the reduction of the cohomology of the twisted sheaf `𝒪̂{n}` on `𝒫_fac(X/A)`, by
  the projection formula `K_p(X) ⊗_Â A{n} ≅ K_p(X, 𝒪̂{n})`.

The filtrations of the abutments correspond under the displayed isomorphisms. The cohomology of forms on
the projective line enters through its computation, and there is no hypothesis on it.

The specialization is normalized by the class of `dT / T`. The independence of this normalization from the
construction, and the comparison with the twists of Breuil–Kisin modules over `B`, are separate statements.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open Masullo.PartII.Chapter2
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.CompletedSupplements (JointCompletion raise restrictBase)
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

variable (k p J) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The twist of complexes over `C` by
the reduced Tate line `C ⊗_Â A{n}` is the twist by `L_Jⁿ`, by the specialization of the Tate line. -/
def reducedTwistConormal (hc : G.IsICrystalline) (n : ℤ) :
    reducedTateTwist k (p := p) J hc n ≅ conormalTwist (completedBP p J.normalization) n :=
  reducedTateTwistIso hc (inverseTateSpecialization k p J hc) n

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The spectral sequence with
coefficients in `𝒪{n}`, in all the forms of its abutment. One spectral sequence `E` has second page
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and converges to the cohomology of

* `(C ⊗ᴸ_B K_p(X)) ⊗_C L_Jⁿ`, with a filtration `F`;
* `(C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})`, with the image of `F` under `reducedTwistConormal`;
* `C ⊗ᴸ_B K`, for every `B`-linear realization `K` of the cohomology `K_p(X, 𝒪̂{n})` of the twisted sheaf,
  with the image of `F` under the reduced projection formula. -/
theorem twisted_hodgeTate_endpoints (hc : G.IsICrystalline) (n : ℤ) :
    let Y := adamsOver p J.normalization (J.structureMap f)
    let T := hodgeTateFibre f N k p J
    ∃ (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u + 1} Ā))
      (F : ∀ d : ℕ, ℕ → Submodule Ā ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) d).obj
        ((conormalTwist (completedBP p J.normalization) n).obj T))),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ formsCohomology Y j n i)) ∧
      AbutsWith E ((conormalTwist (completedBP p J.normalization) n).obj T) F ∧
      AbutsWith E ((reducedTateTwist k (p := p) J hc n).obj T)
        (mapFiltration ((reducedTwistConormal k p J hc n).app T).symm F) ∧
      ∀ (K : DerivedCategory (ModuleCat.{u + 1} (CompletedBase J.prism p)))
        (i : (raise Â).obj (tateKp f N k p hc n) ≅ (restrictBase J.prism p).obj K),
        AbutsWith E
          ((totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.obj K)
          (mapFiltration (realizationFibreIso f N k p J hc n K i ≪≫
            (reducedTwistConormal k p J hc n).app T).symm F) := by
  intro Y T
  obtain ⟨E, F, h₁, h₂⟩ := exists_abutsWith (primewise_twisted_sequence p N f k J n)
  exact ⟨E, F, h₁, h₂, h₂.map _, fun K i => h₂.map _⟩

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The spectral sequence with second
page `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and abutment `H^{i+j}((C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n}))`. -/
theorem tateLine_hodgeTate_sequence (hc : G.IsICrystalline) (n : ℤ) :
    let Y := adamsOver p J.normalization (J.structureMap f)
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))
      (chartSections Y Ā (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      ((reducedTateTwist k (p := p) J hc n).obj (hodgeTateFibre f N k p J)) :=
  tate_hodgeTate_sequence f hc (lineFormsClass N p J) (lineForms_zero N p J) n

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The spectral sequence with second
page `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and abutment `H^{i+j}(C ⊗ᴸ_B K_p(X, 𝒪̂{n}))`, for the cohomology of the twisted
sheaf `𝒪̂{n}` on `𝒫_fac(X/A)`. -/
theorem tateSheaf_hodgeTate_sequence (hc : G.IsICrystalline) (n : ℤ) :
    let Y := adamsOver p J.normalization (J.structureMap f)
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))
      (chartSections Y Ā (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      (tateFibre f N k p J hc n) := by
  intro Y
  have := structureMap_smooth f N J
  exact twisted_chartSequence_of_iso (FormalEt.whole Y) n
    (adamsHodgeTateSheaf p J.normalization (J.structureMap f))
    (adams_connective p J.normalization (J.structureMap f))
    (adamsHodgeTateIso p J.normalization (J.structureMap f)) _ _ (primewiseHodgeTate f N k p J)
    (tateFibreIso f N k p J hc n ≪≫ (reducedTwistConormal k p J hc n).app _)

end General

section Global

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207, second isomorphism of (II.3.8.1.3), for the base built from
`A` itself. There are isomorphisms `C ⊗_Â A{n} ≅ (J/J²)ⁿ` for all integers `n` which are the scalar map in
weight zero, respect products, and in weight `-1` are the specialization of the shifted cofibre of the
unit of the projective line. -/
theorem exists_global_specialization (hc : G.IsICrystalline) :
    let J := jointOfBridge N
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    letI := residueAlgebra N p J
    ∃ e : ∀ n : ℤ, C ⊗[AdicCompletion G.I A] tatePower N .primePower n ≃ₗ[C] linePower (conormal P) n,
      (∀ (c : C) (a : AdicCompletion G.I A), e 0 (c ⊗ₜ tatePowerZero.symm a) =
        (linePowerZero (conormal P)).symm (residueMap N p J a * c)) ∧
      (∀ (m n : ℤ) (c : C) (x : tatePower N .primePower m) (y : tatePower N .primePower n),
        e (m + n) (c ⊗ₜ tateMul hc m n (x ⊗ₜ y)) =
          lineMul (conormal P) m n (e m (c ⊗ₜ x) ⊗ₜ e n (1 ⊗ₜ y))) ∧
      ∀ (c : C) (x : tatePower N .primePower (-1)), e (-1) (c ⊗ₜ x) =
        inverseTateSpecialization .primePower p J hc
          (c ⊗ₜ (show (inverseTateLine N .primePower : Type u) from tatePowerNegOne hc x)) :=
  ⟨tateSpecialization .primePower p (jointOfBridge N) hc, tateSpecialization_zero hc,
    tateSpecialization_mul hc, tateSpecialization_negOne hc⟩

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion, for the base built from `A` itself.
For a smooth scheme `X` over `A/I` and every integer `n` the spectral sequence with second page
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` converges to the cohomology of `(C ⊗ᴸ_B K_p(X)) ⊗_C L_Jⁿ`, of
`(C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})` and of `C ⊗ᴸ_B K_p(X, 𝒪̂{n})`, with corresponding filtrations. The last
complex may be formed with any `B`-linear realization `K` of `K_p(X, 𝒪̂{n})`. -/
theorem global_hodgeTate_endpoints {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (hc : G.IsICrystalline) (n : ℤ) :
    let J := jointOfBridge N
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p J.normalization (J.structureMap f)
    let T := hodgeTateFibre f N .primePower p J
    ∃ (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u + 1} C))
      (F : ∀ d : ℕ, ℕ → Submodule C ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) d).obj
        ((conormalTwist P n).obj T))),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ formsCohomology Y j n i)) ∧
      AbutsWith E ((conormalTwist P n).obj T) F ∧
      AbutsWith E ((reducedTateTwist .primePower (p := p) J hc n).obj T)
        (mapFiltration ((reducedTwistConormal .primePower p J hc n).app T).symm F) ∧
      AbutsWith E (tateFibre f N .primePower p J hc n)
        (mapFiltration (tateFibreIso f N .primePower p J hc n ≪≫
          (reducedTwistConormal .primePower p J hc n).app T).symm F) ∧
      ∀ (K : DerivedCategory (ModuleCat.{u + 1} (CompletedBase J.prism p)))
        (i : (raise (AdicCompletion G.I A)).obj (tateKp f N .primePower p hc n) ≅
          (restrictBase J.prism p).obj K),
        AbutsWith E
          ((totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.obj K)
          (mapFiltration (realizationFibreIso f N .primePower p J hc n K i ≪≫
            (reducedTwistConormal .primePower p J hc n).app T).symm F) := by
  intro J P C Y T
  obtain ⟨E, F, h₁, h₂⟩ := exists_abutsWith (primewise_twisted_sequence p N f .primePower J n)
  exact ⟨E, F, h₁, h₂, h₂.map _, h₂.map _, fun K i => h₂.map _⟩

end Global

end Masullo.ADIV.TateTwist
