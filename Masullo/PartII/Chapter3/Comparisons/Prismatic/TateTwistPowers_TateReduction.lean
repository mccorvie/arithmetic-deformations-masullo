module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_HodgeTate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineFibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Tate
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Edge

/-!
# The conormal reduction of the Tate lines

Complete, Proposition II.3.8.3.2, p. 210, second assertion. Let `B` be the completed base at `p`, let
`C = B/J` and `L_J = J/J²`. We identify `C ⊗_Â A{n}` with `L_Jⁿ` for every integer `n`.

The input is the cohomology of continuous forms on the formal projective line `Y` over `C`. It is an
explicit argument: an isomorphism `δ : L_J^{-1} ≅ H¹(Y, Ω̂¹ ⊗ L_J^{-1})` and the vanishing of
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{-j})` for `(i, j)` different from `(0, 0)` and `(1, 1)`. The identification in weight
`-1` is the composite

`C ⊗_Â A{-1} ≅ H²(C ⊗ᴸ_B K_p(ℙ¹)) ≅ H¹(Y, Ω̂¹ ⊗ L_J^{-1}) ≅ L_J^{-1}`

of reduction of classes, the edge map of the Hodge–Tate filtration and the inverse of `δ`. The other
weights are its tensor powers. No basis of a Tate line is used. The comparison with the twist defined
by Breuil–Kisin modules is a separate statement. It is not used here.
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

section Forms

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (Y : PadicFormalTarget P)

local notation "Ā" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The group `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` in the second
page of the twisted Hodge–Tate spectral sequence, as the cohomology of derived global sections. -/
@[expose] def formsCohomology (j : ℕ) (n i : ℤ) : ModuleCat.{u + 1} Ā :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) i).obj
    ((chartSections Y Ā (FormalEt.whole Y)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (twistedOmega Y j n)))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The edge isomorphism `H²(Y, K) ≅ H¹(Y, Ω̂¹ ⊗ L_J^{-1})`
of a connective complex `K` with cohomology sheaves `Ω̂ʲ ⊗ L_J^{-j}`. -/
def formsEdge (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).obj
      ((chartSections Y Ā (FormalEt.whole Y)).obj K) ≅ formsCohomology Y 1 0 1 :=
  let g (i : ℤ) (j : ℕ) : formsCohomology Y j 0 i ≅ _ :=
    (DerivedCategory.singleFunctor _ 0 ⋙ chartSections Y Ā (FormalEt.whole Y) ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) i).mapIso (w j)
  edgeIso _ (chartSections_ge Y Ā (FormalEt.whole Y)) hK
      ((hv 0 2 (by norm_num) (by norm_num)).of_iso (g 0 2).symm)
      ((hv 2 0 (by norm_num) (by norm_num)).of_iso (g 2 0).symm)
      ((hv 3 0 (by norm_num) (by norm_num)).of_iso (g 3 0).symm) ≪≫ (g 1 1).symm

/-- The edge map of forms is the edge isomorphism, read through the identifications of the cohomology
sheaves. -/
theorem formsEdge_def (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i)) :
    ∃ (h₀₂ : _) (h₂₀ : _) (h₃₀ : _), formsEdge Y K hK w hv =
      edgeIso _ (chartSections_ge Y Ā (FormalEt.whole Y)) hK h₀₂ h₂₀ h₃₀ ≪≫
        ((DerivedCategory.singleFunctor _ 0 ⋙ chartSections Y Ā (FormalEt.whole Y) ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 1).mapIso (w 1)).symm :=
  ⟨_, _, _, rfl⟩

end Forms

section Line

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The formal projective line over `C`: the Adams
pullback of the projective line over the residue ring of the completed prism. -/
@[expose] def formalLine : PadicFormalTarget (completedBP p J.normalization) :=
  adamsOver p J.normalization (projectiveLineMap (Â ⧸ J.prism.I))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The edge isomorphism
`H²(C ⊗ᴸ_B K_p(ℙ¹)) ≅ H¹(Y, Ω̂¹ ⊗ L_J^{-1})`. -/
def lineEdge (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).obj (lineFibre N k p J) ≅
      formsCohomology (formalLine N p J) 1 0 1 :=
  have := projectiveLine_smooth (Â ⧸ J.prism.I)
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).mapIso (lineFibreSections N k p J) ≪≫
    formsEdge (formalLine N p J) _
      (adams_connective p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)))
      (adamsHodgeTateIso p J.normalization (projectiveLineMap (Â ⧸ J.prism.I))) hv

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduction `C ⊗_Â A{-1} ≅ L_J^{-1}` given by the
cohomology of forms on the formal projective line. -/
def inverseTateConormal (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) :
    letI := residueAlgebra N p J
    extendLine Ā (inverseTateLine N k) ≃ₗ[Ā] linePower L (-1) :=
  letI := residueAlgebra N p J
  ((inverseTateFibre N k p J hc).trans (lineEdge N k p J hv).toLinearEquiv).trans
    (δ.symm.trans (linePowerCast L (zero_sub 1)))

/-- The reduction in weight `-1` on a class in `A{-1}`: reduce the class, apply the edge map and read the
result through `δ`. -/
theorem inverseTateConormal_tmul (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) (c : Ā) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    inverseTateConormal N k p J hc δ hv (c ⊗ₜ[Â] x) = linePowerCast L (zero_sub 1)
      (δ.symm ((lineEdge N k p J hv).hom (c • inverseTateReduction N k p J x))) :=
  letI := residueAlgebra N p J
  congrArg (fun z => linePowerCast L (zero_sub 1) (δ.symm ((lineEdge N k p J hv).hom z)))
    (inverseTateFibre_tmul N k p J hc c x)

/-- The edge map of the projective line is the edge map of forms after `lineFibreSections`. -/
theorem lineEdge_def (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) :
    have := projectiveLine_smooth (Â ⧸ J.prism.I)
    lineEdge N k p J hv =
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).mapIso (lineFibreSections N k p J) ≪≫
        formsEdge (formalLine N p J) _
          (adams_connective p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)))
          (adamsHodgeTateIso p J.normalization (projectiveLineMap (Â ⧸ J.prism.I))) hv := by rfl

end Line

end Masullo.ADIV.TateTwist
