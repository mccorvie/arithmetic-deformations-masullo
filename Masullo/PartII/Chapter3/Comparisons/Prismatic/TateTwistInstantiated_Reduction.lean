module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistInstantiated_Scalars
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers

/-!
# Reduction of the projection formula modulo `J_p`

Complete, §II.3.8.1, p. 206, and Proposition II.3.8.3.2, p. 210, second assertion. Let `B` be the
completed base at `p` and `C = B/J`. The complex `K_p(X, 𝒪̂{n})` of the twisted sheaf on `𝒫_fac(X/A)` is a
complex of `Â`-modules. By the projection formula `K_p(X) ⊗_Â A{n} ≅ K_p(X, 𝒪̂{n})` it has a `B`-linear
realization, as `K_p(X)` has. We form its derived reduction `C ⊗ᴸ_B K_p(X, 𝒪̂{n})` and prove

`C ⊗ᴸ_B K_p(X, 𝒪̂{n}) ≅ (C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})`.

The comparison is determined by its compatibility with the reduction maps `K → C ⊗ᴸ_B K`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete, §II.3.8.1, p. 206. The line `B ⊗_Â A{n}` over the completed base. -/
@[expose] def tateLineB (n : ℤ) : ModuleCat.{u} B :=
  extendAlong (toCompletedBase J.prism p) (tatePower N k n)

theorem tateLineB_invertible (hc : G.IsICrystalline) (n : ℤ) :
    Module.Invertible B (tateLineB N k p J n) :=
  have := tatePower_invertible (N := N) (k := k) hc n
  extendAlong_invertible (toCompletedBase J.prism p) (tatePower N k n)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The lines over the two bases agree:
`C ⊗_B (B ⊗_Â A{n}) ≅ C ⊗_Â A{n}`. -/
def tateLineReduction (n : ℤ) :
    extendAlong (baseQuotient N p J) (tateLineB N k p J n) ≃ₗ[Ā] reducedTate k (p := p) J n :=
  extendAlongComp (toCompletedBase J.prism p) (baseQuotient N p J) (tatePower N k n)

variable [Smooth f]

/-- Paper: Complete, §II.3.8.1, p. 206. The `B`-linear realization of `K_p(X, 𝒪̂{n})`. -/
@[expose] def tateKpB (hc : G.IsICrystalline) (n : ℤ) : DerivedCategory (ModuleCat.{u + 1} B) :=
  have := tateLineB_invertible N k p J hc n
  (lineTwist (tateLineB N k p J n)).obj (KpB f N k p J)

/-- Paper: Complete, §II.3.8.1, p. 206. The complex `K_p(X, 𝒪̂{n})` of the twisted sheaf is the complex of
`Â`-modules underlying its `B`-linear realization. The isomorphism is the projection formula
`K_p(X) ⊗_Â A{n} ≅ K_p(X, 𝒪̂{n})`, followed by the identification of `K_p(X)` with its own `B`-linear
realization. -/
def tateKpUnderlying (hc : G.IsICrystalline) (n : ℤ) :
    (raise Â).obj (tateKp f N k p hc n) ≅ (restrictBase J.prism p).obj (tateKpB f N k p J hc n) :=
  have := tatePower_invertible (N := N) (k := k) hc n
  have := tateLineB_invertible N k p J hc n
  (raise Â).mapIso (tateKpIso f N k p hc n).symm ≪≫
    (raiseTwist (tatePower N k n)).symm.app (Kp f N k p) ≪≫
      (lineTwist (tatePower N k n)).mapIso (KpUnderlying f N k p J) ≪≫
        (restrictTwist (toCompletedBase J.prism p) (L' := tateLineB N k p J n) (.refl B _)).app
          (KpB f N k p J)

/-- Paper: Complete, §II.3.8.1, p. 206. The realization of `K_p(X, 𝒪̂{n})` read through the projection
formula. -/
theorem tateKpUnderlying_projection (hc : G.IsICrystalline) (n : ℤ) :
    have := tatePower_invertible (N := N) (k := k) hc n
    have := tateLineB_invertible N k p J hc n
    (raiseTwist (tatePower N k n)).hom.app (Kp f N k p) ≫
        (raise Â).map (tateKpIso f N k p hc n).hom ≫ (tateKpUnderlying f N k p J hc n).hom =
      (lineTwist (tatePower N k n)).map (KpUnderlying f N k p J).hom ≫
        (restrictTwist (toCompletedBase J.prism p) (L' := tateLineB N k p J n) (.refl B _)).hom.app
          (KpB f N k p J) := by
  intro h₁ h₂
  have h : (raise Â).map (tateKpIso f N k p hc n).hom ≫
      (raise Â).map (tateKpIso f N k p hc n).inv = 𝟙 _ :=
    ((raise Â).map_comp _ _).symm.trans ((congrArg (raise Â).map (Iso.hom_inv_id _)).trans
      (CategoryTheory.Functor.map_id _ _))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    (Category.id_comp _)))).trans ?_
  exact Iso.hom_inv_id_app_assoc (raiseTwist (tatePower N k n)) _ _

/-- Paper: Complete, §II.3.8.1, p. 206. The map from `C_A(X, 𝒪̂{n})` to the `B`-linear realization of its
completion `K_p(X, 𝒪̂{n})`. -/
@[expose] def toTateKpB (hc : G.IsICrystalline) (n : ℤ) :
    (raise Â).obj (DerivedCategory.Plus.ι.obj (tateCohomology f N k hc n)) ⟶
      (restrictBase J.prism p).obj (tateKpB f N k p J hc n) :=
  (raise Â).map ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app _) ≫
    (tateKpUnderlying f N k p J hc n).hom

/-- Paper: Complete, §II.3.8.1, p. 206. The map from `C_A(X, 𝒪̂{n})` to the `B`-linear realization of
`K_p(X, 𝒪̂{n})` is the completion at `p`. -/
theorem toTateKpB_completion (hc : G.IsICrystalline) (n : ℤ) :
    ScalarEquiv (p.val : Â) (toTateKpB f N k p J hc n) ∧
      IsDerivedCompleteAt ((restrictBase J.prism p).obj (tateKpB f N k p J hc n)) (p.val : Â) := by
  have h := (completionUnit_scalarEquiv (p.val : Â)
    (DerivedCategory.Plus.ι.obj (tateCohomology f N k hc n))).map
      (ModuleCat.uliftFunctor.{u + 1, u} Â).mapDerivedCategory (raise_smul (p.val : Â))
  have h' := (raised_completion_reflection (I := Ideal.span {(p.val : Â)})
    (hI := Submodule.fg_span_singleton _) rfl _ (Iso.refl _) (Category.comp_id
      ((completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).app
        (DerivedCategory.Plus.ι.obj (tateCohomology f N k hc n))))).1
  exact ⟨h.comp_iso (tateKpUnderlying f N k p J hc n),
    complete_iso (tateKpUnderlying f N k p J hc n) h'⟩

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The derived reduction
`C ⊗ᴸ_B K_p(X, 𝒪̂{n})` of the cohomology of the twisted sheaf. -/
@[expose] def tateFibre (hc : G.IsICrystalline) (n : ℤ) : DerivedCategory (ModuleCat.{u + 1} Ā) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.obj
    (tateKpB f N k p J hc n)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The reduction of the projection
formula modulo `J_p`: `C ⊗ᴸ_B K_p(X, 𝒪̂{n}) ≅ (C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n})`. -/
def tateFibreIso (hc : G.IsICrystalline) (n : ℤ) :
    tateFibre f N k p J hc n ≅
      (reducedTateTwist k (p := p) J hc n).obj (hodgeTateFibre f N k p J) :=
  have := tateLineB_invertible N k p J hc n
  have := reducedTate_invertible k (p := p) J hc n
  extendTwist (baseQuotient N p J) (tateLineReduction N k p J n) (KpB f N k p J)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The reduced projection formula is
compatible with the reduction maps `K_p(X, 𝒪̂{n}) → C ⊗ᴸ_B K_p(X, 𝒪̂{n})` and
`K_p(X) → C ⊗ᴸ_B K_p(X)`. -/
theorem tateFibreIso_unit (hc : G.IsICrystalline) (n : ℤ) :
    have := tateLineB_invertible N k p J hc n
    have := reducedTate_invertible k (p := p) J hc n
    (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction.unit.app
          (tateKpB f N k p J hc n) ≫
        (ModuleCat.restrictScalars.{u + 1} (baseQuotient N p J)).mapDerivedCategory.map
          (tateFibreIso f N k p J hc n).hom =
      (lineTwist (tateLineB N k p J n)).map
          ((totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction.unit.app
            (KpB f N k p J)) ≫
        (restrictTwist (baseQuotient N p J) (tateLineReduction N k p J n)).hom.app
          (hodgeTateFibre f N k p J) :=
  have := tateLineB_invertible N k p J hc n
  have := reducedTate_invertible k (p := p) J hc n
  extendTwist_unit (baseQuotient N p J) (tateLineReduction N k p J n) (KpB f N k p J)

end Masullo.ADIV.TateTwist
