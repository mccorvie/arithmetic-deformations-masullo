module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Global
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_DerivedSections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Lines

/-!
# The Hodge–Tate spectral sequence with a conormal twist

Complete, Proposition II.3.8.3.2, p. 210, second assertion. Let `P = (B, J)` be the completed prism at
`p`, `C = B/J` and `L_J = J/J²`. Tensoring the Hodge–Tate complex of sheaves with `L_Jⁿ` gives a
spectral sequence

`E₂^{i,j} = Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j}) ⇒ H^{i+j}((K_p(X) ⊗ᴸ_B C) ⊗_C L_Jⁿ)`.

The comparison of `L_Jⁿ` with the reduction of the Tate line `A{n}` is a separate statement. It is not
used here.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateChart
open Masullo.Foundations.PrismaticSite Prismatic
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Functor

variable {R : Type u} [CommRing R] (L : ModuleCat.{u} R)

instance tensorFunctor_additive : (tensorFunctor L).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add L f.hom g.hom)

end Functor

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}

local notation "Ā" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Tensoring a sheaf on the formal étale site with two lines is tensoring with their product. -/
def tensorLineMul (F : Sheaf (JEt Y) (ModuleCat.{u + 1} Ā)) {L K M : ModuleCat.{u} Ā}
    [Module.Invertible Ā L] [Module.Invertible Ā K] [Module.Invertible Ā M]
    (e : L ⊗[Ā] K ≃ₗ[Ā] M) : tensorLine (tensorLine F L) K ≅ tensorLine F M :=
  (fullyFaithfulSheafToPresheaf (JEt Y) (ModuleCat.{u + 1} Ā)).preimageIso
    (NatIso.ofComponents (fun V => ((TensorProduct.assoc Ā (F.obj.obj V) L K).trans
      (TensorProduct.congr (.refl Ā _) e)).toModuleIso)
      (fun {_ _} _ => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)))

theorem tensorLineMul_tmul (F : Sheaf (JEt Y) (ModuleCat.{u + 1} Ā)) {L K M : ModuleCat.{u} Ā}
    [Module.Invertible Ā L] [Module.Invertible Ā K] [Module.Invertible Ā M]
    (e : L ⊗[Ā] K ≃ₗ[Ā] M) (V : FormalEt Y) (s : F.obj.obj (op V)) (x : L) (y : K) :
    (tensorLineMul F e).hom.hom.app (op V) ((s ⊗ₜ[Ā] x) ⊗ₜ[Ā] y) = s ⊗ₜ[Ā] e (x ⊗ₜ[Ā] y) := by rfl

variable (Y) in
/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The twist of `Ω̂ʲ ⊗ L_J^{m-j}` by `L_Jⁿ` is
`Ω̂ʲ ⊗ L_J^{m+n-j}`. -/
def twistedOmegaMul (j : ℕ) (m n : ℤ) :
    tensorLine (twistedOmega Y j m) (linePower (conormal P) n) ≅ twistedOmega Y j (m + n) :=
  tensorLineMul (omegaHat Y j) ((lineMul (conormal P) (m - j) n).trans
    (linePowerCast (conormal P) (sub_add_eq_add_sub m (j : ℤ) n)))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The twist by `L_Jⁿ` of a complex of modules over
the residue ring. Since `L_Jⁿ` is flat the tensor product is formed termwise. -/
@[expose] def conormalTwist (P : BP.{u} l) (n : ℤ) :
    DerivedCategory (ModuleCat.{u + 1} (P.obj.carrier ⧸ P.obj.prism.ideal)) ⥤
      DerivedCategory (ModuleCat.{u + 1} (P.obj.carrier ⧸ P.obj.prism.ideal)) :=
  have := tensorFunctor_isEquivalence (linePower (conormal P) n)
  (tensorFunctor (linePower (conormal P) n)).mapDerivedCategory

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Twisting a connective complex of sheaves with
cohomology sheaves `Ω̂ʲ ⊗ L_J^{-j}` by `L_Jⁿ` gives the spectral sequence with second page
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})`. The abutment may be any object `T'` with an isomorphism to the twist. -/
theorem twisted_chartSequence_of_iso (V : FormalEt Y) (n : ℤ)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (T T' : DerivedCategory (ModuleCat.{u + 1} Ā)) (e : T ≅ (chartSections Y Ā V).obj K)
    (e' : T' ≅ (conormalTwist P n).obj T) :
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā)) (chartSections Y Ā V)
      (fun j => twistedOmega Y j n) T' := by
  have := tensorFunctor_isEquivalence (linePower (conormal P) n)
  let F := tensorFunctor (linePower (conormal P) n)
  let H := sheafCoefficient Y F
  have h : (H.mapDerivedCategory.obj K).IsGE 0 := exact_map_ge H K 0 hK
  exact chartSequence Y Ā V (H.mapDerivedCategory.obj K) (fun j => twistedOmega Y j n) _
    (fun j => (tensorLineCongr (omegaHat Y j) (linePowerCast (conormal P)
        (congrArg (· - (j : ℤ)) (zero_add n)))).symm ≪≫ (twistedOmegaMul Y j 0 n).symm ≪≫
      H.mapIso (w j) ≪≫ ((H.mapDerivedCategoryHomologyIso (j : ℤ)).app K).symm)
    (e' ≪≫ F.mapDerivedCategory.mapIso e ≪≫ (chartSectionsCoefficient Y F V).app K)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Twisting a connective complex of sheaves with
cohomology sheaves `Ω̂ʲ ⊗ L_J^{-j}` by `L_Jⁿ` gives the spectral sequence with second page
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})`. -/
theorem twisted_chartSequence (V : FormalEt Y) (n : ℤ)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (T : DerivedCategory (ModuleCat.{u + 1} Ā)) (e : T ≅ (chartSections Y Ā V).obj K) :
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā)) (chartSections Y Ā V)
      (fun j => twistedOmega Y j n) ((conormalTwist P n).obj T) :=
  twisted_chartSequence_of_iso V n K hK w T _ e (Iso.refl _)

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion, on the Adams pullback. -/
theorem adams_twisted_sequence (n : ℤ) :
    let P := completedBP p N
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p N f
    ∀ (T : DerivedCategory (ModuleCat.{u + 1} C))
      (_ : T ≅ (chartSections Y C (FormalEt.whole Y)).obj (adamsHodgeTateSheaf p N f)),
      HasHodgeTateSequence (R := C) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} C))
        (chartSections Y C (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
        ((conormalTwist P n).obj T) := by
  intro P C Y T e
  exact twisted_chartSequence (FormalEt.whole Y) n (adamsHodgeTateSheaf p N f)
    (adams_connective p N f) (adamsHodgeTateIso p N f) T e

end Adams

section Primewise

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The sequence with second page
`Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and abutment `H^{i+j}((K_p(X) ⊗ᴸ_B C) ⊗_C L_Jⁿ)`, for any construction of
the primewise complex and any joint completion. -/
theorem primewise_twisted_sequence (k : AllOrders.Choice) (J : JointCompletion N) (n : ℤ) :
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p J.normalization (J.structureMap f)
    let π := Ideal.Quotient.mk P.obj.prism.ideal
    HasHodgeTateSequence (R := C) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} C))
      (chartSections Y C (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      ((conormalTwist P n).obj
        ((totalDerivedExtensionScalars.{u, u, u + 1} π).functor.obj (KpB f N k p J))) :=
  have := structureMap_smooth f N J
  adams_twisted_sequence p J.normalization (J.structureMap f) n _ (primewiseHodgeTate f N k p J)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion, for the joint completion of
the bridge. -/
theorem global_twisted_sequence (n : ℤ) :
    let J := jointOfBridge N
    let P := completedBP p J.normalization
    let C := P.obj.carrier ⧸ P.obj.prism.ideal
    let Y := adamsOver p J.normalization (J.structureMap f)
    let π := Ideal.Quotient.mk P.obj.prism.ideal
    HasHodgeTateSequence (R := C) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} C))
      (chartSections Y C (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      ((conormalTwist P n).obj
        ((totalDerivedExtensionScalars.{u, u, u + 1} π).functor.obj (KpB f N .primePower p J))) :=
  primewise_twisted_sequence p N f .primePower (jointOfBridge N) n

end Primewise

end Masullo.ADIV.TateTwist
