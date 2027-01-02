module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Sheaf
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_TateConormal

/-!
# Tate twists: powers, sheaves and the conormal reduction

Complete, §II.3.8.1, pp. 206–207, and Proposition II.3.8.3.2, p. 210, second assertion.

Let `A{-1}` be the `Â`-module `H⁰(cofib(Â → C_A(ℙ¹))[2])`, let `A{1}` be its dual and let `A{n}` be the
signed tensor powers. The products `A{m} ⊗ A{n} ≅ A{m+n}` and the dualities `A{-n} ≅ Hom(A{n}, Â)` are in
`TateTwistPowers_Tate`. This file contains

* the twisted structure sheaf `𝒪̂{n}` on `𝒫_fac(X/A)`, with sections `𝒪̂(W) ⊗_Â A{n}`;
* the projection formulas `C_A(X) ⊗ A{n} ≅ C_A(X, 𝒪̂{n})` and `K_p(X) ⊗ A{n} ≅ K_p(X, 𝒪̂{n})`, with their
  compatibility with products and with the cancellation of opposite weights;
* the conormal reduction `C ⊗_Â A{n} ≅ L_Jⁿ` and the twisted Hodge–Tate sequence, both with the
  cohomology of forms on the formal projective line as an explicit argument.

The argument `hc`, that the prism is crystalline, is used for the invertibility of `A{-1}`. No definition
contains a choice of basis. The comparison of `A{n}` with the twists defined by Breuil–Kisin modules
is not part of this file.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open Masullo.PartII.Chapter2
open Masullo.ADIV.PrimeComparison Masullo.ADIV.UncompletedSiteCompletion
open Masullo.ADIV.PrimewiseComparisonUncompleted

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory coefficient_additive

universe u

section Sheaf

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

local notation "Â" => AdicCompletion G.I A
local notation "𝒥" => EtaleChart.topology f N k

/-- Paper: Complete, §II.3.8.1, p. 206. The functor `M ↦ M ⊗_Â A{n}`. -/
@[expose] def tateTwist (hc : G.IsICrystalline) (n : ℤ) : ModuleCat.{u} Â ⥤ ModuleCat.{u} Â :=
  have := tateLineOne_invertible N k hc
  twistPower (tateLineOne N k) n

variable {N k} in
instance tateTwist_additive (hc : G.IsICrystalline) (n : ℤ) : (tateTwist N k hc n).Additive :=
  have := tateLineOne_invertible N k hc
  twistPower_additive (tateLineOne N k) n

variable {N k} in
instance tateTwist_linear (hc : G.IsICrystalline) (n : ℤ) : (tateTwist N k hc n).Linear Â :=
  have := tateLineOne_invertible N k hc
  twistPower_linear (tateLineOne N k) n

variable {N k} in
instance tateTwist_isEquivalence (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).IsEquivalence :=
  have := tateLineOne_invertible N k hc
  twistPower_isEquivalence (tateLineOne N k) n

/-- Paper: Complete, §II.3.8.1, p. 206. The twists by `A{m}` and `A{n}` compose to the twist by
`A{m+n}`. -/
def tateTwistMul (hc : G.IsICrystalline) (m n : ℤ) :
    tateTwist N k hc m ⋙ tateTwist N k hc n ≅ tateTwist N k hc (m + n) :=
  twistByComp (tateMul hc m n)

/-- Paper: Complete, §II.3.8.1, p. 206. The twists by `A{-n}` and `A{n}` cancel, by the pairing of a Tate
line with its dual. -/
def tateTwistCancel (hc : G.IsICrystalline) (n : ℤ) :
    tateTwist N k hc (-n) ⋙ tateTwist N k hc n ≅ 𝟭 (ModuleCat.{u} Â) :=
  twistByComp (N := ModuleCat.of Â Â) (tatePairing hc n) ≪≫
    twistByUnit (L := ModuleCat.of Â Â) (.refl Â Â)

theorem tateTwistCancel_tmul (hc : G.IsICrystalline) (n : ℤ) (M : ModuleCat.{u} Â) (x : M)
    (y : tatePower N k (-n)) (z : tatePower N k n) :
    (tateTwistCancel N k hc n).hom.app M ((x ⊗ₜ[Â] y) ⊗ₜ[Â] z) = tateDual hc n y z • x :=
  (congrArg ((twistByUnit (L := ModuleCat.of Â Â) (.refl Â Â)).hom.app M)
    (twistByComp_tmul (N := ModuleCat.of Â Â) (tatePairing hc n) M x y z)).trans
      ((twistByUnit_tmul (L := ModuleCat.of Â Â) (.refl Â Â) M x _).trans
        (congrArg (· • x) (tateDual_apply hc n y z).symm))

/-- Paper: Complete, §II.3.8.1, p. 206. The twisted structure sheaf `𝒪̂{n}` of `𝒫_fac(X/A)`. -/
@[expose] def tateSheaf (hc : G.IsICrystalline) (n : ℤ) : Sheaf 𝒥 (ModuleCat.{u} Â) :=
  (sheafCompose 𝒥 (tateTwist N k hc n)).obj (completedSheaf f N k)

theorem tateSheaf_obj (hc : G.IsICrystalline) (n : ℤ) (W : (EtaleChart f N k)ᵒᵖ) :
    (tateSheaf f N k hc n).obj.obj W =
      ModuleCat.of Â ((completedSheaf f N k).obj.obj W ⊗[Â] tatePower N k n) :=
  have := tateLineOne_invertible N k hc
  twistedSheaf_obj f N k (tateLineOne N k) n W

/-- Paper: Complete, §II.3.8.1, p. 206. The sheaf `𝒪̂{n}` is the limit of the sheaves
`(𝒪 / Iˢ) ⊗ A{n}`. -/
def tateSheafLimit (hc : G.IsICrystalline) (n : ℤ) :
    IsLimit ((sheafCompose 𝒥 (tateTwist N k hc n)).mapCone (limit.cone (quotientTower f N k))) :=
  have := tateLineOne_invertible N k hc
  twistedSheafLimit f N k (tateLineOne N k) n

/-- Paper: Complete, §II.3.8.1, p. 206. The twist of `𝒪̂{m}` by `A{n}` is `𝒪̂{m+n}`. -/
def tateSheafMul (hc : G.IsICrystalline) (m n : ℤ) :
    (sheafCompose 𝒥 (tateTwist N k hc n)).obj (tateSheaf f N k hc m) ≅ tateSheaf f N k hc (m + n) :=
  (sheafComp 𝒥 (tateTwistMul N k hc m n)).app (completedSheaf f N k)

theorem tateSheafMul_tmul (hc : G.IsICrystalline) (m n : ℤ) (W : (EtaleChart f N k)ᵒᵖ)
    (s : (completedSheaf f N k).obj.obj W) (x : tatePower N k m) (y : tatePower N k n) :
    (tateSheafMul f N k hc m n).hom.hom.app W ((s ⊗ₜ[Â] x) ⊗ₜ[Â] y) =
      s ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ[Â] y) :=
  (ConcreteCategory.congr_hom (sheafComp_app 𝒥 (tateTwistMul N k hc m n) (completedSheaf f N k) W) _).trans
    (twistByComp_tmul (tateMul hc m n) ((completedSheaf f N k).obj.obj W) s x y)

/-- Paper: Complete, §II.3.8.1, p. 206. The cohomology `C_A(X, 𝒪̂{n})`. -/
@[expose] def tateCohomology (hc : G.IsICrystalline) (n : ℤ) :
    DerivedCategory.Plus (ModuleCat.{u} Â) := sheafCohomology 𝒥 (tateSheaf f N k hc n)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula
`C_A(X) ⊗_Â A{n} ≅ C_A(X, 𝒪̂{n})`. -/
def tateCohomologyIso (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategoryPlus.obj (completedSiteCohomology f N k) ≅
      tateCohomology f N k hc n :=
  coefficientCohomology 𝒥 (tateTwist N k hc n) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas respect the products of Tate lines. -/
theorem tateCohomologyIso_mul (hc : G.IsICrystalline) (m n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategoryPlus.map (tateCohomologyIso f N k hc m).hom ≫
        (coefficientCohomology 𝒥 (tateTwist N k hc n) (tateSheaf f N k hc m)).hom ≫
          sheafCohomologyMap 𝒥 (tateSheafMul f N k hc m n).hom =
      (Functor.mapDerivedCategoryPlusCompIsoh (tateTwistMul N k hc m n)).hom.app
          (completedSiteCohomology f N k) ≫ (tateCohomologyIso f N k hc (m + n)).hom :=
  coefficientCohomology_comp 𝒥 (tateTwistMul N k hc m n) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas respect duality: twisting by `A{-n}` and
then by `A{n}` gives the untwisted cohomology. -/
theorem tateCohomologyIso_cancel (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategoryPlus.map (tateCohomologyIso f N k hc (-n)).hom ≫
        (coefficientCohomology 𝒥 (tateTwist N k hc n) (tateSheaf f N k hc (-n))).hom ≫
          sheafCohomologyMap 𝒥 ((sheafComp 𝒥 (tateTwistCancel N k hc n)).hom.app
            (completedSheaf f N k)) =
      (Functor.mapDerivedCategoryPlusCompIsoh (tateTwistCancel N k hc n)).hom.app
          (completedSiteCohomology f N k) ≫
        (coefficientCohomology 𝒥 (𝟭 (ModuleCat.{u} Â)) (completedSheaf f N k)).hom :=
  coefficientCohomology_comp 𝒥 (tateTwistCancel N k hc n) (completedSheaf f N k)

variable (p : Nat.Primes)

/-- Paper: Complete, §II.3.8.1, p. 206. The cohomology `K_p(X, 𝒪̂{n})`, the derived `p`-completion of
`C_A(X, 𝒪̂{n})`. -/
@[expose] def tateKp (hc : G.IsICrystalline) (n : ℤ) : DerivedCategory (ModuleCat.{u} Â) :=
  (completionFunctor (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).obj
    (DerivedCategory.Plus.ι.obj (tateCohomology f N k hc n))

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula `K_p(X) ⊗_Â A{n} ≅ K_p(X, 𝒪̂{n})`. -/
def tateKpIso (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategory.obj (Kp f N k p) ≅ tateKp f N k p hc n :=
  coefficientCompleted 𝒥 (tateTwist N k hc n) (p.val : Â) (completedSheaf f N k)

/-- The projection formulas for `C_A` and `K_p` agree along the completion at `p`. -/
theorem tateKpIso_unit (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategory.map ((completionAtUnit (p.val : Â)).app
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))) ≫
          (tateKpIso f N k p hc n).hom =
      DerivedCategory.Plus.ι.map (tateCohomologyIso f N k hc n).hom ≫
        (completionAtUnit (p.val : Â)).app
          (DerivedCategory.Plus.ι.obj (tateCohomology f N k hc n)) :=
  coefficientCompleted_unit 𝒥 (tateTwist N k hc n) (p.val : Â) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas for `K_p` respect the products of Tate
lines. -/
theorem tateKpIso_mul (hc : G.IsICrystalline) (m n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategory.map (tateKpIso f N k p hc m).hom ≫
        (coefficientCompleted 𝒥 (tateTwist N k hc n) (p.val : Â) (tateSheaf f N k hc m)).hom ≫
          completedCohomologyMap 𝒥 (p.val : Â) (tateSheafMul f N k hc m n).hom =
      (Functor.mapDerivedCategoryCompIsoh (tateTwistMul N k hc m n)).hom.app (Kp f N k p) ≫
        (tateKpIso f N k p hc (m + n)).hom :=
  coefficientCompleted_comp 𝒥 (tateTwistMul N k hc m n) (p.val : Â) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas for `K_p` respect duality. -/
theorem tateKpIso_cancel (hc : G.IsICrystalline) (n : ℤ) :
    (tateTwist N k hc n).mapDerivedCategory.map (tateKpIso f N k p hc (-n)).hom ≫
        (coefficientCompleted 𝒥 (tateTwist N k hc n) (p.val : Â) (tateSheaf f N k hc (-n))).hom ≫
          completedCohomologyMap 𝒥 (p.val : Â) ((sheafComp 𝒥 (tateTwistCancel N k hc n)).hom.app
            (completedSheaf f N k)) =
      (Functor.mapDerivedCategoryCompIsoh (tateTwistCancel N k hc n)).hom.app (Kp f N k p) ≫
        (coefficientCompleted 𝒥 (𝟭 (ModuleCat.{u} Â)) (p.val : Â) (completedSheaf f N k)).hom :=
  coefficientCompleted_comp 𝒥 (tateTwistCancel N k hc n) (p.val : Â) (completedSheaf f N k)

end Sheaf

section Conormal

open Masullo.ADIV.CompletedSupplements (JointCompletion)
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.Prismatic

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "L" => conormal (completedBP p (JointCompletion.normalization J))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The identification
`C ⊗_Â A{n} ≅ L_Jⁿ` for every integer `n`. The argument `δ` is the identification of `H¹` of the one-forms
on the formal projective line over `C`, and `hv` is the vanishing of the other cohomology of forms. -/
def tateConormalIso (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) (n : ℤ) :
    reducedTate k (p := p) J n ≃ₗ[Ā] linePower L n :=
  tateConormal hc (inverseTateConormal N k p J hc δ hv) n

theorem tateConormalIso_def (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) (n : ℤ) :
    tateConormalIso (k := k) hc δ hv n = tateConormal hc (inverseTateConormal N k p J hc δ hv) n := by
  rfl

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. In weight zero the identification
is the scalar map `Â → C`, and it sends the unit to the unit. -/
theorem tateConormalIso_unit (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) :
    letI := residueAlgebra N p J
    tateConormalIso (k := k) hc δ hv 0 ((1 : Ā) ⊗ₜ[Â] tatePowerZero.symm 1) =
      (linePowerZero L).symm 1 :=
  letI := residueAlgebra N p J
  (tateConormal_zero hc (inverseTateConormal N k p J hc δ hv) 1 1).trans
    (congrArg (linePowerZero L).symm ((mul_one _).trans (map_one (residueMap N p J))))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210, second assertion. The twisted Hodge–Tate sequence of
a smooth scheme `X` over `A/I`, with second page `Hⁱ(Y, Ω̂ʲ ⊗ L_J^{n-j})` and abutment
`H^{i+j}((C ⊗ᴸ_B K_p(X)) ⊗_C (C ⊗_Â A{n}))`, given the cohomology of forms on the formal projective
line. -/
theorem tate_hodgeTate_sequence {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (hc : G.IsICrystalline)
    (δ : linePower L (0 - 1) ≃ₗ[Ā] formsCohomology (formalLine N p J) 1 0 1)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (formsCohomology (formalLine N p J) j 0 i)) (n : ℤ) :
    let Y := adamsOver p J.normalization (J.structureMap f)
    HasHodgeTateSequence (R := Ā) (A := Sheaf (JEt Y) (ModuleCat.{u + 1} Ā))
      (chartSections Y Ā (FormalEt.whole Y)) (fun j => twistedOmega Y j n)
      ((reducedTateTwist k (p := p) J hc n).obj (hodgeTateFibre f N k p J)) :=
  tate_twisted_sequence f hc (inverseTateConormal N k p J hc δ hv) n

end Conormal

end Masullo.ADIV.TateTwist
