module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Coefficient
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Cohomology

/-!
# The structure sheaf twisted by the powers of a line, and its cohomology

Complete, §II.3.8.1, pp. 206–207. Let `L` be an invertible `Â`-module. The twist `𝒪̂{Lⁿ}` of the
completed structure sheaf of `𝒫_fac(X/A)` has sections `𝒪̂(W) ⊗_Â Lⁿ`. No sheafification or further
completion is needed, since `L` is invertible: the twist is also the limit of the twists of the
quotients `𝒪 / Iˢ`. We prove

* `C_A(X, 𝒪̂{Lⁿ}) ≅ C_A(X) ⊗_Â Lⁿ`,
* `K_p(X, 𝒪̂{Lⁿ}) ≅ K_p(X) ⊗_Â Lⁿ`,

compatibly with the completion at `p`, with the products `Lᵐ ⊗ Lⁿ ≅ Lᵐ⁺ⁿ` and with the pairings of
`L⁻ⁿ` and `Lⁿ`. Since `Lⁿ` is flat, the tensor product on the right is formed termwise.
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

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

local notation "Â" => AdicCompletion G.I A
local notation "𝒥" => EtaleChart.topology f N k

variable (L : ModuleCat.{u} (AdicCompletion G.I A)) [Module.Invertible (AdicCompletion G.I A) L]
  (n : ℤ)

/-- Paper: Complete, §II.3.8.1, p. 206. The completed structure sheaf of `𝒫_fac(X/A)`, twisted by
`Lⁿ`. -/
@[expose] def twistedSheaf : Sheaf 𝒥 (ModuleCat.{u} Â) :=
  (sheafCompose 𝒥 (twistPower L n)).obj (completedSheaf f N k)

theorem twistedSheaf_obj (W : (EtaleChart f N k)ᵒᵖ) : (twistedSheaf f N k L n).obj.obj W =
    ModuleCat.of Â ((completedSheaf f N k).obj.obj W ⊗[Â] linePower L n) := by rfl

theorem twistedSheaf_map {W W' : (EtaleChart f N k)ᵒᵖ} (g : W ⟶ W')
    (s : (completedSheaf f N k).obj.obj W) (l : linePower L n) :
    (twistedSheaf f N k L n).obj.map g (s ⊗ₜ[Â] l) =
      (completedSheaf f N k).obj.map g s ⊗ₜ[Â] l := by rfl

/-- The twist of the quotient `𝒪 / Iˢ`. -/
@[expose] def twistedQuotient (s : ℕ) : Sheaf 𝒥 (ModuleCat.{u} Â) :=
  (sheafCompose 𝒥 (twistPower L n)).obj (quotientSheaf f N k s)

/-- The projection of the twisted sheaf to the twisted quotient. -/
@[expose] def twistedProjection (s : ℕ) : twistedSheaf f N k L n ⟶ twistedQuotient f N k L n s :=
  (sheafCompose 𝒥 (twistPower L n)).map (completedProjection f N k s)

/-- Paper: Complete, §II.3.8.1, p. 206. The twisted sheaf is complete: it is the limit of the twists
of the quotients `𝒪 / Iˢ`. -/
def twistedSheafLimit : IsLimit ((sheafCompose 𝒥 (twistPower L n)).mapCone
    (limit.cone (quotientTower f N k))) :=
  isLimitOfPreserves (sheafCompose 𝒥 (twistPower L n)) (limit.isLimit (quotientTower f N k))

theorem twistedSheafLimit_π (s : ℕ) : ((sheafCompose 𝒥 (twistPower L n)).mapCone
    (limit.cone (quotientTower f N k))).π.app (op s) = twistedProjection f N k L n s := by rfl

/-- The twist in weight zero is the completed structure sheaf. -/
def twistedSheafZero : twistedSheaf f N k L 0 ≅ completedSheaf f N k :=
  (fullyFaithfulSheafToPresheaf 𝒥 (ModuleCat.{u} Â)).preimageIso
    (Functor.isoWhiskerLeft (completedSheaf f N k).obj (twistPowerZero L) ≪≫
      Functor.rightUnitor _)

/-- Paper: Complete, §II.3.8.1, p. 206. Twisting the sheaf of weight `m` by `Lⁿ` gives the sheaf of
weight `m + n`. -/
def twistedSheafMul (m n : ℤ) : (sheafCompose 𝒥 (twistPower L n)).obj (twistedSheaf f N k L m) ≅
    twistedSheaf f N k L (m + n) :=
  (sheafComp 𝒥 (twistPowerMul L m n)).app (completedSheaf f N k)

theorem twistedSheafMul_tmul (m n : ℤ) (W : (EtaleChart f N k)ᵒᵖ)
    (s : (completedSheaf f N k).obj.obj W) (x : linePower L m) (y : linePower L n) :
    (twistedSheafMul f N k L m n).hom.hom.app W ((s ⊗ₜ[Â] x) ⊗ₜ[Â] y) =
      s ⊗ₜ[Â] lineMul L m n (x ⊗ₜ[Â] y) := by
  have h := sheafComp_app 𝒥 (twistPowerMul L m n) (completedSheaf f N k) W
  exact (ConcreteCategory.congr_hom h _).trans (twistPowerMul_tmul L m n _ s x y)

/-- Paper: Complete, §II.3.8.1, p. 206. The cohomology `C_A(X, 𝒪̂{Lⁿ})`. -/
@[expose] def twistedCohomology : DerivedCategory.Plus (ModuleCat.{u} Â) :=
  sheafCohomology 𝒥 (twistedSheaf f N k L n)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula
`C_A(X) ⊗_Â Lⁿ ≅ C_A(X, 𝒪̂{Lⁿ})`. -/
def twistedCohomologyIso : (twistPower L n).mapDerivedCategoryPlus.obj
    (completedSiteCohomology f N k) ≅ twistedCohomology f N k L n :=
  coefficientCohomology 𝒥 (twistPower L n) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas for `Lᵐ`, for the sheaf of weight
`m` and `Lⁿ`, and for `Lᵐ⁺ⁿ` agree. -/
theorem twistedCohomologyIso_mul (m n : ℤ) :
    (twistPower L n).mapDerivedCategoryPlus.map (twistedCohomologyIso f N k L m).hom ≫
        (coefficientCohomology 𝒥 (twistPower L n) (twistedSheaf f N k L m)).hom ≫
          sheafCohomologyMap 𝒥 (twistedSheafMul f N k L m n).hom =
      (Functor.mapDerivedCategoryPlusCompIsoh (twistPowerMul L m n)).hom.app
          (completedSiteCohomology f N k) ≫
        (twistedCohomologyIso f N k L (m + n)).hom :=
  coefficientCohomology_comp 𝒥 (twistPowerMul L m n) (completedSheaf f N k)

variable (p : Nat.Primes)

/-- Paper: Complete, §II.3.8.1, p. 206. The cohomology `K_p(X, 𝒪̂{Lⁿ})`, the derived `p`-completion
of `C_A(X, 𝒪̂{Lⁿ})`. -/
@[expose] def twistedKp : DerivedCategory (ModuleCat.{u} Â) :=
  (completionFunctor (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)).obj
    (DerivedCategory.Plus.ι.obj (twistedCohomology f N k L n))

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula
`K_p(X) ⊗_Â Lⁿ ≅ K_p(X, 𝒪̂{Lⁿ})`. -/
def twistedKpIso : (twistPower L n).mapDerivedCategory.obj (Kp f N k p) ≅ twistedKp f N k L n p :=
  coefficientCompleted 𝒥 (twistPower L n) (p.val : Â) (completedSheaf f N k)

/-- The two projection formulas agree along the completion at `p`. -/
theorem twistedKpIso_unit :
    (twistPower L n).mapDerivedCategory.map ((completionAtUnit (p.val : Â)).app
        (DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k))) ≫
          (twistedKpIso f N k L n p).hom =
      DerivedCategory.Plus.ι.map (twistedCohomologyIso f N k L n).hom ≫
        (completionAtUnit (p.val : Â)).app
          (DerivedCategory.Plus.ι.obj (twistedCohomology f N k L n)) :=
  coefficientCompleted_unit 𝒥 (twistPower L n) (p.val : Â) (completedSheaf f N k)

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formulas for `K_p` are compatible with the
products of the powers of the line. -/
theorem twistedKpIso_mul (m n : ℤ) :
    (twistPower L n).mapDerivedCategory.map (twistedKpIso f N k L m p).hom ≫
        (coefficientCompleted 𝒥 (twistPower L n) (p.val : Â) (twistedSheaf f N k L m)).hom ≫
          completedCohomologyMap 𝒥 (p.val : Â) (twistedSheafMul f N k L m n).hom =
      (Functor.mapDerivedCategoryCompIsoh (twistPowerMul L m n)).hom.app (Kp f N k p) ≫
        (twistedKpIso f N k L (m + n) p).hom :=
  coefficientCompleted_comp 𝒥 (twistPowerMul L m n) (p.val : Â) (completedSheaf f N k)

end Masullo.ADIV.TateTwist
