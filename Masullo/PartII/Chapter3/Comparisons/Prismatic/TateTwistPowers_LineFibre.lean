module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Conormal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineChange
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts

/-!
# The Hodge–Tate fibre of the projective line

Complete, Proposition II.3.8.3.2, p. 210, second assertion. We prove two statements about the object
`C ⊗ᴸ_B K_p(ℙ¹)`.

* Its cohomology in degree two is `C ⊗_Â A{-1}`, by reduction of cohomology classes.
* It is the object of derived global sections of the Hodge–Tate complex on the Adams pullback of the
  projective line over the residue ring `Â/Î` of the completed prism. Here the projective lines over
  `A/I` and `Â/Î` are identified.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.OpenDescent Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v

section Lift

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M : Type u} [AddCommGroup M]
  [Module R M] {H : Type v} [AddCommGroup H] [Module S H] {φ : R →+* S}

/-- The `S`-linear map `S ⊗ M → H` given by a semilinear map `M → H`. -/
def semilinearLift (hφ : φ = algebraMap R S) (ρ : M →ₛₗ[φ] H) : S ⊗[R] M →ₗ[S] H :=
  letI := Module.compHom H (algebraMap R S)
  haveI : IsScalarTower R S H := ⟨fun r s h => (congrArg (· • h) (Algebra.smul_def r s)).trans
    (mul_smul _ _ _)⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun s :=
        { toFun m := s • ρ m
          map_add' m m' := (congrArg (s • ·) (map_add ρ m m')).trans (smul_add _ _ _)
          map_smul' r m := by
            subst hφ
            refine (congrArg (s • ·) (map_smulₛₗ ρ r m)).trans ?_
            exact smul_comm s (algebraMap R S r) (ρ m) }
      map_add' s s' := LinearMap.ext fun m => add_smul s s' (ρ m)
      map_smul' s s' := LinearMap.ext fun m => mul_smul s s' (ρ m) }

theorem semilinearLift_tmul (hφ : φ = algebraMap R S) (ρ : M →ₛₗ[φ] H) (s : S) (m : M) :
    semilinearLift hφ ρ (s ⊗ₜ m) = s • ρ m := by rfl

/-- The linear extension is bijective if a basis is sent to a basis. -/
theorem semilinearLift_bijective (hφ : φ = algebraMap R S) (ρ : M →ₛₗ[φ] H) {x : M}
    (h : Function.Bijective fun r : R => r • x)
    (h' : Function.Bijective fun s : S => s • ρ x) : Function.Bijective (semilinearLift hφ ρ) := by
  let e : R ≃ₗ[R] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M x) h
  let E : S ≃ₗ[S] S ⊗[R] M := (TensorProduct.AlgebraTensorModule.rid R S S).symm.trans
    (e.baseChange R S _ _)
  have hE (s : S) : semilinearLift hφ ρ (E s) = s • ρ x := by
    have h₁ : E s = s ⊗ₜ[R] e 1 := by rfl
    have h₂ : e 1 = x := one_smul R x
    rw [h₁, h₂, semilinearLift_tmul]
  refine (Function.Bijective.of_comp_iff _ E.bijective).mp ?_
  exact cast (congrArg Function.Bijective (funext fun s => (hE s).symm)) h'

end Lift

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {f' : X' ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- The Adams pullbacks of isomorphic schemes are isomorphic. -/
def adamsTargetIso (j : X' ≅ X) (h : j.hom ≫ f = f') : adamsOver p N f' ≅ adamsOver p N f :=
  (schemeCompletion (completedBP p N)).mapIso
    (X := Over.mk (pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
    (Y := Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
    (Over.isoMk (asIso (pullback.map f' _ f _ j.hom (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans h.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)))
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- The prismatic cohomology of the Adams pullbacks of isomorphic schemes. -/
def adamsDeltaIso (j : X' ≅ X) (h : j.hom ≫ f = f') :
    RGammaDelta (completedBP p N) (adamsOver p N f') ≅ RGammaDelta (completedBP p N) (adamsOver p N f) :=
  (deltaFunctor (completedBP p N)).mapIso (adamsTargetIso p N j h).symm.op

/-- The isomorphism `adamsDeltaIso` is induced by the map of fibre products. -/
theorem adamsDeltaIso_def (j : X' ≅ X) (h : j.hom ≫ f = f') : ∃ (h₁ : _) (h₂ : _) (_ : IsIso (pullback.map f'
      (Spec.map (CommRingCat.ofHom (completedResidue G p))) f
      (Spec.map (CommRingCat.ofHom (completedResidue G p))) j.hom (𝟙 _) (𝟙 _) h₁ h₂)) (h₃ : _),
    adamsDeltaIso p N j h = (deltaFunctor (completedBP p N)).mapIso
      ((schemeCompletion (completedBP p N)).mapIso
        (X := Over.mk (pullback.snd f' (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
        (Y := Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (completedResidue G p)))))
        (Over.isoMk (asIso (pullback.map f' _ f _ j.hom (𝟙 _) (𝟙 _) h₁ h₂)) h₃)).symm.op :=
  ⟨(Category.comp_id _).trans h.symm, (Category.comp_id _).trans (Category.id_comp _).symm,
    inferInstance, (pullback.lift_snd _ _ _).trans (Category.comp_id _), rfl⟩

end Adams

section Line

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- The projective line over `A/I`, read over `Â/Î`, is the projective line over `Â/Î`. -/
private def lineChange : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (A ⧸ G.I)) ≅
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (Â ⧸ J.prism.I)) :=
  lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm

private theorem lineChange_structure :
    (lineChange N J).hom ≫ projectiveLineMap (Â ⧸ J.prism.I) =
      J.structureMap (projectiveLineMap (A ⧸ G.I)) :=
  lineIso_structure (RingEquiv.ofBijective _ J.residueMap_bijective).symm

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The object `C ⊗ᴸ_B K_p(ℙ¹)` is the object of
derived global sections of the Hodge–Tate complex on the Adams pullback of the projective line over the
residue ring of the completed prism. -/
def lineFibreSections : lineFibre N k p J ≅
    (chartSections (adamsOver p J.normalization (projectiveLineMap (Â ⧸ J.prism.I))) Ā
      (FormalEt.whole _)).obj
        (adamsHodgeTateSheaf p J.normalization (projectiveLineMap (Â ⧸ J.prism.I))) :=
  have := projectiveLine_smooth (A ⧸ G.I)
  have := projectiveLine_smooth (Â ⧸ J.prism.I)
  (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.mapIso
      ((adamsAlphaB (projectiveLineMap (A ⧸ G.I)) N k p J).symm ≪≫
        adamsDeltaIso p J.normalization (lineChange N J) (lineChange_structure N J)) ≪≫
    adamsHodgeTateEval p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)) (FormalEt.whole _)

/-- The residue ring `C` as an algebra over `Â`, through `Â → B → C`. -/
@[expose, instance_reducible] def residueAlgebra : Algebra Â Ā := (residueMap N p J).toAlgebra

theorem residueAlgebra_map : letI := residueAlgebra N p J
    algebraMap Â Ā = residueMap N p J := by rfl

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. Reduction of cohomology classes identifies
`C ⊗_Â A{-1}` with the cohomology in degree two of `C ⊗ᴸ_B K_p(ℙ¹)`. -/
def inverseTateFibre (hc : G.IsICrystalline) :
    letI := residueAlgebra N p J
    extendLine Ā (inverseTateLine N k) ≃ₗ[Ā]
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).obj (lineFibre N k p J) :=
  letI := residueAlgebra N p J
  LinearEquiv.ofBijective (semilinearLift (R := Â) (S := Ā) (M := inverseTateLine N k)
    (residueAlgebra_map N p J).symm (inverseTateReduction N k p J)) (by
      obtain ⟨x, h, h'⟩ := exists_reduction_generator N k p J hc
      exact semilinearLift_bijective _ _ h h')

theorem inverseTateFibre_tmul (hc : G.IsICrystalline) (c : Ā) (x : inverseTateLine N k) :
    letI := residueAlgebra N p J
    inverseTateFibre N k p J hc (c ⊗ₜ[Â] x) = c • inverseTateReduction N k p J x := by rfl

/-- The isomorphism `lineFibreSections` is the primewise comparison, followed by the identification of the two
projective lines and the evaluation of the Hodge–Tate complex. -/
theorem lineFibreSections_def : ∃ h : (lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm).hom ≫
      projectiveLineMap (Â ⧸ J.prism.I) = J.structureMap (projectiveLineMap (A ⧸ G.I)),
    have := projectiveLine_smooth (A ⧸ G.I)
    have := projectiveLine_smooth (Â ⧸ J.prism.I)
    lineFibreSections N k p J = show lineFibre N k p J ≅ _ from
      (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.mapIso
        ((adamsAlphaB (projectiveLineMap (A ⧸ G.I)) N k p J).symm ≪≫ adamsDeltaIso p J.normalization
          (lineIso (RingEquiv.ofBijective _ J.residueMap_bijective).symm) h) ≪≫
      adamsHodgeTateEval p J.normalization (projectiveLineMap (Â ⧸ J.prism.I)) (FormalEt.whole _) :=
  ⟨lineChange_structure N J, rfl⟩

end Line

end Masullo.ADIV.TateTwist
