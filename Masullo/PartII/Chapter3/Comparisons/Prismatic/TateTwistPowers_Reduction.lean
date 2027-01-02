module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineClasses
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_PrimeCompletion
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalarsEquivalence.DerivedAdjunction

/-!
# Reduction of cohomology classes to the Hodge–Tate fibre

Complete, Proposition II.3.8.3.2, p. 210, second assertion. Let `B` be the completed base at `p` and
`C = B/J`. The maps

`C_A(X) → K_p(X) → C ⊗ᴸ_B K_p(X)`

induce maps on cohomology, semilinear for `Â → B → C`. For the projective line the cohomology in
degree two of the right side is the extension of scalars `C ⊗_Â A{-1}`: the unit and a generator of
`A{-1}` split `C_A(ℙ¹)`, and both maps preserve such splittings.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open DerivedCompletionReflection Masullo.ADIV.CompletedEtaleComparison
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.StringCobar Masullo.ADIV.PrimeComparison.Prismatic
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open TauCeti

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  preservesBinaryBiproducts_of_preservesBiproducts

universe u

section Raise

variable {S : Type u} [CommRing S]

/-- A class read in the next universe. -/
def raiseClass (K : DerivedCategory (ModuleCat.{u} S)) (q : ℤ) :
    ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K) →ₗ[S]
      classModule ((raise S).obj K) q where
  toFun x := singleAlong (ModuleCat.uliftFunctor.{u + 1, u} S) (Y := ModuleCat.of S S)
    (𝟙 (freeOne S)) q ≫ (raise S).map x
  map_add' x y := by
    refine (congrArg _ (ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory.map_add).trans ?_
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r x := by
    have : (raise S).Linear S := inferInstanceAs
      ((ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory.Linear S)
    refine (congrArg _ ((raise S).map_smul r x)).trans ?_
    exact Linear.comp_smul _ _ _ _ _ _

theorem raiseClass_apply (K : DerivedCategory (ModuleCat.{u} S)) (q : ℤ)
    (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K) : raiseClass K q x =
      singleAlong (ModuleCat.uliftFunctor.{u + 1, u} S) (Y := ModuleCat.of S S)
        (𝟙 (freeOne S)) q ≫ (raise S).map x := by rfl

/-- Reading classes in the next universe preserves splittings. -/
theorem raiseClass_split {K : DerivedCategory (ModuleCat.{u} S)} {q q' : ℤ}
    {a : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of S S) ⟶ K}
    {b : (DerivedCategory.singleFunctor _ q').obj (ModuleCat.of S S) ⟶ K}
    (h : JointlyUniversal (fun _ => True) a b) :
    JointlyUniversal (fun _ => True) (X := (DerivedCategory.singleFunctor _ q).obj (freeOne S))
      (X' := (DerivedCategory.singleFunctor _ q').obj (freeOne S))
      (raiseClass K q a) (raiseClass K q' b) := by
  have hi : IsIso (X := freeOne S) (Y := (ModuleCat.uliftFunctor.{u + 1, u} S).obj (ModuleCat.of S S))
    (𝟙 (freeOne S)) := inferInstanceAs (IsIso (𝟙 (freeOne S)))
  have := singleAlong_isIso (ModuleCat.uliftFunctor.{u + 1, u} S) (Y := ModuleCat.of S S)
    (𝟙 (freeOne S))
  exact (h.map (ModuleCat.uliftFunctor.{u + 1, u} S).mapDerivedCategory).iso_comp _ _

/-- The endomorphisms of the free module are the scalars. -/
theorem freeOne_scalars : Function.Bijective fun r : S => r • 𝟙 (freeOne S) := by
  refine ⟨fun r r' h => ?_, fun f => ⟨(f.hom (freeGen S)).down, freeOne_ext ?_⟩⟩
  · have h' := congrArg (fun f => (f.hom (freeGen S)).down) h
    change r * 1 = r' * 1 at h'
    rwa [mul_one, mul_one] at h'
  · exact ULift.ext (mul_one _)

/-- In a split object, the class in degree two is a basis of the cohomology in degree two. -/
theorem class_basis {K : DerivedCategory (ModuleCat.{u + 1} S)} {a : classModule K 0}
    {b : classModule K 2} (h : JointlyUniversal (fun _ => True)
      (X := (DerivedCategory.singleFunctor _ 0).obj (freeOne S))
      (X' := (DerivedCategory.singleFunctor _ 2).obj (freeOne S)) a b) :
    Function.Bijective fun r : S => r • b :=
  h.basis (fun f => single_hom_zero (by norm_num) f) (single_scalars freeOne_scalars 2)

end Raise

section Scheme

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The quotient map `B → C = B/J` from the
completed base at `p`. -/
@[expose] def baseQuotient : B →+* Ā := Ideal.Quotient.mk (Prism.ideal (PrismCat.prism Q))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The ring map `Â → B → C = B/J`. -/
@[expose] def residueMap : Â →+* Ā := (baseQuotient N p J).comp (toCompletedBase J.prism p)

variable [Smooth f]

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The Hodge–Tate fibre `C ⊗ᴸ_B K_p(X)`. -/
@[expose] def hodgeTateFibre : DerivedCategory (ModuleCat.{u + 1} Ā) :=
  (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).functor.obj (KpB f N k p J)

/-- Classes of `C_A(X)` as classes of `K_p(X)` over the completed base. -/
private def classB (q : ℤ) : ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶
    DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) →ₛₗ[toCompletedBase J.prism p]
      classModule (KpB f N k p J) q :=
  (classExtend (toCompletedBase J.prism p) (KpB f N k p J) q).comp
    ((classMap (toKpB f N k p J) q).comp (raiseClass _ q))

/-- Classes of `K_p(X)` as classes of the Hodge–Tate fibre. -/
private def classC (q : ℤ) :
    classModule (KpB f N k p J) q →ₛₗ[baseQuotient N p J] classModule (hodgeTateFibre f N k p J) q :=
  (classExtend (baseQuotient N p J) (hodgeTateFibre f N k p J) q).comp
    (classMap ((totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction.unit.app (KpB f N k p J)) q)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduction `H^q(C_A(X)) → H^q(C ⊗ᴸ_B K_p(X))`,
on classes read as maps. It is semilinear for `Â → C`. -/
def reductionClass (q : ℤ) : ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶
    DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) →ₛₗ[residueMap N p J]
      classModule (hodgeTateFibre f N k p J) q :=
  have : RingHomCompTriple (toCompletedBase J.prism p) (baseQuotient N p J) (residueMap N p J) := ⟨rfl⟩
  (classC f N k p J q).comp (classB f N k p J q)

/-- Splittings of `C_A(X)` by classes give splittings of `K_p(X)` over the completed base. -/
private theorem classB_split {q q' : ℤ}
    {a : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)}
    {b : (DerivedCategory.singleFunctor _ q').obj (ModuleCat.of Â Â) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)}
    (h : JointlyUniversal (fun _ => True) a b) :
    JointlyUniversal (fun _ => True) (X := (DerivedCategory.singleFunctor _ q).obj (freeOne B))
      (X' := (DerivedCategory.singleFunctor _ q').obj (freeOne B))
      (classB f N k p J q a) (classB f N k p J q' b) := by
  let φ := toCompletedBase J.prism p
  let V := (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory
  have hr : V.ReflectsIsomorphisms :=
    CompleteRestrictScalarsEquivalence.reflectsIsomorphisms_mapDerivedCategory _
  have hB := classAlong_completion J.prism p (J.normalization.bounded p)
  have hK := toKpB_completion f N k p J
  have h₁ : JointlyUniversal (fun E : DerivedCategory (ModuleCat.{u + 1} Â) =>
      IsDerivedCompleteAt E (p.val : Â)) (V.map (classB f N k p J q a)) (V.map (classB f N k p J q' b)) :=
    (raiseClass_split h).transfer (𝟭 _) _ (τ := toKpB f N k p J) (s := classAlong φ q)
      (s' := classAlong φ q') (fun E hE => hK.1.bijective hE) (fun E hE => (hB q).1.bijective hE)
      (fun E hE => (hB q').1.bijective hE) (classExtend_spec φ _ q _) (classExtend_spec φ _ q' _)
  refine JointlyUniversal.of_map V h₁ hK.2 ?_ fun E E' e hE => complete_iso e.some hE
  exact complete_iso (V.mapBiprod _ _).symm (complete_biprod (hB q).2 (hB q').2)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduction carries a splitting of `C_A(X)` by
two classes to a splitting of the Hodge–Tate fibre. -/
theorem reductionClass_split {q q' : ℤ}
    {a : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)}
    {b : (DerivedCategory.singleFunctor _ q').obj (ModuleCat.of Â Â) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)}
    (h : JointlyUniversal (fun _ => True) a b) :
    JointlyUniversal (fun _ => True) (X := (DerivedCategory.singleFunctor _ q).obj (freeOne Ā))
      (X' := (DerivedCategory.singleFunctor _ q').obj (freeOne Ā))
      (reductionClass f N k p J q a) (reductionClass f N k p J q' b) :=
  (classB_split f N k p J h).transfer (ModuleCat.restrictScalars.{u + 1} (baseQuotient N p J)).mapDerivedCategory _
    (fun E _ => UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction _ E)
    (fun E _ => classAlong_universal (baseQuotient N p J) q E) (fun E _ => classAlong_universal (baseQuotient N p J) q' E)
    (classExtend_spec (baseQuotient N p J) _ q _) (classExtend_spec (baseQuotient N p J) _ q' _)

/-- The reduction of a class is determined by the two scalar extensions of which it is composed. -/
theorem reductionClass_spec (q : ℤ) (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶
      DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)) :
    ∃ z : classModule (KpB f N k p J) q,
      classAlong (toCompletedBase J.prism p) q ≫ (restrictBase J.prism p).map z =
        raiseClass _ q x ≫ toKpB f N k p J ∧
      classAlong (baseQuotient N p J) q ≫
        (ModuleCat.restrictScalars.{u + 1} (baseQuotient N p J)).mapDerivedCategory.map
          (reductionClass f N k p J q x) =
        z ≫ (totalDerivedExtensionScalars.{u, u, u + 1} (baseQuotient N p J)).adjunction.unit.app
          (KpB f N k p J) :=
  ⟨_, classExtend_spec (toCompletedBase J.prism p) (KpB f N k p J) q _,
    classExtend_spec (baseQuotient N p J) (hodgeTateFibre f N k p J) q _⟩

end Scheme

section Line

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "Q" => ObjectProperty.FullSubcategory.obj
  (completedBP p (JointCompletion.normalization J))
local notation "Ā" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The Hodge–Tate fibre of the projective line. -/
@[expose] def lineFibre : DerivedCategory (ModuleCat.{u + 1} Ā) :=
  have := projectiveLine_smooth (A ⧸ G.I)
  hodgeTateFibre (projectiveLineMap (A ⧸ G.I)) N k p J

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The reduction `A{-1} → H²(C ⊗ᴸ_B K_p(ℙ¹))`. -/
def inverseTateReduction : inverseTateLine N k →ₛₗ[residueMap N p J]
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Ā) 2).obj (lineFibre N k p J) where
  toFun x :=
    have := projectiveLine_smooth (A ⧸ G.I)
    classEquiv (lineFibre N k p J) 2
      (reductionClass (projectiveLineMap (A ⧸ G.I)) N k p J 2 (inverseTateClass N k x))
  map_add' x y := by
    have := projectiveLine_smooth (A ⧸ G.I)
    refine (congrArg _ ((congrArg _ (map_add _ x y)).trans (map_add _ _ _))).trans ?_
    exact map_add (classEquiv (lineFibre N k p J) 2) _ _
  map_smul' r x := by
    have := projectiveLine_smooth (A ⧸ G.I)
    refine (congrArg _ ((congrArg _ (map_smul _ r x)).trans (map_smulₛₗ _ _ _))).trans ?_
    exact map_smul (classEquiv (lineFibre N k p J) 2) _ _

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. A generator of `A{-1}` reduces to a generator of
the cohomology of the Hodge–Tate fibre in degree two. -/
theorem exists_reduction_generator (hc : G.IsICrystalline) : ∃ x : inverseTateLine N k,
    (Function.Bijective fun r : Â => r • x) ∧
      Function.Bijective fun c : Ā => c • inverseTateReduction N k p J x := by
  have := projectiveLine_smooth (A ⧸ G.I)
  obtain ⟨x, hx, h⟩ := exists_split_generator N k hc
  refine ⟨x, hx, ?_⟩
  have h₁ := class_basis (reductionClass_split (projectiveLineMap (A ⧸ G.I)) N k p J h)
  refine cast (congrArg Function.Bijective (funext fun c => ?_))
    ((classEquiv (lineFibre N k p J) 2).bijective.comp h₁)
  exact map_smul (classEquiv (lineFibre N k p J) 2) c _

/-- The reduction in weight `-1` is the reduction of classes in degree two. -/
theorem inverseTateReduction_apply (x : inverseTateLine N k) :
    have := projectiveLine_smooth (A ⧸ G.I)
    inverseTateReduction N k p J x = classEquiv (lineFibre N k p J) 2
      (reductionClass (projectiveLineMap (A ⧸ G.I)) N k p J 2 (inverseTateClass N k x)) := by rfl

end Line

end Masullo.ADIV.TateTwist
