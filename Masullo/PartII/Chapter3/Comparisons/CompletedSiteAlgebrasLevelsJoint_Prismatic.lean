module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Alpha
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Etale
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_RestrictionAlgebra
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_NaturalStrings

/-!
# Geometric pullback on the derived prismatic algebra

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Compose the points of all prism tests
with the given map. The change of label from a test to the whole scheme induces a
homotopy of algebra maps. This gives functoriality in the homotopy category and
agreement with restriction for étale maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open PrimewiseComparisonUncompleted CompletedEtaleComparison
attribute [local instance] HasDerivedCategory.standard uliftCategory SmoothOver.smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Sm" => SmoothOver (Spec (CommRingCat.of (A ⧸ AllOrders.Prism.I G)))
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "P(" X ")" => prismaticModel (SmoothOver.structureMap X) N p J
local notation "PA(" X ")" => HomotopyCategory.mk (prismaticAlgebra (SmoothOver.structureMap X) N p J)
local notation "T(" X ")" => formerSectionsToTotal
  (JointCompletion.structureMap J (SmoothOver.structureMap X)) (JointCompletion.normalization J) p
local notation "E(" X ")" => PrismTest.rings
  (JointCompletion.structureMap J (SmoothOver.structureMap X)) (JointCompletion.normalization J) p
local notation "push(" g ")" => pushTests N p J (SmoothOver.map g) (SmoothOver.map_structureMap g)
local notation "pull(" g ")" => pullTests N p J (SmoothOver.map g) (SmoothOver.map_structureMap g)

variable {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback on the prismatic algebra
represented by evaluation on the composed points. -/
def prismPull (g : Y ⟶ X) : PA(X) ⟶ PA(Y) :=
  (Model.represents_exists P(X) P(Y) pull(g) (tests_small Y.structureMap N p J)).choose

/-- The representing map on cosimplicial algebras is the restriction on prism tests. -/
theorem prismPull_represents (g : Y ⟶ X) :
    Model.Represents P(X) P(Y) pull(g) (prismPull N p J g) :=
  (Model.represents_exists _ _ _ (tests_small Y.structureMap N p J)).choose_spec

private theorem monoHom {C : Type*} [Category* C] {S T : C} (e : S ≅ T) : Mono e.hom :=
  inferInstance

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Forgetting the algebra structure
gives the geometric pullback along the map of Adams twists. -/
theorem prismPull_underlying (g : Y ⟶ X) :
    (raise B).map ((algebraToDerived Bc).map (prismPull N p J g)) ≫
        (prismaticAlgebraUnderlying Y.structureMap N p J).hom =
      (prismaticAlgebraUnderlying X.structureMap N p J).hom ≫ prismaticPullback N p J g := by
  have := monoHom T(Y)
  apply (cancel_mono (T(Y)).hom).mp
  have h := (prismPull_represents N p J g).underlying
  erw [Category.assoc, prismaticAlgebraUnderlying_total, h, Category.assoc,
    ← formerSections_push N p J (SmoothOver.map g) (SmoothOver.map_structureMap g),
    ← Category.assoc, prismaticAlgebraUnderlying_total]
  rfl

section Labels

private theorem quotient_identity {R : Type} [CommRing R] {H : GlobalPrism R} {q : Nat.Primes}
    (S : CommAlgCat.{0} (CompletedBase H q)) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (𝟙 S : S ⟶ S).hom.toRingHom
      (residueIdeal_le_comap q (𝟙 S) n))) = 𝟙 _ := by
  rw [PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id]

private def identityLabel (X : Sm) : push(𝟙 X) ⟶ 𝟭 _ where
  app S :=
    { space := MorphismProperty.Over.homMk S.space.hom (Category.comp_id _)
      ring := 𝟙 _
      delta := fun _ => rfl
      point := fun n => by
        refine (congrArg (S.point n ≫ ·) (Category.comp_id S.space.hom).symm).trans ?_
        exact (Category.id_comp _).symm.trans
          (congrArg (· ≫ _) (quotient_identity S.ring n).symm) }
  naturality S T t := by
    apply PrismTest.Hom.ext
    · apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id T.space.hom).trans t.space.w.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

private def compositeLabel (g : Z ⟶ Y) (h : Y ⟶ X) :
    push(g ≫ h) ⟶ push(g) ⋙ push(h) where
  app S :=
    { space := 𝟙 _
      ring := 𝟙 _
      delta := fun _ => rfl
      point := fun n => by
        have e : ((S.point n ≫ S.space.hom ≫ SmoothOver.map g) ≫ 𝟙 Y.scheme ≫
            SmoothOver.map h) ≫ 𝟙 X.scheme =
            S.point n ≫ S.space.hom ≫ SmoothOver.map g ≫ SmoothOver.map h := by
          rw [Category.comp_id, Category.id_comp, Category.assoc, Category.assoc]
        exact e.trans ((Category.id_comp _).symm.trans
          (congrArg (· ≫ _) (quotient_identity S.ring n).symm)) }
  naturality _ _ _ := PrismTest.Hom.ext rfl ((Category.comp_id _).trans (Category.id_comp _).symm)

private def etaleLabel (X : Sm) {U : Scheme.{0}} (π : U ⟶ X.scheme) [Etale π] :
    push(etaleMap X π) ⟶ includeTests π X.structureMap N p J where
  app S :=
    { space := MorphismProperty.Over.homMk (S.space.hom ≫ π) (Category.comp_id _)
      ring := 𝟙 _
      delta := fun _ => rfl
      point := fun n => (Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (quotient_identity S.ring n).symm) }
  naturality S T t := by
    apply PrismTest.Hom.ext
    · apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id _).trans
        ((congrArg (· ≫ π) t.space.w.symm).trans (Category.assoc _ _ _))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem representsId {R : Type} [CommRing R] {D : CosimplicialObject (CommAlgCat.{1} R)}
    (M : Model D) : Model.Represents M M (𝟙 _) (𝟙 _) := by
  refine ⟨M, 𝟙 _, 𝟙 _, ?_, ?_, Category.id_comp _⟩
  · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]

end Labels

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullback along the identity acts
as the identity in the homotopy category of derived commutative algebras. -/
theorem prismPull_id (X : Sm) : prismPull N p J (𝟙 X) = 𝟙 _ := by
  obtain ⟨H, hn, h₀, h₁⟩ := NaturalStrings.homotopy E(X) (identityLabel N p J X)
    pull(𝟙 X) (𝟙 _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact (prismPull_represents N p J (𝟙 X)).homotopy (representsId P(X))
    (tests_small X.structureMap N p J) H hn h₀ h₁

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Composition on the prismatic algebra. -/
theorem prismPull_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    prismPull N p J (g ≫ h) = prismPull N p J h ≫ prismPull N p J g := by
  obtain ⟨H, hn, h₀, h₁⟩ := NaturalStrings.homotopy E(X) (compositeLabel N p J g h)
    pull(g ≫ h) (pull(h) ≫ pull(g)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hc := tests_small Z.structureMap N p J
  exact (prismPull_represents N p J (g ≫ h)).homotopy
    ((prismPull_represents N p J h).comp (prismPull_represents N p J g) hc) hc H hn h₀ h₁

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. For étale maps the pullback agrees
with the algebra map defined by restriction of the labels of the tests. -/
theorem prismPull_etale (X : Sm) {U : Scheme.{0}} (π : U ⟶ X.scheme) [Etale π] :
    prismPull N p J (etaleMap X π) = prismaticAlgebraRestriction π X.structureMap N p J := by
  obtain ⟨H, hn, h₀, h₁⟩ := NaturalStrings.homotopy E(X) (etaleLabel N p J X π)
    pull(etaleMap X π) (restrictTests π X.structureMap N p J) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact (prismPull_represents N p J (etaleMap X π)).homotopy
    (prismaticAlgebraRestriction_represents π X.structureMap N p J)
    (tests_small (π ≫ X.structureMap) N p J) H hn h₀ h₁

end Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint
