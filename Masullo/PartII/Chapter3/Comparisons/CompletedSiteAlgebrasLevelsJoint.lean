module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsJoint_Etale
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsJoint_Squares

/-!
# One pair of natural multiplicative comparisons for both completions

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10).

The functors on the completed factorial and étale algebras are defined by transport from
the prismatic algebra. We prove that after forgetting multiplication, restricting scalars
and using the affine normalizations, their maps are precisely the pullbacks given by smooth
tests and by the big étale hypersheaf. Thus the two squares in the homotopy category of
derived commutative algebras lift the two independently computed squares in the derived
category. This construction does not assert higher coherence of those squares.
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

open PrimewiseComparisonUncompleted.FactorialProduct ViaLevels UncompletedSiteCompletion

section Forget

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]

private theorem mapSquare (F : C ⥤ D) {S T U V : C} {a : S ⟶ T} {b : U ⟶ V}
    {r : S ⟶ U} {s : T ⟶ V} (h : a ≫ s = r ≫ b) :
    F.map a ≫ F.map s = F.map r ≫ F.map b := by
  rw [← F.map_comp, h, F.map_comp]

private theorem recover (F : C ⥤ D) {S T U V : C} {a : S ⟶ T} {b : U ⟶ V}
    {r : S ⟶ U} {s : T ⟶ V} {W X Y Z : D} {i : F.obj S ⟶ W} {j : F.obj T ⟶ X}
    {l : F.obj U ⟶ Y} {m : F.obj V ⟶ Z} {e : W ⟶ X} (d : Y ≅ Z) {u : W ⟶ Y} {v : X ⟶ Z}
    (h : a ≫ s = r ≫ b) (ha : F.map a ≫ j = i ≫ e) (hb : F.map b ≫ m = l ≫ d.hom)
    (hs : F.map s ≫ m = j ≫ v) (he : e ≫ v = u ≫ d.hom) :
    F.map r ≫ l = i ≫ u := by
  rw [← cancel_mono d.hom, Category.assoc, ← hb, ← Category.assoc, ← mapSquare F h,
    Category.assoc, hs, ← Category.assoc, ha, Category.assoc, he, Category.assoc]

private theorem recoverMapped (F : C ⥤ D) (R : H ⥤ D) {S T U V : C}
    {a : S ⟶ T} {b : U ⟶ V} {r : S ⟶ U} {s : T ⟶ V} {W X Y Z : H}
    {i : F.obj S ⟶ R.obj W} {j : F.obj T ⟶ R.obj X} {l : F.obj U ⟶ R.obj Y}
    {m : F.obj V ⟶ R.obj Z} {e : W ⟶ X} (d : Y ≅ Z) {u : W ⟶ Y} {v : X ⟶ Z}
    (h : a ≫ s = r ≫ b) (ha : F.map a ≫ j = i ≫ R.map e)
    (hb : F.map b ≫ m = l ≫ R.map d.hom) (hs : F.map s ≫ m = j ≫ R.map v)
    (he : e ≫ v = u ≫ d.hom) : F.map r ≫ l = i ≫ R.map u :=
  recover F (R.mapIso d) h ha hb hs (mapSquare R he)

end Forget

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Sm" => SmoothOver (Spec (CommRingCat.of (A ⧸ AllOrders.Prism.I G)))
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "sf(" g ")" => CategoryTheory.Functor.map (factorialFunctor N k p J) (Quiver.Hom.op g)
local notation "ef(" g ")" => CategoryTheory.Functor.map (etaleFunctor N k p J) (Quiver.Hom.op g)
local notation "sc(" g ")" => CategoryTheory.Functor.map (factorialCartierFunctor N k p J)
  (Quiver.Hom.op g)
local notation "ec(" g ")" => CategoryTheory.Functor.map (etaleCartierFunctor N k p J)
  (Quiver.Hom.op g)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "F" => ((algebraToDerived Bc ⋙ raise B) ⋙ Rs) ⋙ V

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullback on étale algebras
induces the completed pullback of the big étale hypersheaf under the affine normalization. -/
theorem etaleFunctor_underlying (g : Y ⟶ X) :
    (F).map ef(g) ≫ (levelsUnderlying Y.structureMap N k p J).hom =
      (levelsUnderlying X.structureMap N k p J).hom ≫ (raise A).map (etalePullbackAt N k p g) :=
  recover (F) (levelsEtaleComparison Y.structureMap N k p J)
    (secondArrow_natural N k p J g)
    (secondArrow_viaLevels X.structureMap N k p J) (secondArrow_viaLevels Y.structureMap N k p J)
    (mapSquare (V) (mapSquare (Rs) (prismPull_underlying N p J g)))
    (levelsEtaleComparison_natural N k p J g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullback on factorial algebras
induces the pullback computed by composition of smooth tests. -/
theorem factorialFunctor_underlying (g : Y ⟶ X) :
    (F).map sf(g) ≫ (siteAlgebraUnderlying Y.structureMap N k p J).hom =
      (siteAlgebraUnderlying X.structureMap N k p J).hom ≫ (raise A).map (directPullbackAt N k p g) :=
  recoverMapped (F) (raise A) (levelsIso Y.structureMap N k p) (firstArrow_natural N k p J g)
    (firstArrow_viaLevels X.structureMap N k p J) (firstArrow_viaLevels Y.structureMap N k p J)
    (etaleFunctor_underlying N k p J g) (levelsIso_natural N k p g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The same identification of étale
pullbacks for the affine normalization at the Cartier ideal. -/
theorem etaleCartierFunctor_underlying (g : Y ⟶ X) :
    (F).map ec(g) ≫ (levelsCartierUnderlying Y.structureMap N k p J).hom =
      (levelsCartierUnderlying X.structureMap N k p J).hom ≫
        (raise A).map (etalePullbackAtCartier N k p g) :=
  recover (F) (levelsEtaleComparisonCartier Y.structureMap N k p J)
    (secondCartierArrow_natural N k p J g)
    (secondCartierArrow_viaLevels X.structureMap N k p J)
    (secondCartierArrow_viaLevels Y.structureMap N k p J)
    (mapSquare (V) (mapSquare (Rs) (prismPull_underlying N p J g)))
    (levelsEtaleComparisonCartier_natural N k p J g)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The same identification of factorial
pullbacks for the Cartier ideal. -/
theorem factorialCartierFunctor_underlying (g : Y ⟶ X) :
    (F).map sc(g) ≫ (siteCartierUnderlying Y.structureMap N k p J).hom =
      (siteCartierUnderlying X.structureMap N k p J).hom ≫
        (raise A).map (directPullbackAtCartier N k p g) :=
  recoverMapped (F) (raise A) (levelsCartierIso Y.structureMap N k p)
    (firstCartierArrow_natural N k p J g)
    (firstCartierArrow_viaLevels X.structureMap N k p J)
    (firstCartierArrow_viaLevels Y.structureMap N k p J)
    (etaleCartierFunctor_underlying N k p J g) (levelsCartierIso_natural N k p g)

section Family

private def assemble {C D : Type*} [Category* C] [Category* D] (P Q : C ⥤ D)
    (a : ∀ W, P.obj W ⟶ Q.obj W) (ha : ∀ W, IsIso (a W))
    (h : ∀ {W Z} (g : W ⟶ Z), a W ≫ Q.map g = P.map g ≫ a Z) : P ≅ Q :=
  NatIso.ofComponents (fun W => haveI := ha W; asIso (a W)) (fun g => (h g).symm)

local notation "S" => factorialFunctor N k p J
local notation "E" => etaleFunctor N k p J
local notation "P" => prismFunctor N p J
local notation "SJ" => factorialCartierFunctor N k p J
local notation "EJ" => etaleCartierFunctor N k p J
local notation "a(" X ")" => homMk (firstArrow (SmoothOver.structureMap X) N k p J)
local notation "b(" X ")" => homMk (secondArrow (SmoothOver.structureMap X) N k p J)
local notation "c(" X ")" => homMk (firstCartierArrow (SmoothOver.structureMap X) N k p J)
local notation "d(" X ")" => homMk (secondCartierArrow (SmoothOver.structureMap X) N k p J)
local notation "χs(" X ")" => homMk (siteAlgebraChange (SmoothOver.structureMap X) N k p J)
local notation "χe(" X ")" => homMk (etaleAlgebraChange (SmoothOver.structureMap X) N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10).
One commutative diagram of natural isomorphisms in the homotopy category of
derived commutative algebras over the completed base. Its components are the
four specified comparison arrows and the two canonical changes of ideal. -/
theorem jointFamily :
    ∃ (a : S ≅ E) (b : E ≅ P) (c : SJ ≅ EJ) (d : EJ ≅ P) (i : S ≅ SJ) (j : E ≅ EJ),
      a ≪≫ j = i ≪≫ c ∧ j ≪≫ d = b ∧
      ∀ X : Sm, a.hom.app (op X) = a(X) ∧ b.hom.app (op X) = b(X) ∧
        c.hom.app (op X) = c(X) ∧ d.hom.app (op X) = d(X) ∧
        i.hom.app (op X) = χs(X) ∧ j.hom.app (op X) = χe(X) := by
  refine ⟨assemble S E (fun W => a(W.unop)) (fun W => firstArrow_isIso W.unop.structureMap N k p J)
      (fun g => firstArrow_natural N k p J g.unop),
    assemble E P (fun W => b(W.unop)) (fun W => secondArrow_isIso W.unop.structureMap N k p J)
      (fun g => secondArrow_natural N k p J g.unop),
    assemble SJ EJ (fun W => c(W.unop)) (fun W => firstCartierIso N k p J W.unop)
      (fun g => firstCartierArrow_natural N k p J g.unop),
    assemble EJ P (fun W => d(W.unop)) (fun W => secondCartierIso N k p J W.unop)
      (fun g => secondCartierArrow_natural N k p J g.unop),
    assemble S SJ (fun W => χs(W.unop)) (fun W => siteAlgebraChange_isIso W.unop.structureMap N k p J)
      (fun g => (algebraChange_natural N k p J g.unop).1),
    assemble E EJ (fun W => χe(W.unop)) (fun W => etaleAlgebraChange_isIso W.unop.structureMap N k p J)
      (fun g => (algebraChange_natural N k p J g.unop).2),
    ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact Iso.ext (NatTrans.ext (funext fun W => firstArrow_change W.unop.structureMap N k p J))
  · exact Iso.ext (NatTrans.ext (funext fun W => secondArrow_change W.unop.structureMap N k p J))

open EtaleNorm Masullo.PartII.Chapter3.EtaleRestriction

variable (X)
local notation "f" => SmoothOver.structureMap X
local notation "uS" => siteAlgebraUnderlying f N k p J
local notation "uE" => levelsUnderlying f N k p J
local notation "uSJ" => siteCartierUnderlying f N k p J
local notation "uEJ" => levelsCartierUnderlying f N k p J
local notation "uP" => CategoryTheory.Functor.map V
  (CategoryTheory.Functor.map Rs (Iso.hom (prismaticAlgebraUnderlying f N p J)))
local notation "χ(" M ")" => NatTrans.app (Iso.hom (completeAtChange G p)) M

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The components of `jointFamily`
have the affine normalizations of `ViaLevels.arrows_viaLevels` and
`ViaLevels.cartierArrows_viaLevels`. We retain both specific witnesses here so the
formulas for the pullbacks and for the change of ideal use the same identifications. -/
theorem jointNormalization :
    (affineToCompletion f N k p ≫ (uE).inv ≫
      (V).map ((Rs).map (modelUnderlying (etaleSiteModel f N k p J)).hom) =
        affineToAlgebra f N k p J) ∧
    (affineToCartierCompletion f N k p ≫ (uEJ).inv ≫
      (V).map ((Rs).map (modelUnderlying (etaleCartierModel f N k p J)).hom) =
        affineToCartierAlgebra f N k p J) ∧
    (F).map a(X) ≫ (uE).hom = (uS).hom ≫ (raise A).map (levelsIso f N k p).hom ∧
    (F).map b(X) ≫ uP = (uE).hom ≫ (levelsEtaleComparison f N k p J).hom ∧
    (F).map c(X) ≫ (uEJ).hom = (uSJ).hom ≫ (raise A).map (levelsCartierIso f N k p).hom ∧
    (F).map d(X) ≫ uP = (uEJ).hom ≫ (levelsEtaleComparisonCartier f N k p J).hom ∧
    (F).map χs(X) ≫ (uSJ).hom = (uS).hom ≫ (raise A).map χ(siteCohomology f N k) ∧
    (F).map χe(X) ≫ (uEJ).hom = (uE).hom ≫ (raise A).map χ(etaleCohomology f N k) :=
  ⟨levelsUnderlying_affine f N k p J, levelsCartierUnderlying_affine f N k p J,
    firstArrow_viaLevels f N k p J, secondArrow_viaLevels f N k p J,
    firstCartierArrow_viaLevels f N k p J, secondCartierArrow_viaLevels f N k p J,
    siteAlgebraChange_underlying f N k p J, etaleAlgebraChange_viaLevels f N k p J⟩

end Family

end Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint
