module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevels
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsJoint_Prismatic

/-!
# The two comparisons in the homotopy category of derived commutative algebras

Paper: Complete Theorem II.3.7.1.4, pp. 205–206.
Use the geometric functor on prism tests and transport its pullbacks back through the
specified equivalences. This defines pullbacks on the given algebra objects for both
ideals. The comparison with the independently specified maps of complexes is made in
`CompletedSiteAlgebrasLevelsJoint`.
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

open PrimewiseComparisonUncompleted.FactorialProduct

section Transport

variable {C D : Type*} [Category* C] [Category* D]

/-- Transport a functor to specified objects by pointwise isomorphisms. -/
@[expose] def alongIso (F : C ⥤ D) (S : C → D) (a : ∀ X, S X ⟶ F.obj X)
    (ha : ∀ X, IsIso (a X)) : C ⥤ D where
  obj := S
  map {X Y} g := haveI := ha Y
                 a X ≫ F.map g ≫ inv (a Y)
  map_id X := by
    have := ha X
    rw [F.map_id, Category.id_comp, IsIso.hom_inv_id]
  map_comp {X Y Z} g h := by
    have := ha Y
    have := ha Z
    simp only [F.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]

private theorem alongSquare (F : C ⥤ D) (S : C → D) (a : ∀ X, S X ⟶ F.obj X)
    (ha : ∀ X, IsIso (a X)) {X Y : C} (g : X ⟶ Y) :
    a X ≫ F.map g = (alongIso F S a ha).map g ≫ a Y := by
  have := ha Y
  simp only [alongIso, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem triangle {X Y Z U V W : C} {b : X ⟶ Z} {d : Y ⟶ Z}
    {e : X ⟶ Y} {f : U ⟶ V} {m : U ⟶ W} {n : V ⟶ W}
    {r : X ⟶ U} {s : Y ⟶ V} {t : Z ⟶ W} (hn : IsIso n)
    (h : e ≫ d = b) (k : f ≫ n = m) (l : b ≫ t = r ≫ m)
    (q : d ≫ t = s ≫ n) : e ≫ s = r ≫ f := by
  rw [← cancel_mono n, Category.assoc, ← q, ← Category.assoc, h, l, Category.assoc, k]

private theorem fourSides {S T S₁ T₁ U V U₁ V₁ : C}
    {a : S ⟶ T} {b : S₁ ⟶ T₁} {c : U ⟶ V} {d : U₁ ⟶ V₁}
    {r : S ⟶ U} {t : S₁ ⟶ U₁} {s : T ⟶ V} {v : T₁ ⟶ V₁}
    {i : S ⟶ S₁} {j : T ⟶ T₁} {l : U ⟶ U₁} {m : V ⟶ V₁}
    (hd : IsIso d) (h : a ≫ s = r ≫ c) (k : b ≫ v = t ≫ d)
    (x : a ≫ j = i ≫ b) (y : c ≫ m = l ≫ d) (z : j ≫ v = s ≫ m) :
    i ≫ t = r ≫ l := by
  rw [← cancel_mono d, Category.assoc, ← k, ← Category.assoc, ← x, Category.assoc, z,
    ← Category.assoc, h, Category.assoc, y, Category.assoc]

end Transport

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Sm" => SmoothOver (Spec (CommRingCat.of (A ⧸ AllOrders.Prism.I G)))
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "a(" X ")" => homMk (firstArrow (SmoothOver.structureMap X) N k p J)
local notation "b(" X ")" => homMk (secondArrow (SmoothOver.structureMap X) N k p J)
local notation "c(" X ")" => homMk (firstCartierArrow (SmoothOver.structureMap X) N k p J)
local notation "d(" X ")" => homMk (secondCartierArrow (SmoothOver.structureMap X) N k p J)
local notation "χs(" X ")" => homMk (siteAlgebraChange (SmoothOver.structureMap X) N k p J)
local notation "χe(" X ")" => homMk (etaleAlgebraChange (SmoothOver.structureMap X) N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The geometric functor on derived
prismatic algebras in the homotopy category. -/
@[expose] def prismFunctor : Smᵒᵖ ⥤ (TotalLoc.derivedAlgebras Bc).obj.HomotopyCategory where
  obj X := HomotopyCategory.mk (prismaticAlgebra X.unop.structureMap N p J)
  map g := prismPull N p J g.unop
  map_id X := prismPull_id N p J X.unop
  map_comp g h := prismPull_comp N p J h.unop g.unop

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullbacks on the completed étale
algebras transported through the second comparison. -/
@[expose] def etaleFunctor : Smᵒᵖ ⥤ (TotalLoc.derivedAlgebras Bc).obj.HomotopyCategory :=
  alongIso (prismFunctor N p J) (fun X => HomotopyCategory.mk (etaleAlgebra X.unop.structureMap N k p J))
    (fun X => b(X.unop)) (fun X => secondArrow_isIso X.unop.structureMap N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullbacks on the completed factorial
algebras transported through the first comparison. -/
@[expose] def factorialFunctor : Smᵒᵖ ⥤ (TotalLoc.derivedAlgebras Bc).obj.HomotopyCategory :=
  alongIso (etaleFunctor N k p J) (fun X => HomotopyCategory.mk (KpSiteAlgebra X.unop.structureMap N k p J))
    (fun X => a(X.unop)) (fun X => firstArrow_isIso X.unop.structureMap N k p J)

/-- The first Cartier arrow is invertible in the homotopy category. -/
theorem firstCartierIso (X : Sm) : IsIso c(X) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (firstCartierArrow_isEquivalence X.structureMap N k p J).isIso_homotopyCategoryHomMk

/-- The second Cartier arrow is invertible in the homotopy category. -/
theorem secondCartierIso (X : Sm) : IsIso d(X) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (secondCartierArrow_isEquivalence X.structureMap N k p J).isIso_homotopyCategoryHomMk

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullbacks on the étale algebras
for the Cartier ideal, using the same prismatic functor. -/
@[expose] def etaleCartierFunctor : Smᵒᵖ ⥤ (TotalLoc.derivedAlgebras Bc).obj.HomotopyCategory :=
  alongIso (prismFunctor N p J) (fun X => HomotopyCategory.mk (etaleCartierAlgebra X.unop.structureMap N k p J))
    (fun X => d(X.unop)) (fun X => secondCartierIso N k p J X.unop)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Pullbacks on the factorial algebras
for the Cartier ideal. -/
@[expose] def factorialCartierFunctor : Smᵒᵖ ⥤ (TotalLoc.derivedAlgebras Bc).obj.HomotopyCategory :=
  alongIso (etaleCartierFunctor N k p J)
    (fun X => HomotopyCategory.mk (siteCartierAlgebra X.unop.structureMap N k p J))
    (fun X => c(X.unop)) (fun X => firstCartierIso N k p J X.unop)

local notation "sf(" g ")" => CategoryTheory.Functor.map (factorialFunctor N k p J) (Quiver.Hom.op g)
local notation "ef(" g ")" => CategoryTheory.Functor.map (etaleFunctor N k p J) (Quiver.Hom.op g)
local notation "sc(" g ")" => CategoryTheory.Functor.map (factorialCartierFunctor N k p J)
  (Quiver.Hom.op g)
local notation "ec(" g ")" => CategoryTheory.Functor.map (etaleCartierFunctor N k p J)
  (Quiver.Hom.op g)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. First square of algebra maps. -/
theorem firstArrow_natural (g : Y ⟶ X) : a(X) ≫ ef(g) = sf(g) ≫ a(Y) :=
  alongSquare (etaleFunctor N k p J) (fun W => HomotopyCategory.mk (KpSiteAlgebra W.unop.structureMap N k p J))
    (fun W => a(W.unop)) (fun W => firstArrow_isIso W.unop.structureMap N k p J) g.op

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Second square of algebra maps. -/
theorem secondArrow_natural (g : Y ⟶ X) : b(X) ≫ prismPull N p J g = ef(g) ≫ b(Y) :=
  alongSquare (prismFunctor N p J) (fun W => HomotopyCategory.mk (etaleAlgebra W.unop.structureMap N k p J))
    (fun W => b(W.unop)) (fun W => secondArrow_isIso W.unop.structureMap N k p J) g.op

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. First Cartier square of algebra maps. -/
theorem firstCartierArrow_natural (g : Y ⟶ X) : c(X) ≫ ec(g) = sc(g) ≫ c(Y) :=
  alongSquare (etaleCartierFunctor N k p J)
    (fun W => HomotopyCategory.mk (siteCartierAlgebra W.unop.structureMap N k p J))
    (fun W => c(W.unop)) (fun W => firstCartierIso N k p J W.unop) g.op

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Second Cartier square of algebra maps. -/
theorem secondCartierArrow_natural (g : Y ⟶ X) : d(X) ≫ prismPull N p J g = ec(g) ≫ d(Y) :=
  alongSquare (prismFunctor N p J) (fun W => HomotopyCategory.mk (etaleCartierAlgebra W.unop.structureMap N k p J))
    (fun W => d(W.unop)) (fun W => secondCartierIso N k p J W.unop) g.op

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The two canonical changes of ideal
are natural in the homotopy category of derived algebras. -/
theorem algebraChange_natural (g : Y ⟶ X) :
    χs(X) ≫ sc(g) = sf(g) ≫ χs(Y) ∧ χe(X) ≫ ec(g) = ef(g) ≫ χe(Y) := by
  have t := triangle (secondCartierIso N k p J Y)
    (secondArrow_change X.structureMap N k p J) (secondArrow_change Y.structureMap N k p J)
    (secondArrow_natural N k p J g) (secondCartierArrow_natural N k p J g)
  exact ⟨fourSides (firstCartierIso N k p J Y) (firstArrow_natural N k p J g)
    (firstCartierArrow_natural N k p J g) (firstArrow_change X.structureMap N k p J)
    (firstArrow_change Y.structureMap N k p J) t, t⟩

end Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint
