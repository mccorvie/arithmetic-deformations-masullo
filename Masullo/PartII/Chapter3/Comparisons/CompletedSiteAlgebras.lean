module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Identification
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Algebra

/-!
# The commutative algebras of the two completed sites

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The completed factorial
site and the completed étale site each have a derived commutative algebra over `B`, built from the
rings of that site on the diagram of charts. The maps of rings from the factorial site to the étale
site give an equivalence of these algebras. Over the original base its underlying map is the derived
`(p, I)`-completion of `C_A^fac(X) → C_A^et(X)`.

Scope: this is the first arrow of (II.3.7.1.10). The étale algebra is not obtained by transport of
a product along the comparison. The second arrow and the completions at `(p, J_p)` are not treated.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  [Smooth f]

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "TC" => total B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "V" => restrictAdicRaised G
local notation "FS" => siteAlgebra f N k p J
local notation "FE" => etaleSiteAlgebra f N k p J
local notation "first" => firstCochains f N k p J
local notation "under" => algebraToDerived Bc
local notation "SM" => siteModel f N k p J
local notation "SA" => KpSiteAlgebra f N k p J
local notation "Cf" => siteCohomology f N k
local notation "Ce" => etaleCohomology f N k

/-- The étale algebra has small cohomology. -/
theorem etale_small : HasSmallCohomology ((TC).obj FE) :=
  .of_iso (firstIso f N k p J) (site_small f N k p J)

/-- A small subalgebra of the cosimplicial algebra of the étale site. -/
def etaleSiteModel : Model FE := (model_nonempty (etale_small f N k p J)).some

local notation "EM" => etaleSiteModel f N k p J

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The derived commutative algebra over `B` of
the completed étale site, built from the étale rings on the diagram of charts. -/
@[expose] def etaleAlgebra : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ := derivedAlgebra (EM).alg

local notation "EA" => etaleAlgebra f N k p J

/-- The étale algebra is the limit of its cosimplicial diagram of algebras. -/
theorem etaleAlgebra_isLimit :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (EM).alg ∧ IsLimitCone c ∧ apex c = EA :=
  derivedAlgebra_isLimit _

/-- Over the original base, the complex underlying the algebra of the factorial site is the
completion of `C_A^fac(X)`. -/
@[expose] def siteAlgebraUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk SA)))) ≅
      (raise A).obj ((completeAtPrime G p).obj Cf) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying SM)) ≪≫ (siteAlgebraIso f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Over the original base, the complex underlying
the algebra of the étale site is the completion of `C_A^et(X)`. -/
@[expose] def etaleAlgebraUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EA)))) ≅
      (raise A).obj ((completeAtPrime G p).obj Ce) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying EM)) ≪≫ (etaleAlgebraIso f N k p J).symm

private theorem unit_inverse {C : Type*} [Category* C] {W X₁ Y₁ Z₁ : C} {u : W ⟶ Z₁} {v : W ⟶ Y₁}
    {m : X₁ ≅ Y₁} {i : Z₁ ≅ Y₁} (h : u ≫ i.hom = v) :
    u ≫ (m ≪≫ i.symm).inv ≫ m.hom = v := by
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id, h]

/-- On the cohomology of the factorial site, the identification of its algebra is the completion
unit followed by completion of the rings on strings of charts. -/
theorem siteAlgebraUnderlying_unit :
    (raise A).map ((primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj Cf)) ≫
        (siteAlgebraUnderlying f N k p J).inv ≫ (V).map ((Rs).map (modelUnderlying SM).hom) =
      fromSite f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying SM)))
    (siteAlgebraIso_unit f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. On the cohomology of the factorial site, the
identification of the étale algebra is `C_A^fac(X) → C_A^et(X)` and the completion unit, followed by
the strings of completed étale rings. -/
theorem etaleAlgebraUnderlying_unit :
    (raise A).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫
          (primeCompletionUnitO G p).app (DerivedCategory.Plus.ι.obj Ce)) ≫
        (etaleAlgebraUnderlying f N k p J).inv ≫ (V).map ((Rs).map (modelUnderlying EM).hom) =
      etaleFromSite f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying EM)))
    (etaleAlgebraIso_unit f N k p J)

/-- The identification of the factorial algebra with the completion over `A` agrees with its
identification with `K_p(X)` over the adic completion of `A`. -/
theorem siteAlgebraUnderlying_Kp :
    (siteAlgebraUnderlying f N k p J).hom ≫
        (CompletedEtaleComparison.raisedSiteIso f N k p).hom =
      (V).map (siteUnderlying f N k p J).hom := by
  let m := (V).mapIso ((Rs).mapIso (modelUnderlying SM))
  let r := CompletedEtaleComparison.raisedSiteIso f N k p
  let s := (V).mapIso (siteIso f N k p J)
  have h : (m ≪≫ (r ≪≫ s).symm).hom ≫ r.hom = m.hom ≫ s.inv := by
    rw [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h' : (V).map (siteUnderlying f N k p J).hom ≫ s.hom = m.hom :=
    ((V).map_comp _ _).symm.trans (congrArg (V).map (siteUnderlying_eq f N k p J))
  exact h.trans ((Iso.comp_inv_eq s).mpr h'.symm)

/-- The first arrow is induced by the strict map of cosimplicial algebras. -/
theorem exists_firstArrow :
    ∃ e : Edge SA EA, e.IsEquivalence ∧ Model.Represents SM EM first (homMk e) :=
  (exists_equivalence SM EM first (firstCochains_isIso f N k p J) (etale_small f N k p J)).imp
    fun _ a => ⟨a.1, a.2.1⟩

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The first arrow, as a
map of derived commutative algebras over `B`. -/
def firstArrow : Edge SA EA := (exists_firstArrow f N k p J).choose

theorem firstArrow_isEquivalence : (firstArrow f N k p J).IsEquivalence :=
  (exists_firstArrow f N k p J).choose_spec.1

theorem firstArrow_represents :
    Model.Represents SM EM first (homMk (firstArrow f N k p J)) :=
  (exists_firstArrow f N k p J).choose_spec.2

/-- In the homotopy category of algebras the first arrow is determined by the strict map of
cosimplicial algebras. -/
theorem firstArrow_unique (e : Edge SA EA) (he : Model.Represents SM EM first (homMk e)) :
    homMk e = homMk (firstArrow f N k p J) :=
  he.unique (firstArrow_represents f N k p J) (etale_small f N k p J)

private theorem paste_inverse {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {r : X₁ ⟶ X₂}
    {m : X₁ ≅ Y₁} {m' : X₂ ≅ Y₂} {s : Y₁ ⟶ Y₂} {i : Z₁ ≅ Y₁} {i' : Z₂ ≅ Y₂} {t : Z₁ ⟶ Z₂}
    (h : r ≫ m'.hom = m.hom ≫ s) (h' : t ≫ i'.hom = i.hom ≫ s) :
    r ≫ (m' ≪≫ i'.symm).hom = (m ≪≫ i.symm).hom ≫ t := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, Category.assoc, ← (Iso.inv_comp_eq i).mpr h', Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem map_square {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} {r : X₁ ⟶ X₂} {m : X₁ ≅ Y₁} {m' : X₂ ≅ Y₂} {s : Y₁ ⟶ Y₂}
    (h : r ≫ m'.hom = m.hom ≫ s) :
    P.map r ≫ (P.mapIso m').hom = (P.mapIso m).hom ≫ P.map s :=
  (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. After the product is
forgotten and scalars are restricted to `A`, the first arrow is the derived `(p, I)`-completion of
the natural map `C_A^fac(X) → C_A^et(X)`. -/
theorem firstArrow_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstArrow f N k p J))))) ≫
        (etaleAlgebraUnderlying f N k p J).hom =
      (siteAlgebraUnderlying f N k p J).hom ≫
        (raise A).map (factorialEtaleIso f N k p).hom :=
  paste_inverse (map_square (V) (map_square (Rs) (firstArrow_represents f N k p J).underlying))
    (etaleAlgebraIso_first f N k p J)

/-- The underlying map, written with the completion functor applied to `facToEt`. -/
theorem firstArrow_facToEt :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstArrow f N k p J))))) ≫
        (etaleAlgebraUnderlying f N k p J).hom =
      (siteAlgebraUnderlying f N k p J).hom ≫
        (raise A).map ((completeAtPrime G p).map (facToEt f N k)) :=
  firstArrow_underlying f N k p J

end Masullo.ADIV.CompletedSiteAlgebras
