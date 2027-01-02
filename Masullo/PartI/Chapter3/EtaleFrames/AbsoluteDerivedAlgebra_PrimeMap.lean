module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_PrimeResidue

/-!
# A comparison over the original resolution

Paper: Complete I.3.5.2.2, p. 101. The maps into the jointly completed coefficients commute both with
all cosimplicial operators and with changes of smooth affine ring.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
local notation "C" => Affine.commonFunctor
local notation "U" => AbsoluteTaylor.universal
local notation "res" g:max => homMk (arrow g)
local notation "wh" => Functor.whiskeringRight SimplexCategory (CommAlgCat Sh) (CommAlgCat Sh)

open PrincipalTower
local notation "Alg" => (CommAlgCat Sh : Type 1)
local notation "pt" p:max => ((p : ℕ) : Sh)


variable (p : Nat.Primes)

private theorem compareAt {X Y : Nerve} {a b : SimplexCategory}
    (f : X.obj a ⟶ Y.obj b)
    (x : (completed (pt p) X).obj a) (y : (completed (pt p) Y).obj b)
    (hy : ∀ n : ℕ,
      (change (pt p) le_rfl f).hom
        (((limit.π (tower (pt p) X) (op n)).app a).hom x) =
        ((limit.π (tower (pt p) Y) (op n)).app b).hom y) :
    primeCompletionMap p f.hom (mapAt p X a x) = mapAt p Y b y := by
  apply AdicCompletion.ext_evalₐ
  intro n
  unfold primeCompletionMap
  erw [AdicCompletion.evalₐ_mapₐ, mapAt_proj, mapAt_proj, ← hy n]
  obtain ⟨z, hz⟩ := project_surj (pt p) n (X.obj a)
    (((limit.π (tower (pt p) X) (op n)).app a).hom x)
  rw [← hz, residue_project, Ideal.quotientMap_mk]
  have e := congrArg (fun w => w.hom z) (project_change (pt p) (le_refl n) f)
  exact (residue_project p n (Y.obj b) (f.hom z)).symm.trans
    (congrArg (residue p n (Y.obj b)) e.symm)

/-- From the p-power limit to simultaneous (p,h)-completion. -/
@[expose] def comparison (X : Nerve) :
    completed (pt p) X ⟶ X ⋙ primeCompletionFunctor p where
  app a := CommAlgCat.ofHom (mapAt p X a)
  naturality a b f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    refine (compareAt p (X.map f) x (((completed (pt p) X).map f).hom x) ?_).symm
    intro n
    exact congrArg (fun z => z.hom x) ((limit.π (tower (pt p) X) (op n)).naturality f).symm

theorem unit_comparison (X : Nerve) :
    unit (pt p) X ≫ comparison p X =
      (Functor.rightUnitor X).inv ≫ Functor.whiskerLeft X (completionUnit p) := by
  apply NatTrans.ext
  funext a
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change mapAt p X a (((unit (pt p) X).app a).hom x) =
    AdicCompletion.of (primeIdeal p (X.obj a)) (X.obj a) x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [mapAt_proj, AdicCompletion.evalₐ_of]
  have e := congrArg (fun z => (z.app a).hom x) (unit_proj (pt p) X (op n))
  exact (congrArg (residue p n (X.obj a)) e).trans (residue_project p n (X.obj a) x)

theorem comparison_natural {X Y : Nerve} (f : X ⟶ Y) :
    (complete (pt p)).map f ≫ comparison p Y =
      comparison p X ≫ Functor.whiskerRight f (primeCompletionFunctor p) := by
  apply NatTrans.ext
  funext a
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  refine (compareAt p (f.app a) x ((((complete (pt p)).map f).app a).hom x) ?_).symm
  intro n
  exact congrArg (fun z => (z.app a).hom x) (limMap_π (changeTower (pt p) f) (op n)).symm

/-- One transformation of diagrams on all smooth affine rings. -/
@[expose] def primeComparison : (C) ⋙ complete (pt p) ⟶ prime p where
  app Y := comparison p ((C).obj Y)
  naturality _ _ f := comparison_natural p ((C).map f)

theorem marked (Y : SmoothZ) :
    unit (pt p) ((C).obj Y) ≫ (primeComparison p).app Y = toCompletedCommon p Y :=
  unit_comparison p ((C).obj Y)

end Masullo.Complete.EInfinity.AbsoluteTaylor.SemiLinear
