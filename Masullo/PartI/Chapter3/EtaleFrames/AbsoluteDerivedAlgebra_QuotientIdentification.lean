module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_TaylorMap
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ScalarTower

/-!
# The Taylor system is already the system of Habiro quotient algebras

Paper: Complete I.3.5.1.1, p. 98, proof, and I.3.2.1.3, p. 84.
The map from pre-cyclotomic Habiro diagonals is multiplicative, and
it identifies the two inverse diagrams of cosimplicial algebras after
restriction along Taylor expansion.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Hab.TaylorNatural
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)
local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "L" Y:max a:max => (Functor.obj (Hab.common habiroData Y) a : HA)
local notation "M" Y:max a:max => (Functor.obj (Affine.common Y) a : SA)

open PrincipalTower Masullo.ADII.Scholze.RelativeTotal

local notation "U" => restrictAlgebras taylor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U
local notation "T" => tower H₀
local notation "D" => tower (taylor H₀)
local notation "Q" Y:max => (Functor.obj HB Y : SimplexCategory ⥤ HA)
local notation "J" Y:max => (Functor.obj SB Y : SimplexCategory ⥤ SA)


variable (Y : Sm)

theorem parameter_eq : taylor H₀ = hs := taylor_algebraMap h

/-- Taylor expansion as a homomorphism of algebras over ℋ. -/
def taylorHom (a : SimplexCategory) : L Y a ⟶ (U).obj (M Y a) :=
  ConcreteCategory.ofHom (C := CommAlgCat Habiro)
    (show ↑(L Y a) →ₐ[Habiro] ↑((U).obj (M Y a)) from
      { taylorRing Y a with commutes' := taylorRing_scalar Y a })

theorem taylorHom_apply (a : SimplexCategory) (x : L Y a) :
    (taylorHom Y a).hom x = (taylorNerve Y).app a x := by
  exact taylorRing_apply Y a x

/-- Taylor expansion in all cosimplicial degrees. -/
def taylorAlgebra : Q Y ⟶ J Y ⋙ U where
  app := taylorHom Y
  naturality a b g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    change (taylorHom Y b).hom (((Q Y).map g).hom x) =
      ((J Y).map g).hom ((taylorHom Y a).hom x)
    erw [taylorHom_apply, taylorHom_apply]
    exact ConcreteCategory.congr_hom ((taylorNerve Y).naturality g) x

/-- On each coefficient this is the original Taylor comparison. -/
theorem taylorAlgebra_apply (a : SimplexCategory) (x : L Y a) :
    ((taylorAlgebra Y).app a).hom x = (taylorNerve Y).app a x :=
  taylorHom_apply Y a x

theorem taylorAlgebra_natural {Y Z : Sm} (f : Y ⟶ Z) :
    (HB).map f ≫ taylorAlgebra Z = taylorAlgebra Y ≫ (W).map ((SB).map f) := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  change (taylorHom Z a).hom ((((HB).map f).app a).hom x) =
    (((SB).map f).app a).hom ((taylorHom Y a).hom x)
  erw [taylorHom_apply, taylorHom_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (taylorNerve_natural f) a) x

private theorem same_scalar (a : SimplexCategory) (z : Habiro) (x : M Y a) :
    z • (show (U).obj (M Y a) from x) =
      (show (U).obj (M Y a) from z • (show (Taylor.restricted.obj (M Y a)) from x)) := by
  change z • (show (U).obj (M Y a) from x) = (show (U).obj (M Y a) from (taylor z) • x)
  simp only [Algebra.smul_def]
  rfl

theorem algebra_reduction (a : SimplexCategory) :
    Reduction H₀ ((algebraModules Habiro).map ((taylorAlgebra Y).app a)) := by
  have e := taylorNerve_reduction Y a
  refine ⟨e.left, ?_, ?_, ?_⟩
  · intro x y h
    apply e.right
    exact (same_scalar Y a H₀ x).symm.trans (h.trans (same_scalar Y a H₀ y))
  · intro y
    obtain ⟨x, z, hz⟩ := e.lift y
    refine ⟨x, z, ?_⟩
    change (show (U).obj (M Y a) from y) - (taylorHom Y a).hom x =
      H₀ • (show (U).obj (M Y a) from z)
    exact (congrArg (fun v : (U).obj (M Y a) => (show (U).obj (M Y a) from y) - v)
      (taylorHom_apply Y a x)).trans (hz.trans (same_scalar Y a H₀ z).symm)
  · intro x y hy
    exact e.kernel x y ((taylorHom_apply Y a x).symm.trans (hy.trans (same_scalar Y a H₀ y)))

/-- All quotient algebras, including their transition maps. -/
def algebraPowers : (T) (Q Y) ≅ (D) (J Y) ⋙ W :=
  @asIso _ _ _ _ _ (scalarTower_iso taylor H₀ (taylorAlgebra Y) (algebra_reduction Y))

theorem algebraPowers_projection (n : ℕᵒᵖ) :
    (reductions H₀ (Q Y)).π.app n ≫ (algebraPowers Y).hom.app n =
      taylorAlgebra Y ≫ (W).map ((reductions (taylor H₀) (J Y)).π.app n) :=
  scalarTower_projection taylor H₀ (taylorAlgebra Y) n

theorem algebraPowers_natural {Y Z : Sm} (f : Y ⟶ Z) :
    changeTower H₀ ((HB).map f) ≫ (algebraPowers Z).hom =
      (algebraPowers Y).hom ≫ Functor.whiskerRight (changeTower (taylor H₀) ((SB).map f)) W :=
  scalarTower_natural taylor H₀ (taylorAlgebra Y) (taylorAlgebra Z) _ _ (taylorAlgebra_natural f)


/-- Transport the scalar parameter so the Taylor tower is literally
the one used by `powerCone`. -/
def algebraPowersAt {t : Sh} (e : taylor H₀ = t) :
    (T) (Q Y) ≅ tower t (J Y) ⋙ W := by
  subst t
  exact algebraPowers Y

theorem powersAt_projection {t : Sh} (e : taylor H₀ = t) (n : ℕᵒᵖ) :
    (reductions H₀ (Q Y)).π.app n ≫ (algebraPowersAt Y e).hom.app n =
      taylorAlgebra Y ≫ (W).map ((reductions t (J Y)).π.app n) := by
  subst t
  exact algebraPowers_projection Y n

theorem powersAt_natural {t : Sh} (e : taylor H₀ = t) {Y Z : Sm} (f : Y ⟶ Z) :
    changeTower H₀ ((HB).map f) ≫ (algebraPowersAt Z e).hom =
      (algebraPowersAt Y e).hom ≫ Functor.whiskerRight (changeTower t ((SB).map f)) W := by
  subst t
  exact algebraPowers_natural f

/-- Paper: Complete I.3.5.1.1, p. 98. The system of quotient algebras of
the original common Habiro diagram agrees, compatibly with all projections
and all smooth ring maps, with the restriction of the system in the
absolute Taylor comparison. -/
theorem original_quotient_algebras :
    (∀ (Y : Sm) (n : ℕᵒᵖ), (reductions H₀ (Q Y)).π.app n ≫
        (algebraPowersAt Y parameter_eq).hom.app n =
          taylorAlgebra Y ≫ (W).map ((reductions hs (J Y)).π.app n)) ∧
    (∀ {Y Z : Sm} (f : Y ⟶ Z), changeTower H₀ ((HB).map f) ≫
        (algebraPowersAt Z parameter_eq).hom =
          (algebraPowersAt Y parameter_eq).hom ≫
            Functor.whiskerRight (changeTower hs ((SB).map f)) W) :=
  ⟨fun Y => powersAt_projection Y parameter_eq, fun f => powersAt_natural parameter_eq f⟩

end Masullo.Complete.EInfinity.AbsoluteTaylor
