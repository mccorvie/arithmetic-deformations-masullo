module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_EtaleFibre
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap

/-!
# Étale restriction of the étale rings

Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206 (setup). Let
`π : Y ⟶ X` be étale. An affine étale scheme `U` over `Y` is one over `X`, with the same
presentations. Hence the cosimplicial rings `etalePresheaf` of `Y` are the restriction of those of
`X` (`etaleTransport_isIso`). The resulting map of rings commutes with the maps from the
factorial rings (`etaleUnit_restrict`, `etaleModuleUnit_restrict`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "v" => restrictChart π f
local notation "v₁" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "Md" => algebraModule A
local notation "W" => projectionLift A
local notation "E(" g ")" => etalePresheaf g N k
local notation "u(" g ")" => etalePresheafUnit g N k

/-- The factorial rings of `Y` are the restriction of those of `X`. -/
@[expose] def ringsRestriction : v₁ ⋙ rings f N k ≅ rings (π ≫ f) N k :=
  Functor.isoWhiskerRight (Functor.curry.mapIso (levelFunctorIso N k π f)) lim

/-- The restriction of the factorial rings on underlying modules. -/
theorem underlying_restrict (i : Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory) :
    (Md).map ((ringsRestriction π f N k).hom.app i) ≫ (underlying (π ≫ f) N k).hom.app i =
      (underlying f N k).hom.app ((v₁).obj i) ≫
        limMap ((Functor.curry.map (levelModulesIso π f N k).inv).app i) := by
  refine limit.hom_ext fun r => ?_
  have h₁ := underlying_proj (π ≫ f) N k i (OrderDual.ofDual r)
  have h₂ := underlying_proj f N k ((v₁).obj i) (OrderDual.ofDual r)
  have h₃ : (ringsRestriction π f N k).hom.app i ≫
      limit.π ((stages (π ≫ f) N k).obj i) r =
        limit.π ((stages f N k).obj ((v₁).obj i)) r ≫ (levelFunctorIso N k π f).hom.app (i, r) :=
    limMap_π ((Functor.curry.map (levelFunctorIso N k π f).hom).app i) r
  have h₄ : limMap ((Functor.curry.map (levelModulesIso π f N k).inv).app i) ≫
      limit.π ((Functor.curry.obj (levelModules (π ≫ f) N k)).obj i) r =
        limit.π ((Functor.curry.obj (levelModules f N k)).obj ((v₁).obj i)) r ≫
          (levelModulesIso π f N k).inv.app (i, r) := limMap_π _ r
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₄).symm.trans (Category.assoc _ _ _).symm)
  refine ((Md).map_comp _ _).symm.trans ((congrArg (Md).map h₃).trans
    (((Md).map_comp _ _).trans ?_))
  exact (congrArg (· ≫ _) h₂).symm.trans (Category.assoc _ _ _)

private def transportUnit : Functor.curry.obj (rings (π ≫ f) N k) ⟶
    Chart.toAffineEtale (π ≫ f) ⋙ (etaleComp π).op ⋙ E(f) :=
  Functor.curry.map (ringsRestriction π f N k).inv ≫ Functor.whiskerLeft v u(f)

/-- The map from the étale rings of `Y` to those of `X`, extended from the factorial rings by the
universal property of the Kan extension. -/
def etaleTransport : E(π ≫ f) ⟶ (etaleComp π).op ⋙ E(f) :=
  have : (E(π ≫ f)).IsLeftKanExtension u(π ≫ f) :=
    (etalePresheaf_isKan (π ≫ f) N k).some.isLeftKanExtension
  (E(π ≫ f)).descOfIsLeftKanExtension u(π ≫ f) _ (transportUnit π f N k)

/-- On the factorial rings the transport is the inverse of `ringsRestriction`. -/
theorem etaleTransport_unit (c : Masullo.PartII.Chapter2.Chart (π ≫ f)) (a : SimplexCategory) :
    ((u(π ≫ f)).app c).app a ≫ ((etaleTransport π f N k).app (op c.U)).app a =
      (ringsRestriction π f N k).inv.app (c, a) ≫ ((u(f)).app ((v).obj c)).app a := by
  have : (E(π ≫ f)).IsLeftKanExtension u(π ≫ f) :=
    (etalePresheaf_isKan (π ≫ f) N k).some.isLeftKanExtension
  have h := (E(π ≫ f)).descOfIsLeftKanExtension_fac u(π ≫ f) _ (transportUnit π f N k)
  exact NatTrans.congr_app (NatTrans.congr_app h c) a

private theorem value_of_square {P P' Q Q' : CommAlgCat.{u} A} (u : P ⟶ Q) (t : Q ⟶ Q')
    (s : P ⟶ P') (w : P' ⟶ Q') (r : P' ⟶ P) (h : u ≫ t = s ≫ w) (hr : r ≫ s = 𝟙 P') (y : P') :
    t.hom (u.hom (r.hom y)) = w.hom y :=
  (ConcreteCategory.congr_hom h (r.hom y)).trans
    (congrArg w.hom (ConcreteCategory.congr_hom hr y))

section Bijective
variable [Smooth f] (U : Y.AffineEtale) (a : SimplexCategory)

private def overX (V : GeneratingSet (π ≫ f) U) : GeneratingSet f ((etaleComp π).obj U) :=
  ⟨V.1, by
    rw [chartScalars_etaleComp π f U]
    exact V.2⟩

private def overY (V : GeneratingSet f ((etaleComp π).obj U)) : GeneratingSet (π ≫ f) U :=
  ⟨V.1, by
    rw [← chartScalars_etaleComp π f U]
    exact V.2⟩

private theorem transport_surjective : Function.Surjective
    (((etaleTransport π f N k).app (op U)).app a).hom := by
  intro x
  obtain ⟨V⟩ := (generatingSet_isFiltered (f := π ≫ f) U).nonempty
  obtain ⟨V', g, y, hy⟩ := etale_lift f N k ((etaleComp π).obj U) a (overX π f U V) x
  have h := value_of_square _ _ _ _ _
    (etaleTransport_unit π f N k ((GeneratingSet.toChart U).obj (overY π f U V')) a)
    ((ringsRestriction π f N k).hom_inv_id_app ((GeneratingSet.toChart U).obj (overY π f U V'), a))
    y
  exact ⟨_, h.trans hy⟩

private theorem transport_injective : Function.Injective
    (((etaleTransport π f N k).app (op U)).app a).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨V₀⟩ := (generatingSet_isFiltered (f := π ≫ f) U).nonempty
  obtain ⟨V, g₀, y, rfl⟩ := etale_lift (π ≫ f) N k U a V₀ z
  let c := (GeneratingSet.toChart U).obj V
  let y' := ((ringsRestriction π f N k).inv.app (c, a)).hom y
  have h₀ : (((u(f)).app ((v).obj c)).app a).hom y' = 0 :=
    (ConcreteCategory.congr_hom (etaleTransport_unit π f N k c a) y).symm.trans hz
  obtain ⟨V', g, hg⟩ := etale_zero f N k ((etaleComp π).obj U) a (overX π f U V) y' h₀
  let c' := (GeneratingSet.toChart U).obj (overY π f U V')
  let g' : V ⟶ overY π f U V' := homOfLE (leOfHom g)
  let t := (GeneratingSet.toChart (f := π ≫ f) U).map g'
  have n := ConcreteCategory.congr_hom ((ringsRestriction π f N k).inv.naturality
    (show (c, a) ⟶ (c', a) from (t, 𝟙 a))) y
  have hz' : ((rings (π ≫ f) N k).map (show (c, a) ⟶ (c', a) from (t, 𝟙 a))).hom y = 0 := by
    have hi : Function.Injective ((ringsRestriction π f N k).inv.app (c', a)).hom :=
      Function.LeftInverse.injective
        (ConcreteCategory.congr_hom ((ringsRestriction π f N k).inv_hom_id_app (c', a)))
    refine hi ((n.trans ?_).trans (map_zero _).symm)
    exact hg
  have e := ConcreteCategory.congr_hom (etale_enlarge (π ≫ f) N k U a g') y
  exact e.symm.trans ((congrArg (((u(π ≫ f)).app c').app a).hom hz').trans (map_zero _))

end Bijective

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The étale rings of `Y` are the restriction of the
étale rings of `X`. -/
theorem etaleTransport_isIso [Smooth f] : IsIso (etaleTransport π f N k) := by
  have h (U : Y.AffineEtaleᵒᵖ) (a : SimplexCategory) :
      IsIso (((etaleTransport π f N k).app U).app a) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨transport_injective π f N k U.unop a, transport_surjective π f N k U.unop a⟩
  have h' (U : Y.AffineEtaleᵒᵖ) : IsIso ((etaleTransport π f N k).app U) :=
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable [Smooth f]

/-- The restriction of the étale rings along an étale map, on presheaves. -/
def etalePresheafRestriction : (etaleComp π).op ⋙ E(f) ⟶ E(π ≫ f) :=
  @inv _ _ _ _ _ (etaleTransport_isIso π f N k)

theorem etalePresheafRestriction_isIso : IsIso (etalePresheafRestriction π f N k) :=
  @IsIso.inv_isIso _ _ _ _ _ (etaleTransport_isIso π f N k)

/-- The restriction of the étale rings extends the restriction of the factorial rings. -/
theorem etalePresheafRestriction_unit (c : Masullo.PartII.Chapter2.Chart (π ≫ f))
    (a : SimplexCategory) :
    ((u(f)).app ((v).obj c)).app a ≫ ((etalePresheafRestriction π f N k).app (op c.U)).app a =
      (ringsRestriction π f N k).hom.app (c, a) ≫ ((u(π ≫ f)).app c).app a := by
  have h₁ := etaleTransport_unit π f N k c a
  have h₂ : ((etaleTransport π f N k).app (op c.U)).app a ≫
      ((etalePresheafRestriction π f N k).app (op c.U)).app a = 𝟙 _ :=
    NatTrans.congr_app (NatTrans.congr_app
      (@IsIso.hom_inv_id _ _ _ _ _ (etaleTransport_isIso π f N k)) (op c.U)) a
  have h₃ : (ringsRestriction π f N k).hom.app (c, a) ≫
      (ringsRestriction π f N k).inv.app (c, a) = 𝟙 _ :=
    (ringsRestriction π f N k).hom_inv_id_app (c, a)
  have h₄ : ((u(f)).app ((v).obj c)).app a = (ringsRestriction π f N k).hom.app (c, a) ≫
      ((u(π ≫ f)).app c).app a ≫ ((etaleTransport π f N k).app (op c.U)).app a :=
    ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).trans (Category.id_comp _)))).symm
  refine (congrArg (· ≫ _) h₄).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _))

/-- The restriction of the étale rings on the diagrams of charts. -/
@[expose] def etaleRingsRestriction : v₁ ⋙ etaleRings f N k ⟶ etaleRings (π ≫ f) N k :=
  Functor.uncurry.map (Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f))
    (etalePresheafRestriction π f N k))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The maps of rings from the factorial
site to the étale site commute with étale restriction. -/
theorem etaleUnit_restrict :
    Functor.whiskerLeft v₁ (etaleUnit f N k) ≫ etaleRingsRestriction π f N k =
      (ringsRestriction π f N k).hom ≫ etaleUnit (π ≫ f) N k :=
  NatTrans.ext (funext fun i => etalePresheafRestriction_unit π f N k i.1 i.2)

/-- The restriction of the étale rings on underlying modules. -/
@[expose] def etaleModulesRestriction : v₁ ⋙ etaleModules f N k ⟶ etaleModules (π ≫ f) N k :=
  Functor.whiskerRight (etaleRingsRestriction π f N k) (Md ⋙ W)

private theorem paste_unit {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {R R' O O' E E' : C} (a : R ≅ O) (a' : R' ≅ O') (r : R ⟶ R') (o : O ⟶ O') (e : R ⟶ E)
    (e' : R' ⟶ E') (t : E ⟶ E') (h₁ : r ≫ a'.hom = a.hom ≫ o) (h₂ : e ≫ t = r ≫ e') :
    (F.map a.inv ≫ F.map e) ≫ F.map t = F.map o ≫ F.map a'.inv ≫ F.map e' := by
  have h₃ : a.inv ≫ r = o ≫ a'.inv :=
    (Iso.inv_comp_eq a).mpr (((Iso.eq_comp_inv a').mpr h₁).trans (Category.assoc _ _ _))
  simp only [← F.map_comp, Category.assoc, h₂]
  exact congrArg F.map ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e') h₃).trans (Category.assoc _ _ _)))

/-- On underlying modules the maps from the factorial rings to the étale rings commute with étale
restriction. -/
theorem etaleModuleUnit_restrict :
    Functor.whiskerLeft v₁ (etaleModuleUnit f N k) ≫ etaleModulesRestriction π f N k =
      origRestriction π f N k ≫ etaleModuleUnit (π ≫ f) N k := by
  refine NatTrans.ext (funext fun i => ?_)
  exact paste_unit W ((underlying f N k).app ((v₁).obj i)) ((underlying (π ≫ f) N k).app i)
    ((Md).map ((ringsRestriction π f N k).hom.app i))
    (limMap ((Functor.curry.map (levelModulesIso π f N k).inv).app i))
    ((Md).map ((etaleUnit f N k).app ((v₁).obj i))) ((Md).map ((etaleUnit (π ≫ f) N k).app i))
    ((Md).map ((etaleRingsRestriction π f N k).app i)) (underlying_restrict π f N k i)
    (((Md).map_comp _ _).symm.trans ((congrArg (Md).map
      (NatTrans.congr_app (etaleUnit_restrict π f N k) i)).trans ((Md).map_comp _ _)))

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
