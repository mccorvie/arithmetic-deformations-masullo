module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Geometry
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.HabiroLiftComparison

/-! # Strict comparisons for framed lifts before and after Taylor completion -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RH" => CommRingCat.of Habiro
local notation "CA" => ChainAlgebra RH
local notation "Ev" => ChainAlgebra.evaluation RH
local notation "BEF" => realizationBEFunctor RH

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
open IAlgebra QOmegaAlgebra
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "RS" => CommRingCat.of Sh
local notation "RAH" => RelativeAlgebra.functor Habiro
local notation "red(" R ")" => (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h})

section Lists
variable (B : SmoothZ) {n : ℕ} (V : Fin n → B.obj)

/-- The strict map for a list presents the specified comparison with
Habiro cohomology, including the completion unit. -/
theorem listBEMap_underlying (hv : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (singletonDerived ((RAH).obj (cech habiroData (listPresentation B V hv)))).hom ≫
      Q.map (listBEMap B V hv).map ≫
      (singletonDerived (habiroAlgebraFunctor.obj B)).inv ≫
        (habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit).hom.app B =
      (listRealization B V hv).hom ≫ listToHabiro B V hv := by
  erw [← Category.assoc, singletonDerived_natural (listAlgMap B V hv), Category.assoc,
    Iso.hom_inv_id_assoc]
  exact listAlg_underlying_iso B V hv

end Lists

section Lifts
variable {B : SmoothZ} {R : Type} [CommRing R] [Algebra (Polynomial ℤ) R] {e : ℕ}
    (P : ToricPresentation e R) (φ : red(R) ≃+* B.obj)

/-- Paper: Complete I.1.6.4.2, p. 45. The actual change from lift to list
and from list to the common nerve, on the uncompleted bar. -/
@[expose] def liftBEMap :
    realizationBEAlgebra ((RAH).obj (cech habiroData P)) ⟶ affineBEFunctor.obj B :=
  (BEF).map ((RAH).map (liftToCommon P φ))

theorem liftBEMap_weak : BEQuasiIso RH (liftBEMap P φ) := by
  apply (realizationBEFunctor_weak_iff ((RAH).map (liftToCommon P φ))).mpr
  let F := RAH ⋙ Ev
  change QuasiIso (F.map (liftToCommon P φ))
  rw [liftToCommon, Functor.map_comp]
  apply (quasiIso_iff_comp_left _ _).mpr
  exact listAlg_weak B (liftValues P φ) (liftValues_generate P φ)

end Lifts

/-- A framed lift, with repeated generators allowed, gives the same strict
algebra up to zigzag as the global functor on its special fibre. -/
theorem globalBE_frame (R : smoothLifts.FullSubcategory) {d k : ℕ}
    (F : FramedPresentation d k R.obj) :
    BEZigzag (globalBEFunctor.obj (op (TaylorNatural.smoothSpec.obj (op (specialFiber.obj R)))))
      (realizationBEAlgebra ((RAH).obj (cech habiroData F.presentation))) := by
  let B := specialFiber.obj R
  let φ : red(R.obj) ≃+* B.obj := RingEquiv.refl _
  exact .trans _ _ _ (globalBE_affine B)
    (.symm _ _ (.rel _ _ ⟨liftBEMap F.presentation φ,liftBEMap_weak F.presentation φ⟩))

/-- Realization of the completed-base presentation. -/
@[expose] def completedBEFunctor : IAlgebra ⥤ BEAlgebra RS :=
  IAlgebra.presentation.functor ⋙ realizationBEFunctor RS

theorem completedBE_weak {A B : IAlgebra} (u : A ⟶ B) (hu : weakEquivalences u) :
    BEQuasiIso RS (completedBEFunctor.map u) :=
  (realizationBEFunctor_weak_iff (IAlgebra.presentation.functor.map u)).mpr hu

/-- Restrict Taylor coefficients at each level before taking the bar.
The resulting functor still takes weak equivalences to strict quasi-isomorphisms. -/
@[expose] def restrictedBEFunctor : IAlgebra ⥤ BEAlgebra RH :=
  IAlgebra.presentation.functor ⋙ restrictTaylor ⋙ BEF

theorem restrictedBE_weak {A B : IAlgebra} (u : A ⟶ B) (hu : weakEquivalences u) :
    BEQuasiIso RH (restrictedBEFunctor.map u) := by
  have : QuasiIso (underlying.map u) := hu
  apply (realizationBEFunctor_weak_iff (restrictTaylor.map (IAlgebra.presentation.functor.map u))).mpr
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (underlying.map u)
    (ModuleCat.restrictScalars taylor)

/-- The prescribed finite diagonal comparison for a framed object gives
strict weak arrows over Ŝ and on restriction to ℋ. -/
theorem framedBE_comparison {M : DiscreteModel} (T : Totalization M)
    (R : smoothLifts.FullSubcategory) {d k : ℕ} (F : FramedPresentation d k R.obj) :
    let v := liftMap F.presentation (specialFiber.obj R) (RingEquiv.refl _)
    let a := T.total.map v
    BEQuasiIso RS (completedBEFunctor.map a) ∧ BEQuasiIso RH (restrictedBEFunctor.map a) := by
  obtain ⟨W,l,r,hl,hr,hF⟩ := (framed_comparisons T).2
  have h := ((hF R d).2 k F).1
  exact ⟨completedBE_weak _ h, restrictedBE_weak _ h⟩

/-- Any strict model of the site-to-étale comparison has its source
connected by strict weak maps to the uncompleted global functor. -/
theorem globalBE_of_siteToEtale {Y : SmSch} {M : PairedSite.HabiroModel}
    {C E : CA} {f : C ⟶ E} {c e} (hs : IsSiteToEtale M Y f c e) :
    BEZigzag (globalBEFunctor.obj (op Y)) (realizationBEAlgebra C) :=
  .trans _ _ _ (globalBE_site Y) (realizationBE_same_limit (SiteMultiplication.site_limit Y) hs.1)

end Masullo.Complete.EInfinity
