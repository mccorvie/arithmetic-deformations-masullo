module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Model
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochains
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Comparison

/-!
# Transpose of evaluation on the small crystalline site

Complete, Theorem II.3.8.2.1, pp. 208–209. We compute the two counits on complexes
before localization. Naturality of the derived limit unit then identifies the
resulting map with the transpose of inverse crystalline comparison.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Coherent Evaluation SiteTower Marked CechClosureAbelian

attribute [local instance] HasDerivedCategory.standard largeModules_limits crystallineBaseFactPrime
attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "tr" a:arg => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)

section Site

variable {D : Type u} [CommRing D] {p : Nat.Primes}
  [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

variable {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ}
  {F : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} D}

local notation "Δ" => doubleConstant C D
local notation "Λ" => doubleLimit C D
local notation "li" => (lim : (ℕᵒᵖ ⥤ ModuleCat D) ⥤ _)
local notation "lw" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat D) _) lim
local notation "Γ" => sections p γ g

private theorem siteCounit (W : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} D) (n : ℕᵒᵖ) (c : C) :
    (((doubleAdj C D).counit.app W).app n).app c =
      limit.π (W ⋙ lim) n ≫ limit.π (W.obj n) c := by
  unfold doubleAdj
  rw [Adjunction.comp_counit_app, NatTrans.comp_app, Adjunction.whiskerRight_counit_app_app]
  rfl

private theorem siteComponent (hr : Reaches T) (M : ModuleSheaf (site p γ g)) (n : ℕ) (c : C) :
    ((toLimit p γ g).app M ≫ limMap ((Evaluation.sectionMap hr).app M)) ≫
        (((doubleAdj C D).counit.app ((evaluate T).obj M)).app (op n)).app c =
      (((smallCone T).app M).app (op n)).app c := by
  erw [siteCounit, Category.assoc, limMap_π_assoc, ← Category.assoc, toLimit_projection,
    sectionMap_projection]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (show M.sections from x).property (hr n c).choose_spec.some.op

private def siteConeMap (hr : Reaches T) (K : CochainComplex (ModuleSheaf (site p γ g)) ℤ) :
    (mc (Γ)).obj K ⟶ (mc (Λ)).obj ((mc (evaluate T)).obj K) :=
  strictLimitMap p γ g K ≫ (mc (li)).map ((tr (Evaluation.sectionMap hr)).app K)

private theorem siteConeMap_eq (hr : Reaches T) (K : CochainComplex (ModuleSheaf (site p γ g)) ℤ) :
    (mc (Δ)).map (siteConeMap hr K) ≫
        (tr (doubleAdj C D).counit).app ((mc (evaluate T)).obj K) =
      (tr (smallCone T)).app K := by
  ext1 q
  exact NatTrans.ext (funext fun n => NatTrans.ext (funext fun c =>
    siteComponent hr (K.X q) n.unop c))

variable (R : SiteResolution p γ g) (I : InjectiveResolution F)

private def extendedCone (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ liftedComplex I) :
    (mc (Γ)).obj R.cocomplex ⟶ (mc (Λ)).obj (liftedComplex I) :=
  siteConeMap hr R.cocomplex ≫ (mc (Λ)).map y

private theorem extendedCone_eq (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ liftedComplex I) :
    (mc (Δ)).map (extendedCone R I hr y) ≫
        (tr (doubleAdj C D).counit).app (liftedComplex I) =
      (tr (smallCone T)).app R.cocomplex ≫ y := by
  have h : (mc (Δ)).map ((mc (Λ)).map y) ≫ (tr (doubleAdj C D).counit).app (liftedComplex I) =
      (tr (doubleAdj C D).counit).app ((mc (evaluate T)).obj R.cocomplex) ≫ y :=
    (tr (doubleAdj C D).counit).naturality y
  unfold extendedCone
  rw [Functor.map_comp, Category.assoc, h, ← Category.assoc, siteConeMap_eq]
  rfl

local notation "Lg" => largeLimit C D
local notation "W" => familyPlus (X := levelSections p γ g) (SiteTower.restrictStep p γ g)
local notation "rLim" => towerLimit (ModuleCat D)

/-- The strict sections of the chosen resolution compute the limit of the finite sites. -/
@[expose] def siteDerivedIso :
    Q.obj ((mc (Γ)).obj R.cocomplex) ≅ Plus.ι.obj ((rLim).obj (siteTower R)) :=
  familyDerivedLimit (SiteTower.restrictStep p γ g) (project p γ g)
    (project_restrictStep p γ g) (resolutionPlus R)
    (strictTower_surjective p γ g R.cocomplex R.injective)
    (strictLimitMap_isIso p γ g R.cocomplex R.injective)

private theorem siteLimit_natural (a : siteTower R ⟶ coherentPlus I)
    (b : strictTower p γ g R.cocomplex ⟶ towerComplex (Lg) I)
    (hb : Plus.ι.map a = Q.map b) :
    (siteDerivedIso R).hom ≫ Plus.ι.map ((rLim).map a) =
      Q.map (strictLimitMap p γ g R.cocomplex ≫ (mc (li)).map b) ≫ (strictIso I).hom := by
  let x : (W) (resolutionPlus R) ⟶ towerPlus (Lg) I := ObjectProperty.homMk b
  have hx : a = Plus.Q.map x := Plus.ι.map_injective hb
  have h : Plus.ι.map ((towerLimitUnit (ModuleCat.{u+1} D)).app ((W) (resolutionPlus R))) ≫
      Plus.ι.map ((rLim).map a) = Q.map ((mc (li)).map b) ≫ (strictIso I).hom := by
    rw [hx]
    exact congrArg (fun t => Plus.ι.map t)
      ((towerLimitUnit (ModuleCat.{u+1} D)).naturality x).symm
  rw [Q.map_comp, Category.assoc, ← h]
  exact Category.assoc _ _ _

private theorem siteStrict_eq (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ liftedComplex I) :
    strictLimitMap p γ g R.cocomplex ≫ (mc (li)).map
        (strictMap (X := sectionTower p γ g) (L := lw)
          (G := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (Lg))
          R I (Evaluation.sectionMap hr) (towerLimitLift C D).hom y) =
      extendedCone R I hr y ≫
        (NatIso.mapHomologicalComplex (modelExchange C D) (.up ℤ)).hom.app I.cochainComplex := by
  unfold strictMap extendedCone siteConeMap
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. Identify the actual complex of small global
sections, restricted along the base scalars, with crystalline sections via the
common derived limit of the finite sites. -/
@[expose] def smallModelIso :
    Q.obj ((mc (Γ)).obj R.cocomplex) ≅
      crystallineSections p γ g (Ideal.mem_span_singleton_self _) :=
  siteDerivedIso R ≪≫ (siteLimitIso R).symm

private theorem siteModel_strict (e : functionTower T ⟶ F)
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ liftedComplex I)
    (hy : Evaluation.Extends R (Evaluation.unitMap e) I y) :
    (siteDerivedIso R).hom ≫ Plus.ι.map ((rLim).map (Evaluation.towerMap R e I hT hr)) =
      Q.map (extendedCone R I hr y) ≫ (modelIso I).hom := by
  refine (siteLimit_natural R I _ _ (towerMap_strict R e I hT hr y hy)).trans ?_
  erw [siteStrict_eq, Q.map_comp, Category.assoc]
  rfl

private theorem transpose_site (e : functionTower T ⟶ F)
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ liftedComplex I)
    (hy : Evaluation.Extends R (Evaluation.unitMap e) I y) :
    ∀ (a : siteTower R ⟶ coherentPlus I), a = Evaluation.towerMap R e I hT hr →
      (Δ).mapDerivedCategory.map (smallModelIso R).hom ≫
        transpose I ((siteLimitIso R).hom ≫ Plus.ι.map ((rLim).map a)) =
      (Δ).mapDerivedCategoryFactors.hom.app ((mc (Γ)).obj R.cocomplex) ≫
        Q.map ((tr (smallCone T)).app R.cocomplex) ≫ Q.map y ≫ (liftedUnit I).inv := by
  rintro _ rfl
  erw [← transpose_pre, smallModelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, siteModel_strict R I e hT hr y hy, transpose_strict,
    extendedCone_eq, Q.map_comp, Category.assoc]

end Site

section Comparison

open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f]

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => CompletedBase G p ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (Ideal.span {(p.val : S)})) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "pdBase" => crystallineBasePowers p N
local notation "Charts" => chartEvaluation p N f
local notation "Δ" => doubleConstant (DiagonalChart f × SimplexCategory) S

variable (I : InjectiveResolution (pdPrecision p N f).positiveTower) (R : FibreResolution p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. On the small global sections model, the
transpose of inverse crystalline comparison is evaluation at all PD thickenings
followed by any extension of the functions map and the inverse resolution unit.
The equality holds in the derived category of the entire tower of diagrams. -/
theorem transpose_pdCrystallineIso_inv :
    letI := crystallineBaseAlgebra p N
    ∀ (y : (mc (evaluate (Charts).thickenings)).obj R.cocomplex ⟶ liftedComplex I),
      Evaluation.Extends R (Evaluation.unitMap (Charts).functionsIso.inv) I y →
      (Δ).mapDerivedCategory.map (smallModelIso (p := p) (γ := pdBase) (g := special) R).hom ≫
          transpose I (pdCrystallineIso I R).inv =
        (Δ).mapDerivedCategoryFactors.hom.app ((mc (sections p pdBase special)).obj R.cocomplex) ≫
          Q.map ((tr (smallCone (Charts).thickenings)).app R.cocomplex) ≫
            Q.map y ≫ (liftedUnit I).inv := by
  let := crystallineBaseAlgebra p N
  intro y hy
  exact transpose_site (p := p) (γ := pdBase) (g := special) (T := (Charts).thickenings)
    R I (Charts).functionsIso.inv (Charts).affine (Charts).reaches y hy
    (crystallineTowerIso I R).inv (crystallineTowerIso_inv I R)

end Comparison

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
