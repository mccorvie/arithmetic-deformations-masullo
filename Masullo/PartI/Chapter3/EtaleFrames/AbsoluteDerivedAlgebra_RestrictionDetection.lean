module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_ExtendedComparison

/-!
# Detecting the extended comparison after restriction

Paper: Complete I.3.5.1.1, p. 98. Restriction to ℋ reflects equivalences
of the models over Ŝ. The map of completed nerves can therefore be
tested on the original Taylor limits.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)

open PrincipalTower Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.CrystallineSite.TaylorSite

local notation "Q₀" n:max X:max => quotient H₀ n X
local notation "π₀" n:max X:max => project H₀ n X

local notation "HN" => (SimplexCategory ⥤ HA)
local notation "SN" => (SimplexCategory ⥤ SA)
local notation "U" => restrictAlgebras taylor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U


attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory


open AlgebraicTopology HomologicalComplex
open Masullo.ADIV.PrimeComparison Masullo.ADII.Hab.PrimePower.CosimplicialCup
open DerivedCategory (Q)
open HabiroFamily

local notation "R₀" => ModuleCat.restrictScalars taylor
local notation "RC" => Functor.mapHomologicalComplex R₀ (ComplexShape.up ℕ)
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "AH" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "upN" => ComplexShape.embeddingUpNat


local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "AltSh" => alternatingCofaceMapComplex (ModuleCat Sh)
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (R₀)
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (algebraModules Sh)
local notation "W₂" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (algebraModules Habiro)

private def moduleIso (B : SA) :
    (R₀).obj ((algebraModules Sh).obj B) ≅ (algebraModules Habiro).obj ((U).obj B) :=
  (show (R₀).obj ((algebraModules Sh).obj B) ≃ₗ[Habiro]
       (algebraModules Habiro).obj ((U).obj B) from
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        exact Algebra.smul_def (taylor r) (show B from x) }).toModuleIso

private def underlyingIso : W₁ ⋙ W₀ ≅ W ⋙ W₂ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun n => moduleIso (X.obj n))
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (fun f => NatTrans.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

private def resAlt : AltSh ⋙ RC ≅ W₀ ⋙ Alt :=
  NatIso.ofComponents (fun X =>
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change ((Alt).obj (X ⋙ R₀)).d i (i+1) = (R₀).map (((AltSh).obj X).d i (i+1))
      simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
        CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
      rfl)) (by
        intro X Y f
        ext n : 1
        exact (Category.comp_id ((R₀).map (f.app ⦋n⦌))).trans (Category.id_comp _).symm)

/-- Alternating cochains commute with restriction to the Habiro ring. -/
def restrictAlternating :
    affineCochains Sh ⋙ RC ≅ W ⋙ affineCochains Habiro :=
  Functor.isoWhiskerLeft W₁ resAlt ≪≫ Functor.isoWhiskerRight underlyingIso Alt

/-- Compare restriction of the coefficient modules with restriction of the
algebra before forming the alternating complex. -/
def taylorCoefficients (X : SN) :
    (Alt).obj (X ⋙ Taylor.restricted) ≅ (affineCochains Habiro).obj ((W).obj X) :=
  (Alt).mapIso (underlyingIso.app X)

theorem taylorCoefficients_apply (X : SN) (n : ℕ) (x : X.obj ⦋n⦌) :
    ((taylorCoefficients X).hom.f n) x = x := by rfl

theorem normalization_restrict (X : SN) :
    TaylorNatural.normalizedInclusion.app X ≫ (taylorCoefficients X).hom =
      (RC).map (Descent.normalizationInclusion.app X) ≫ restrictAlternating.hom.app X := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := TaylorNatural.normalizedInclusion_apply X n x
  have h := Descent.normalizationInclusion_apply X n x
  exact e.trans h.symm

theorem detect {X Y : SN} (f : X ⟶ Y) :
    QuasiIso (Amap ((W).map f)) ↔ QuasiIso (Amap f) := by
  refine (quasiIso_extendMap_iff ((affineCochains Habiro).map ((W).map f)) upN).trans ?_
  refine Iff.trans ?_ (quasiIso_extendMap_iff ((affineCochains Sh).map f) upN).symm
  refine Iff.trans ?_ (quasiIso_map_iff_of_preservesHomology ((affineCochains Sh).map f) (R₀))
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (restrictAlternating.symm.app X) (restrictAlternating.symm.app Y)
      (restrictAlternating.symm.hom.naturality f).symm)

theorem extendedLimit_quasiIso {X Y : HN} (f : X ⟶ Y)
    (hf : QuasiIso (Amap (taylorMap f))) :
    QuasiIso (Amap (extendedLimitMap f)) := by
  apply (detect _).mp
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have h : IsIso (Q.map (Amap (taylorMap f))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have e := congrArg (AH ⋙ Q).map (extendedIdentification_natural f)
  rw [Functor.map_comp, Functor.map_comp] at e
  apply (isIso_comp_left_iff ((AH ⋙ Q).map (extendedIdentification X).hom) _).mp
  erw [← e]
  exact IsIso.comp_isIso' h (inferInstanceAs (IsIso ((AH ⋙ Q).map (extendedIdentification Y).hom)))

end Masullo.Complete.EInfinity.AbsoluteTaylor
