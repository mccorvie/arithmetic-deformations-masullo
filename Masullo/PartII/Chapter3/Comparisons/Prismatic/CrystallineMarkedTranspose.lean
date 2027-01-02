module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransposeModels
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections

/-!
# The adjoint of the marked crystalline comparison

Complete, Theorem II.3.8.2.1, pp. 208–209. Both resolutions are resolutions
of entire diagrams on chart-simplex pairs.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicGeometry Masullo.Roos
open Masullo.Foundations.PrismaticSite Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower.Marked Prismatic CochainComplex.DerivedExtensionScalars Transpose
attribute [local instance] HasDerivedCategory.standard

universe u

section Derived
variable {I : Type u} [SmallCategory I] {R S : Type u} [CommRing R] [CommRing S]
  (q : R →+* S) {V : I ⥤ ModuleCat.{u} R} {W : I ⥤ ModuleCat.{u} S}
  (a : V ⟶ W ⋙ ModuleCat.restrictScalars q)

local notation "U" => ModuleCat.restrictScalars q
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "C" M:arg => HomologicalComplex.extend (Functor.obj complexFunctor M)
  ComplexShape.embeddingUpNat
attribute [local instance] Transpose.extensionAdditive

/-- Compare the lifted section map with the derived tensor comparison. The
formula for the termwise map is checked in each degree before localization. -/
theorem transpose_on_sections (J : InjectiveResolution V) (K : InjectiveResolution W)
    (g : (mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C V) ⟶ C W)
    (h : ∀ i, (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv ((C V).X i) ((C W).X i)
      (g.f i) = (cochainMap q a).f i) :
    let P := ModuleCat.uliftFunctor.{u+1,u} R
    let T := ModuleCat.uliftFunctor.{u+1,u} S
    let F := totalDerivedExtensionScalars.{u,u,u+1} q
    F.adjunction.homEquiv (P.mapDerivedCategory.obj (Q.obj (C V))) (largeSections K)
      ((F.functor.map (P.mapDerivedCategoryFactors.hom.app (C V)) ≫
       F.comparison.app ((mc P).obj (C V)) ≫ Q.map (tensorIso q (C V)).hom ≫
       T.mapDerivedCategoryFactors.inv.app ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C V)) ≫
       T.mapDerivedCategory.map (Q.map g)) ≫ T.mapDerivedCategory.map (realize K)) =
      P.mapDerivedCategory.map (realize J) ≫ P.mapDerivedCategory.map (CrystallineTower.sectionMap q a J K) ≫
        (exchange q).hom.app (diagramSections K) := by
  intro P T F
  have w := (exchange q).hom.naturality (realize K)
  dsimp only [Functor.comp_map] at w
  erw [Adjunction.homEquiv_naturality_right, raised_transpose q _ _ g (cochainMap q a) h,
    Category.assoc, ← w, ← P.mapDerivedCategory.map_comp_assoc, ← P.mapDerivedCategory.map_comp_assoc,
    realize_sectionMap, Category.assoc]
  rfl

end Derived

section Marked
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "q" => Ideal.Quotient.mk (IB)
local notation "π₀" => crystallineProjection p N
local notation "V" => M.algebras ⋙ forgetMod B

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Identify the source of the
marked reduction by the specified integral resolution on all chart-simplex pairs. -/
@[expose] def resolvedSectionsIso (J : InjectiveResolution (V))
    (K : InjectiveResolution M.fibreModules) :
    (ext π₀).obj (largeSections J) ≅ largeSections K :=
  (ext π₀).mapIso ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.mapIso
    (resolution J)).symm ≪≫ sectionsIso M K

/-- The class modulo the extended ideal, simultaneously on all marked terms. -/
@[expose] def markedClass : V ⟶ M.fibreModules ⋙ ModuleCat.restrictScalars q :=
  classMap (IB) M.algebras

/-- Postcomposition with the resolution map induced by the completed PD
identification acts on the transpose by the restricted diagram isomorphism. -/
theorem completed_transpose (J : InjectiveResolution (V))
    (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (MarkedFamily.completedModules p N f))
    (h : (extAdj π₀).homEquiv _ _ (resolvedSectionsIso M J K).hom =
      largeProjection q (markedClass M) J K) :
    (extAdj π₀).homEquiv _ _
        ((resolvedSectionsIso M J K ≪≫ M.sectionsCompletedIso K L).hom) =
      largeProjection q (markedClass M ≫
        Functor.whiskerRight M.fibreModuleIso.hom (ModuleCat.restrictScalars q)) J L := by
  let x : InjectiveResolution.Hom K L M.fibreModuleIso.hom :=
    ⟨InjectiveResolution.desc M.fibreModuleIso.hom L K,
      congr($(InjectiveResolution.desc_commutes M.fibreModuleIso.hom L K).f 0)⟩
  erw [Iso.trans_hom, Adjunction.homEquiv_naturality_right, h]
  exact largeProjection_natural q (markedClass M) J x

end Marked
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
