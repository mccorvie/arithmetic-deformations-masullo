module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparisonReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_MarkedFibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Changes

/-!
# From the reduced marked row to the crystalline sections

Complete, Theorem II.3.8.2.1, pp. 208–209. The comparison is natural both
in the marking of the Adams diagonals and in the injective resolution.
The last step takes the source comparison as an explicit argument.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

open CrystallineTower.Marked NerveRoos ChaoticNerve HodgeTateChart
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "π₀" => crystallineProjection p N
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))

open CrystallineTower.Marked.MarkedFamily
local notation "J" => DiagonalChart f × SimplexCategory
local notation "ΔΓ" => RGammaDelta 𝐏 (adamsOver p N f)

/-- Reduction to the marked fibre, on the integral derived row. -/
def markedReduction :
    (ext π₀).obj ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
        (derivedRow (M.algebras ⋙ forgetMod B))) ≅
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj (derivedRow M.fibreModules) :=
  fibreReductionIso IB M.algebras (marked_kernel M)

/-- Compute the raised row by the resolution used for the sections of the tower. -/
def markedResolution (K : InjectiveResolution M.fibreModules) :
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj (derivedRow M.fibreModules) ≅
      M.sections K :=
  (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso (resolution K)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The fibre and resolution factors
of the comparison, before the identification of the integral source. -/
def sectionsIso (K : InjectiveResolution M.fibreModules) :
    (ext π₀).obj ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (derivedRow (M.algebras ⋙ forgetMod B))) ≅ M.sections K :=
  markedReduction M ≪≫ markedResolution M K

section Maps
variable {M} {P : MarkedFamily p N f} (a : M.algebras ⟶ P.algebras)
  {K : InjectiveResolution M.fibreModules} {L : InjectiveResolution P.fibreModules}

/-- Reduction of the given arrow on algebras induces the map on the fibre rows. -/
theorem markedReduction_natural :
    (ext π₀).map ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
      ((row (J) B).map (Functor.whiskerRight a (forgetMod B)))) ≫ (markedReduction P).hom =
    (markedReduction M).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
      ((row (J) S).map (fibreModuleMap a)) :=
  fibreReductionIso_natural IB (marked_kernel M) (marked_kernel P) a

/-- The resolution square for the actual map on the Cartier fibres. -/
theorem markedResolution_natural (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
      ((row (J) S).map (fibreModuleMap a)) ≫ (markedResolution P L).hom =
    (markedResolution M K).hom ≫ largeMap x :=
  ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map_commSq
    (CommSq.mk (resolution_natural x))).w

/-- Naturality for all maps of the marked algebras and all resolution maps over them. -/
theorem sectionsIso_natural (x : InjectiveResolution.Hom K L (fibreModuleMap a)) :
    (ext π₀).map ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
      ((row (J) B).map (Functor.whiskerRight a (forgetMod B)))) ≫ (sectionsIso P L).hom =
    (sectionsIso M K).hom ≫ largeMap x :=
  ((CommSq.mk (markedReduction_natural a)).vert_comp
    (CommSq.mk (markedResolution_natural a x))).w

end Maps

/-- Keeping the marking fixed, every resolution map over the identity
transports the comparison to the new resolution. -/
theorem sectionsIso_resolution {K L : InjectiveResolution M.fibreModules}
    (x : InjectiveResolution.Hom K L (𝟙 M.fibreModules)) :
    (sectionsIso M K).hom ≫ largeMap x = (sectionsIso M L).hom := by
  have h := resolution_natural x
  erw [(row (J) S).map_id, Category.id_comp] at h
  let F := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
  exact (Category.assoc (markedReduction M).hom (markedResolution M K).hom (largeMap x)).trans
    (congrArg ((markedReduction M).hom ≫ ·)
    ((F.map_comp (resolution K).hom
      (DerivedCategory.Q.map ((lim.mapHomologicalComplex _).map x.hom'))).symm.trans
      (congrArg F.map h.symm)))

section Labels
variable (P : MarkedFamily p N f)

/-- The isomorphism used at the integral boundary, with inverse the reverse change. -/
@[expose] def labels : M.algebras ≅ P.algebras where
  hom := M.change P
  inv := P.change M
  hom_inv_id := (M.change_trans P M).trans M.change_refl
  inv_hom_id := (P.change_trans M P).trans P.change_refl

/-- Apply the row functor to the label change before raising the module universe. -/
@[expose] def labelRow :
    derivedRow (M.algebras ⋙ forgetMod B) ≅ derivedRow (P.algebras ⋙ forgetMod B) :=
  (row (J) B).mapIso (Functor.isoWhiskerRight (labels M P) (forgetMod B))

variable {M P} {K : InjectiveResolution M.fibreModules} {L : InjectiveResolution P.fibreModules}

/-- Simultaneous change of the marked family and resolution. -/
theorem sectionsIso_change (x : InjectiveResolution.Hom K L (fibreModuleMap (M.change P))) :
    (ext π₀).map ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
      (labelRow M P).hom) ≫ (sectionsIso P L).hom =
    (sectionsIso M K).hom ≫ largeMap x :=
  sectionsIso_natural (M.change P) x

/-- Interface for a source expressed using the unexposed `derivedRowIso`.
Only its defining formula at the label isomorphism is needed. -/
theorem sectionsIso_derivedRowIso
    (h : derivedRowIso (Functor.isoWhiskerRight (labels M P) (forgetMod B)) = labelRow M P)
    (x : InjectiveResolution.Hom K L (fibreModuleMap (M.change P))) :
    (ext π₀).map ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
      (derivedRowIso (Functor.isoWhiskerRight (labels M P) (forgetMod B))).hom) ≫
      (sectionsIso P L).hom = (sectionsIso M K).hom ≫ largeMap x := by
  rw [h]
  exact sectionsIso_change x

end Labels

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Precompose the marked
comparison with the geometric base change and a specified integral source map. -/
def twistedSectionsIso (K : InjectiveResolution M.fibreModules)
    (α : ΔΓ ≅ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (derivedRow (M.algebras ⋙ forgetMod B))) :
    RGammaDelta 𝐐 𝐓 ≅ M.sections K := by
  let := instCocontinuous_of_bs_3_12 (π₀)
  exact (globalProjectionComparison p N f (Iso.refl (ΔΓ))).symm ≪≫
    (ext π₀).mapIso α ≪≫ sectionsIso M K

section Composition

private theorem paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z : C} {T V W : D} (b : T ≅ F.obj X) (α : X ≅ Y) (β : X ≅ Z)
    {g : Y ⟶ Z} (h : α.hom ≫ g = β.hom) (s : F.obj Y ≅ V) (t : F.obj Z ≅ W)
    {r : V ⟶ W} (w : F.map g ≫ t.hom = s.hom ≫ r) :
    (b ≪≫ F.mapIso α ≪≫ s).hom ≫ r = (b ≪≫ F.mapIso β ≪≫ t).hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← w, ← F.map_comp_assoc, h]

variable {M} {P : MarkedFamily p N f}
  {K : InjectiveResolution M.fibreModules} {L : InjectiveResolution P.fibreModules}

/-- The square for the integral source gives independence of labels and
resolutions for the composite starting at the twisted prismatic term. -/
theorem twistedSectionsIso_change
    (α : ΔΓ ≅ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (derivedRow (M.algebras ⋙ forgetMod B)))
    (β : ΔΓ ≅ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (derivedRow (P.algebras ⋙ forgetMod B)))
    (h : α.hom ≫ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
      (labelRow M P).hom = β.hom)
    (x : InjectiveResolution.Hom K L (fibreModuleMap (M.change P))) :
    (twistedSectionsIso M K α).hom ≫ largeMap x = (twistedSectionsIso P L β).hom := by
  let := instCocontinuous_of_bs_3_12 (π₀)
  exact paste (ext π₀) (globalProjectionComparison p N f (Iso.refl (ΔΓ))).symm
    α β h (sectionsIso M K) (sectionsIso P L) (sectionsIso_change x)

end Composition

/-- The geometric base change, integral source, and fibre factors of the presentation. -/
theorem twistedSectionsIso_factor (K : InjectiveResolution M.fibreModules)
    (α : ΔΓ ≅ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (derivedRow (M.algebras ⋙ forgetMod B))) :
    letI := instCocontinuous_of_bs_3_12 (π₀)
    twistedSectionsIso M K α =
      (globalProjectionComparison p N f (Iso.refl (ΔΓ))).symm ≪≫
        (ext π₀).mapIso α ≪≫ sectionsIso M K := by rfl

/-- The two arrows of the resolved comparison. -/
theorem sectionsIso_hom (K : InjectiveResolution M.fibreModules) :
    (sectionsIso M K).hom = (fibreReductionIso IB M.algebras (marked_kernel M)).hom ≫
      (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map (resolution K).hom := by rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
