module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTransposeScalar_Cones

/-!
# Restricting the transpose on the whole PD tower

Complete II.3.8.2.1, pp. 208–209. Apply the cone calculation to the section
isomorphism and extend to every derived source by naturality.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
open CategoryTheory CategoryTheory.Limits DerivedCategory Coherent Marked Evaluation
attribute [local instance] HasDerivedCategory.standard
universe u
variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S] (q : S →+* S)

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "sc" F:arg => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0
local notation "s" => CochainComplex.singleFunctor _ (0 : ℤ)
local notation "D" => doubleConstant C S
local notation "F" => towerLift C S

section Post

variable {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} {Z : DerivedCategory (ModuleCat.{u+1} S)}

private theorem naturalThrough {T₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (t : T ⟶ T₂)
    {Y : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S) ℤ}
    (a : (s).obj T₂ ⟶ Y)
    (b : (s).obj ((twist.{u,u} C q).obj T₂) ⟶ (mc (twist.{u,u} C q)).obj Y)
    [IsIso b]
    (h : (sc (twist.{u,u} C q)).hom.app T₂ ≫ b = (mc (twist.{u,u} C q)).map a) :
    (mc (twist.{u,u+1} C q)).map ((mc (F)).map ((s).map t)) ≫ (scalarSingle q T₂).hom =
      (scalarSingle q T).hom ≫ (mc (F)).map ((s).map ((twist.{u,u} C q).map t)) := by
  have k := (sc (twist.{u,u} C q)).hom.naturality t
  simp only [Functor.comp_map] at k
  have e := singleLeg q (T := T) ((s).map t ≫ a)
    ((s).map ((twist.{u,u} C q).map t) ≫ b) (by
      erw [← Category.assoc, ← k, Category.assoc, h, Functor.map_comp])
  apply (cancel_mono ((mc (F)).map b)).mp
  rw [Category.assoc, singleLeg q a b h, Category.assoc, ← (mc (F)).map_comp,
    e, (mc (F)).map_comp]
  exact ((mc (twist.{u,u+1} C q)).map_comp _ _).symm

private theorem scalarSingle_natural {T₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (t : T ⟶ T₂) :
    (mc (twist.{u,u+1} C q)).map ((mc (F)).map ((s).map t)) ≫ (scalarSingle q T₂).hom =
      (scalarSingle q T).hom ≫ (mc (F)).map ((s).map ((twist.{u,u} C q).map t)) := by
  exact naturalThrough q t (Y := (s).obj T₂) (𝟙 _)
    ((sc (twist.{u,u} C q)).inv.app T₂)
    ((Iso.hom_inv_id_app _ _).trans ((mc (twist.{u,u} C q)).map_id _).symm)

theorem scalarMap_post {T₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} S} (t : T ⟶ T₂)
    (a : (D).mapDerivedCategory.obj Z ⟶ Q.obj ((mc (F)).obj ((s).obj T))) :
    scalarMap q (T := T₂) (a ≫ Q.map ((mc (F)).map ((s).map t))) =
      scalarMap q a ≫ Q.map ((mc (F)).map ((s).map ((twist.{u,u} C q).map t))) := by
  unfold scalarMap
  rw [scalarTarget_hom, scalarTarget_hom, Functor.map_comp, Category.assoc,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Category.assoc,
    Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp, scalarSingle_natural]

end Post

section Completion

local notation "W" => Functor.obj (Functor.whiskeringRight C (ModuleCat S) (ModuleCat S))
  (ModuleCat.restrictScalars q)
variable {P : C ⥤ ModuleCat.{u} S} (K : InjectiveResolution P)

private theorem scalarCompleted :
    scalarMap q (Z := largeSections K) (T := (Functor.const ℕᵒᵖ).obj P)
      ((D).mapDerivedCategory.map (largeLimitIso K).inv ≫ completedTranspose K) =
      (D).mapDerivedCategory.map (scalarSections q K) ≫
        coneValue ((sc (W)).inv.app P ≫ (mc (W)).map K.ι') := by
  rw [scalarMap_pre]
  unfold scalarSections
  erw [(D).mapDerivedCategory.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (scalarMap_coneValue q K.ι')

end Completion

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline TauCeti DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite Coherent Marked
open scoped Simplicial
universe u
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "U" => ModuleCat.restrictScalars (basePhi p N)
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)
local notation "TT" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "E" => MarkedFamily.completedModules p N f
local notation "D" => doubleConstant Index S
local notation "F" => Evaluation.towerLift Index S
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

/-- Restriction of the transpose of the PD section isomorphism, computed
directly on the original completed resolution. -/
theorem scalarMap_pdSectionsIso
    (K : InjectiveResolution (E)) (I : InjectiveResolution (TT)) :
    scalarMap (basePhi p N) (transpose I (pdSectionsIso p N f K I).hom) =
      (D).mapDerivedCategory.map (scalarSections (basePhi p N) K) ≫
        coneValue ((HomologicalComplex.singleMapHomologicalComplex (W) (.up ℤ) 0).inv.app (E) ≫
          (mc (W)).map K.ι') ≫
        Q.map ((mc (F)).map ((single).map (Functor.whiskerRight (pdCone p N f) (W)))) := by
  rw [pdSectionsIso_transpose, ← Category.assoc, scalarMap_post, scalarCompleted]
  exact Category.assoc _ _ _

/-- Paper: Complete II.3.8.2.1, p. 208. Restrict the transpose of any map
into the PD limit by factoring through the completed sections. -/
theorem scalarMap_transpose
    (K : InjectiveResolution (E)) (I : InjectiveResolution (TT))
    {Z : DerivedCategory (ModuleCat.{u+1} S)} (g : Z ⟶ coherentLimit I) :
    scalarMap (basePhi p N) (transpose I g) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map
          (g ≫ (pdSectionsIso p N f K I).inv)) ≫
      (D).mapDerivedCategory.map (scalarSections (basePhi p N) K) ≫
        coneValue ((HomologicalComplex.singleMapHomologicalComplex (W) (.up ℤ) 0).inv.app (E) ≫
          (mc (W)).map K.ι') ≫
        Q.map ((mc (F)).map ((single).map (Functor.whiskerRight (pdCone p N f) (W)))) := by
  rw [← scalarMap_pdSectionsIso p N f K I]
  refine Eq.trans ?_ (scalarMap_pre (basePhi p N) (g ≫ (pdSectionsIso p N f K I).inv)
    (transpose I (pdSectionsIso p N f K I).hom))
  erw [← transpose_pre, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete II.3.8.2.1, p. 208. Transposition commutes with restriction
along the base Frobenius, on arbitrary maps to the coherent PD limit. -/
theorem transpose_pdRestriction_scalar
    (K : InjectiveResolution (E)) (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT)) (H : InjectiveResolution (TT ⋙ W))
    {Z : DerivedCategory (ModuleCat.{u+1} S)} (g : Z ⟶ coherentLimit I) :
    transpose H
      ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map g ≫
        (pdRestriction p N f K J I H).hom) =
      scalarMap (basePhi p N) (transpose I g) := by
  have hs : scalarSections (basePhi p N) K = restrictionSource (basePhi p N) K := by
    rw [scalarSections_eq]
    unfold restrictionSource
    rw [liftRestrictIso_def]
    rfl
  rw [transpose_pdRestriction_strict, scalarMap_transpose p N f K I, hs]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
