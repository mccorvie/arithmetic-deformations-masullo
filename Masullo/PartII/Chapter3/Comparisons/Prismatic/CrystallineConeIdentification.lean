module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Limit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Comparison

/-!
# Comparing the marked and ordinary completion cones

Paper: Complete II.3.8.2.1, pp. 208–209. The strict square is a square of
natural transformations over all positive exponents. Naturality carries it
to the derived limit before any evaluation at a single precision.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry DerivedCategory Opposite Coherent MarkedFamily
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f] (M : MarkedFamily p N f)

local notation "E" => completedModules p N f
local notation "T" => PrecisionData.positiveTower (pdPrecision p N f)

/-- The two routes from the marked fibre to the tower of ordinary quotients agree
as maps of diagrams. On each component both reduce the same completed element. -/
theorem MarkedFamily.reductionCone_positiveIso :
    M.reductionCone ≫ M.positiveIso.hom =
      (Functor.const ℕᵒᵖ).map M.fibreModuleIso.hom ≫ pdCone p N f :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- Paper: Complete II.3.8.2.1, p. 208. Factor the marked comparison through the
completed diagram and the coherent comparison for the ordinary PD cone. -/
theorem MarkedFamily.sectionsIso_pdCone (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (I : InjectiveResolution T) :
    (M.sectionsIso K I).hom = (M.sectionsCompletedIso K L).hom ≫
      (coherentLimitIso (pdPrecision p N f) (pdCone p N f) (pdCone_exact p N f) L I).hom :=
  coherentLimitIso_natural M.precision M.reductionCone (pdCone p N f)
    M.reductionCone_shortExact (pdCone_exact p N f) M.fibreModuleIso.hom M.positiveIso.hom
    M.reductionCone_positiveIso (extension M.fibreModuleIso.hom K L) (InjectiveResolution.of _) I

open CechClosureAbelian

local notation "I₀" => standardChartResolution p N f
local notation "D₀" => pdCrystallineIso (I₀) (standardFibreResolution p N f)

/-- Paper: Complete II.3.8.2.1, p. 208. The final map out of the limit of the
ordinary cone is the inverse of crystalline evaluation on the PD thickenings. -/
theorem canonicalCrystallineIso_pdCone (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) :
    (canonicalCrystallineIso K).hom = (M.sectionsCompletedIso K L).hom ≫
      (coherentLimitIso (pdPrecision p N f) (pdCone p N f) (pdCone_exact p N f) L I₀).hom ≫
        (D₀).hom := by
  rw [canonicalCrystallineIso_factor, M.sectionsIso_pdCone K L, Category.assoc]

local notation "S" => CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "φ" => basePhi p N
local notation "U" => ModuleCat.restrictScalars φ
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)

section Semilinear

private theorem precomposeProjection {V : Type u} [CommRing V] {C : Type u} [SmallCategory C]
    {P Q : C ⥤ ModuleCat.{u} V} (q : V →+* V) (g : P ⟶ Q)
    (a : Q ⟶ Q ⋙ ModuleCat.restrictScalars q)
    (K : InjectiveResolution P) (L : InjectiveResolution Q) :
    largeMap (extension g K L) ≫ largeProjection q a L L =
      largeProjection q (g ≫ a) K L := by
  rw [largeProjection, largeProjection, largeMap]
  erw [← Functor.map_comp_assoc, sectionMap_pre]
  rfl

end Semilinear

namespace MarkedFamily

/-- The semilinear action on the marked fibre diagram, expressed in PD coordinates. -/
@[expose] def fibreModulePhi : M.fibreModules ⟶ M.fibreModules ⋙ U :=
  M.fibreModuleIso.hom ≫ completedPhi p N f ≫ Functor.whiskerRight M.fibreModuleIso.inv (U)

/-- The action in PD coordinates is the given marked δ-ring Frobenius at each simplex. -/
theorem fibreModulePhi_apply (i : Index) (x : M.fibre.obj i) :
    M.fibreModulePhi.app i x = markedPhi (M.diagram i.1) i.2 x := by
  exact (congrArg (M.fibreIso.inv.app i).hom (M.fibreIso_phi i x).symm).trans
    (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (M.fibreIso.hom_inv_id_app i)) _)

/-- The strict comparison intertwines the marked and completed actions. -/
theorem fibreModuleIso_phi :
    M.fibreModulePhi ≫ Functor.whiskerRight M.fibreModuleIso.hom (U) =
      M.fibreModuleIso.hom ≫ completedPhi p N f := by
  rw [fibreModulePhi, Category.assoc, Category.assoc, ← Functor.whiskerRight_comp,
    Iso.inv_hom_id, Functor.whiskerRight_id', Category.comp_id]

/-- The marked action on derived sections agrees with the one from the completed diagram. -/
theorem sectionsCompletedIso_phi (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) :
    (M.sectionsCompletedIso K L).hom ≫ largeProjection φ (completedPhi p N f) L L =
      largeProjection φ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (M.sectionsCompletedIso K L).hom :=
  (precomposeProjection φ M.fibreModuleIso.hom (completedPhi p N f) K L).trans
    ((congrArg (fun a => largeProjection φ a K L) M.fibreModuleIso_phi.symm).trans
      (largeProjection_natural φ M.fibreModulePhi K
        (extension M.fibreModuleIso.hom K L)).symm)

end MarkedFamily

section Frobenius

private theorem composeActions {C : Type*} [Category* C] (F : C ⥤ C)
    {x y z : C} (g : x ⟶ y) (k : y ⟶ z) (a : x ⟶ F.obj x) (b : y ⟶ F.obj y) (c : z ⟶ F.obj z)
    (h : g ≫ b = a ≫ F.map g) (l : k ≫ c = b ≫ F.map k) :
    (g ≫ k) ≫ c = a ≫ F.map (g ≫ k) := by
  rw [Category.assoc, l, ← Category.assoc, h, Category.assoc, F.map_comp]

private theorem transferAction {C : Type*} [Category* C] (F : C ⥤ C)
    {x y z : C} (g : x ⟶ y) (e : y ≅ z) (a : x ⟶ F.obj x) (b : y ⟶ F.obj y)
    (h : g ≫ b = a ≫ F.map g) :
    (g ≫ e.hom) ≫ e.inv ≫ b ≫ F.map e.hom = a ≫ F.map (g ≫ e.hom) := by
  rw [Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, F.map_comp]

/-- Paper: Complete II.3.8.2.1, p. 208. The map through the completed modules and
the ordinary PD limit intertwines the two semilinear actions. -/
theorem MarkedFamily.completedFactor_phi (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (J : InjectiveResolution (E ⋙ U)) (I : InjectiveResolution T)
    (H : InjectiveResolution (T ⋙ W)) :
    ((M.sectionsCompletedIso K L).hom ≫ (pdSectionsIso p N f L I).hom) ≫
        pdLimitFrobenius p N f L J I H =
      largeProjection φ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map
          ((M.sectionsCompletedIso K L).hom ≫ (pdSectionsIso p N f L I).hom) :=
  composeActions (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory _ _ _ _ _
    (M.sectionsCompletedIso_phi K L) (pdSectionsIso_phi p N f L J I H)

/-- Paper: Complete II.3.8.2.1, p. 208. After crystalline evaluation the action
on the target is expressed via the PD limit. -/
theorem completedCrystallineFactor_phi (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (J : InjectiveResolution (E ⋙ U))
    (H : InjectiveResolution (T ⋙ W)) :
    (((M.sectionsCompletedIso K L).hom ≫ (pdSectionsIso p N f L I₀).hom) ≫ (D₀).hom) ≫
        (D₀).inv ≫ pdLimitFrobenius p N f L J I₀ H ≫
          (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (D₀).hom =
      largeProjection φ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map
          (((M.sectionsCompletedIso K L).hom ≫ (pdSectionsIso p N f L I₀).hom) ≫ (D₀).hom) :=
  transferAction (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory _ (D₀) _ _
    (M.completedFactor_phi K L J I₀ H)

end Frobenius

section Identification

/-- Paper: Complete II.3.8.2.1, p. 208. The marked comparison equals the strict
completed comparison followed by the PD cone comparison for all resolutions. -/
theorem MarkedFamily.sectionsIso_factor (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (I : InjectiveResolution T) :
    (M.sectionsIso K I).hom = (M.sectionsCompletedIso K L).hom ≫ (pdSectionsIso p N f L I).hom := by
  rw [M.sectionsIso_pdCone K L, coherentLimitIso_def]
  rfl

/-- Paper: Complete II.3.8.2.1, p. 208. The canonical crystalline comparison
passes through the completed diagram, the PD limit and inverse evaluation. -/
theorem canonicalCrystallineIso_completed (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) :
    (canonicalCrystallineIso K).hom = (M.sectionsCompletedIso K L).hom ≫
      (pdSectionsIso p N f L I₀).hom ≫ (D₀).hom := by
  rw [canonicalCrystallineIso_factor, M.sectionsIso_factor K L, Category.assoc]

/-- Paper: Complete II.3.8.2.1, p. 208. The marked comparison intertwines
Frobenius on the marked diagram and on the full PD limit. -/
theorem MarkedFamily.sectionsIso_phi (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (J : InjectiveResolution (E ⋙ U)) (I : InjectiveResolution T)
    (H : InjectiveResolution (T ⋙ W)) :
    (M.sectionsIso K I).hom ≫ pdLimitFrobenius p N f L J I H =
      largeProjection φ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (M.sectionsIso K I).hom := by
  rw [M.sectionsIso_factor K L]
  exact M.completedFactor_phi K L J I H

/-- Paper: Complete II.3.8.2.1, p. 208. The canonical comparison intertwines
the marked Frobenius and the PD limit action transported by crystalline evaluation. -/
theorem canonicalCrystallineIso_pdLimitFrobenius (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution E) (J : InjectiveResolution (E ⋙ U))
    (H : InjectiveResolution (T ⋙ W)) :
    (canonicalCrystallineIso K).hom ≫ (D₀).inv ≫ pdLimitFrobenius p N f L J I₀ H ≫
          (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (D₀).hom =
      largeProjection φ M.fibreModulePhi K K ≫
        (ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.map (canonicalCrystallineIso K).hom := by
  have h := (canonicalCrystallineIso_completed M K L).trans (Category.assoc _ _ _).symm
  rw [h]
  exact completedCrystallineFactor_phi M K L J H

end Identification

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
