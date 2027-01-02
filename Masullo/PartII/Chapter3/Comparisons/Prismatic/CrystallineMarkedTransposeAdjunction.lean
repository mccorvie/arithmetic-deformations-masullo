module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTranspose

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory CategoryTheory.Limits DerivedCategory AlgebraicGeometry Masullo.Roos
open Masullo.Foundations.PrismaticSite Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open CrystallineTower.Marked Prismatic CochainComplex.DerivedExtensionScalars Transpose
open HomologicalComplex Masullo.PartII.Chapter2
attribute [local instance] HasDerivedCategory.standard Transpose.extensionAdditive
universe u

section Computation
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "C" M:arg => HomologicalComplex.extend (Functor.obj complexFunctor M)
  ComplexShape.embeddingUpNat

private theorem realize_roos {V : I ⥤ ModuleCat.{u} R} (J : InjectiveResolution V) :
    realize J ≫ (resolution J).inv = (roosIso V).inv := by
  erw [resolution_inv, roosIso_inv]
  exact realize_unit J

variable (H : Ideal R) (L : I ⥤ CommAlgCat.{u} R)
local notation "S" => R ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "V" => L ⋙ forgetMod R
local notation "W" => L ⋙ cartierFibre H ⋙ forgetMod (S)
local notation "E" => ModuleCat.extendScalars q
local notation "emb" => ComplexShape.embeddingUpNat

private theorem component (i : ℤ) :
    (ModuleCat.extendRestrictScalarsAdj.{u} q).homEquiv ((C (V)).X i) ((C (W)).X i)
      ((ordinaryMap H L).f i) = (cochainMap q (classMap H L)).f i := by
  apply ordinaryMap_unit
  · intro n
    erw [reduceProducts_f, Equiv.apply_symm_apply]
    rfl
  · intro j x
    exact baseFibreIso_hom_mk H (L.obj j) x

private def smallModel (h : Regular H (V)) :
    (derivedBaseChange q).obj (derivedRow (V)) ≅
      Q.obj ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C (V))) :=
  have hi := comparison_regular.{u,0} H (C (V)) (h.imp_right (by
    rintro ⟨d, hd, he, hr⟩
    exact ⟨d, hd, he, cochains_regular (V) d hr⟩))
  (derivedBaseChange q).mapIso (roosIso (V)) ≪≫
    @asIso _ _ _ _ ((totalDerivedExtensionScalars.{u,u,0} q).comparison.app (C (V))) hi

private theorem raw_reduction (h : Regular H (V)) :
    let F := (totalDerivedExtensionScalars.{u,u,u+1} q)
    let P := ModuleCat.uliftFunctor.{u+1,u} R
    let T := ModuleCat.uliftFunctor.{u+1,u} (S)
    let s := smallModel H L h
    let b := (Functor.isoWhiskerLeft L (baseFibreIso H)).inv
    (fibreReductionIso H L h).hom =
      ((F.functor.map (P.mapDerivedCategory.map (roosIso (V)).hom ≫
        P.mapDerivedCategoryFactors.hom.app (C (V))) ≫
        F.comparison.app ((mc P).obj (C (V))) ≫ Q.map (tensorIso q (C (V))).hom ≫
        T.mapDerivedCategoryFactors.inv.app ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C (V)))) ≫
        T.mapDerivedCategory.map s.inv) ≫
        T.mapDerivedCategory.map ((s.hom ≫
          Q.map ((mapHomologicalComplexExtendIso (E) (complexFunctor.obj (V)) emb).inv ≫
            extendMap (reduceProducts H (V)) emb) ≫
          (roosIso ((V) ⋙ E)).inv) ≫ (row I (S)).map b) := by
  have hp : ∃ d : R, H = Ideal.span {d} := by
    rcases h with hb | ⟨d, _, hd, _⟩
    · exact ⟨0, hb.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨d, hd⟩
  have e := fibreReductionIso_hom H L h hp
  dsimp only at e
  erw [ordinary_hom] at e
  exact e

private theorem reduction_calc (h : Regular H (V)) (K : InjectiveResolution (W)) :
    let P := ModuleCat.uliftFunctor.{u+1,u} R
    let T := ModuleCat.uliftFunctor.{u+1,u} (S)
    let F := totalDerivedExtensionScalars.{u,u,u+1} q
    F.functor.map (P.mapDerivedCategory.map (roosIso (V)).inv) ≫
      (fibreReductionIso H L h).hom ≫ T.mapDerivedCategory.map (resolution K).hom =
      (F.functor.map (P.mapDerivedCategoryFactors.hom.app (C (V))) ≫
       F.comparison.app ((mc P).obj (C (V))) ≫ Q.map (tensorIso q (C (V))).hom ≫
       T.mapDerivedCategoryFactors.inv.app ((mc (ModuleCat.extendScalars.{u,u,u} q)).obj (C (V))) ≫
       T.mapDerivedCategory.map (Q.map (ordinaryMap H L))) ≫ T.mapDerivedCategory.map (realize K) := by
  intro P T F
  let b := (Functor.isoWhiskerLeft L (baseFibreIso H)).inv
  have w : (roosIso ((V) ⋙ E)).inv ≫ (row I (S)).map b =
      Q.map (extendMap (complexFunctor.map b) emb) ≫ (roosIso (W)).inv := by
    erw [← cancel_mono (roosIso (W)).hom, Category.assoc, roosIso_natural b, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e := raw_reduction H L h
  dsimp only at e
  rw [e]
  erw [Category.assoc _ _ (T.mapDerivedCategory.map (resolution K).hom),
    Category.assoc _ (T.mapDerivedCategory.map (smallModel H L h).inv),
    Category.assoc (F.functor.map (_ ≫ _))]
  erw [← F.functor.map_comp_assoc, ← Category.assoc (P.mapDerivedCategory.map (roosIso (V)).inv),
    ← P.mapDerivedCategory.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← T.mapDerivedCategory.map_comp_assoc (smallModel H L h).inv,
    Category.assoc _ _ ((row I (S)).map b), Category.assoc _ _ ((row I (S)).map b),
    (smallModel H L h).inv_hom_id_assoc, w]
  have r : (roosIso (W)).inv ≫ (resolution K).hom = realize K := by
    erw [← realize_roos K, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← T.mapDerivedCategory.map_comp _ (resolution K).hom, Category.assoc (Q.map _),
    Category.assoc (Q.map _), r]
  unfold ordinaryMap
  rw [← Category.assoc (mapHomologicalComplexExtendIso (E) _ emb).inv]
  erw [Q.map_comp (_ ≫ _) (extendMap _ _), ← Category.assoc _ _ (realize K),
    T.mapDerivedCategory.map_comp _ (realize K), Category.assoc (F.functor.map _) _ (T.mapDerivedCategory.map (realize K)),
    Category.assoc (F.comparison.app _), Category.assoc (Q.map (tensorIso q _).hom),
    Category.assoc (F.comparison.app _), Category.assoc (Q.map (tensorIso q _).hom),
    Category.assoc (T.mapDerivedCategoryFactors.inv.app _)]
  rfl

end Computation

section Compute
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
variable (H : Ideal R) (L : I ⥤ CommAlgCat.{u} R)
local notation "S" => R ⧸ H
local notation "q" => Ideal.Quotient.mk H
local notation "V" => L ⋙ forgetMod R
local notation "W" => L ⋙ cartierFibre H ⋙ forgetMod (S)

private theorem fibre_transpose (h : Regular H (V))
    (J : InjectiveResolution (V)) (K : InjectiveResolution (W)) :
    let P := ModuleCat.uliftFunctor.{u+1,u} R
    let T := ModuleCat.uliftFunctor.{u+1,u} (S)
    let F := totalDerivedExtensionScalars.{u,u,u+1} q
    F.adjunction.homEquiv (largeSections J) (largeSections K)
      (F.functor.map (P.mapDerivedCategory.map (resolution J).inv) ≫
        (fibreReductionIso H L h).hom ≫ T.mapDerivedCategory.map (resolution K).hom) =
      largeProjection q (classMap H L) J K := by
  intro P T F
  have := realize_isIso J
  apply (cancel_epi (P.mapDerivedCategory.map (realize J))).mp
  erw [← Adjunction.homEquiv_naturality_left, ← F.functor.map_comp_assoc,
    ← P.mapDerivedCategory.map_comp, realize_roos J, reduction_calc H L h K]
  unfold largeProjection
  rw [CrystallineTower.liftRestrictIso_def]
  exact transpose_on_sections q (classMap H L) J K (ordinaryMap H L) (component H L)

end Compute

section Marked
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "q" => Ideal.Quotient.mk (IB)
local notation "π₀" => crystallineProjection p N
local notation "V" => M.algebras ⋙ forgetMod B

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The transpose on the marked fibre
is the projection on the whole diagram of integral terms. -/
theorem resolvedSectionsIso_transpose (J : InjectiveResolution (V))
    (K : InjectiveResolution M.fibreModules) :
    (extAdj π₀).homEquiv _ _ (resolvedSectionsIso M J K).hom =
      largeProjection q (markedClass M) J K := by
  unfold resolvedSectionsIso
  erw [Iso.trans_hom, sectionsIso_hom]
  exact fibre_transpose (IB) M.algebras (marked_kernel M) J K

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The transpose to the
completed diagram is induced by reduction followed by the PD identification. -/
theorem resolvedCompletedIso_transpose (J : InjectiveResolution (V))
    (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (MarkedFamily.completedModules p N f)) :
    (extAdj π₀).homEquiv _ _
        ((resolvedSectionsIso M J K ≪≫ M.sectionsCompletedIso K L).hom) =
      largeProjection q (markedClass M ≫
        Functor.whiskerRight M.fibreModuleIso.hom (ModuleCat.restrictScalars q)) J L :=
  completed_transpose M J K L (resolvedSectionsIso_transpose M J K)

end Marked
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
