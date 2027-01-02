module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Alike
import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Discrete

/-!
# Calculating scalar extension on a coherent diagram of complexes

Paper: Complete I.1.6.4.3, p. 46. When the derived comparison with the
termwise tensor is invertible, the entire diagram can be calculated with
that tensor. This includes unbounded complexes.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory HomologicalComplex DerivedCategory SSet SectionLimit CAlgEndpoint
attribute [local instance] modAdditive HasDerivedCategory.standard

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "E" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "L" => Functor.mapHomologicalComplex E (ComplexShape.up ℤ)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "Ch" T:max => CochainComplex (ModuleCat T : Type 1) ℤ


/-- Test extension of a quasi-isomorphism by the two canonical comparison maps. -/
theorem quasiIso_map {K M : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ M)
    (hf : QuasiIso f) (hK : K.KFlat) (hM : IsIso ((derived φ).comparison.app M)) :
    QuasiIso ((L).map f) := by
  let T := derived φ
  have : IsIso (T.comparison.app K) := T.comparison_isIso_of_kFlat K hK
  have : IsIso (T.comparison.app K ≫ Q.map ((L).map f)) := by
    erw [← T.comparison.naturality f]
    have hi : IsIso ((Q ⋙ T.functor).map f) := T.functor.map_isIso (Q.map f)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi hM
  exact (isIso_Q_map_iff_quasiIso _ _).mp (IsIso.of_isIso_comp_left (T.comparison.app K) _)


theorem singleton_flat (T : Type) [CommRing T] :
    Alike (nerveMap (flatCochains T).ι ≫ toSingleton T) (onSingleton T) := by
  have := TotalLoc.quasicategory_singleton T
  let a : (flatCochains T).ι ⋙ flatReplacement T ⟶ 𝟭 (Flat T) :=
    { app X := ObjectProperty.homMk ((flatAugmentation T).app X.obj)
      naturality _ _ f := InducedCategory.hom_ext ((flatAugmentation T).naturality f.hom) }
  refine alike_of_transformation a (onSingleton T) fun X => ?_
  exact (isEquivalence_map_iff _).mp (onSingleton_inverts T _
    ⟨_, _, a.app X, flatAugmentation_quasiIso T X.obj, rfl⟩)

theorem singleton_quasi {J : Type 1} [Category.{0} J] {F G : J ⥤ Ch R}
    (a : F ⟶ G) (h : ∀ j, QuasiIso (a.app j)) :
    Alike (nerveMap F ≫ toSingleton R) (nerveMap G ≫ toSingleton R) := by
  have := TotalLoc.quasicategory_singleton R
  refine alike_of_transformation a (toSingleton R) fun j => ?_
  exact (isEquivalence_map_iff _).mp ((toSingleton_localizes R (TotalLoc.endpoint R).2).isEquivalence_map _
    ⟨_, _, _, (HomologicalComplex.mem_quasiIso_iff _).mpr (h j), rfl⟩)

/-- Compute after applying the actual simplicial functor on singleton fibres. -/
theorem modules_on_complexes {J : Type 1} [Category.{0} J] (F : J ⥤ Ch R)
    (h : ∀ j, IsIso ((derived φ).comparison.app (F.obj j))) :
    Alike ((nerveMap F ≫ toSingleton R) ≫ modules φ)
      (nerveMap (F ⋙ L) ≫ toSingleton S) := by
  have := TotalLoc.quasicategory_singleton S
  let a := Functor.whiskerLeft F (Functor.whiskerRight (flatAugmentation R) (L))
  have ha := singleton_quasi a (fun j =>
    quasiIso_map φ ((flatAugmentation R).app (F.obj j)) (flatAugmentation_quasiIso R _)
      ((flatReplacement R).obj (F.obj j)).property (h j))
  have hb := (singleton_flat S).symm.pre (nerveMap (F ⋙ flatReplacement R ⋙ flat φ))
  have hc := (alike_iff_exists.mpr (modules_onSingleton φ)).pre (nerveMap (F ⋙ flatReplacement R))
  exact hc.trans (hb.trans ha)

end Masullo.Complete.EInfinity.AlgebraScalar
