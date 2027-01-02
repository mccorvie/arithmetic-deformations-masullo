module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Terms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_OpenLocalization
public import Mathlib.Algebra.Category.ModuleCat.Localization

/-!
# Relative forms on opens containing a localization

The two coordinate rings admit the same localization. The two modules
of forms therefore also have a common localization, with compatibility
given by the composition law for pullback on forms.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry

universe u

variable {B : Type u} [CommRing B]

/-- Detect invertibility after localization by a common target. -/
theorem common_localization (S : Submonoid B) {M N P : ModuleCat.{u} B}
    (f : M ⟶ N) (g : N ⟶ P) (j : M ⟶ P) (h : j = f ≫ g)
    (hg : IsLocalizedModule S g.hom) (hj : IsLocalizedModule S j.hom) :
    IsIso ((ModuleCat.localizedModuleFunctor S).map f) := by
  have e : IsLocalizedModule.map S j.hom g.hom f.hom = LinearMap.id := by
    apply IsLocalizedModule.ext S j.hom (IsLocalizedModule.map_units g.hom)
    rw [IsLocalizedModule.map_comp, LinearMap.id_comp, h]
    rfl
  have hb : Function.Bijective (IsLocalizedModule.map S j.hom g.hom f.hom) :=
    e.symm ▸ Function.bijective_id
  have hc := (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (S := S) j.hom g.hom).mp hb
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (S := S)
      (M.localizedModuleMkLinearMap S) (N.localizedModuleMkLinearMap S)).mpr hc)

variable (D : Type u) [CommRing D] (B : Type u) [CommRing B]
  {A C : Type u} [CommRing A] [CommRing C]
  [Algebra D A] [Algebra D C] [Algebra B A] [Algebra B C]

private theorem termMap_common (T : Type u) [CommRing T] [Algebra D T] [Algebra B T]
    [Algebra A T] [Algebra C T] [IsScalarTower D A T] [IsScalarTower B A T]
    [IsScalarTower D C T] [IsScalarTower B C T]
    (f : A →+* C) (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C)
    (l : (algebraMap C T).comp f = algebraMap A T)
    (S : Submonoid B) [IsLocalization (Algebra.algebraMapSubmonoid A S) T]
    [IsLocalization (Algebra.algebraMapSubmonoid C S) T] (k : ℕ) :
    IsIso ((ModuleCat.localizedModuleFunctor S).map (termMap D B f h e k)) :=
  common_localization S _ _ _
    (termMap_comp D B f (algebraMap C T) (algebraMap A T) h e
      (IsScalarTower.algebraMap_eq D C T).symm (IsScalarTower.algebraMap_eq B C T).symm
      (IsScalarTower.algebraMap_eq D A T).symm (IsScalarTower.algebraMap_eq B A T).symm l.symm k)
    (termMap_localization D B C T S k) (termMap_localization D B A T S k)

private theorem termMap_factor (f : A →+* C) (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))] (S : Submonoid B)
    (T : Type u) [CommRing T] [Algebra A T] [IsLocalization (Algebra.algebraMapSubmonoid A S) T]
    (g : C →+* T) (hg : g.comp f = algebraMap A T) (k : ℕ) :
    IsIso ((ModuleCat.localizedModuleFunctor S).map (termMap D B f h e k)) := by
  let := f.toAlgebra
  have : IsScalarTower B A C := IsScalarTower.of_algebraMap_eq' e.symm
  let M := Algebra.algebraMapSubmonoid A S
  have ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) := ‹_›
  let := g.toAlgebra
  let := ((algebraMap A T).comp (algebraMap D A)).toAlgebra
  let := ((algebraMap A T).comp (algebraMap B A)).toAlgebra
  have : IsScalarTower D A T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B A T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq' hg.symm
  have : IsScalarTower D C T := IsScalarTower.of_algebraMap_eq' (by
    change (algebraMap A T).comp (algebraMap D A) = g.comp (algebraMap D C)
    rw [← h, ← RingHom.comp_assoc, show g.comp f = algebraMap A T from hg])
  have : IsScalarTower B C T := IsScalarTower.of_algebraMap_eq' (by
    change (algebraMap A T).comp (algebraMap B A) = g.comp (algebraMap B C)
    rw [← e, ← RingHom.comp_assoc, show g.comp f = algebraMap A T from hg])
  have : IsLocalization (Algebra.algebraMapSubmonoid C S) T := by
    rw [← Algebra.algebraMapSubmonoid_map_map (A := A)]
    exact localize_open M C T
  exact termMap_common D B T f h e hg S k

/-- On the fixed test B the restriction in each degree becomes invertible
at S whenever the target open contains the localized source. -/
theorem termMap_open (f : A →+* C) (h : f.comp (algebraMap D A) = algebraMap D C)
    (e : f.comp (algebraMap B A) = algebraMap B C)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    (S : Submonoid B)
    (hr : Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization (Algebra.algebraMapSubmonoid A S))))) ⊆
      Set.range (Spec.map (CommRingCat.ofHom f))) (k : ℕ) :
    IsIso ((ModuleCat.localizedModuleFunctor S).map (termMap D B f h e k)) := by
  let := f.toAlgebra
  let M := Algebra.algebraMapSubmonoid A S
  let T := Localization M
  have ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) := ‹_›
  obtain ⟨g, hg⟩ := open_factor M C hr
  exact termMap_factor D B f h e S T g hg k

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
