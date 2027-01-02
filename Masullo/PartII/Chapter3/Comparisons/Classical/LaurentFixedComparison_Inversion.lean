module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Semilinear
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Reduction
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Inverting an element in the derived category

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.3), p. 211 (`2:thm:p-etale`,
lines 17487–17504).

For `e ∈ S` let `invert e` be derived extension of scalars to `S[1/e]`, considered over `S`. The
unit `toInvert e` is the universal map to an object on which `e` acts invertibly
(`toInvert_bijective`). We call a map with this property an inversion of `e`. A map of complexes
which is a localization of modules in every degree is an inversion, since localization is exact.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ElementInversion

open CategoryTheory CochainComplex.DerivedExtensionScalars SemilinearBaseChange
open scoped ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)

section Scalars

variable {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')

/-- Restriction of scalars takes multiplication by `φ s` to multiplication by `s`. -/
theorem restrict_smul (s : S) (X : DerivedCategory (ModuleCat.{u} S')) :
    (res φ).map (φ s • 𝟙 X) = s • 𝟙 ((res φ).obj X) := by
  let K := DerivedCategory.Q.objPreimage X
  let i : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have h : (res φ).map (φ s • 𝟙 (DerivedCategory.Q.obj K)) = s • 𝟙 _ := by
    have h₁ : φ s • 𝟙 (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (φ s • 𝟙 K) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have h₂ : ((U φ).mapHomologicalComplex (.up ℤ)).map (φ s • 𝟙 K) = s • 𝟙 _ := rfl
    have h₃ := (U φ).mapDerivedCategoryFactors.hom.naturality (φ s • 𝟙 K)
    simp only [Functor.comp_map] at h₃
    rw [h₁, ← cancel_mono ((U φ).mapDerivedCategoryFactors.hom.app K), h₃, h₂, Functor.map_smul,
      CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp]
    exact congrArg (s • ·) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h' : φ s • 𝟙 X = i.inv ≫ (φ s • 𝟙 _) ≫ i.hom := by simp
  rw [h', Functor.map_comp, Functor.map_comp, h, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id]

/-- An element of `S` acts invertibly on a restriction of scalars if its image does. -/
theorem restrict_inverts (s : S) {X : DerivedCategory (ModuleCat.{u} S')}
    (h : IsIso (φ s • 𝟙 X)) : IsIso (s • 𝟙 ((res φ).obj X)) := by
  rw [← restrict_smul]
  infer_instance

/-- Invertibility of an element is invariant under isomorphism. -/
theorem inverts_of_iso (s : S) {X Y : DerivedCategory (ModuleCat.{u} S)} (i : X ≅ Y)
    (h : IsIso (s • 𝟙 X)) : IsIso (s • 𝟙 Y) := by
  have e : s • 𝟙 Y = i.inv ≫ (s • 𝟙 X) ≫ i.hom := by simp
  rw [e]
  infer_instance

/-- A unit acts invertibly. -/
theorem inverts_of_isUnit {s : S} (h : IsUnit s) (X : DerivedCategory (ModuleCat.{u} S)) :
    IsIso (s • 𝟙 X) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨(↑t⁻¹ : S) • 𝟙 X, by simp [smul_smul], by simp [smul_smul]⟩

end Scalars

section Homology

variable {S : Type u} [CommRing S]

private theorem homology_linear (n : ℤ) :
    Functor.Linear S (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) n
  have : Functor.Linear S H :=
    ⟨fun f r => ShortComplex.homologyMap_smul
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} S) (.up ℤ) n).map f) r⟩
  let : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{u} S))
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ)) H
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n) :=
    ⟨DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) n⟩
  exact (Localization.functor_linear_iff (DerivedCategory.Q (C := ModuleCat.{u} S))
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ)) S H
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n)).mp inferInstance

end Homology

section Invert

variable {S : Type u} [CommRing S] (e : S)

local notation "q" => algebraMap S (Localization.Away e)

/-- Derived localization at the powers of `e`, considered over the original ring. Localization is
flat, hence this functor inverts `e` on cohomology. -/
@[expose] def invert : DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} S) :=
  scalarExtension q ⋙ res q

/-- The localization map. -/
@[expose] def toInvert : 𝟭 (DerivedCategory (ModuleCat.{u} S)) ⟶ invert e :=
  (scalarAdjunction q).unit

/-- The element `e` is invertible after localization. -/
theorem inverts_invert (X : DerivedCategory (ModuleCat.{u} S)) :
    IsIso (e • 𝟙 ((invert e).obj X)) :=
  restrict_inverts q e (inverts_of_isUnit (IsLocalization.Away.algebraMap_isUnit e) _)

/-- Localization is flat. -/
theorem flat_away : (q).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers e))

/-- The adjunction at the universe level used for the cohomology of flat extensions. -/
private def stacksAdjunction :
    (totalDerivedExtensionScalars.{u,u,u} q).functor ⊣ res q :=
  let D := totalDerivedExtensionScalars.{u,u,u} q
  @derivedExtensionScalarsAdjunction.{u,u,u} _ _ _ _ _ _ _ D.functor D.comparison D.isLeftDerived

/-- Two choices of the total derived functor are isomorphic. -/
private def extensionIso :
    scalarExtension q ≅ (totalDerivedExtensionScalars.{u,u,u} q).functor :=
  (scalarAdjunction q).leftAdjointUniq (stacksAdjunction e)

private theorem counit_isIso : IsIso (scalarAdjunction q).counit :=
  (scalarAdjunction q).isIso_counit_of_iso (Functor.isoWhiskerLeft (res q) (extensionIso e) ≪≫
    RingTheory.TorIndependence.restrictScalarsDerivedExtendIso.{u,u+1} (Submonoid.powers e)
      (A₂ := Localization.Away e))

section Tensor

variable {E : Type u} [CommRing E] [Algebra S E] [IsLocalization (Submonoid.powers e) E]
  {M : Type u} [AddCommGroup M] [Module S M]

include e in
private theorem tensorUnit_localized :
    IsLocalizedModule (Submonoid.powers e) (TensorProduct.mk S E M 1) :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers e) E _).mpr
    (TensorProduct.isBaseChange S M E)

private theorem tensorUnit_bijective (hb : Function.Bijective fun x : M => e • x) :
    Function.Bijective (TensorProduct.mk S E M 1) := by
  have hs (s : Submonoid.powers e) : Function.Bijective fun x : M => s.val • x := by
    obtain ⟨_, n, rfl⟩ := s
    have : (fun x : M => e ^ n • x) = (fun x : M => e • x)^[n] := (smul_iterate e n).symm
    exact this ▸ hb.iterate n
  let f : M →ₗ[S] TensorProduct S E M := TensorProduct.mk S _ M 1
  have hl : IsLocalizedModule (Submonoid.powers e) f := tensorUnit_localized e
  constructor
  · intro x y h
    obtain ⟨s, hs'⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers e) f).mp h
    exact (hs s).injective hs'
  · intro y
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers e) f y
    obtain ⟨z, rfl⟩ := (hs s).surjective x
    refine ⟨z, ?_⟩
    apply (IsLocalizedModule.smul_injective f s)
    exact (f.map_smul s.val z).symm.trans h.symm

private theorem lTensor_bijective {N : Type u} [AddCommGroup N] [Module S N] (f : M →ₗ[S] N)
    (h : IsLocalizedModule (Submonoid.powers e) f) : Function.Bijective (f.lTensor E) := by
  have hM := tensorUnit_localized e (E := E) (M := M)
  have hb := tensorUnit_bijective e (E := E) (M := N)
    ((Module.End.isUnit_iff _).mp (h.map_units ⟨e, Submonoid.mem_powers e⟩))
  have hc : f.lTensor E ∘ₗ TensorProduct.mk S E M 1 = TensorProduct.mk S E N 1 ∘ₗ f :=
    LinearMap.ext fun x => LinearMap.lTensor_tmul E f 1 x
  have hN : IsLocalizedModule (Submonoid.powers e) (f.lTensor E ∘ₗ TensorProduct.mk S E M 1) := by
    rw [hc]
    exact (IsLocalizedModule.comp_iff_of_bijective_left _ _ hb).mpr h
  have hj := IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp (Submonoid.powers e)
    (TensorProduct.mk S E M 1) (f.lTensor E)
  have hj' : (IsLocalizedModule.linearEquiv (Submonoid.powers e) (TensorProduct.mk S E M 1)
    (f.lTensor E ∘ₗ TensorProduct.mk S E M 1) : _ → _) = f.lTensor E := congrArg DFunLike.coe hj
  exact hj' ▸ LinearEquiv.bijective _

end Tensor

private theorem moduleUnit_aux {E : Type u} [CommRing E] (g : S →+* E)
    (hE : letI := g.toAlgebra; IsLocalization (Submonoid.powers e) E)
    (M : ModuleCat.{u} S) (h : IsIso (e • 𝟙 M)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj.{u,u,u} g).unit.app M) := by
  let := g.toAlgebra
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact tensorUnit_bijective e (E := E) (M := M) (ConcreteCategory.bijective_of_isIso (e • 𝟙 M))

private theorem moduleUnit_isIso (M : ModuleCat.{u} S) (h : IsIso (e • 𝟙 M)) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj.{u,u,u} q).unit.app M) :=
  moduleUnit_aux e q (by rw [toAlgebra_algebraMap]; infer_instance) M h

/-- The localization map is an isomorphism if `e` is already invertible. -/
theorem toInvert_isIso {Y : DerivedCategory (ModuleCat.{u} S)} (h : IsIso (e • 𝟙 Y)) :
    IsIso ((toInvert e).app Y) := by
  have hf := flat_away e
  have hi : (toInvert e).app Y ≫ (res q).map ((extensionIso e).hom.app Y) =
      (stacksAdjunction e).unit.app Y := Adjunction.unit_leftAdjointUniq_hom_app _ _ Y
  have hm : IsIso ((res q).map ((extensionIso e).hom.app Y)) :=
    ((res q).mapIso ((extensionIso e).app Y)).isIso_hom
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ ((toInvert e).app Y) _ hm
    (hi ▸ (DerivedCategory.isIso_iff (C := ModuleCat.{u} S) _).mpr ?_)
  intro n
  have hn := RingTheory.TorIndependence.homology_derivedUnit_comp_flatDerivedHomologyIso_hom.{u,u+1}
    q hf n Y
  have hu := moduleUnit_isIso e ((DerivedCategory.homologyFunctor _ n).obj Y) (by
    have : e • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).obj Y) =
      (DerivedCategory.homologyFunctor _ n).map (e • 𝟙 Y) := by
        rw [(homology_linear n).map_smul, CategoryTheory.Functor.map_id]
    rw [this]
    infer_instance)
  rw [← hn] at hu
  exact (isIso_comp_right_iff _ _).mp hu

/-- Maps into an object on which `e` is invertible extend uniquely along the localization map. -/
theorem toInvert_bijective (X : DerivedCategory (ModuleCat.{u} S))
    {Y : DerivedCategory (ModuleCat.{u} S)} (h : IsIso (e • 𝟙 Y)) :
    Function.Bijective fun g : (invert e).obj X ⟶ Y => (toInvert e).app X ≫ g := by
  have hc := counit_isIso e
  have hY := toInvert_isIso e h
  have hr := (scalarAdjunction q).fullyFaithfulROfIsIsoCounit
  constructor
  · intro g g' hg
    obtain ⟨k, hk⟩ := hr.map_surjective (g ≫ (toInvert e).app Y)
    obtain ⟨k', hk'⟩ := hr.map_surjective (g' ≫ (toInvert e).app Y)
    have hkk : k = k' := by
      apply ((scalarAdjunction q).homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hk, hk']
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (toInvert e).app Y) hg).trans (Category.assoc _ _ _))
    exact (cancel_mono ((toInvert e).app Y)).mp
      (hk.symm.trans ((congrArg (res q).map hkk).trans hk'))
  · intro f
    refine ⟨(invert e).map f ≫ inv ((toInvert e).app Y), ?_⟩
    have hn := (toInvert e).naturality f
    exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).mpr hn.symm)

/-- After derived extension of scalars to `S[1/e]` the localization map is an isomorphism. -/
theorem extend_toInvert (X : DerivedCategory (ModuleCat.{u} S)) :
    IsIso ((scalarExtension q).map ((toInvert e).app X)) := by
  have hc := counit_isIso e
  have h := (scalarAdjunction q).left_triangle_components X
  have hi := NatIso.isIso_app_of_isIso (scalarAdjunction q).counit ((scalarExtension q).obj X)
  have h' : IsIso ((scalarExtension q).map ((toInvert e).app X) ≫
      (scalarAdjunction q).counit.app ((scalarExtension q).obj X)) :=
    h ▸ (inferInstance : IsIso (𝟙 ((scalarExtension q).obj X)))
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hi h'

/-- Derived extension of scalars to `S[1/e]` is the exact functor of termwise extension. -/
private def extensionFlatIso :
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (flat_away e)
    scalarExtension q ≅ (ModuleCat.extendScalars.{u,u,u} q).mapDerivedCategory :=
  extensionIso e ≪≫
    RingTheory.TorIndependence.flatDerivedExtensionScalarsIso.{u,u+1} q (flat_away e)

/-- A map `f : X ⟶ Y` in the derived category is an inversion of `e` if `e` acts invertibly on `Y`
and `f` becomes an isomorphism after derived extension of scalars to `S[1/e]`. -/
structure IsInversion {X Y : DerivedCategory (ModuleCat.{u} S)} (f : X ⟶ Y) : Prop where
  /-- The element acts invertibly on the target. -/
  inverts : IsIso (e • 𝟙 Y)
  /-- The map is an isomorphism after localization. -/
  localized : IsIso ((scalarExtension (algebraMap S (Localization.Away e))).map f)

/-- The localization map is an inversion. -/
theorem toInvert_isInversion (X : DerivedCategory (ModuleCat.{u} S)) :
    IsInversion e ((toInvert e).app X) :=
  ⟨inverts_invert e X, extend_toInvert e X⟩

variable {e}

namespace IsInversion

variable {X Y Z : DerivedCategory (ModuleCat.{u} S)} {f : X ⟶ Y}

/-- Composition with an isomorphism of the target. -/
theorem comp_isIso (hf : IsInversion e f) (g : Y ⟶ Z) [IsIso g] : IsInversion e (f ≫ g) := by
  have := hf.localized
  refine ⟨inverts_of_iso e (asIso g) hf.inverts, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- Composition with an isomorphism of the source. -/
theorem isIso_comp (hf : IsInversion e f) (g : Z ⟶ X) [IsIso g] : IsInversion e (g ≫ f) := by
  have := hf.localized
  refine ⟨hf.inverts, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- The target of an inversion is the localization of its source. -/
def iso (hf : IsInversion e f) : (invert e).obj X ≅ Y :=
  (res q).mapIso (@asIso _ _ _ _ _ hf.localized) ≪≫
    (@asIso _ _ _ _ ((toInvert e).app Y) (toInvert_isIso e hf.inverts)).symm

/-- The identification of the target is compatible with the maps from the source. -/
theorem toInvert_iso (hf : IsInversion e f) : (toInvert e).app X ≫ hf.iso.hom = f := by
  let i := @asIso _ _ _ _ ((toInvert e).app Y) (toInvert_isIso e hf.inverts)
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq i).mpr ((toInvert e).naturality f).symm)

/-- Maps into an object on which `e` is invertible extend uniquely along an inversion of `e`. -/
theorem bijective (hf : IsInversion e f) (h : IsIso (e • 𝟙 Z)) :
    Function.Bijective fun g : Y ⟶ Z => f ≫ g := by
  have hb := toInvert_bijective e X h
  have he (g : Y ⟶ Z) : f ≫ g = (toInvert e).app X ≫ hf.iso.hom ≫ g :=
    (congrArg (· ≫ g) hf.toInvert_iso).symm.trans (Category.assoc _ _ _)
  constructor
  · intro g g' hg
    exact (cancel_epi hf.iso.hom).mp (hb.injective ((he g).symm.trans (hg.trans (he g'))))
  · intro k
    obtain ⟨g, hg⟩ := hb.surjective k
    exact ⟨hf.iso.inv ≫ g, (he _).trans ((congrArg _ (hf.iso.hom_inv_id_assoc g)).trans hg)⟩

/-- Derived reduction of an inversion of `e` is an inversion of `e`, also in the presence of
torsion. -/
theorem reduce (hf : IsInversion e f) (m : ℕ) :
    IsInversion e ((FiniteFixed.derivedReduction m).map f) := by
  have hl := FiniteFixed.derivedReduction_linear (C := ModuleCat.{u} S) m S
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (flat_away e)
  have h₁ := hf.inverts
  have h₂ := hf.localized
  have i {A B : DerivedCategory (ModuleCat.{u} S)} (g : A ⟶ B) :=
    (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (extensionFlatIso e) (Arrow.mk g))
  constructor
  · have : e • 𝟙 ((FiniteFixed.derivedReduction m).obj Y) =
        (FiniteFixed.derivedReduction m).map (e • 𝟙 Y) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [this]
    infer_instance
  · exact (i _).mpr (FiniteFixed.isIso_map_derivedReduction _ m f ((i f).mp h₂))

end IsInversion

private theorem localized_aux {E : Type u} [CommRing E] (g : S →+* E)
    (hE : letI := g.toAlgebra; IsLocalization (Submonoid.powers e) E)
    {M N : ModuleCat.{u} S} (f : M ⟶ N) (h : IsLocalizedModule (Submonoid.powers e) f.hom) :
    IsIso ((ModuleCat.extendScalars.{u,u,u} g).map f) := by
  let := g.toAlgebra
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact lTensor_bijective e (E := E) f.hom h

/-- A map of complexes which is a localization of modules in every degree is an inversion. -/
theorem isInversion_of_terms {K L : CochainComplex (ModuleCat.{u} S) ℤ} (f : K ⟶ L)
    (h : ∀ i, IsLocalizedModule (Submonoid.powers e) (f.f i).hom) :
    IsInversion e (DerivedCategory.Q.map f) := by
  constructor
  · have hi (i : ℤ) : IsIso (e • 𝟙 (L.X i)) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact (Module.End.isUnit_iff _).mp
        ((h i).map_units ⟨e, Submonoid.mem_powers e⟩)
    have : ∀ i, IsIso ((e • 𝟙 L).f i) := hi
    have hL : IsIso (e • 𝟙 L) := HomologicalComplex.Hom.isIso_of_components _
    have : e • 𝟙 (DerivedCategory.Q.obj L) = DerivedCategory.Q.map (e • 𝟙 L) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [this]
    infer_instance
  · have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (flat_away e)
    let T := ModuleCat.extendScalars.{u,u,u} q
    have hi (i : ℤ) : IsIso (((T.mapHomologicalComplex (.up ℤ)).map f).f i) :=
      localized_aux q (by rw [toAlgebra_algebraMap]; infer_instance) (f.f i) (h i)
    have hT : IsIso ((T.mapHomologicalComplex (.up ℤ)).map f) :=
      HomologicalComplex.Hom.isIso_of_components _
    have h₁ : IsIso (T.mapDerivedCategory.map (DerivedCategory.Q.map f)) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (Arrow.isoOfNatIso T.mapDerivedCategoryFactors (Arrow.mk f))).mpr
          (inferInstanceAs (IsIso (DerivedCategory.Q.map
            ((T.mapHomologicalComplex (.up ℤ)).map f))))
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (extensionFlatIso e) (Arrow.mk (DerivedCategory.Q.map f)))).mpr h₁

end Invert

end Masullo.ADIV.PrimeComparison.ElementInversion
