module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Resolved
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseResolution
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.BaseStep
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Derived sections over a quotient ring and over the base

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `C` be a small category. The functor `largeLimit C V` takes the limit over `C` of a diagram of
`V`-modules and puts it in the next module universe. For a ring map `q : V → W` and a diagram `M`
of `W`-modules we can resolve `M` over `W`, or resolve its restriction over `V`. The comparison
`restrictedLevelIso` identifies the value of `largeLimit` on the second resolution with the
restriction of `largeSections` on the first one. The resolutions are arbitrary. The comparison
carries canonical maps over `V` to the semilinear maps `largeProjection` and `largeTransition`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory Marked
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

universe u

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation "limC" => lim.mapHomologicalComplex (ComplexShape.up ℤ)

section LargeLimit

variable (C : Type u) [SmallCategory C] (V : Type u) [CommRing V]

/-- The limit over `C` of a diagram of `V`-modules, in the next module universe. -/
@[expose] def largeLimit : (C ⥤ ModuleCat.{u} V) ⥤ ModuleCat.{u+1} V :=
  lim ⋙ ModuleCat.uliftFunctor.{u+1,u} V

instance largeLimit_additive : (largeLimit C V).Additive :=
  letI := (lim (J := C) (C := ModuleCat.{u} V)).additive_of_preserves_binary_products
  inferInstanceAs (lim ⋙ ModuleCat.uliftFunctor.{u+1,u} V).Additive

instance largeLimit_preservesLimits : PreservesLimitsOfSize.{0,0} (largeLimit C V) :=
  letI : PreservesLimitsOfSize.{0,0} (ModuleCat.uliftFunctor.{u+1,u} V) :=
    preservesLimitsOfSize_shrink.{0,u,0,u} _
  letI : PreservesLimitsOfSize.{0,0} (lim (J := C) (C := ModuleCat.{u} V)) :=
    preservesLimitsOfSize_shrink.{0,u,0,u} _
  inferInstanceAs (PreservesLimitsOfSize.{0,0} (lim ⋙ ModuleCat.uliftFunctor.{u+1,u} V))

instance largeLimit_preservesInjective : (largeLimit C V).PreservesInjectiveObjects where
  injective_obj {T} hT := by
    have : Injective ((lim (J := C) (C := ModuleCat.{u} V)).obj T) :=
      constLimAdj.map_injective T hT
    exact ModuleCat.ulift_injective_of_injective.{u,u,u+1} V
      (M := (lim (J := C) (C := ModuleCat.{u} V)).obj T)

end LargeLimit

section Base

variable {C : Type u} [SmallCategory C] {V : Type u} [CommRing V] {F F' : C ⥤ ModuleCat.{u} V}

/-- The value of `largeLimit` on a resolution is `largeSections`. -/
@[expose] def largeLimitIso (K : InjectiveResolution F) :
    resolved (largeLimit C V) K ≅ largeSections K :=
  ((ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategoryFactors.app
    ((limC).obj K.cochainComplex)).symm

/-- The canonical maps are the maps `largeMap`, for any map of resolutions. -/
theorem largeLimitIso_natural {g : F ⟶ F'} {K : InjectiveResolution F}
    {K' : InjectiveResolution F'} (x : InjectiveResolution.Hom K K' g) :
    resolvedMap (largeLimit C V) g K K' ≫ (largeLimitIso K').hom =
      (largeLimitIso K).hom ≫ largeMap x :=
  (congrArg (· ≫ (largeLimitIso K').hom) (resolvedMap_eq (largeLimit C V) x)).trans
    ((ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategoryFactors.inv.naturality
      ((limC).map x.hom'))

end Base

section Squares

variable {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B)

private theorem leg_square {x y z : A} {o o' r : B} {a : o ⟶ o'} (c : o ≅ L.obj x)
    (c' : o' ≅ L.obj y) {t : x ⟶ y} (n : a ≫ c'.hom = c.hom ≫ L.map t) (b : y ≅ z)
    {s : x ⟶ z} (h : t ≫ b.hom = s) (i : L.obj z ≅ r) :
    a ≫ (c' ≪≫ L.mapIso b ≪≫ i).hom = c.hom ≫ L.map s ≫ i.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, L.mapIso_hom, reassoc_of% n, ← L.map_comp_assoc, h]

private theorem step_square {x y z w : A} {o o' r r' : B} {a : o ⟶ o'} (c : o ≅ L.obj x)
    (c' : o' ≅ L.obj y) {t : x ⟶ y} (n : a ≫ c'.hom = c.hom ≫ L.map t) (b : x ≅ z) (b' : y ≅ w)
    {g : z ⟶ w} (h : b.hom ≫ g = t ≫ b'.hom) (i : L.obj z ≅ r) (i' : L.obj w ≅ r') :
    a ≫ (c' ≪≫ L.mapIso b' ≪≫ i').hom =
      (c ≪≫ L.mapIso b ≪≫ i).hom ≫ i.inv ≫ L.map g ≫ i'.hom := by
  simp only [Iso.trans_hom, L.mapIso_hom, Category.assoc, i.hom_inv_id_assoc]
  rw [reassoc_of% n, ← L.map_comp_assoc, ← L.map_comp_assoc, h]

private theorem map_square {x y z w : A} {o o' r r' : B} {a : o ⟶ o'} (c : o ≅ L.obj x)
    (c' : o' ≅ L.obj y) {t : x ⟶ y} (n : a ≫ c'.hom = c.hom ≫ L.map t) (b : x ≅ z) (b' : y ≅ w)
    {g : z ⟶ w} (h : b.hom ≫ g = t ≫ b'.hom) (i : L.obj z ≅ r) (i' : L.obj w ≅ r') {m : r ⟶ r'}
    (k : L.map g ≫ i'.hom = i.hom ≫ m) :
    a ≫ (c' ≪≫ L.mapIso b' ≪≫ i').hom = (c ≪≫ L.mapIso b ≪≫ i).hom ≫ m := by
  rw [step_square L c c' n b b' h i i', k, i.inv_hom_id_assoc]

end Squares

section Semilinear

variable {C : Type u} [SmallCategory C] {V W T : Type u} [CommRing V] [CommRing W] [CommRing T]
  (q : V →+* W)

/-- The comparison of derived limits over the two rings is natural for linear maps over `W`, with
any maps of resolutions. -/
theorem sectionBaseIso_natural {M M' : C ⥤ ModuleCat.{u} W} {g : M ⟶ M'}
    {J : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q)}
    {J' : InjectiveResolution (M' ⋙ ModuleCat.restrictScalars q)}
    (x : InjectiveResolution.Hom J J' (Functor.whiskerRight g (ModuleCat.restrictScalars q)))
    {K : InjectiveResolution M} {K' : InjectiveResolution M'} (y : InjectiveResolution.Hom K K' g) :
    (sectionBaseIso q J K).hom ≫ (res q).map (Q.map ((limC).map y.hom')) =
      Q.map ((limC).map x.hom') ≫ (sectionBaseIso q J' K').hom :=
  ((sectionMap_post q (𝟙 _) g J y).trans
    (congrArg (fun t => sectionMap q t J K') (Category.id_comp _))).trans
      (sectionBase_natural q J' K' _ J x.hom' x.ι'_comp_hom').symm

/-- The value of `largeLimit` on a resolution of the restricted diagram is the restriction of
`largeSections`. The two resolutions are over different rings and are unrelated. -/
@[expose] def restrictedLevelIso {M : C ⥤ ModuleCat.{u} W}
    (J : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q)) (K : InjectiveResolution M) :
    resolved (largeLimit C V) J ≅ (res q).obj (largeSections K) :=
  largeLimitIso J ≪≫
    (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory.mapIso (sectionBaseIso q J K) ≪≫
      (liftRestrictIso q).app _

/-- A map into the restricted diagram induces the semilinear projection `largeProjection`. -/
theorem restrictedLevelIso_projection {P : C ⥤ ModuleCat.{u} V} {M : C ⥤ ModuleCat.{u} W}
    (a : P ⟶ M ⋙ ModuleCat.restrictScalars q) (I : InjectiveResolution P)
    (J : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q)) (K : InjectiveResolution M) :
    resolvedMap (largeLimit C V) a I J ≫ (restrictedLevelIso q J K).hom =
      (largeLimitIso I).hom ≫ largeProjection q a I K :=
  leg_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
    (largeLimitIso I) (largeLimitIso J) (largeLimitIso_natural (extension a I J))
    (sectionBaseIso q J K)
    (sectionBase_natural q J K a I (extension a I J).hom' (extension a I J).ι'_comp_hom')
    ((liftRestrictIso q).app _)

/-- Two resolutions of the restricted diagram give the same comparison. -/
theorem restrictedLevelIso_change {M : C ⥤ ModuleCat.{u} W}
    (J J' : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q)) (K : InjectiveResolution M) :
    resolvedMap (largeLimit C V) (𝟙 _) J J' ≫ (restrictedLevelIso q J' K).hom =
      (restrictedLevelIso q J K).hom := by
  rw [restrictedLevelIso_projection, ← restrictedLevelIso_projection q (𝟙 _) J J K,
    resolvedMap_id, Category.id_comp]

/-- A semilinear map of diagrams induces the transition `largeTransition`. -/
theorem restrictedLevelIso_transition (s : W →+* T) {M : C ⥤ ModuleCat.{u} W}
    {N : C ⥤ ModuleCat.{u} T} (a : M ⟶ N ⋙ ModuleCat.restrictScalars s)
    (I : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q))
    (J : InjectiveResolution (N ⋙ ModuleCat.restrictScalars (s.comp q)))
    (K : InjectiveResolution M) (H : InjectiveResolution N) :
    resolvedMap (largeLimit C V) (Functor.whiskerRight a (ModuleCat.restrictScalars q)) I J ≫
        (restrictedLevelIso (s.comp q) J H).hom =
      (restrictedLevelIso q I K).hom ≫ largeTransition q s a K H :=
  step_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
    (largeLimitIso I) (largeLimitIso J) (largeLimitIso_natural (extension _ I J))
    (sectionBaseIso q I K) (sectionBaseIso (s.comp q) J H)
    (sectionBase_step q s a I J K H (extension _ I J))
    ((liftRestrictIso q).app _) ((liftRestrictIso (s.comp q)).app _)

/-- Naturality for linear maps over `W`, with any map of resolutions over `W`. -/
theorem restrictedLevelIso_natural {M M' : C ⥤ ModuleCat.{u} W} {g : M ⟶ M'}
    (J : InjectiveResolution (M ⋙ ModuleCat.restrictScalars q))
    (J' : InjectiveResolution (M' ⋙ ModuleCat.restrictScalars q))
    {K : InjectiveResolution M} {K' : InjectiveResolution M'} (y : InjectiveResolution.Hom K K' g) :
    resolvedMap (largeLimit C V) (Functor.whiskerRight g (ModuleCat.restrictScalars q)) J J' ≫
        (restrictedLevelIso q J' K').hom =
      (restrictedLevelIso q J K).hom ≫ (res q).map (largeMap y) := by
  let x := extension (Functor.whiskerRight g (ModuleCat.restrictScalars q)) J J'
  exact map_square (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory
    (largeLimitIso J) (largeLimitIso J') (largeLimitIso_natural x)
    (sectionBaseIso q J K) (sectionBaseIso q J' K') (sectionBaseIso_natural q x y)
    ((liftRestrictIso q).app _)
    ((liftRestrictIso q).app _) ((liftRestrictIso q).hom.naturality (Q.map ((limC).map y.hom')))

end Semilinear

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
