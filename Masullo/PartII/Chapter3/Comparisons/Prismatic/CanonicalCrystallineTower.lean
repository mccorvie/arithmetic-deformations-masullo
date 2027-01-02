module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_PrecisionLimit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Changes

/-!
# The canonical comparison of crystalline towers

Complete, Theorem II.3.8.2.1, pp. 208–209.

For a marked family `M` the tower of marked terms is isomorphic to the tower of ordinary PD
quotients `Dᵃ/pᵐDᵃ`, as a tower of diagrams on all charts and simplices (`M.towerIso`). We resolve
each tower once over `ℕᵒᵖ` and take the limit over charts and simplices on every level. This gives
strict complexes of `ℕᵒᵖ`-diagrams of `S`-modules and one isomorphism `M.coherentIso` in the derived
category of `ℕᵒᵖ`-diagrams. It does not depend on choices:

* any map of resolutions over `M.towerIso` induces it;
* it is compatible with the change `M.change M'` of the marked family;
* at the level `n` it is `M.levelSectionIso n`, for arbitrary resolutions over `S/pⁿ⁺¹`, and the
  transitions are `M.sectionTransition` and `pdTransition`.

The derived limit over `ℕᵒᵖ` is a functor on the derived category of towers. It carries
`M.coherentIso` to one isomorphism of derived limits. The derived sections of the marked terms
before reduction modulo `p` are canonically this derived limit (`M.sectionsIso`).

Scope: the comparison with the small crystalline site is not made here.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m
local notation "Index" => DiagonalChart f × SimplexCategory

section Ordinary

variable (p N f) in
/-- The quotients `Dᵃ/pᵐDᵃ` of the ordinary PD envelopes at all precisions. -/
@[expose] def pdPrecision : PrecisionData (pI S) Index where
  diagram := finitePDQuotientDiagram p N f
  reduction h := pdReduction p f N h
  reduction_refl := pdReduction_refl p N
  reduction_trans := pdReduction_trans p N

/-- Its tower is `pdQuotientTower`. -/
theorem pdPrecision_tower : (pdPrecision p N f).tower = pdQuotientTower p N f := rfl

/-- Its inverse system of derived sections is `pdSectionTower`. -/
theorem pdPrecision_system (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    precisionSystem (pdPrecision p N f) H = pdSectionTower p f N H := rfl

variable (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- The level `n` of the coherent sections of the ordinary PD quotients. -/
@[expose] def pdLevelIso (n : ℕ)
    (H : InjectiveResolution (PD (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J')).obj (op n) ≅
      (res (red (n+1))).obj (pdLevel p f N n H) :=
  coherentLevelIso (pdPrecision p N f) J' n H

/-- The transitions of the coherent sections of the ordinary PD quotients are the
maps `pdTransition`. -/
theorem pdLevelIso_transition (n : ℕ)
    (H : InjectiveResolution (PD (n+1+1))) (H' : InjectiveResolution (PD (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J')).map (stepDown n) ≫
        (pdLevelIso J' n H').hom =
      (pdLevelIso J' (n+1) H).hom ≫ pdTransition p f N n H H' :=
  coherentLevelIso_transition (pdPrecision p N f) J' n H H'

/-- The inverse system underlying the coherent sections of the ordinary PD quotients. -/
@[expose] def pdSystemIso
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J') ≅ pdSectionTower p f N H :=
  coherentSystemIso (pdPrecision p N f) J' H

end Ordinary

namespace MarkedFamily

variable [Smooth f] (M M' M'' : MarkedFamily p N f)

section Strict

/-- The marked terms modulo `IB` and `pᵐ` at all precisions. -/
@[expose] def precision : PrecisionData (pI S) Index where
  diagram := M.quotientModules
  reduction h := M.quotientReduction h
  reduction_refl := M.quotientReduction_refl
  reduction_trans := M.quotientReduction_trans

/-- Its tower is `M.tower`. -/
theorem precision_tower : M.precision.tower = M.tower := rfl

/-- Its inverse system of derived sections is `M.sectionTower`. -/
theorem precision_system (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1))) :
    precisionSystem M.precision K = M.sectionTower K := rfl

/-- The isomorphism `M.towerIso` over the positive precisions. -/
@[expose] def positiveIso : M.precision.positiveTower ≅ (pdPrecision p N f).positiveTower :=
  Functor.isoWhiskerLeft positive M.towerIso

/-- At the level `n` it is the restriction of `M.quotientModuleIso (n+1)`. -/
theorem positiveIso_app (n : ℕ) : M.positiveIso.hom.app (op n) =
    Functor.whiskerRight (M.quotientModuleIso (n+1)).hom
      (ModuleCat.restrictScalars (red (n+1))) := rfl

variable {M M'} in
/-- The map of towers over the positive precisions induced by a map of families. -/
@[expose] def positiveMap (a : M.algebras ⟶ M'.algebras) :
    M.precision.positiveTower ⟶ M'.precision.positiveTower :=
  Functor.whiskerLeft positive (towerMap a)

variable {M M'} in
/-- A change of family commutes with the identifications over the positive precisions. -/
theorem positiveMap_iso {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a) :
    positiveMap a ≫ M'.positiveIso.hom = M.positiveIso.hom :=
  (Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (fun t => Functor.whiskerLeft positive t) (towerMap_iso ha))

end Strict

section Canonical

variable (J : InjectiveResolution M.precision.positiveTower)
  (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphism between the coherent
derived sections of the marked terms and of the ordinary PD quotients, in the derived category of
`ℕᵒᵖ`-diagrams of `S`-modules. -/
@[expose] def coherentIso : coherentSections J ≅ coherentSections J' :=
  towerValueIso (largeLimit Index S) M.positiveIso J J'

/-- The coherent sections are represented by the strict complex of towers obtained by taking the
limit over all charts and simplices on every level of the resolution. -/
theorem coherentSections_strict :
    coherentSections J = Q.obj (towerComplex (largeLimit Index S) J) := rfl

/-- Any map of resolutions of towers over `M.towerIso` induces the canonical isomorphism, by a map
of strict complexes of towers. -/
theorem coherentIso_strict (x : InjectiveResolution.Hom J J' M.positiveIso.hom) :
    (M.coherentIso J J').hom = Q.map ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      (largeLimit Index S)).mapHomologicalComplex (ComplexShape.up ℤ)).map x.hom') :=
  resolvedMap_eq _ x

/-- A change of the resolutions does not change the canonical isomorphism. -/
theorem coherentIso_resolutions (L : InjectiveResolution M.precision.positiveTower)
    (L' : InjectiveResolution (pdPrecision p N f).positiveTower) :
    (towerValueIso (largeLimit Index S) (Iso.refl _) J L).hom ≫ (M.coherentIso L L').hom =
      (M.coherentIso J J').hom ≫ (towerValueIso (largeLimit Index S) (Iso.refl _) J' L').hom :=
  (resolvedMap_comp _ _ _ _ _ _).trans ((congrArg (fun t => resolvedMap _ t J L')
    ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (resolvedMap_comp _ _ _ _ _ _).symm)

end Canonical

section Change

variable {M M' M''}

/-- The map of coherent derived sections induced by a map of families. -/
@[expose] def coherentMap (a : M.algebras ⟶ M'.algebras)
    (J : InjectiveResolution M.precision.positiveTower)
    (L : InjectiveResolution M'.precision.positiveTower) :
    coherentSections J ⟶ coherentSections L :=
  towerValueMap (largeLimit Index S) (positiveMap a) J L

/-- Identities induce identities. -/
theorem coherentMap_id (J : InjectiveResolution M.precision.positiveTower) :
    coherentMap (𝟙 M.algebras) J J = 𝟙 _ := by
  have h : positiveMap (𝟙 M.algebras) = 𝟙 _ := by
    refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun z => ?_)))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact (congrArg (fun t => resolvedMap _ t J J) h).trans (resolvedMap_id _ J)

/-- The induced maps compose. The resolution in the middle is arbitrary. -/
theorem coherentMap_comp (a : M.algebras ⟶ M'.algebras) (b : M'.algebras ⟶ M''.algebras)
    (J : InjectiveResolution M.precision.positiveTower)
    (L : InjectiveResolution M'.precision.positiveTower)
    (L' : InjectiveResolution M''.precision.positiveTower) :
    coherentMap a J L ≫ coherentMap b L L' = coherentMap (a ≫ b) J L' := by
  have h : positiveMap a ≫ positiveMap b = positiveMap (a ≫ b) := by
    refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext fun z => ?_)))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact (resolvedMap_comp _ _ _ _ _ _).trans (congrArg (fun t => resolvedMap _ t J L') h)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphism is natural in the marked
family, for every map which keeps the labels of the unraised variables. -/
theorem coherentIso_natural {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    (J : InjectiveResolution M.precision.positiveTower)
    (L : InjectiveResolution M'.precision.positiveTower)
    (J' : InjectiveResolution (pdPrecision p N f).positiveTower) :
    coherentMap a J L ≫ (M'.coherentIso L J').hom = (M.coherentIso J J').hom :=
  (resolvedMap_comp _ _ _ _ _ _).trans
    (congrArg (fun t => resolvedMap _ t J J') (positiveMap_iso ha))

variable (M M') in
/-- The isomorphism of coherent derived sections given by the change of family. -/
@[expose] def coherentChange (J : InjectiveResolution M.precision.positiveTower)
    (L : InjectiveResolution M'.precision.positiveTower) :
    coherentSections J ≅ coherentSections L where
  hom := coherentMap (M.change M') J L
  inv := coherentMap (M'.change M) L J
  hom_inv_id := by rw [coherentMap_comp, change_trans, change_refl, coherentMap_id]
  inv_hom_id := by rw [coherentMap_comp, change_trans, change_refl, coherentMap_id]

variable (M M') in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphisms of two marked families
differ by the change of family. -/
theorem coherentChange_iso (J : InjectiveResolution M.precision.positiveTower)
    (L : InjectiveResolution M'.precision.positiveTower)
    (J' : InjectiveResolution (pdPrecision p N f).positiveTower) :
    M.coherentChange M' J L ≪≫ M'.coherentIso L J' = M.coherentIso J J' :=
  Iso.ext (coherentIso_natural (M.change_keepsLabels M') J L J')

end Change

section Levels

variable (J : InjectiveResolution M.precision.positiveTower)
  (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- The level `n` of the coherent sections of the marked terms, for any resolution
over `S/pⁿ⁺¹`. -/
@[expose] def levelIso (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J)).obj (op n) ≅
      (res (red (n+1))).obj (largeSections K) :=
  coherentLevelIso M.precision J n K

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The transitions of the coherent sections of the
marked terms are the maps `M.sectionTransition`. -/
theorem levelIso_transition (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1+1)))
    (K' : InjectiveResolution (M.quotientModules (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J)).map (stepDown n) ≫
        (M.levelIso J n K').hom =
      (M.levelIso J (n+1) K).hom ≫ M.sectionTransition n K K' :=
  coherentLevelIso_transition M.precision J n K K'

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. At the level `n` the canonical isomorphism is
`M.levelSectionIso n`. The resolutions `K` and `H` over `S/pⁿ⁺¹` are arbitrary and unrelated to the
resolutions `J` and `J'` of the towers. -/
theorem coherentIso_level (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1))) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).map (M.coherentIso J J').hom).app (op n) ≫
        (pdLevelIso J' n H).hom =
      (M.levelIso J n K).hom ≫ (res (red (n+1))).map (M.levelSectionIso n K H).hom :=
  coherentLevelIso_natural M.precision J (pdPrecision p N f) J' M.positiveIso.hom n
    (M.quotientModuleIso (n+1)).hom (M.positiveIso_app n)
    ⟨InjectiveResolution.desc (M.quotientModuleIso (n+1)).hom H K,
      congr($(InjectiveResolution.desc_commutes (M.quotientModuleIso (n+1)).hom H K).f 0)⟩

/-- The inverse system underlying the coherent sections of the marked terms. -/
@[expose] def systemIso (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1))) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (coherentSections J) ≅ M.sectionTower K :=
  coherentSystemIso M.precision J K

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The isomorphism of inverse systems in the derived
category of `S`-modules underlying the canonical isomorphism is `M.sectionTowerIso`. -/
theorem coherentIso_system (K : ∀ n : ℕ, InjectiveResolution (M.quotientModules (n+1)))
    (H : ∀ n : ℕ, InjectiveResolution (PD (n+1))) :
    (underlying ℕᵒᵖ (ModuleCat.{u+1} S)).map (M.coherentIso J J').hom ≫ (pdSystemIso J' H).hom =
      (M.systemIso J K).hom ≫ (M.sectionTowerIso K H).hom :=
  NatTrans.ext (funext fun n => by
    exact M.coherentIso_level J J' n.unop (K n.unop) (H n.unop))

end Levels

section Limit

variable (J : InjectiveResolution M.precision.positiveTower)
  (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphism of derived limits over
the precisions. It is the value of the derived limit functor on `M.coherentIso`. -/
@[expose] def limitIso : coherentLimit J ≅ coherentLimit J' :=
  Plus.ι.mapIso ((towerLimit (ModuleCat.{u+1} S)).mapIso
    (towerValuePlusIso (largeLimit Index S) M.positiveIso J J'))

/-- The object of the bounded below category under the derived limit carries `M.coherentIso`. -/
theorem limitIso_source : Plus.ι.map
    (towerValuePlusIso (largeLimit Index S) M.positiveIso J J').hom = (M.coherentIso J J').hom :=
  towerValuePlusMap_eq _ _ J J'

private theorem paste {D : Type*} [Category* D] {x x' y y' z z' : D} {a : x ⟶ x'} {e : x ⟶ y}
    {e' : x' ⟶ y'} {m : y ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} {n : z ⟶ z'} (h : a ≫ e' = e ≫ m)
    (l : m ≫ k' = k ≫ n) : a ≫ e' ≫ k' = (e ≫ k) ≫ n := by
  rw [← Category.assoc, h, Category.assoc, l, Category.assoc]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The projections of the derived limits to the
precision `n+1` carry the canonical isomorphism to `M.levelSectionIso n`. -/
theorem limitIso_leg (n : ℕ) (K : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1))) :
    (M.limitIso J J').hom ≫ coherentLimitLeg (pdPrecision p N f) J' n H =
      coherentLimitLeg M.precision J n K ≫
        (res (red (n+1))).map (M.levelSectionIso n K H).hom := by
  have h := towerLimitLeg_naturality (op n)
    (towerValuePlusIso (largeLimit Index S) M.positiveIso J J').hom
  rw [limitIso_source] at h
  exact paste h (M.coherentIso_level J J' n K H)

variable {M M'} in
/-- The canonical isomorphism of derived limits is natural in the marked family. -/
theorem limitIso_natural {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    (L : InjectiveResolution M'.precision.positiveTower) :
    coherentLimitMap (positiveMap a) J L ≫ (M'.limitIso L J').hom = (M.limitIso J J').hom := by
  have h : towerValuePlusMap (largeLimit Index S) (positiveMap a) J L ≫
      (towerValuePlusIso (largeLimit Index S) M'.positiveIso L J').hom =
      (towerValuePlusIso (largeLimit Index S) M.positiveIso J J').hom := by
    apply Plus.ι.map_injective
    rw [Functor.map_comp, limitIso_source, limitIso_source, towerValuePlusMap_eq]
    exact coherentIso_natural ha J L J'
  refine (Plus.ι.map_comp _ _).symm.trans (congrArg (fun t => Plus.ι.map t) ?_)
  exact (Functor.map_comp _ _ _).symm.trans
    (congrArg (fun t => (towerLimit (ModuleCat.{u+1} S)).map t) h)

end Limit

section Sections

/-- The reductions of the marked terms modulo `IB` at all positive precisions. -/
@[expose] def reductionCone :
    (Functor.const ℕᵒᵖ).obj M.fibreModules ⟶ M.precision.positiveTower :=
  precisionCone M.precision (fun n => M.fibreReduction (n+1))
    (fun n => M.fibreReduction_step (Nat.le_succ (n+1)))

/-- The marked terms modulo `IB` are the kernel of the surjective difference map of their
reductions, because every term is `p`-adically complete. -/
theorem reductionCone_shortExact :
    (ShortComplex.mk _ _ (constant_zero M.reductionCone)).ShortExact :=
  precision_shortExact M.precision M.reductionCone
    (fun n i z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨primePowerClass p (n+1+1) (markedTerm (M.diagram i.1) i.2) x, rfl⟩)
    (fun i x h => complete_separated (markedTerm_complete (M.diagram i.1) (M.adams i.1) i.2) x h)
    (fun i y h => complete_glue (markedTerm_complete (M.diagram i.1) (M.adams i.1) i.2) y h)

variable (K : InjectiveResolution M.fibreModules)
  (J : InjectiveResolution M.precision.positiveTower)
  (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived sections of the marked terms modulo
`IB` are canonically the derived limit of the coherent sections of their reductions. -/
@[expose] def sectionsLimitIso : M.sections K ≅ coherentLimit J :=
  coherentLimitIso M.precision M.reductionCone M.reductionCone_shortExact K J

/-- The projections of this isomorphism are the maps `M.sectionLeg n`, for all resolutions. -/
theorem sectionsLimitIso_leg (n : ℕ) (H : InjectiveResolution (M.quotientModules (n+1))) :
    (M.sectionsLimitIso K J).hom ≫ coherentLimitLeg M.precision J n H = M.sectionLeg n K H :=
  coherentLimitIso_leg M.precision M.reductionCone M.reductionCone_shortExact K J n H

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphism from the derived sections
of the marked terms modulo `IB` to the derived limit of the coherent sections of the ordinary PD
quotients. -/
@[expose] def sectionsIso : M.sections K ≅ coherentLimit J' :=
  coherentLimitIso M.precision M.reductionCone M.reductionCone_shortExact K
    (InjectiveResolution.of _) ≪≫ M.limitIso (InjectiveResolution.of _) J'

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The projection of the canonical isomorphism to the
precision `n+1` is reduction followed by `M.levelSectionIso n`, for all resolutions. -/
theorem sectionsIso_leg (n : ℕ) (L : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1))) :
    (M.sectionsIso K J').hom ≫ coherentLimitLeg (pdPrecision p N f) J' n H =
      M.sectionLeg n K L ≫ (res (red (n+1))).map (M.levelSectionIso n L H).hom := by
  have h₁ := M.limitIso_leg (InjectiveResolution.of _) J' n L H
  have h₂ := M.sectionsLimitIso_leg K (InjectiveResolution.of _) n L
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)))

variable {M M'} in
private theorem reductionCone_map (a : M.algebras ⟶ M'.algebras) :
    M.reductionCone ≫ positiveMap a =
      (Functor.const ℕᵒᵖ).map (fibreModuleMap a) ≫ M'.reductionCone :=
  NatTrans.ext (funext fun n => by exact fibreReduction_map a (n.unop+1))

variable {M M'} in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical isomorphism is natural in the marked
family, for any extension of the change of family to the resolutions. -/
theorem sectionsIso_natural {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    {K' : InjectiveResolution M'.fibreModules}
    (x : InjectiveResolution.Hom K K' (fibreModuleMap a)) :
    largeMap x ≫ (M'.sectionsIso K' J').hom = (M.sectionsIso K J').hom := by
  have h₁ := coherentLimitIso_natural M.precision M.reductionCone M'.reductionCone
    M.reductionCone_shortExact M'.reductionCone_shortExact (fibreModuleMap a) (positiveMap a)
    (reductionCone_map a) x (InjectiveResolution.of _) (InjectiveResolution.of _)
  have h₂ := limitIso_natural (InjectiveResolution.of _) J' ha (InjectiveResolution.of _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).symm.trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)))

end Sections

section Transfer

variable (K : InjectiveResolution M.fibreModules)
  (J' : InjectiveResolution (pdPrecision p N f).positiveTower)

/-- An isomorphism from the coherent sections of the ordinary PD quotients to another object `W` of
the derived category of towers identifies the derived sections of the marked terms with the
derived limit of `W`. -/
@[expose] def sectionsTransfer {W : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} S)}
    (e : coherentPlus J' ≅ W) :
    M.sections K ≅ Plus.ι.obj ((towerLimit (ModuleCat.{u+1} S)).obj W) :=
  M.sectionsIso K J' ≪≫ Plus.ι.mapIso ((towerLimit (ModuleCat.{u+1} S)).mapIso e)

private theorem paste_transfer {D : Type*} [Category* D] {x y y' v v' r z : D} {s : x ⟶ y}
    {t : y ⟶ y'} {l : y ⟶ v} {l' : y' ⟶ v'} {w : v ⟶ v'} (h : t ≫ l' = l ≫ w) (j : v ≅ z)
    {c : x ⟶ r} {k : r ⟶ z} (h' : s ≫ l ≫ j.hom = c ≫ k) :
    (s ≫ t) ≫ l' = c ≫ k ≫ j.inv ≫ w := by
  rw [Category.assoc, h, ← reassoc_of% h', j.hom_inv_id_assoc]

/-- The level `n` of an isomorphism from the coherent sections of the ordinary PD quotients, read on
the derived sections of the PD quotients at precision `n+1`. -/
@[expose] def transferLevel {W : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} S)}
    (e : coherentPlus J' ≅ W) (n : ℕ) (H : InjectiveResolution (PD (n+1))) :
    (res (red (n+1))).obj (pdLevel p f N n H) ⟶
      ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).obj (Plus.ι.obj W)).obj (op n) :=
  (pdLevelIso J' n H).inv ≫
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} S)).map (Plus.ι.map e.hom)).app (op n)

/-- The projection of this isomorphism to a level of `W`, for all resolutions. Only the level `n` of
`e` enters on the right. -/
theorem sectionsTransfer_leg {W : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} S)}
    (e : coherentPlus J' ≅ W) (n : ℕ) (L : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1))) :
    (M.sectionsTransfer K J' e).hom ≫ towerLimitLeg (A := ModuleCat.{u+1} S) (op n) W =
      M.sectionLeg n K L ≫ (res (red (n+1))).map (M.levelSectionIso n L H).hom ≫
        transferLevel J' e n H :=
  paste_transfer (towerLimitLeg_naturality (op n) e.hom) (pdLevelIso J' n H)
    (M.sectionsIso_leg K J' n L H)

variable {M M'} in
/-- The isomorphism is natural in the marked family. -/
theorem sectionsTransfer_natural {W : DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} S)}
    (e : coherentPlus J' ≅ W) {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    {K' : InjectiveResolution M'.fibreModules}
    (x : InjectiveResolution.Hom K K' (fibreModuleMap a)) :
    largeMap x ≫ (M'.sectionsTransfer K' J' e).hom = (M.sectionsTransfer K J' e).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (sectionsIso_natural K J' ha x))

end Transfer

section AllPrecisions

local notation "limS" => lim (J := Index) (C := ModuleCat S)

variable (J : InjectiveResolution M.tower) (J' : InjectiveResolution (pdQuotientTower p N f))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The same canonical isomorphism over all precisions
`m ≥ 0` and in the original module universe. It is induced by `M.towerIso`. -/
@[expose] def allPrecisionIso : towerValue (limS) J ≅ towerValue (limS) J' :=
  towerValueIso (limS) M.towerIso J J'

/-- At the precision `m` it is the map of derived limits over `S/pᵐ` induced by
`M.quotientModuleIso m`, for arbitrary resolutions over `S/pᵐ` and over `S`. -/
theorem allPrecisionIso_level (m : ℕ)
    (L : InjectiveResolution (M.quotientModules m ⋙ ModuleCat.restrictScalars (red m)))
    (L' : InjectiveResolution ((PD m) ⋙ ModuleCat.restrictScalars (red m)))
    {K : InjectiveResolution (M.quotientModules m)} {H : InjectiveResolution (PD m)}
    (y : InjectiveResolution.Hom K H (M.quotientModuleIso m).hom) :
    ((underlying ℕᵒᵖ (ModuleCat.{u} S)).map (M.allPrecisionIso J J').hom).app (op m) ≫
        (towerValueLevelIso (limS) (op m) J' L').hom ≫ (sectionBaseIso (red m) L' H).hom =
      ((towerValueLevelIso (limS) (op m) J L).hom ≫ (sectionBaseIso (red m) L K).hom) ≫
        (res (red m)).map (Q.map ((lim.mapHomologicalComplex (ComplexShape.up ℤ)).map y.hom')) :=
  paste (towerValueLevelIso_natural (limS) (op m) M.towerIso.hom J J' L L')
    (sectionBaseIso_natural (red m) (extension (Functor.whiskerRight (M.quotientModuleIso m).hom
      (ModuleCat.restrictScalars (red m))) L L') y).symm

variable {M M'} in
/-- It is natural in the marked family. -/
theorem allPrecisionIso_natural {a : M.algebras ⟶ M'.algebras} (ha : KeepsLabels a)
    (L : InjectiveResolution M'.tower) :
    towerValueMap (limS) (towerMap a) J L ≫ (M'.allPrecisionIso L J').hom =
      (M.allPrecisionIso J J').hom :=
  (resolvedMap_comp _ _ _ _ _ _).trans
    (congrArg (fun t => resolvedMap _ t J J') (towerMap_iso ha))

end AllPrecisions

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
