module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_CompletedRing
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_CompletedChange
import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Special

/-!
# The complexes `K_c` over `B_c`

Complete, Part II, Theorem II.3.5.2.2, pp. 187–189. Let `c = (U, V, a)` be a base chart.

* `completedComplex`, `completedUnit`: the complex `K_c = LΛ_I C_{H_A,c}(X/Y)` over `B_c` and the map
  `C_{H_A,c}(X/Y) → K_c`. Maps to derived `I`-complete complexes over `B_c` factor uniquely through it.
* `completedBaseChange`: the map `K_c → K_{c'}` over `B_c → B_{c'}` for `c → c'`. It is the unique map which
  extends `C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)`. It respects identities and composition.
* `completedSpecial`: the map from `K_c` to the complex of the special fibre, over `B_c → D̂`. Over an
  `I`-crystalline prism it is a base change. It is natural in `c`.

All maps are constructed from the canonical maps of the complexes. No smooth lift is chosen.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 (Chart)

universe u

attribute [local instance] HasDerivedCategory.standard

local notation:max "res" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

section Abstract

variable {R R' S S' T : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [CommRing T]

private theorem lift_id {σ : R →+* S} {ε : S →+* S} {ε₀ : R →+* R} {ρ : R →+* S} {J : Ideal S}
    (hε : ε = RingHom.id S) (hε₀ : ε₀ = RingHom.id R) (h : ε.comp σ = ρ) (h' : σ.comp ε₀ = ρ)
    {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}
    {a : X ⟶ (res σ).obj Y} (ha : IsCompletedBaseChange σ J a) {b : Y ⟶ (res ε).obj Y}
    (e : scalarComp h a b = scalarComp h' (scalarId ε₀ hε₀ X) a) : b = scalarId ε hε Y := by
  obtain rfl : ρ = σ := h.symm.trans (by rw [hε, RingHom.id_comp])
  refine ha.hom_ext (L := J) h (by rw [hε, Ideal.map_id]) ha.complete ?_
  rw [e, id_scalarComp hε₀ h', scalarComp_id hε h]

variable {W : Type u} [CommRing W] {σ : R →+* S} {τ : S →+* T} {υ : T →+* W} {ρ : R →+* T}
  {π : S →+* W} {ω : R →+* W}
variable {P : DerivedCategory (ModuleCat.{u} R)} {Q : DerivedCategory (ModuleCat.{u} S)}
  {K : DerivedCategory (ModuleCat.{u} T)} {V : DerivedCategory (ModuleCat.{u} W)}

private theorem paste_left (h₁ : τ.comp σ = ρ) (h₂ : υ.comp τ = π) (h₃ : π.comp σ = ω) (h₄ : υ.comp ρ = ω)
    {a : P ⟶ (res σ).obj Q} {b : Q ⟶ (res τ).obj K} {c : K ⟶ (res υ).obj V} {d : P ⟶ (res ρ).obj K}
    (e : scalarComp h₁ a b = d) : scalarComp h₃ a (scalarComp h₂ b c) = scalarComp h₄ d c :=
  (scalarComp_assoc h₁ h₂ h₃ h₄ a b c).symm.trans (congrArg (fun z => scalarComp h₄ z c) e)

private theorem paste_right (h₁ : τ.comp σ = ρ) (h₂ : υ.comp τ = π) (h₃ : π.comp σ = ω)
    (h₄ : υ.comp ρ = ω) {a : P ⟶ (res σ).obj Q} {b : Q ⟶ (res τ).obj K} {c : K ⟶ (res υ).obj V}
    {d : Q ⟶ (res π).obj V} (e : scalarComp h₂ b c = d) :
    scalarComp h₄ (scalarComp h₁ a b) c = scalarComp h₃ a d :=
  (scalarComp_assoc h₁ h₂ h₃ h₄ a b c).trans (congrArg (scalarComp h₃ a) e)

end Abstract

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section Complex

variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The complex `K_c = LΛ_I C_{H_A,c}(X/Y)` in the derived
category of `B_c`-modules, for `c = (U, V, a)`. -/
@[expose] def completedComplex : DerivedCategory (ModuleCat.{u} (completedBaseRing N k C a)) :=
  completedExtension (toCompleted N k C a) (completedIdeal N k C a) (completedIdeal_fg N k C a)
    (relativeComplex f N k C a).obj

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The completion map `C_{H_A,c}(X/Y) → K_c`, over
`D_c → B_c`. -/
@[expose] def completedUnit :
    (relativeComplex f N k C a).obj ⟶ (res (toCompleted N k C a)).obj (completedComplex f N k C a) :=
  completedExtensionUnit _ _ (completedIdeal_fg N k C a) _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The complex `K_c` is derived `I`-complete, and every map
over `D_c → B_c` from `C_{H_A,c}(X/Y)` to a derived `I`-complete complex factors uniquely through `K_c`. -/
theorem completedUnit_isCompletedBaseChange :
    IsCompletedBaseChange (toCompleted N k C a) (completedIdeal N k C a) (completedUnit f N k C a) :=
  completedExtensionUnit_isCompletedBaseChange _ _ _ _

end Complex

section Change

variable {C D E : Chart g} {a a' a'' : SimplexCategory}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `K_c → K_{c'}` over `B_c → B_{c'}` for
`c → c'`. -/
def completedBaseChange (t : C ⟶ D) (θ : a ⟶ a') : completedComplex f N k C a ⟶
    (res (completedBaseMap N k t θ)).obj (completedComplex f N k D a') :=
  (completedUnit_isCompletedBaseChange f N k C a).lift (completedBaseMap_toCompleted N k t θ)
    (completedIdeal_map N k t θ) (completedUnit_isCompletedBaseChange f N k D a').complete
      (scalarComp rfl (relativeBaseChange f N k t θ).hom (completedUnit f N k D a'))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `K_c → K_{c'}` extends the map
`C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)`. -/
theorem completedUnit_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    scalarComp (completedBaseMap_toCompleted N k t θ) (completedUnit f N k C a)
        (completedBaseChange f N k t θ) =
      scalarComp rfl (relativeBaseChange f N k t θ).hom (completedUnit f N k D a') :=
  (completedUnit_isCompletedBaseChange f N k C a).comp_lift _ _ _ _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `K_c → K_{c'}` is the only map over `B_c → B_{c'}`
which extends `C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)`. -/
theorem completedBaseChange_unique (t : C ⟶ D) (θ : a ⟶ a') {b : completedComplex f N k C a ⟶
      (res (completedBaseMap N k t θ)).obj (completedComplex f N k D a')}
    (h : scalarComp (completedBaseMap_toCompleted N k t θ) (completedUnit f N k C a) b =
      scalarComp rfl (relativeBaseChange f N k t θ).hom (completedUnit f N k D a')) :
    b = completedBaseChange f N k t θ :=
  (completedUnit_isCompletedBaseChange f N k C a).hom_ext (completedBaseMap_toCompleted N k t θ)
    (completedIdeal_map N k t θ) (completedUnit_isCompletedBaseChange f N k D a').complete
      (h.trans (completedUnit_baseChange f N k t θ).symm)

/-- The maps `D_c → D_{c'} → D_{c''}` compose. -/
theorem baseMap_ringHom_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    (baseMap N k t' θ').hom.toRingHom.comp (baseMap N k t θ).hom.toRingHom =
      (baseMap N k (t ≫ t') (θ ≫ θ')).hom.toRingHom :=
  congrArg (fun z : baseRing N k C a ⟶ baseRing N k E a'' => z.hom.toRingHom)
    (baseMap_comp N k t t' θ θ').symm

/-- The map `D_c → D_c` of the identity is the identity. -/
theorem baseMap_ringHom_id (C : Chart g) (a : SimplexCategory) :
    (baseMap N k (𝟙 C) (𝟙 a)).hom.toRingHom = RingHom.id (baseRing N k C a) :=
  congrArg (fun z : baseRing N k C a ⟶ baseRing N k C a => z.hom.toRingHom) (baseMap_id N k C a)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The maps `C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)` respect
composition. -/
theorem relativeBaseChange_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    scalarComp (baseMap_ringHom_comp N k t t' θ θ') (relativeBaseChange f N k t θ).hom
        (relativeBaseChange f N k t' θ').hom = (relativeBaseChange f N k (t ≫ t') (θ ≫ θ')).hom := by
  have h := congrArg (fun z => z.hom) (baseChange_comp (mixedSystem g f N k) t t' θ θ')
  refine Eq.trans ?_ h
  exact congrArg (fun z => (relativeBaseChange f N k t θ).hom ≫ (res (baseMap N k t θ).hom.toRingHom).map
    (relativeBaseChange f N k t' θ').hom ≫ z) (scalarTriangle_eq _ _ _ _ _).symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map `C_{H_A,c}(X/Y) → C_{H_A,c}(X/Y)` of the
identity is the identity. -/
theorem relativeBaseChange_id (C : Chart g) (a : SimplexCategory) :
    (relativeBaseChange f N k (𝟙 C) (𝟙 a)).hom =
      scalarId _ (baseMap_ringHom_id N k C a) (relativeComplex f N k C a).obj := by
  have h := congrArg (fun z => z.hom) (baseChange_id (mixedSystem g f N k) C a)
  have h' : (relativeBaseChange f N k (𝟙 C) (𝟙 a)).hom ≫
      (restrictId _ (baseMap_ringHom_id N k C a)).hom.app (relativeComplex f N k C a).obj = 𝟙 _ :=
    (congrArg ((relativeBaseChange f N k (𝟙 C) (𝟙 a)).hom ≫ ·) (scalarCounit_eq _ _ _).symm).trans h
  exact (Iso.comp_hom_eq_id ((restrictId _ (baseMap_ringHom_id N k C a)).app _)).mp h'

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The maps `K_c → K_{c'}` respect composition. -/
theorem completedBaseChange_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    scalarComp (completedBaseMap_comp N k t t' θ θ') (completedBaseChange f N k t θ)
        (completedBaseChange f N k t' θ') = completedBaseChange f N k (t ≫ t') (θ ≫ θ') := by
  refine completedBaseChange_unique f N k _ _ ?_
  have r₁ : (completedBaseMap N k t' θ').comp ((toCompleted N k D a').comp (baseMap N k t θ).hom.toRingHom) =
      (toCompleted N k E a'').comp (baseMap N k (t ≫ t') (θ ≫ θ')).hom.toRingHom := by
    rw [← completedBaseMap_toCompleted, ← RingHom.comp_assoc, completedBaseMap_comp,
      completedBaseMap_toCompleted]
  have r₂ : ((toCompleted N k E a'').comp (baseMap N k t' θ').hom.toRingHom).comp
      (baseMap N k t θ).hom.toRingHom =
        (toCompleted N k E a'').comp (baseMap N k (t ≫ t') (θ ≫ θ')).hom.toRingHom := by
    rw [RingHom.comp_assoc, baseMap_ringHom_comp]
  refine (paste_left (completedBaseMap_toCompleted N k t θ) _ _ r₁
    (completedUnit_baseChange f N k t θ)).trans ?_
  refine (paste_right rfl (completedBaseMap_toCompleted N k t' θ') r₂ r₁
    (completedUnit_baseChange f N k t' θ')).trans ?_
  exact paste_left (baseMap_ringHom_comp N k t t' θ θ') rfl r₂ rfl (relativeBaseChange_comp f N k t t' θ θ')

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `K_c → K_c` of the identity is the identity. -/
theorem completedBaseChange_id (C : Chart g) (a : SimplexCategory) :
    completedBaseChange f N k (𝟙 C) (𝟙 a) =
      scalarId _ (completedBaseMap_id N k C a) (completedComplex f N k C a) :=
  lift_id (completedBaseMap_id N k C a) (baseMap_ringHom_id N k C a)
    (completedBaseMap_toCompleted N k (𝟙 C) (𝟙 a)) rfl (completedUnit_isCompletedBaseChange f N k C a)
      ((completedUnit_baseChange f N k (𝟙 C) (𝟙 a)).trans
        (congrArg (fun z => scalarComp rfl z (completedUnit f N k C a)) (relativeBaseChange_id f N k C a)))

end Change

section Special

variable [Smooth g] [Smooth f]

section Chart

variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map from `K_c` to the complex of the special fibre,
over `B_c → D̂`. -/
def completedSpecial : completedComplex f N k C a ⟶
    (res (completedReduction N k f C a)).obj (specialComplex f C a).obj :=
  (completedUnit_isCompletedBaseChange f N k C a).lift (L := ⊥) (completedReduction_toCompleted N k f C a)
    (completedIdeal_map_reduction N k f C a).le (isDerivedComplete_bot _) (complexReduction f N k C a).hom

/-- The map from `K_c` to the special fibre extends the map from `C_{H_A,c}(X/Y)`. -/
theorem completedUnit_special : scalarComp (completedReduction_toCompleted N k f C a)
    (completedUnit f N k C a) (completedSpecial f N k C a) = (complexReduction f N k C a).hom :=
  (completedUnit_isCompletedBaseChange f N k C a).comp_lift _ _ _ _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Over an `I`-crystalline prism the complex of the special
fibre is the derived base change of `K_c` along `B_c → D̂`. -/
theorem completedSpecial_isBaseChange (hG : G.IsICrystalline) :
    IsBaseChange (completedReduction N k f C a) (completedSpecial f N k C a) := by
  refine (completedUnit_isCompletedBaseChange f N k C a).isBaseChange_lift
    (completedReduction_toCompleted N k f C a) (completedIdeal_map_reduction N k f C a) _ ?_
  rw [completedUnit_special]
  exact (isBaseChange_iff _).mpr (reductionTranspose_isIso f N k C a hG)

end Chart

variable {C D : Chart g} {a a' : SimplexCategory}

private theorem complexReduction_square (t : C ⟶ D) (θ : a ⟶ a') :
    scalarComp (specialRing_square f N k t θ) (relativeBaseChange f N k t θ).hom
        (complexReduction f N k D a').hom =
      scalarComp rfl (complexReduction f N k C a).hom (specialBaseChange f t θ).hom := by
  have h := congrArg (fun z => z.hom) (complexReduction_baseChange f N k t θ)
  have e := exactSquare_restrictComp _ _ _ _ _ (specialRing_square f N k t θ)
    (specialRing_square f N k t θ) rfl (specialComplex f D a').obj
  refine (congrArg (fun z => (relativeBaseChange f N k t θ).hom ≫
    (res (baseMap N k t θ).hom.toRingHom).map (complexReduction f N k D a').hom ≫ z) e.symm).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (restrictComp _ _ _ rfl).hom.app (specialComplex f D a').obj)
    h).trans (Category.assoc _ _ _))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The maps from `K_c` to the complexes of the special fibre
are natural in `c`. -/
theorem completedSpecial_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    scalarComp (completedReduction_baseMap N k f t θ) (completedBaseChange f N k t θ)
        (completedSpecial f N k D a') =
      scalarComp rfl (completedSpecial f N k C a) (specialBaseChange f t θ).hom := by
  have r₁ : ((specialBaseMap f t θ).hom.toRingHom.comp (completedReduction N k f C a)).comp
      (toCompleted N k C a) =
        (specialBaseMap f t θ).hom.toRingHom.comp (specialRingMap f N k C a).hom.toRingHom := by
    rw [RingHom.comp_assoc, completedReduction_toCompleted]
  have r₂ : (completedReduction N k f D a').comp
      ((toCompleted N k D a').comp (baseMap N k t θ).hom.toRingHom) =
        (specialBaseMap f t θ).hom.toRingHom.comp (specialRingMap f N k C a).hom.toRingHom := by
    rw [← RingHom.comp_assoc, completedReduction_toCompleted, specialRing_square]
  have hJ : (completedIdeal N k C a).map ((specialBaseMap f t θ).hom.toRingHom.comp
      (completedReduction N k f C a)) ≤ ⊥ := by
    rw [← Ideal.map_map, completedIdeal_map_reduction, Ideal.map_bot]
  refine (completedUnit_isCompletedBaseChange f N k C a).hom_ext r₁ hJ (isDerivedComplete_bot _) ?_
  refine (paste_left (completedBaseMap_toCompleted N k t θ) _ _ r₂
    (completedUnit_baseChange f N k t θ)).trans ?_
  refine (paste_right rfl (completedReduction_toCompleted N k f D a') (specialRing_square f N k t θ) r₂
    (completedUnit_special f N k D a')).trans ((complexReduction_square f N k t θ).trans ?_)
  exact (paste_left (completedReduction_toCompleted N k f C a) rfl r₁ rfl
    (completedUnit_special f N k C a)).symm

end Special

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
