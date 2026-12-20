module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Complete §III.4.2.4.3, pp. 323–324. Scalar change, functorial resolutions, and maps of Milnor models. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

/-! ### Helper linear, scalar-change, completion-functoriality, and Milnor-tower constructions -/

section CategoricalHelpers

/-- Functorial K-injective replacement of cochain complexes. -/
structure KResolutions (C : Type*) [Category* C] [Abelian C] where
  J : CochainComplex C ℤ ⥤ CochainComplex C ℤ
  ι : 𝟭 _ ⟶ J
  qi (K) : QuasiIso (ι.app K)
  inj (K) : (J.obj K).IsKInjective

/-- `ULift.{1} Λ`-linear structure on `Sheaf J (ModuleCat.{1} (ULift.{1} Λ))` inherited from
`ModuleCat.{1} (ULift.{1} Λ)`. -/
instance instLinearSheafULiftModule {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (Λ : Type) [CommRing Λ] :
    Linear (ULift.{1} Λ) (Sheaf J (ModuleCat.{1} (ULift.{1} Λ))) where
  homModule _ _ :=
    { smul := fun r f ↦ InducedCategory.homMk (r • f.hom)
      one_smul := fun f ↦ InducedCategory.hom_ext (one_smul _ f.hom)
      mul_smul := fun r s f ↦ InducedCategory.hom_ext (mul_smul r s f.hom)
      smul_zero := fun r ↦ InducedCategory.hom_ext (smul_zero r)
      smul_add := fun r f g ↦ InducedCategory.hom_ext (smul_add r f.hom g.hom)
      add_smul := fun r s f ↦ InducedCategory.hom_ext (add_smul r s f.hom)
      zero_smul := fun f ↦ InducedCategory.hom_ext (zero_smul _ f.hom) }
  smul_comp _ _ _ r f g := InducedCategory.hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := InducedCategory.hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

/-- Scalar extension functor `Sheaf X_ét (ULift Λ₁) ⥤ Sheaf X_ét (ULift Λ₂)` along `φ : Λ₁ →+* Λ₂`
formed by termwise `ModuleCat.extendScalars` followed by sheafification. -/
def sheafExtendScalars {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂]
    (φ : Λ₁ →+* Λ₂) :
    Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₁)) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₂)) :=
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₁)) ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom φ)) ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₂))

/-- Compute extension of scalars by extending each presheaf value and sheafifying. -/
theorem sheafExtendScalars_def {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂]
    (φ : Λ₁ →+* Λ₂) :
    sheafExtendScalars (X := X) φ =
      sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₁)) ⋙
        (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom φ)) ⋙
        presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₂)) := by
  rfl

private theorem sheafExtendScalars_map_add {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁]
    [CommRing Λ₂] (φ : Λ₁ →+* Λ₂)
    {ℱ 𝒢 : Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₁))} (f g : ℱ ⟶ 𝒢) :
    (sheafExtendScalars (X := X) φ).map (f + g) =
      (sheafExtendScalars (X := X) φ).map f + (sheafExtendScalars (X := X) φ).map g := by
  let E := ModuleCat.extendScalars.{1, 1, 1} (uliftRingHom φ)
  have : E.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{1, 1, 1} (uliftRingHom φ)).isLeftAdjoint
  have : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  delta sheafExtendScalars
  exact Functor.map_add _

instance instSheafExtendScalarsAdditive {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁]
    [CommRing Λ₂] (φ : Λ₁ →+* Λ₂) :
    (sheafExtendScalars (X := X) φ).Additive where
  map_add := sheafExtendScalars_map_add φ _ _

/-- Scalar restriction functor `Sheaf X_ét (ULift Λ₂) ⥤ Sheaf X_ét (ULift Λ₁)` along `φ : Λ₁ →+* Λ₂`
(exact without sheafification since `ModuleCat.restrictScalars` preserves all limits). -/
def sheafRestrictScalars {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂]
    (φ : Λ₁ →+* Λ₂) :
    Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₂)) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ₁)) :=
  sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom φ))

instance instSheafRestrictScalarsAdditive {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁]
    [CommRing Λ₂] (φ : Λ₁ →+* Λ₂) :
    (sheafRestrictScalars (X := X) φ).Additive where
  map_add := by
    intro _ _ _ _
    exact InducedCategory.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- Compute restriction of scalars by postcomposition on the underlying presheaf. -/
theorem sheafRestrictScalars_def {X : Scheme.{0}} {Λ₁ Λ₂ : Type} [CommRing Λ₁] [CommRing Λ₂]
    (φ : Λ₁ →+* Λ₂) :
    sheafRestrictScalars (X := X) φ =
      sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom φ)) := by rfl

section CompletionFunctoriality

variable {Λ : Type*} [CommRing Λ]
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [Linear Λ 𝒜] [HasProductsOfShape ℕ 𝒜]

private theorem derivedElemStageMap_sq (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℕ) :
    ((t ^ (m + 1)) • 𝟙 K) ≫ f = f ≫ ((t ^ (m + 1)) • 𝟙 L) := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Induced morphism `K /ᴸ t^{m+1} ⟶ L /ᴸ t^{m+1}` on stage `m` of derived `t`-completion. -/
def derivedElemStageMap (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℕ) :
    derivedElemStage t K m ⟶ derivedElemStage t L m :=
  CochainComplex.mappingCone.map _ _ f f (derivedElemStageMap_sq t f m)

section CompletionSquares

universe v w

private theorem oneMinusShift_naturality {C : Type w} [Category.{v} C] [Preadditive C]
    {X Y : ℕ → C} [HasProduct X] [HasProduct Y]
    (u : ∀ m, X (m + 1) ⟶ X m) (v : ∀ m, Y (m + 1) ⟶ Y m)
    (f : ∀ m, X m ⟶ Y m) (h : ∀ m, u m ≫ f m = f (m + 1) ≫ v m)
    {a : (∏ᶜ X) ⟶ (∏ᶜ X)} {b : (∏ᶜ Y) ⟶ (∏ᶜ Y)}
    (ha : ∀ m, a ≫ Pi.π X m = Pi.π X m - Pi.π X (m + 1) ≫ u m)
    (hb : ∀ m, b ≫ Pi.π Y m = Pi.π Y m - Pi.π Y (m + 1) ≫ v m) :
    a ≫ Limits.Pi.map f = Limits.Pi.map f ≫ b := by
  apply Pi.hom_ext
  intro m
  rw [Category.assoc, Pi.map_π, ← Category.assoc, ha, Preadditive.sub_comp,
    Category.assoc (Limits.Pi.map f), hb, Preadditive.comp_sub, Pi.map_π, Pi.map_π_assoc,
    Category.assoc, h]

private theorem derivedElemStep_naturality (t : Λ) {K L : CochainComplex 𝒜 ℤ}
    (f : K ⟶ L) (m : ℕ) :
    derivedElemStep t K m ≫ derivedElemStageMap t f m =
      derivedElemStageMap t f (m + 1) ≫ derivedElemStep t L m := by
  rw [derivedElemStep_def, derivedElemStep_def]
  delta derivedElemStageMap derivedElemStage
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1 <;> simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

end CompletionSquares

private theorem derivedElemCompletionMapF_sq (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    derivedElemOneMinusShift t K ≫ Limits.Pi.map (derivedElemStageMap t f) =
      Limits.Pi.map (derivedElemStageMap t f) ≫ derivedElemOneMinusShift t L :=
  oneMinusShift_naturality (derivedElemStep t K) (derivedElemStep t L)
    (derivedElemStageMap t f) (derivedElemStep_naturality t f)
    (derivedElemOneMinusShift_π t K) (derivedElemOneMinusShift_π t L)

/-- Functorial action `LΛ_t f : LΛ_t K ⟶ LΛ_t L` of derived `t`-adic completion on morphisms. -/
def derivedElemCompletionMapF (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    derivedElemCompletion t K ⟶ derivedElemCompletion t L :=
  (CochainComplex.mappingCone.map _ _ (Limits.Pi.map (derivedElemStageMap t f))
    (Limits.Pi.map (derivedElemStageMap t f)) (derivedElemCompletionMapF_sq t f))⟦(-1 : ℤ)⟧'

private theorem derivedPairStageMap_sq (t₁ t₂ : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L)
    (m : ℕ) :
    ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ K m)) ≫ derivedElemStageMap t₁ f m =
      derivedElemStageMap t₁ f m ≫ ((t₂ ^ (m + 1)) • 𝟙 (derivedElemStage t₁ L m)) := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Induced morphism `K /ᴸ (t₁^{m+1}, t₂^{m+1}) ⟶ L /ᴸ (t₁^{m+1}, t₂^{m+1})`. -/
def derivedPairStageMap (t₁ t₂ : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℕ) :
    derivedPairStage t₁ t₂ K m ⟶ derivedPairStage t₁ t₂ L m :=
  CochainComplex.mappingCone.map _ _ (derivedElemStageMap t₁ f m) (derivedElemStageMap t₁ f m)
    (derivedPairStageMap_sq t₁ t₂ f m)

private theorem derivedPairCompletionMapF_sq (t₁ t₂ : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    derivedPairOneMinusShift t₁ t₂ K ≫ Limits.Pi.map (derivedPairStageMap t₁ t₂ f) =
      Limits.Pi.map (derivedPairStageMap t₁ t₂ f) ≫ derivedPairOneMinusShift t₁ t₂ L := by
  refine oneMinusShift_naturality (derivedPairStep t₁ t₂ K) (derivedPairStep t₁ t₂ L)
    (derivedPairStageMap t₁ t₂ f) ?_
    (derivedPairOneMinusShift_π t₁ t₂ K) (derivedPairOneMinusShift_π t₁ t₂ L)
  intro m
  rw [derivedPairStep_def, derivedPairStep_def]
  delta derivedPairStageMap derivedPairStage
  rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 1 <;> simp only [Linear.smul_comp, Linear.comp_smul, derivedElemStep_naturality]

/-- Functorial action `LΛ_{(t₁, t₂)} f : LΛ_{(t₁, t₂)} K ⟶ LΛ_{(t₁, t₂)} L` on morphisms. -/
def derivedPairCompletionMapF (t₁ t₂ : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    derivedPairCompletion t₁ t₂ K ⟶ derivedPairCompletion t₁ t₂ L :=
  (CochainComplex.mappingCone.map _ _ (Limits.Pi.map (derivedPairStageMap t₁ t₂ f))
    (Limits.Pi.map (derivedPairStageMap t₁ t₂ f))
    (derivedPairCompletionMapF_sq t₁ t₂ f))⟦(-1 : ℤ)⟧'

/-- The maps of pair completion complexes respect composition. Applied after
functorial K-injective replacement, they preserve strict commutative squares. -/
theorem derivedPairCompletionMapF_comp (t₁ t₂ : Λ) {K L P : CochainComplex 𝒜 ℤ}
    (f : K ⟶ L) (g : L ⟶ P) :
    derivedPairCompletionMapF t₁ t₂ (f ≫ g) =
      derivedPairCompletionMapF t₁ t₂ f ≫ derivedPairCompletionMapF t₁ t₂ g := by
  have elemComp (m : ℕ) : derivedElemStageMap t₁ (f ≫ g) m =
      derivedElemStageMap t₁ f m ≫ derivedElemStageMap t₁ g m := by
    delta derivedElemStageMap derivedElemStage
    exact CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _
  have pairComp (m : ℕ) : derivedPairStageMap t₁ t₂ (f ≫ g) m =
      derivedPairStageMap t₁ t₂ f m ≫ derivedPairStageMap t₁ t₂ g m := by
    delta derivedPairStageMap derivedPairStage
    rw [← CochainComplex.mappingCone.map_comp]
    congr 1 <;> exact elemComp m
  have productComp : Limits.Pi.map (derivedPairStageMap t₁ t₂ (f ≫ g)) =
      Limits.Pi.map (derivedPairStageMap t₁ t₂ f) ≫ Limits.Pi.map (derivedPairStageMap t₁ t₂ g) := by
    rw [Limits.Pi.map_comp_map]
    exact congrArg Limits.Pi.map (funext pairComp)
  delta derivedPairCompletionMapF derivedPairCompletion CochainComplex.mappingCocone
  rw [← (shiftFunctor (CochainComplex 𝒜 ℤ) (-1 : ℤ)).map_comp,
    ← CochainComplex.mappingCone.map_comp]
  apply congrArg ((shiftFunctor (CochainComplex 𝒜 ℤ) (-1 : ℤ)).map)
  congr 1

/-- Compute the single cone map without fixing a proof of the scalar square. -/
theorem derivedElemStageMap_def (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℕ) :
    ∃ h, derivedElemStageMap t f m = CochainComplex.mappingCone.map
      ((t ^ (m + 1)) • 𝟙 K) ((t ^ (m + 1)) • 𝟙 L) f f h :=
  ⟨derivedElemStageMap_sq t f m, rfl⟩

/-- Compute the double cone map in terms of the first cone map. -/
theorem derivedPairStageMap_def (a b : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) (m : ℕ) :
    ∃ h, derivedPairStageMap a b f m = CochainComplex.mappingCone.map
      ((b ^ (m + 1)) • 𝟙 (derivedElemStage a K m)) ((b ^ (m + 1)) • 𝟙 (derivedElemStage a L m))
      (derivedElemStageMap a f m) (derivedElemStageMap a f m) h :=
  ⟨derivedPairStageMap_sq a b f m, rfl⟩

/-- Compute the Milnor map as a shifted map of cones on the products of stages. -/
theorem derivedPairCompletionMapF_def (a b : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    ∃ h, derivedPairCompletionMapF a b f =
      (CochainComplex.mappingCone.map (derivedPairOneMinusShift a b K)
        (derivedPairOneMinusShift a b L) (Limits.Pi.map (derivedPairStageMap a b f))
        (Limits.Pi.map (derivedPairStageMap a b f)) h)⟦(-1 : ℤ)⟧' :=
  ⟨derivedPairCompletionMapF_sq a b f, rfl⟩

/-- The map on principal completions is induced by the scalar square at each stage. -/
theorem derivedElemCompletionMapF_def (t : Λ) {K L : CochainComplex 𝒜 ℤ} (f : K ⟶ L) :
    let g : ∀ n, derivedElemStage t K n ⟶ derivedElemStage t L n :=
      fun _ ↦ CochainComplex.mappingCone.map _ _ f f (by
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
    derivedElemCompletionMapF t f =
      (CochainComplex.mappingCone.map (derivedElemOneMinusShift t K)
        (derivedElemOneMinusShift t L) (Limits.Pi.map g) (Limits.Pi.map g)
        (by exact derivedElemCompletionMapF_sq t f))⟦(-1 : ℤ)⟧' := by
  rfl

end CompletionFunctoriality

section MilnorTowerModel

variable {Λ : Type} [CommRing Λ]

private theorem milnorTowerMap_sq {X Y : ℕ → ModuleCat.{0} Λ}
    {stepX : ∀ r : ℕ, X (r + 1) ⟶ X r} {stepY : ∀ r : ℕ, Y (r + 1) ⟶ Y r}
    (φ : ∀ r : ℕ, X r ⟶ Y r) (hφ : ∀ r : ℕ, stepX r ≫ φ r = φ (r + 1) ≫ stepY r) :
    let PX : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, X r)
    let PY : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, Y r)
    let oneMinusTX : PX ⟶ PX := ModuleCat.ofHom
      { toFun := fun x r ↦ x r - (stepX r).hom (x (r + 1))
        map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]; abel
        map_smul' := fun a x ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub] }
    let oneMinusTY : PY ⟶ PY := ModuleCat.ofHom
      { toFun := fun y r ↦ y r - (stepY r).hom (y (r + 1))
        map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]; abel
        map_smul' := fun a x ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub] }
    let Φ : PX ⟶ PY := ModuleCat.ofHom
      { toFun := fun x r ↦ (φ r).hom (x r)
        map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]
        map_smul' := fun a x ↦ funext fun r ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul] }
    HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map oneMinusTX)
        ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map Φ)
        ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map Φ)
        ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map oneMinusTY)
        ComplexShape.embeddingUpNat := by
  intro PX PY oneMinusTX oneMinusTY Φ
  have square : oneMinusTX ≫ Φ = Φ ≫ oneMinusTY := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ funext fun r ↦ ?_
    have hr := congrArg (fun f : X (r + 1) ⟶ Y r ↦ f.hom (x (r + 1))) (hφ r)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hr
    simp only [oneMinusTX, oneMinusTY, Φ, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub, hr]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    ← Functor.map_comp, ← Functor.map_comp, square]

/-- Induced morphism `R lim_r X_r ⟶ R lim_r Y_r` on the Milnor tower complex for a compatible
morphism of towers `φ : X_r ⟶ Y_r`. -/
def milnorTowerMap {X Y : ℕ → ModuleCat.{0} Λ}
    {stepX : ∀ r : ℕ, X (r + 1) ⟶ X r} {stepY : ∀ r : ℕ, Y (r + 1) ⟶ Y r}
    (φ : ∀ r : ℕ, X r ⟶ Y r) (hφ : ∀ r : ℕ, stepX r ≫ φ r = φ (r + 1) ≫ stepY r) :
    milnorTowerComplex X stepX ⟶ milnorTowerComplex Y stepY :=
  let PX : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, X r)
  let PY : ModuleCat.{0} Λ := ModuleCat.of Λ (∀ r : ℕ, Y r)
  let Φ : PX ⟶ PY := ModuleCat.ofHom
    { toFun := fun x r ↦ (φ r).hom (x r)
      map_add' := fun x y ↦ funext fun r ↦ by simp only [Pi.add_apply, map_add]
      map_smul' := fun a x ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul] }
  let Φc := HomologicalComplex.extendMap ((CochainComplex.single₀ (ModuleCat.{0} Λ)).map Φ)
    ComplexShape.embeddingUpNat
  (CochainComplex.mappingCone.map _ _ Φc Φc (milnorTowerMap_sq φ hφ))⟦(-1 : ℤ)⟧'

/-- The product square giving the Milnor tower map, expressed using the two shifts. -/
public theorem quasiIso_milnorTowerMap_iff {X Y : ℕ → ModuleCat.{0} Λ}
    {stepX : ∀ r : ℕ, X (r + 1) ⟶ X r} {stepY : ∀ r : ℕ, Y (r + 1) ⟶ Y r}
    (φ : ∀ r : ℕ, X r ⟶ Y r) (hφ : ∀ r : ℕ, stepX r ≫ φ r = φ (r + 1) ≫ stepY r) :
    let D := CochainComplex.single₀ (ModuleCat.{0} Λ) ⋙ ComplexShape.embeddingUpNat.extendFunctor _
    let T : Module.End Λ (∀ r, X r) :=
      LinearMap.pi fun r ↦ (stepX r).hom.comp (LinearMap.proj (r + 1))
    let W : Module.End Λ (∀ r, Y r) :=
      LinearMap.pi fun r ↦ (stepY r).hom.comp (LinearMap.proj (r + 1))
    let f := LinearMap.piMap fun r ↦ (φ r).hom
    ∃ h : D.map (ModuleCat.ofHom (1 - T)) ≫ D.map (ModuleCat.ofHom f) =
        D.map (ModuleCat.ofHom f) ≫ D.map (ModuleCat.ofHom (1 - W)),
      QuasiIso (milnorTowerMap φ hφ) ↔ QuasiIso ((CochainComplex.mappingCone.map _ _ _ _ h)⟦(-1 : ℤ)⟧') :=
  ⟨milnorTowerMap_sq φ hφ, Iff.rfl⟩

end MilnorTowerModel

end CategoricalHelpers

/-! ### §III.4.2.4.3: The filtration of the structure sheaf by powers of `h`,
Lemma III.4.2.4.3, and Proposition III.4.2.4.4 -/

end Masullo.ADIII
