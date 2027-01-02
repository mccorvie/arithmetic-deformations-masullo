module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Criterion

/-!
# Derived reductions over a change of rings

Complete, Theorem II.3.5.2.2, p. 188, and its proof. Consider rings `A → R` and `A₀ → S` with maps
`σ : A → A₀` and `ρ : R → S` which commute. A map `φ : C → C'` over `ρ` in the derived categories
gives a map `C ⊗ᴸ_A A₀ → C'` over `A₀` (`squareTranspose`). We call `φ` a derived reduction modulo
`I` if it comes from a map of complexes which satisfies `ReducesModulo`. If `I = ker σ`, the map
`C ⊗ᴸ_A A₀ → C'` is then an isomorphism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits CochainComplex
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance] HasDerivedCategory.standard

section Exact

variable {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E]
  [Abelian C] [Abelian D] [Abelian D'] [Abelian E]
variable (F : C ⥤ D) (H : D ⥤ E) (F' : C ⥤ D') (H' : D' ⥤ E)
  [F.Additive] [H.Additive] [F'.Additive] [H'.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [PreservesFiniteLimits H'] [PreservesFiniteColimits H']

/-- The map of complexes given by a square of functors in every degree. -/
@[expose] def squareComplex (τ : F ⋙ H ⟶ F' ⋙ H') (K : CochainComplex C ℤ) :
    (H.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶
      (H'.mapHomologicalComplex (.up ℤ)).obj ((F'.mapHomologicalComplex (.up ℤ)).obj K) :=
  (NatTrans.mapHomologicalComplex τ (.up ℤ)).app K

private def exactSquareQ (τ : F ⋙ H ⟶ F' ⋙ H') :
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ H.mapDerivedCategory ⟶
      DerivedCategory.Q ⋙ F'.mapDerivedCategory ⋙ H'.mapDerivedCategory :=
  Functor.whiskerRight F.mapDerivedCategoryFactors.hom H.mapDerivedCategory ≫
    Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ)) H.mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (.up ℤ)) DerivedCategory.Q ≫
    Functor.whiskerLeft (F'.mapHomologicalComplex (.up ℤ)) H'.mapDerivedCategoryFactors.inv ≫
    Functor.whiskerRight F'.mapDerivedCategoryFactors.inv H'.mapDerivedCategory

/-- The map of composites of exact functors on derived categories given by a square of functors. -/
def exactSquare (τ : F ⋙ H ⟶ F' ⋙ H') :
    F.mapDerivedCategory ⋙ H.mapDerivedCategory ⟶ F'.mapDerivedCategory ⋙ H'.mapDerivedCategory :=
  letI _i₁ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ H.mapDerivedCategory)
      (F.mapDerivedCategory ⋙ H.mapDerivedCategory) := ⟨Iso.refl _⟩
  letI _i₂ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ F'.mapDerivedCategory ⋙ H'.mapDerivedCategory)
      (F'.mapDerivedCategory ⋙ H'.mapDerivedCategory) := ⟨Iso.refl _⟩
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _
    (exactSquareQ F H F' H' τ)

/-- On complexes `exactSquare` is the given map in every degree. -/
theorem exactSquare_Q (τ : F ⋙ H ⟶ F' ⋙ H') (K : CochainComplex C ℤ) :
    (exactSquare F H F' H' τ).app (DerivedCategory.Q.obj K) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map (squareComplex F H F' H' τ K) ≫
        H'.mapDerivedCategoryFactors.inv.app ((F'.mapHomologicalComplex (.up ℤ)).obj K) ≫
        H'.mapDerivedCategory.map (F'.mapDerivedCategoryFactors.inv.app K) := by
  let i₁ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ H.mapDerivedCategory)
      (F.mapDerivedCategory ⋙ H.mapDerivedCategory) := ⟨Iso.refl _⟩
  let i₂ : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    (DerivedCategory.Q ⋙ F'.mapDerivedCategory ⋙ H'.mapDerivedCategory)
      (F'.mapDerivedCategory ⋙ H'.mapDerivedCategory) := ⟨Iso.refl _⟩
  refine (Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _ (exactSquareQ F H F' H' τ) K).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end Exact

local notation "resc" σ:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ)
  (ComplexShape.up ℤ)

local notation "resd" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

section Reduction

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]

/-- A map over `ρ : R → S` in the derived category is a derived reduction modulo the ideal `I` of `A`
if it is given by a map of complexes which satisfies `ReducesModulo`. -/
@[expose] def IsDerivedReduction (α : A →+* R) (I : Ideal A) (ρ : R →+* S)
    {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}
    (φ : X ⟶ (resd ρ).obj Y) : Prop :=
  ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (c : K ⟶ (resc ρ).obj L) (a : X ≅ DerivedCategory.Q.obj K) (b : Y ≅ DerivedCategory.Q.obj L),
      a.hom ≫ scalarQ ρ c = φ ≫ (resd ρ).map b.hom ∧ ReducesModulo α I c

/-- The transpose of a derived reduction out of the derived extension of scalars along `ρ` is an
isomorphism. -/
theorem IsDerivedReduction.isIso_scalarTranspose {α : A →+* R} {I : Ideal A} {ρ : R →+* S}
    (hρ : Function.Surjective ρ) (hk : RingHom.ker ρ = I.map α)
    (hα : ∀ d : A, IsRegular d → I = Ideal.span {d} → IsRegular (α d))
    {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}
    {φ : X ⟶ (resd ρ).obj Y} (h : IsDerivedReduction α I ρ φ) : IsIso (scalarTranspose ρ φ) := by
  obtain ⟨K, L, c, a, b, w, hc⟩ := h
  refine isIso_scalarTranspose_of_square ρ φ _ a.hom b.hom w (isIso_scalarTranspose_Q ρ hρ c ?_)
  rcases hc with ⟨hI, hc⟩ | ⟨d, hd, hI, e, hc⟩
  · exact .inl ⟨by rw [hk, hI, Ideal.map_bot], hc⟩
  · exact .inr ⟨α d, hα d hd hI, by rw [hk, hI, Ideal.map_span, Set.image_singleton], e, hc⟩

end Reduction

section Square

variable {A A₀ R S : Type u} [CommRing A] [CommRing A₀] [CommRing R] [CommRing S]
variable (α : A →+* R) (σ : A →+* A₀) (ρ : R →+* S) (β : A₀ →+* S)

/-- Restriction of scalars along the two composites of a commutative square of rings. -/
@[expose] def restrictSquare (w : ρ.comp α = β.comp σ) :
    ModuleCat.restrictScalars.{u} ρ ⋙ ModuleCat.restrictScalars.{u} α ⟶
      ModuleCat.restrictScalars.{u} β ⋙ ModuleCat.restrictScalars.{u} σ where
  app M := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{u} α).obj ((ModuleCat.restrictScalars.{u} ρ).obj M))
    (Y := (ModuleCat.restrictScalars.{u} σ).obj ((ModuleCat.restrictScalars.{u} β).obj M))
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun s : S => s • (show M from x)) (RingHom.congr_fun w a) }
  naturality _ _ _ := rfl

/-- The comparison `restrictSquare` is an isomorphism. -/
theorem restrictSquare_isIso (w : ρ.comp α = β.comp σ) (M : ModuleCat.{u} S) :
    IsIso ((restrictSquare α σ ρ β w).app M) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id

variable {X : DerivedCategory (ModuleCat.{u} R)} {Y : DerivedCategory (ModuleCat.{u} S)}

/-- A map over `ρ : R → S` as a map over `σ : A → A₀`, after restriction of scalars. -/
@[expose] def squareRestrict (w : ρ.comp α = β.comp σ) (φ : X ⟶ (resd ρ).obj Y) :
    (resd α).obj X ⟶ (resd σ).obj ((resd β).obj Y) :=
  (resd α).map φ ≫ (exactSquare _ _ _ _ (restrictSquare α σ ρ β w)).app Y

/-- Paper: Complete Equation (II.3.5.2.4), p. 188. The map `X ⊗ᴸ_A A₀ → Y` of `A₀`-complexes given by
a map `X → Y` over `ρ : R → S`. Here `X` is regarded as a complex over `A` and `Y` as one over
`A₀`. -/
@[expose] def squareTranspose (w : ρ.comp α = β.comp σ) (φ : X ⟶ (resd ρ).obj Y) :
    (totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj ((resd α).obj X) ⟶ (resd β).obj Y :=
  scalarTranspose σ (squareRestrict α σ ρ β w φ)

variable {α σ ρ β}

private theorem square_model (w : ρ.comp α = β.comp σ) {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {L : CochainComplex (ModuleCat.{u} S) ℤ} (c : K ⟶ (resc ρ).obj L) :
    (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors.hom.app K ≫
      scalarQ σ ((resc α).map c ≫
        squareComplex _ _ _ _ (restrictSquare α σ ρ β w) L) =
      squareRestrict α σ ρ β w (scalarQ ρ c) ≫
        (resd σ).map ((ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors.hom.app L) := by
  let Fα := (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors
  let Fβ := (ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors
  let Fρ := (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategoryFactors
  have h₁ : (resd σ).map (Fβ.inv.app L) ≫ (resd σ).map (Fβ.hom.app L) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have h₂ : (resd α).map (Fρ.inv.app L) ≫ (resd α).map (Fρ.hom.app L) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have h₃ : (resd α).map (DerivedCategory.Q.map c) ≫ Fα.hom.app _ =
      Fα.hom.app K ≫ DerivedCategory.Q.map ((resc α).map c) := Fα.hom.naturality c
  unfold squareRestrict scalarQ
  rw [exactSquare_Q, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  erw [h₁, Category.comp_id, reassoc_of% h₂, reassoc_of% h₃]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Let `σ : A → A₀` be surjective with kernel `I`. If a
map `X → Y` over `R → S` is a derived reduction modulo `I`, then `X ⊗ᴸ_A A₀ → Y` is an
isomorphism. -/
theorem IsDerivedReduction.isIso_squareTranspose (w : ρ.comp α = β.comp σ)
    (hσ : Function.Surjective σ) {φ : X ⟶ (resd ρ).obj Y}
    (h : IsDerivedReduction α (RingHom.ker σ) ρ φ) : IsIso (squareTranspose α σ ρ β w φ) := by
  obtain ⟨K, L, c, a, b, e, hc⟩ := h
  let θ := squareComplex _ _ _ _ (restrictSquare α σ ρ β w) L
  have hθ : IsIso θ := by
    have (n : ℤ) : IsIso (θ.f n) := restrictSquare_isIso α σ ρ β w (L.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have hc' : ReducesModulo (RingHom.id A) (RingHom.ker σ) ((resc α).map c) :=
    hc.map (ModuleCat.restrictScalars.{u} α) (RingHom.id A) (fun _ _ => rfl)
      (fun _ => inferInstance) (fun _ _ _ => inferInstance)
  have hc'' : ReducesModulo (RingHom.id A) (RingHom.ker σ) ((resc α).map c ≫ θ) := by
    refine (reducesModulo_iff_of_square (RingHom.id A) _ ((resc α).map c) _ (𝟙 _) θ
      (Category.id_comp _) (fun d hd => ?_) (fun d hd => ?_)).mp hc'
    all_goals
      ext n x
      have hz : ∀ y : L.X n, ρ (α d) • y = 0 := fun y => by
        rw [show ρ (α d) = β (σ d) from RingHom.congr_fun w d, RingHom.mem_ker.mp hd, map_zero,
          zero_smul]
      exact ((c.f n).hom.map_smul (α d) x).trans (hz ((c.f n).hom x))
  refine isIso_scalarTranspose_of_square σ _ _
    ((resd α).map a.hom ≫ (ModuleCat.restrictScalars.{u} α).mapDerivedCategoryFactors.hom.app K)
    ((resd β).map b.hom ≫ (ModuleCat.restrictScalars.{u} β).mapDerivedCategoryFactors.hom.app L)
    ?_ (isIso_scalarTranspose_Q σ hσ _ hc'')
  have n := (exactSquare _ _ _ _ (restrictSquare α σ ρ β w)).naturality b.hom
  have e' := congrArg (resd α).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  rw [Category.assoc, square_model, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  unfold squareRestrict
  rw [← Category.assoc, e', Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) n

end Square

end Masullo.PartII.Chapter3.EtaleMixed
