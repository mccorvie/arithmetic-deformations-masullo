module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Masullo.PartIII.Chapter4.DeformedDeRham_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.4.2 ("An integral version of the deformed de Rham
complex"), PDF pp. 322–323; TeX lines 29034–29088.

Covers:
* `(III.4.2.4.5)` (`3lt:good`): the integral derived `h`-complete complex
  `GΩ_X = LΛ_h RΓ(𝒮_G(X), 𝒪)` on smooth `B`-schemes `X`.
* The concrete framed-affine complex `N(lim_{r,m} E(P^•, K^•)/(h^m, G_r))` (using the full
  normalized complex, including degrees greater than the relative dimension) and its functorial
  generator-substitution maps.
* **Theorem III.4.2.4.2** (`3lt:formal`, Independence, functoriality, and the special fibre,
  pp. 322–323):
  - derived `h`-completeness of `GΩ_X`,
  - concrete presentation independence and composition compatibility,
  - contravariant functoriality on smooth `B`-schemes,
  - special-fibre identifications `GΩ_X /ᴸ h ≃ RΓ(Cris_A(X/B), 𝒪) ≃ RΓ(X_ét, R lim_r N(𝒪_{D^•_r}))`
    for the identity embedding `X = Y`,
  - recovery of the formal `q`-de Rham complex `Masullo.ADII.Site.derivedSections` of Part I over
    `F = H = ℚ` with the multiplicative choice of generators.

All standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
etc.) are passed explicitly rather than via proposition-typed `variable` binders. Continued in
`Masullo.PartIII.Chapter4.DeformedDeRhamFiltration` (§III.4.2.4.3). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Simplicial
open Masullo.ADII.Higher
open Masullo.ADII.Scholze

/-! ### §III.4.2.4.2: `GΩ_X`, concrete complex, and Theorem III.4.2.4.2 -/

section DerivedElemCompletenessHelpers

open Pretriangulated
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A]

private theorem ddr351_smul_cone {D : Type*} [Category* D] [Preadditive D] [Linear A D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T : Triangle D) (hT : T ∈ distTriang D) (e : T.obj₁ ≅ T.obj₂) (a : A)
    (h : T.mor₁ = a • e.hom) (h' : a • T.mor₃ = 0) :
    (a * a) • 𝟙 T.obj₃ = 0 := by
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ T hT (a • 𝟙 T.obj₃) (by
    rw [Linear.smul_comp, Category.id_comp, h'])
  have h₂ : a • T.mor₂ = 0 := by
    have h₀ := comp_distTriang_mor_zero₁₂ T hT
    rw [h, Linear.smul_comp, ← Linear.comp_smul] at h₀
    exact (cancel_epi e.hom).mp (h₀.trans comp_zero.symm)
  rw [mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem ddr351_stage_complete (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℕ)
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))] :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemStage t K m)) t := by
  apply isDerivedCompleteAt_of_isNilpotent
  let a := t ^ (m + 1)
  have hT := DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 K)
  have h₁ : DerivedCategory.Q.map (a • 𝟙 K) = a • 𝟙 _ := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have h := ddr351_smul_cone (A := A) _ hT (Iso.refl _) a h₁ (by
    have h₀ := comp_distTriang_mor_zero₃₁ _ hT
    have h₃ : (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (a • 𝟙 K))).mor₁⟦(1 : ℤ)⟧' = a • 𝟙 _ := by
      refine (congrArg (fun f ↦ f⟦(1 : ℤ)⟧') h₁).trans ?_
      rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
      rfl
    rw [h₃, Linear.comp_smul, Category.comp_id] at h₀
    exact h₀)
  refine ⟨(m + 1) + (m + 1), End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom, pow_add]
  exact h

private theorem ddr351_isZero_cocone {X : CochainComplex (ModuleCat.{u} A) ℤ} (f : X ⟶ X)
    (hf : QuasiIso f) : IsZero (DerivedCategory.Q.obj (CochainComplex.mappingCocone f)) :=
  (Triangle.isZero₁_iff_isIso₂ _ (DerivedCategory.mappingCocone_triangle_distinguished f)).2
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf)

open CountableMilnorTower in
/-- A compatible family of short exact sequences from a constant tower to a tower whose
Milnor operator is a quasi-isomorphism makes the augmentation a quasi-isomorphism. -/
private theorem ddr351_quasiIso_lift {K Y : CochainComplex (ModuleCat.{u} A) ℤ}
    {X : ℕ → CochainComplex (ModuleCat.{u} A) ℤ}
    (s : ∀ n, X (n + 1) ⟶ X n) (a : ∀ n, K ⟶ X n) (b : ∀ n, X n ⟶ Y) (v : Y ⟶ Y)
    (ha : ∀ n, a (n + 1) ≫ s n = a n) (hb : ∀ n, s n ≫ b n = b (n + 1) ≫ v)
    (w : ∀ n, a n ≫ b n = 0) (hS : ∀ n, (ShortComplex.mk (a n) (b n) (w n)).ShortExact)
    (hv : QuasiIso (Pi.lift fun n : ℕ ↦
      Pi.π (fun _ : ℕ ↦ Y) n - Pi.π (fun _ : ℕ ↦ Y) (n + 1) ≫ v))
    (d : (∏ᶜ X) ⟶ (∏ᶜ X)) (hd : ∀ n, d ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ s n)
    (h : CochainComplex.HomComplex.δ (-1) 0 0 +
      CochainComplex.HomComplex.Cochain.ofHom (Pi.lift a ≫ d) = 0) :
    QuasiIso (CochainComplex.mappingCocone.lift d (Pi.lift a) 0 h) := by
  let F : Tower.{u, u} (A := A) := Functor.ofOpSequence s
  let C : Tower.{u, u} (A := A) := (Functor.const ℕᵒᵖ).obj K
  let G : Tower.{u, u} (A := A) := Functor.ofOpSequence (X := fun _ : ℕ ↦ Y) fun _ ↦ v
  have hF (n : ℕ) : F.map (homOfLE (Nat.le_succ n)).op = s n :=
    Functor.ofOpSequence_map_homOfLE_succ s n
  have hG (n : ℕ) : G.map (homOfLE (Nat.le_succ n)).op = v :=
    Functor.ofOpSequence_map_homOfLE_succ (X := fun _ : ℕ ↦ Y) (fun _ ↦ v) n
  let α : C ⟶ F := NatTrans.ofOpSequence a fun n ↦ by
    rw [hF]; exact (Category.id_comp _).trans (ha n).symm
  let β : F ⟶ G := NatTrans.ofOpSequence b fun n ↦ by rw [hF, hG]; exact hb n
  have hαβ : α ≫ β = 0 := NatTrans.ext (funext fun n ↦ w n.unop)
  let T := ShortComplex.mk α β hαβ
  have hT : T.ShortExact := by
    have hpt (n : ℕᵒᵖ) : (T.map ((evaluation ℕᵒᵖ _).obj n)).ShortExact := hS n.unop
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [T.exact_iff_isZero_homology]
      exact Functor.isZero _ fun n ↦ ((T.map ((evaluation ℕᵒᵖ _).obj n)).exact_iff_isZero_homology.mp
        (hpt n).exact).of_iso (T.mapHomologyIso ((evaluation ℕᵒᵖ _).obj n)).symm
    · have (n : ℕᵒᵖ) : Mono (α.app n) := (hpt n).mono_f
      exact NatTrans.mono_of_mono_app α
    · have (n : ℕᵒᵖ) : Epi (β.app n) := (hpt n).epi_g
      exact NatTrans.epi_of_epi_app β
  have hdF : d = oneMinusShift F := by
    apply Pi.hom_ext
    intro n
    exact (hd n).trans ((congrArg (fun z : X (n + 1) ⟶ X n ↦ Pi.π X n - Pi.π X (n + 1) ≫ z) (hF n)).symm.trans
      (oneMinusShift_π F n).symm)
  subst hdF
  have hM := countableMilnorFunctor_map_shortExact T hT
  have hvG : oneMinusShift G = Pi.lift fun n : ℕ ↦
      Pi.π (fun _ : ℕ ↦ Y) n - Pi.π (fun _ : ℕ ↦ Y) (n + 1) ≫ v := by
    apply Pi.hom_ext
    intro n
    exact (oneMinusShift_π G n).trans ((congrArg (fun z : Y ⟶ Y ↦ Pi.π (fun _ : ℕ ↦ Y) n -
      Pi.π (fun _ : ℕ ↦ Y) (n + 1) ≫ z) (hG n)).trans
        (Pi.lift_comp_π (fun n : ℕ ↦ Pi.π (fun _ : ℕ ↦ Y) n -
          Pi.π (fun _ : ℕ ↦ Y) (n + 1) ≫ v) n).symm)
  have hZ : IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj G)) :=
    ddr351_isZero_cocone (oneMinusShift G) (hvG ▸ hv)
  have hα : QuasiIso (countableMilnorFunctor.map α) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hM)).1 hZ
  have (n : ℕ) : Epi (C.map (homOfLE (Nat.le_succ n)).op) := inferInstanceAs (Epi (𝟙 K))
  have hc := quasiIso_augmentationMap_ofCone (constCone ℕᵒᵖ K) (isLimitConstCone ℕᵒᵖ K)
  let e : TowerAugmentation F := ⟨K, a, fun n ↦ by rw [hF]; exact ha n⟩
  have he := TowerAugmentation.augmentationMap_naturality
    (TowerAugmentation.ofCone (constCone ℕᵒᵖ K)) e (𝟙 K) α
    (fun n ↦ (Category.id_comp _).trans (Category.id_comp _).symm)
  have he' : TowerAugmentation.augmentationMap e =
      TowerAugmentation.augmentationMap (TowerAugmentation.ofCone (constCone ℕᵒᵖ K)) ≫
        countableMilnorFunctor.map α := (Category.id_comp _).symm.trans he
  have hq : QuasiIso (TowerAugmentation.augmentationMap e) := by
    rw [he']
    exact quasiIso_comp _ _ (hφ := hc) (hφ' := hα)
  exact hq

private theorem ddr351_complete_of_iso [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]
    {X Y : DerivedCategory (ModuleCat.{u} A)} (e : X ≅ Y) (t : A)
    (hX : IsDerivedCompleteAt X t) : IsDerivedCompleteAt Y t := by
  rw [isDerivedCompleteAt_iff_isIso] at hX ⊢
  have h := oneSubSmulShift_naturality t e.hom
  have : IsIso (Limits.Pi.map fun _ : ℕ ↦ e.hom) := Limits.Pi.map_isIso _
  have h' : IsIso (Limits.Pi.map (fun _ : ℕ ↦ e.hom) ≫ oneSubSmulShift Y t) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (Limits.Pi.map fun _ : ℕ ↦ e.hom) _

private theorem ddr351_completion_complete (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]
    [PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{u} A))] :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemCompletion t K)) t := by
  have hP : IsDerivedCompleteAt (DerivedCategory.Q.obj (∏ᶜ derivedElemStage t K)) t :=
    ddr351_complete_of_iso (PreservesProduct.iso DerivedCategory.Q (derivedElemStage t K)).symm t
      (isDerivedCompleteAt_pi fun n ↦ ddr351_stage_complete t K n)
  exact isDerivedCompleteAt_of_distTriang
    (DerivedCategory.mappingCocone_triangle_distinguished (derivedElemOneMinusShift t K)) hP hP

private theorem ddr351_shift_quasiIso (t : A) (L : CochainComplex (ModuleCat.{u} A) ℤ)
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]
    [PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{u} A))]
    (hL : IsDerivedCompleteAt (DerivedCategory.Q.obj L) t) :
    QuasiIso (oneSubSmulShift (L⟦(1 : ℤ)⟧) t) := by
  have h₁ : IsDerivedCompleteAt (DerivedCategory.Q.obj (L⟦(1 : ℤ)⟧)) t :=
    ddr351_complete_of_iso ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app L).symm t
      (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) _ t hL)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  rw [isDerivedCompleteAt_iff_isIso] at h₁
  have he : piComparison DerivedCategory.Q (fun _ : ℕ ↦ L⟦(1 : ℤ)⟧) ≫ oneSubSmulShift _ t =
      DerivedCategory.Q.map (oneSubSmulShift (L⟦(1 : ℤ)⟧) t) ≫ piComparison DerivedCategory.Q _ := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Category.assoc, oneSubSmulShift_π, piComparison_comp_π, ← Functor.map_comp,
      oneSubSmulShift_π, Functor.map_sub, Functor.Linear.map_smul, Preadditive.comp_sub,
      Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  have h₂ : IsIso (DerivedCategory.Q.map (oneSubSmulShift (L⟦(1 : ℤ)⟧) t) ≫
      piComparison DerivedCategory.Q fun _ : ℕ ↦ L⟦(1 : ℤ)⟧) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (piComparison DerivedCategory.Q fun _ : ℕ ↦ L⟦(1 : ℤ)⟧)

/-- A complex on which the telescope of `t` is invertible is derived `t`-complete. -/
private theorem ddr351_complete_of_telescope (t : A) (L : CochainComplex (ModuleCat.{u} A) ℤ)
    (hL : QuasiIso (oneSubSmulShift (L⟦(1 : ℤ)⟧) t)) : IsDerivedElemComplete t L := by
  obtain ⟨h, hh⟩ := derivedElemCompletionMap_lift t L
  rw [IsDerivedElemComplete, DerivedCategory.isIso_Q_map_iff_quasiIso, hh]
  refine ddr351_quasiIso_lift (derivedElemStep t L) _
    (fun n ↦ (CochainComplex.mappingCone.triangle ((t ^ (n + 1)) • 𝟙 L)).mor₃) (t • 𝟙 _) ?_ ?_
    (fun n ↦ (CochainComplex.mappingCone.triangleRotateShortComplex ((t ^ (n + 1)) • 𝟙 L)).zero)
    (fun n ↦ ?_) hL _ (derivedElemOneMinusShift_π t L) h
  · intro n
    rw [derivedElemStep_def]
    exact (CochainComplex.mappingCone.inr_desc _ _ _ _).trans (Category.id_comp _)
  · intro n
    have hs : (t • 𝟙 L)⟦(1 : ℤ)⟧' = t • 𝟙 (L⟦(1 : ℤ)⟧) := by
      rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rw [derivedElemStep_def, ← hs]
    exact (CochainComplex.mappingCone.triangleMap _ _ _ _ (by
      simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1)])).comm₃.symm
  · exact HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
      (CochainComplex.mappingCone.triangleRotateShortComplexSplitting _ i).shortExact

private theorem ddr351_derivedElemCompletion_complete (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsDerivedElemComplete t (derivedElemCompletion t K) := by
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  exact ddr351_complete_of_telescope t _ (ddr351_shift_quasiIso t _ (ddr351_completion_complete t K))

end DerivedElemCompletenessHelpers
section DeformedDeRham

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "memH" => presentationMap_ker_mem_h (H := H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Cochain-level integral deformed de Rham
complex `GΩ_X = LΛ_h RΓ(𝒮_G(X), 𝒪)` obtained by applying derived `h`-adic completion to the
derived global sections complex of the structure sheaf on `𝒮_G(X)`. -/
def deformedDeRhamComplex (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ :=
  derivedElemCompletion (ULift.up (PowerSeries.X : S))
    (deformationSiteSheafComplex M X (deformationStructureSheaf M X))

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. The integral deformed de Rham object
`GΩ_X ∈ D(ULift S)`. -/
def deformedDeRham (X : (smoothBSchemes H).FullSubcategory) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} S)) :=
  DerivedCategory.Q.obj (deformedDeRhamComplex M X)

section ConcreteDeformedHelpers

private def concreteDegKer {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) : Ideal P[Fin (a.len + 1) × U] :=
  RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val)

private def concreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) : Type :=
  (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit

private instance instCommRingConcreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) : CommRing (concreteDegRing M U a) :=
  inferInstanceAs (CommRing (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit)

private instance instAlgebraSConcreteDegRing {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) : Algebra S (concreteDegRing M U a) :=
  letI : Algebra S (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit :=
    ((diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).of.comp
      (algebraMap S (adamsEnvelope M (concreteDegKer (H := H) U a)))).toAlgebra
  inferInstanceAs (Algebra S (diagonalMixedSystem M (concreteDegKer (H := H) U a) (memH _)).limit)

section EnvelopeSubstitution

private theorem rename_primeDenoms_le {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) :
    primeDenoms M v ι ≤ (primeDenoms M v κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.rename φ (MvPolynomial.C (M.divisionFactor v (j + 1))) ∈
    primeDenoms M v κ
  rw [MvPolynomial.rename_C]
  exact Submonoid.subset_closure ⟨j, rfl⟩

private theorem rename_allDenoms_le {ι κ : Type} (φ : ι → κ) :
    allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom := by
  apply iSup_le
  intro v p hp
  exact le_iSup (fun u ↦ primeDenoms M u κ) v (rename_primeDenoms_le M φ v hp)

private theorem rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    MvPolynomial.rename φ (polyFrobenius M v ι p) =
      polyFrobenius M v κ (MvPolynomial.rename φ p) := by
  have he : (MvPolynomial.rename φ).toRingHom.comp (polyFrobenius M v ι) =
      (polyFrobenius M v κ).comp (MvPolynomial.rename φ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow, MvPolynomial.rename_X]
  exact DFunLike.congr_fun he p

private def primeRename {ι κ : Type} (φ : ι → κ) (v : HeightOneSpectrum (𝓞 F)) :
    Localization (primeDenoms M v ι) →+* Localization (primeDenoms M v κ) :=
  IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_primeDenoms_le M φ v)

private theorem primeRename_divided {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    primeRename M φ v (dividedFrobenius M v ι z) =
      dividedFrobenius M v κ (primeRename M φ v z) := by
  have hf : (primeRename M φ v).comp (locFrobenius M v ι) =
      (locFrobenius M v κ).comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, primeRename, locFrobenius, IsLocalization.map_eq,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_polyFrobenius]
  have hπ : primeRename M φ v (algebraMap (𝓞 H) _ (c.pi v)) =
      algebraMap (𝓞 H) _ (c.pi v) := by
    change primeRename M φ v (algebraMap P[ι] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))) =
      algebraMap P[κ] _ (MvPolynomial.C (PowerSeries.C (c.pi v)))
    simp only [primeRename, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C]
  apply (existsUnique_dividedFrobenius M v κ (primeRename M φ v z)).unique _
    (existsUnique_dividedFrobenius M v κ _).exists.choose_spec
  have hz := congrArg (primeRename M φ v) (existsUnique_dividedFrobenius M v ι z).exists.choose_spec
  rw [map_mul, hπ, map_sub, map_pow, ← RingHom.comp_apply, hf, RingHom.comp_apply] at hz
  exact hz

private theorem primeRename_fraction {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : P[ι]) :
    primeRename M φ v (primeFraction M v p) = primeFraction M v (MvPolynomial.rename φ p) := by
  rw [primeRename, primeFraction, primeFraction, Localization.mk_eq_mk'_apply,
    Localization.mk_eq_mk'_apply, IsLocalization.map_mk']
  congr 1
  · exact rename_polyFrobenius M φ v p
  · exact Subtype.ext (MvPolynomial.rename_C φ _)

private theorem primeRename_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (v : HeightOneSpectrum (𝓞 F))
    {z : Localization (primeDenoms M v ι)} (hz : z ∈ primeEnvelope M v K) :
    primeRename M φ v z ∈ primeEnvelope M v L := by
  rw [primeEnvelope, Algebra.mem_sInf] at hz ⊢
  rintro E ⟨hfrac, hdiv⟩
  let T : Subalgebra P[ι] (Localization (primeDenoms M v ι)) :=
    { E.toSubsemiring.comap (primeRename M φ v) with
      algebraMap_mem' := fun p ↦ by
        change primeRename M φ v (algebraMap P[ι] _ p) ∈ E
        rw [primeRename, IsLocalization.map_eq]
        exact E.algebraMap_mem _ }
  apply hz T
  constructor
  · intro p hp
    change primeRename M φ v (primeFraction M v p) ∈ E
    rw [primeRename_fraction]
    exact hfrac _ (Ideal.map_le_iff_le_comap.mp hKL hp)
  · intro y hy
    change primeRename M φ v (dividedFrobenius M v ι y) ∈ E
    rw [primeRename_divided]
    exact hdiv _ hy

private theorem rename_includePrimeLoc {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (z : Localization (primeDenoms M v ι)) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) =
      includePrimeLoc M v κ (primeRename M φ v z) := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  have he : f.comp (includePrimeLoc M v ι).toRingHom =
      (includePrimeLoc M v κ).toRingHom.comp (primeRename M φ v) := by
    apply IsLocalization.ringHom_ext (primeDenoms M v ι)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, f, primeRename, IsLocalization.map_eq]
  exact DFunLike.congr_fun he z

private theorem rename_adamsEnvelope_mem {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (x : adamsEnvelope M K) :
    IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) x.val ∈ adamsEnvelope M L := by
  let f : Localization (allDenoms M ι) →+* Localization (allDenoms M κ) :=
    IsLocalization.map _ (MvPolynomial.rename φ).toRingHom (rename_allDenoms_le M φ)
  let T : Subalgebra P[ι] (Localization (allDenoms M ι)) :=
    { (adamsEnvelope M L).toSubsemiring.comap f with
      algebraMap_mem' := fun p ↦ by
        change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
          (rename_allDenoms_le M φ) (algebraMap P[ι] (Localization (allDenoms M ι)) p) ∈
            adamsEnvelope M L
        rw [IsLocalization.map_eq]
        exact (adamsEnvelope M L).algebraMap_mem _ }
  have hle : adamsEnvelope M K ≤ T := by
    rw [adamsEnvelope]
    apply Algebra.adjoin_le
    intro y hy
    obtain ⟨v, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ) (includePrimeLoc M v ι z) ∈ adamsEnvelope M L
    rw [rename_includePrimeLoc]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨v, _, primeRename_mem M φ hKL v hz, rfl⟩)
  exact hle x.property

private theorem adamsEnvelopeMap_commutes {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (s : S) :
    (⟨IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
        (rename_allDenoms_le M φ) (algebraMap S (adamsEnvelope M K) s).val,
      rename_adamsEnvelope_mem M φ hKL _⟩ : adamsEnvelope M L) =
      algebraMap S (adamsEnvelope M L) s := by
  apply Subtype.ext
  change IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom
      (rename_allDenoms_le M φ)
      (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C s)) =
    algebraMap P[κ] (Localization (allDenoms M κ)) (MvPolynomial.C s)
  rw [IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]

private def adamsEnvelopeMap {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]} {L : Ideal P[κ]}
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) :
    adamsEnvelope M K →ₐ[S] adamsEnvelope M L where
  toFun x := ⟨_, rename_adamsEnvelope_mem M φ hKL x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' s := adamsEnvelopeMap_commutes M φ hKL s

private theorem adamsEnvelopeMap_algebraMap {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (p : P[ι]) :
    adamsEnvelopeMap M φ hKL (algebraMap P[ι] (adamsEnvelope M K) p) =
      algebraMap P[κ] (adamsEnvelope M L) (MvPolynomial.rename φ p) := by
  apply Subtype.ext
  exact IsLocalization.map_eq _ p

-- The order map is specified on polynomials. In the rational quotient all
-- denominators are units, so this already determines it on the envelope.

private theorem divisionFactor_constantCoeff_ne_zero (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem allDenoms_units_of_nilpotent_h {ι A : Type} [CommRing A]
    (f : P[ι] →+* A) (hh : IsNilpotent (f (MvPolynomial.C PowerSeries.X)))
    (hc : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (f (MvPolynomial.C (PowerSeries.C b))))
    (s : allDenoms M ι) : IsUnit (f s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M ι ≤ (IsUnit.submonoid A).comap f) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (f (MvPolynomial.C d))
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ d - PowerSeries.C d.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  rw [sub_eq_iff_eq_add, add_comm] at hu
  rw [hu, map_add, map_mul, map_add, map_mul]
  apply IsNilpotent.isUnit_add_left_of_commute _ (hc _ (divisionFactor_constantCoeff_ne_zero M v j))
    (Commute.all _ _)
  obtain ⟨n, hn⟩ := hh
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

private theorem allDenoms_units_mod_pow {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (s : allDenoms M ι) :
    IsUnit ((Algebra.TensorProduct.includeLeft :
        (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H).toRingHom.comp
      (Ideal.Quotient.mk (K ^ r)) s.val) := by
  let A := TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H
  let l : (P[ι] ⧸ K ^ r) →ₐ[𝓞 H] A := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (K ^ r))
  apply allDenoms_units_of_nilpotent_h M f _ _ s
  · refine ⟨r, ?_⟩
    rw [← map_pow]
    change l (Ideal.Quotient.mk (K ^ r) (MvPolynomial.C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hh r), map_zero]
  · intro b hb
    have he : f (MvPolynomial.C (PowerSeries.C b)) = t (algebraMap (𝓞 H) H b) :=
      (l.commutes b).trans (t.commutes b).symm
    rw [he]
    have hb' : algebraMap (𝓞 H) H b ≠ 0 := fun h ↦
      hb ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hb').map t

private theorem orderIdeal_le_ker {ι A : Type} [CommRing A] (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (r : ℕ) (u : adamsEnvelope M K →+* A)
    (f : TensorProduct (𝓞 H) (P[ι] ⧸ K ^ r) H →+* A)
    (hf : ∀ p : P[ι], u (algebraMap _ _ p) = f (evalOrderMap M K hh r (algebraMap _ _ p))) :
    orderIdeal M K hh r ≤ RingHom.ker u := by
  intro x hx
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (allDenoms M ι) x.val
  have he : x * algebraMap P[ι] (adamsEnvelope M K) s.val = algebraMap _ _ p := Subtype.ext hs
  have hu : IsUnit (u (algebraMap _ _ s.val)) := by
    rw [hf, evalOrderMap_algebraMap]
    exact (allDenoms_units_mod_pow M K hh r s).map f
  rw [RingHom.mem_ker, ← hu.mul_left_inj, ← map_mul, he, hf, ← he, map_mul,
    (RingHom.mem_ker.mp hx : evalOrderMap M K hh r x = 0), zero_mul, map_zero, zero_mul]

private theorem adamsEnvelopeMap_order_le {ι κ : Type} (φ : ι → κ)
    {K : Ideal P[ι]} {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    orderIdeal M K hh r ≤ (orderIdeal M L hh' r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  let a := (MvPolynomial.rename (R := S) φ).restrictScalars (𝓞 H)
  have hq : K ^ r ≤ (L ^ r).comap a.toRingHom :=
    Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hKL r)
  let q := Ideal.quotientMapₐ (L ^ r) a hq
  let f := Algebra.TensorProduct.map q (AlgHom.id (𝓞 H) H)
  refine orderIdeal_le_ker M K hh r
    ((evalOrderMap M L hh' r).comp (adamsEnvelopeMap M φ hKL).toRingHom) f.toRingHom ?_
  intro p
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    adamsEnvelopeMap_algebraMap, evalOrderMap_algebraMap, evalOrderMap_algebraMap]
  rfl

private theorem adamsEnvelopeMap_hFactorial_le {ι κ : Type} (φ : ι → κ) {K : Ideal P[ι]}
    {L : Ideal P[κ]} (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L) (r : ℕ) :
    (hFactorialSystem M K hh).level r ≤
      ((hFactorialSystem M L hh').level r).comap (adamsEnvelopeMap M φ hKL).toRingHom := by
  rw [hFactorialSystem_level, hFactorialSystem_level, ← Ideal.map_le_iff_le_comap,
    hFactorialFiltration, hFactorialFiltration, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact Ideal.mul_mono le_rfl (Ideal.map_le_iff_le_comap.mpr
    (adamsEnvelopeMap_order_le M φ hh hh' hKL r))

private theorem presentationMap_rename_ker_le {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') (u : ι → R) (v : κ → R')
    (φ : ι → κ) (hφ : ∀ i, f (u i) = v (φ i)) :
    (RingHom.ker (presentationMap H u)).map (MvPolynomial.rename φ).toRingHom ≤
      RingHom.ker (presentationMap H v) := by
  have hcomp : (presentationMap H v).comp (MvPolynomial.rename φ).toRingHom =
      f.toRingHom.comp (presentationMap H u) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.C s)) =
        f (presentationMap H u (MvPolynomial.C s))
      rw [MvPolynomial.rename_C]
      simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.commutes]
    · intro i
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.X i)) =
        f (presentationMap H u (MvPolynomial.X i))
      rw [MvPolynomial.rename_X]
      simp only [presentationMap, MvPolynomial.eval₂Hom_X']
      exact (hφ i).symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ((presentationMap H v).comp (MvPolynomial.rename φ).toRingHom) a = 0
  rw [hcomp]
  change f (presentationMap H u a) = 0
  rw [show presentationMap H u a = 0 from ha, map_zero]

private theorem mixed_le {A B : Type} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (ρ : A →ₐ[S] B) (s : S) {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap ρ.toRingHom) :
    Ideal.span {algebraMap S A s} ⊔ I ≤ (Ideal.span {algebraMap S B s} ⊔ J).comap ρ.toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  exact sup_le_sup le_rfl (Ideal.map_le_iff_le_comap.mpr h)

private theorem diagonal_level_eq {ι : Type} (K : Ideal P[ι])
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (n : ℕ) :
    (diagonalMixedSystem M K hh).level n =
      Ideal.span {algebraMap S (adamsEnvelope M K) (PowerSeries.X ^ n)} ⊔
      (hFactorialSystem M K hh).level n := by
  rw [diagonalMixedSystem_level, hFactorialSystem_level]
  rfl

end EnvelopeSubstitution

private theorem exists_concreteDeformedMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {U' : Finset R'}
    (hU : ∀ u ∈ U, f u ∈ U') {a b : SimplexCategory} (θ : a ⟶ b) :
    let φ : Fin (a.len + 1) × U → Fin (b.len + 1) × U' :=
      fun p ↦ (θ.toOrderHom p.1, ⟨f p.2.val, hU p.2.val p.2.property⟩)
    let K := concreteDegKer (H := H) U a
    let L := concreteDegKer (H := H) U' b
    let A := diagonalMixedSystem M K (memH _)
    let B := diagonalMixedSystem M L (memH _)
    ∃! ψ : concreteDegRing M U a →ₐ[S] concreteDegRing M U' b,
      ∃ (ρ : adamsEnvelope M K →ₐ[S] adamsEnvelope M L)
        (hρ : ∀ n, A.level n ≤ (B.level n).comap ρ.toRingHom)
        (hd : allDenoms M _ ≤ (allDenoms M _).comap (MvPolynomial.rename φ).toRingHom),
        (∀ x : adamsEnvelope M K,
          (ρ x).val = IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val) ∧
        (∀ p : P[Fin (a.len + 1) × U],
          ρ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.rename φ p)) ∧
        ψ.toRingHom = A.map B ρ.toRingHom id monotone_id hρ := by
  intro φ K L A B
  have hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L :=
    presentationMap_rename_ker_le f (fun p : Fin (a.len + 1) × U ↦ p.2.val)
      (fun p : Fin (b.len + 1) × U' ↦ p.2.val) φ (fun _ ↦ rfl)
  let ρ := adamsEnvelopeMap M φ hKL
  have hd := rename_allDenoms_le M φ
  have hv (x : adamsEnvelope M K) : (ρ x).val =
      IsLocalization.map _ (MvPolynomial.rename φ).toRingHom hd x.val := rfl
  have hρ (n) : A.level n ≤ (B.level n).comap ρ.toRingHom := by
    dsimp only [A, B, K, L, concreteDegKer]
    rw [diagonal_level_eq, diagonal_level_eq]
    exact mixed_le ρ (PowerSeries.X ^ n) (adamsEnvelopeMap_hFactorial_le M φ (memH _) (memH _) hKL n)
  let ψ : concreteDegRing M U a →ₐ[S] concreteDegRing M U' b :=
    { __ := A.map B ρ.toRingHom id monotone_id hρ
      commutes' := fun s ↦ (Masullo.System.map_of A B ρ.toRingHom id monotone_id hρ
        (algebraMap S (adamsEnvelope M K) s)).trans (congrArg B.of (ρ.commutes s)) }
  refine ⟨ψ, ⟨ρ, hρ, hd, hv, ?_, rfl⟩, ?_⟩
  · intro p
    apply Subtype.ext
    exact (hv (algebraMap _ _ p)).trans (IsLocalization.map_eq hd p)
  · rintro ψ' ⟨ρ', hρ', hd', hv', _, hψ'⟩
    have he : ρ' = ρ := by
      apply AlgHom.ext
      intro x
      exact Subtype.ext ((hv' x).trans (hv x).symm)
    subst ρ'
    exact AlgHom.toRingHom_injective hψ'

private def concreteDeformedRingMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {U' : Finset R'}
    (hU : ∀ u ∈ U, f u ∈ U') {a b : SimplexCategory} (θ : a ⟶ b) :
    concreteDegRing M U a →ₐ[S] concreteDegRing M U' b :=
  (exists_concreteDeformedMap M f hU θ).exists.choose

section ConcreteIdentity

private theorem systemMap_id_same_level {A : Type} [CommRing A] (D : Masullo.System A)
    (f : A →+* A) (hf : ∀ x, f x = x) (h : ∀ n, D.level n ≤ (D.level n).comap f)
    (x : D.limit) : D.map D f id monotone_id h x = x := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (D.level n) f (h n) (x.val n) = x.val n
  rw [← hp, Ideal.quotientMap_mk, hf]

private theorem localizedRename_id {ι : Type} (φ : ι → ι) (hφ : φ = id)
    (hd : allDenoms M ι ≤ (allDenoms M ι).comap (MvPolynomial.rename φ).toRingHom) :
    IsLocalization.map (Localization (allDenoms M ι)) (MvPolynomial.rename φ).toRingHom hd =
      RingHom.id (Localization (allDenoms M ι)) := by
  apply IsLocalization.map_unique
  intro p
  simp only [RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hφ,
    MvPolynomial.rename_id_apply]

end ConcreteIdentity

private theorem concreteDeformedRingMap_id {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) :
    concreteDeformedRingMap M (AlgHom.id (𝓞 H) R) (fun _ hu ↦ hu) (𝟙 a) =
      AlgHom.id S (concreteDegRing M U a) := by
  obtain ⟨ρ, hρ, hd, hv, _, hm⟩ :=
    (exists_concreteDeformedMap M (AlgHom.id (𝓞 H) R) (U := U) (U' := U)
      (fun _ hu ↦ hu) (𝟙 a)).exists.choose_spec
  have hρid (x : adamsEnvelope M (concreteDegKer (H := H) U a)) : ρ x = x := by
    apply Subtype.ext
    exact (hv x).trans (RingHom.congr_fun (localizedRename_id M _ rfl hd) x.val)
  apply AlgHom.toRingHom_injective
  exact hm.trans (RingHom.ext (systemMap_id_same_level _ ρ.toRingHom hρid hρ))

section ConcreteComposition

private theorem systemMap_comp_same_level {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (D : Masullo.System A) (E : Masullo.System B) (G : Masullo.System C)
    (f : A →+* B) (g : B →+* C) (k : A →+* C) (hk : ∀ x, k x = g (f x))
    (hf : ∀ n, D.level n ≤ (E.level n).comap f)
    (hg : ∀ n, E.level n ≤ (G.level n).comap g)
    (h : ∀ n, D.level n ≤ (G.level n).comap k) (x : D.limit) :
    D.map G k id monotone_id h x =
      E.map G g id monotone_id hg (D.map E f id monotone_id hf x) := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  change Ideal.quotientMap (G.level n) k (h n) (x.val n) =
    Ideal.quotientMap (G.level n) g (hg n) (Ideal.quotientMap (E.level n) f (hf n) (x.val n))
  rw [← hp, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, hk]

private theorem localizedRename_comp_apply {ι κ μ : Type} (φ : ι → κ) (ψ : κ → μ) (χ : ι → μ)
    (hχ : χ = ψ ∘ φ)
    (hφ : allDenoms M ι ≤ (allDenoms M κ).comap (MvPolynomial.rename φ).toRingHom)
    (hψ : allDenoms M κ ≤ (allDenoms M μ).comap (MvPolynomial.rename ψ).toRingHom)
    (h : allDenoms M ι ≤ (allDenoms M μ).comap (MvPolynomial.rename χ).toRingHom)
    (x : Localization (allDenoms M ι)) :
    IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename χ).toRingHom h x =
      IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom hψ
        (IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom hφ x) := by
  apply RingHom.congr_fun
    (g := (IsLocalization.map (Localization (allDenoms M μ)) (MvPolynomial.rename ψ).toRingHom hψ).comp
      (IsLocalization.map (Localization (allDenoms M κ)) (MvPolynomial.rename φ).toRingHom hφ))
  apply IsLocalization.ringHom_ext (allDenoms M ι)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, hχ, MvPolynomial.rename_rename]

end ConcreteComposition

private theorem concreteDeformedRingMap_comp {R₁ R₂ R₃ : Type} [CommRing R₁] [Algebra (𝓞 H) R₁]
    [CommRing R₂] [Algebra (𝓞 H) R₂] [CommRing R₃] [Algebra (𝓞 H) R₃]
    (f : R₁ →ₐ[𝓞 H] R₂) (g : R₂ →ₐ[𝓞 H] R₃) {U₁ : Finset R₁} {U₂ : Finset R₂} {U₃ : Finset R₃}
    (hU₁ : ∀ u ∈ U₁, f u ∈ U₂) (hU₂ : ∀ u ∈ U₂, g u ∈ U₃)
    {a b c : SimplexCategory} (θ₁ : a ⟶ b) (θ₂ : b ⟶ c) :
    concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂) =
      (concreteDeformedRingMap M g hU₂ θ₂).comp (concreteDeformedRingMap M f hU₁ θ₁) := by
  let φ : Fin (a.len + 1) × U₁ → Fin (b.len + 1) × U₂ :=
    fun p ↦ (θ₁.toOrderHom p.1, ⟨f p.2.val, hU₁ _ p.2.property⟩)
  let ψ : Fin (b.len + 1) × U₂ → Fin (c.len + 1) × U₃ :=
    fun p ↦ (θ₂.toOrderHom p.1, ⟨g p.2.val, hU₂ _ p.2.property⟩)
  let χ : Fin (a.len + 1) × U₁ → Fin (c.len + 1) × U₃ :=
    fun p ↦ ((θ₁ ≫ θ₂).toOrderHom p.1, ⟨g (f p.2.val), hU₂ _ (hU₁ _ p.2.property)⟩)
  obtain ⟨ρ₁, hρ₁, hφ, hv₁, _, hm₁⟩ := (exists_concreteDeformedMap M f hU₁ θ₁).exists.choose_spec
  obtain ⟨ρ₂, hρ₂, hψ, hv₂, _, hm₂⟩ := (exists_concreteDeformedMap M g hU₂ θ₂).exists.choose_spec
  obtain ⟨ρ, hρ, hχ, hv, _, hm⟩ :=
    (exists_concreteDeformedMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).exists.choose_spec
  have hcomp (x : adamsEnvelope M (concreteDegKer (H := H) U₁ a)) : ρ x = ρ₂ (ρ₁ x) := by
    apply Subtype.ext
    rw [hv, hv₂, hv₁]
    exact localizedRename_comp_apply M φ ψ χ rfl hφ hψ hχ x.val
  apply AlgHom.toRingHom_injective
  change (concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).toRingHom =
    (concreteDeformedRingMap M g hU₂ θ₂).toRingHom.comp (concreteDeformedRingMap M f hU₁ θ₁).toRingHom
  rw [show (concreteDeformedRingMap M f hU₁ θ₁).toRingHom = _ from hm₁,
    show (concreteDeformedRingMap M g hU₂ θ₂).toRingHom = _ from hm₂,
    show (concreteDeformedRingMap M (g.comp f) (fun u hu ↦ hU₂ _ (hU₁ u hu)) (θ₁ ≫ θ₂)).toRingHom =
      _ from hm]
  exact RingHom.ext (systemMap_comp_same_level _ _ _ _ _ _ hcomp hρ₁ hρ₂ hρ)

end ConcreteDeformedHelpers

/-- Paper: Complete III.4.2.4.2, p. 322. The concrete cosimplicial ring of
mixed-completed chart sections, with multiplication and unit inherited from the chart rings. -/
def concreteDeformedRings {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    SimplexCategory ⥤ CommAlgCat.{0} S where
  obj a := CommAlgCat.of S (concreteDegRing M U a)
  map θ := CommAlgCat.ofHom (concreteDeformedRingMap M (AlgHom.id (𝓞 H) R) (fun _ hu ↦ hu) θ)
  map_id a := by
    ext x
    exact AlgHom.congr_fun (concreteDeformedRingMap_id M U a) x
  map_comp θ₁ θ₂ := by
    ext x
    exact AlgHom.congr_fun
      (concreteDeformedRingMap_comp M (AlgHom.id (𝓞 H) R) (AlgHom.id (𝓞 H) R)
        (fun _ hu ↦ hu) (fun _ hu ↦ hu) θ₁ θ₂) x

/-- Paper: Complete III.4.2.4.2, p. 322. The underlying cosimplicial module of the
mixed-completed chart rings. -/
def concreteDeformedCosimplicial {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CosimplicialObject (ModuleCat.{0} S) :=
  (RelativeAlgebra.modules S).obj (concreteDeformedRings M U)

/-- Paper: Complete III.4.2.4.2, p. 322. The full normalized cochain complex of the
mixed-completed chart rings. -/
def concreteDeformedComplex {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CochainComplex (ModuleCat.{0} S) ℕ :=
  (RelativeAlgebra.cochains S).obj (concreteDeformedRings M U)

private theorem concreteDeformedRingsMap_naturality {R R' : Type}
    [CommRing R] [Algebra (𝓞 H) R] [CommRing R'] [Algebra (𝓞 H) R']
    (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'} (h : ∀ x ∈ U, f x ∈ V)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    (concreteDeformedRings M U).map θ ≫ CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 b)) =
      CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 a)) ≫
        (concreteDeformedRings M V).map θ := by
  have hb := concreteDeformedRingMap_comp M (AlgHom.id (𝓞 H) R) f
    (fun _ hx ↦ hx) h θ (𝟙 b)
  have ha := concreteDeformedRingMap_comp M f (AlgHom.id (𝓞 H) R')
    h (fun _ hx ↦ hx) (𝟙 a) θ
  rw [Category.comp_id] at hb
  rw [Category.id_comp] at ha
  ext x
  exact AlgHom.congr_fun (hb.symm.trans ha) x

/-- Paper: Complete III.4.2.4.2, p. 322. Substitution of generators at every vertex
defines a natural transformation of the cosimplicial rings. -/
def concreteDeformedRingsMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (h : ∀ x ∈ U, f x ∈ V) : concreteDeformedRings M U ⟶ concreteDeformedRings M V where
  app a := CommAlgCat.ofHom (concreteDeformedRingMap M f h (𝟙 a))
  naturality _ _ θ := concreteDeformedRingsMap_naturality M f h θ

/-- Paper: Complete III.4.2.4.2, p. 322. The map on normalized cochains induced
by generator substitution on the cosimplicial rings. -/
def concreteDeformedComplexMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (h : ∀ x ∈ U, f x ∈ V) : concreteDeformedComplex M U ⟶ concreteDeformedComplex M V :=
  (RelativeAlgebra.cochains S).map (concreteDeformedRingsMap M f h)

/-- Paper: Complete III.4.2.4.2, pp. 322–323. A finite generating presentation of a
smooth affine scheme. -/
structure DeformedPresentation where
  ring : (smoothBAlgebras H).FullSubcategory
  generators : Finset ring.obj
  generates : Algebra.adjoin (𝓞 H) (generators : Set ring.obj) = ⊤

/-- A map of the algebras preserving their indicated generators. -/
@[ext] structure DeformedPresentationHom (A B : DeformedPresentation (H := H)) where
  hom : A.ring ⟶ B.ring
  mapsGenerators : ∀ x ∈ A.generators, hom.hom.hom x ∈ B.generators

instance instCategoryDeformedPresentation : Category (DeformedPresentation (H := H)) where
  Hom := DeformedPresentationHom
  id A := ⟨𝟙 A.ring, fun _ h ↦ h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x hx ↦ g.mapsGenerators _ (f.mapsGenerators x hx)⟩
  id_comp f := DeformedPresentationHom.ext (Category.id_comp f.hom)
  comp_id f := DeformedPresentationHom.ext (Category.comp_id f.hom)
  assoc f g h := DeformedPresentationHom.ext (Category.assoc f.hom g.hom h.hom)

/-- Forgetting the chosen generators. -/
@[expose] def deformedPresentationRing : DeformedPresentation (H := H) ⥤ (smoothBAlgebras H).FullSubcategory where
  obj A := A.ring
  map f := f.hom

/-- The spectrum on smooth algebras, retaining smoothness of the structural morphism. -/
def smoothSpecB : (smoothBAlgebras H).FullSubcategory ⥤ (smoothBSchemes H).FullSubcategoryᵒᵖ :=
  (ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)).rightOp

private theorem concreteDeformedRingsMap_id (A : DeformedPresentation (H := H)) :
    concreteDeformedRingsMap M (AlgHom.id (𝓞 H) A.ring.obj) (U := A.generators)
      (V := A.generators) (fun _ hx ↦ hx) = 𝟙 (concreteDeformedRings M A.generators) := by
  apply NatTrans.ext
  funext a
  exact congrArg CommAlgCat.ofHom (concreteDeformedRingMap_id M A.generators a)

private theorem concreteDeformedRingsMap_comp_presentations
    {A B C : DeformedPresentation (H := H)} (f : A ⟶ B) (g : B ⟶ C) :
    concreteDeformedRingsMap M (f ≫ g).hom.hom.hom (f ≫ g).mapsGenerators =
      concreteDeformedRingsMap M f.hom.hom.hom f.mapsGenerators ≫
        concreteDeformedRingsMap M g.hom.hom.hom g.mapsGenerators := by
  apply NatTrans.ext
  funext a
  have h := concreteDeformedRingMap_comp M f.hom.hom.hom g.hom.hom.hom
    f.mapsGenerators g.mapsGenerators (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  exact congrArg CommAlgCat.ofHom h

/-- Paper: Complete III.4.2.4.2, p. 323. The diagram of rings on all affine
presentations, with the actual maps of the Adams fractions. -/
def deformedPresentationRings :
    DeformedPresentation (H := H) ⥤ (SimplexCategory ⥤ CommAlgCat.{0} S) where
  obj A := concreteDeformedRings M A.generators
  map f := concreteDeformedRingsMap M f.hom.hom.hom f.mapsGenerators
  map_id A := concreteDeformedRingsMap_id M A
  map_comp f g := concreteDeformedRingsMap_comp_presentations M f g

/-- Paper: Complete III.4.2.4.2, pp. 322–323. The commutative ℐ-chain algebra on each
presentation, with operations induced by the cosimplicial chart rings. -/
@[expose] def deformedPresentationAlgebra :
    DeformedPresentation (H := H) ⥤ ChainAlgebra (CommRingCat.of S) :=
  deformedPresentationRings M ⋙ RelativeAlgebra.functor S

/-- Paper: Complete Theorem III.4.2.4.2 (derived `h`-completeness), p. 322. For any smooth
`B`-scheme `X`, the complex `GΩ_X` is derived `h`-complete. -/
theorem deformedDeRham_complete (X : (smoothBSchemes H).FullSubcategory) :
    IsDerivedElemComplete (ULift.up (PowerSeries.X : S)) (deformedDeRhamComplex M X) :=
  ddr351_derivedElemCompletion_complete _ _

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. The canonical map from the
presentation algebra to the full normalized affine cochain complex is a quasi-isomorphism. -/
theorem deformedDeRham_concrete_comparison (A : DeformedPresentation (H := H)) :
    QuasiIso ((RelativeAlgebra.κ S).app ((deformedPresentationRings M).obj A)) :=
  RelativeAlgebra.quasiIso_κ_app S ((deformedPresentationRings M).obj A)

/-- Paper: Complete III.4.2.4.2, p. 323. The étale topology on smooth `B`-schemes.
It is induced by the big étale topology on schemes. -/
def smoothBEtaleTopology (H : Type) [Field H] [NumberField H] :
    GrothendieckTopology (smoothBSchemes H).FullSubcategory :=
  ((smoothBSchemes H).ι ⋙ Over.forget (specB H)).inducedTopology Scheme.etaleTopology

private theorem smoothBEtaleChart_smooth (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) : (smoothBSchemes H) (Over.mk (U.hom ≫ X.obj.hom)) := by
  have : Smooth X.obj.hom := X.property
  have : Etale U.hom := U.prop
  exact (inferInstance : Smooth (U.hom ≫ X.obj.hom))

/-- The functor taking an étale scheme over `X` to its structural map over `B`. -/
def smoothBEtaleChart (X : (smoothBSchemes H).FullSubcategory) :
    X.obj.left.Etale ⥤ (smoothBSchemes H).FullSubcategory :=
  ObjectProperty.lift _ (MorphismProperty.Over.forget _ _ _ ⋙ Over.map X.obj.hom)
    (smoothBEtaleChart_smooth X)

section SmoothBEtaleContinuity

private theorem smallTopology_eq_comap (P : MorphismProperty Scheme.{0})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (Y : Scheme.{0}) :
    Y.smallGrothendieckTopology (Q := P) P =
      ((Scheme.precoverage P).comap
        (MorphismProperty.Over.forget P ⊤ Y ⋙ Over.forget Y)).toGrothendieck :=
  (MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
    (P := P) («S» := Y) (Scheme.precoverage P) (by intro X R h; exact h.2)).symm

-- Only pullbacks along covering arrows are required on the intermediate category.
private theorem chart_continuous_of_pullbacks (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasPullbacks C] (T : C ⥤ D) (V : D ⥤ Scheme.{0})
    [PreservesLimitsOfShape WalkingCospan T]
    (hp : ∀ {X Y Z : D} (f : X ⟶ Z) (g : Y ⟶ Z), P (V.map f) →
      HasPullback f g ∧ PreservesLimit (cospan f g) V) :
    T.IsContinuous ((Scheme.precoverage P).comap (T ⋙ V)).toGrothendieck
      (V.inducedTopology (Scheme.grothendieckTopology P)) := by
  let J := (Scheme.precoverage P).comap V
  have prop {X Y : D} {R : Presieve Y} (hR : R ∈ J Y) {f : X ⟶ Y} (hf : R f) :
      P (V.map f) := by
    have h : R.map V ∈ Scheme.precoverage P (V.obj Y) := hR
    exact h.2 (R.map_map hf)
  have : J.HasPullbacks := by
    refine ⟨fun g hR ↦ ⟨fun hf ↦ (hp _ g (prop hR hf)).1⟩⟩
  have : J.PullbacksPreservedBy V := by
    refine ⟨?_⟩
    intro X R hR
    refine ⟨?_⟩
    intro Y Z f g hf _
    exact (hp f g (prop hR hf)).2
  have : J.IsStableUnderBaseChange := by
    refine ⟨?_⟩
    intro ι X Y f hf Z g W p q h
    have hP (i : ι) : P (V.map (f i)) := prop hf ⟨i⟩
    simp only [J, Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hf ⊢
    refine Precoverage.mem_coverings_of_isPullback _ hf (V.map g) _ (fun i ↦ V.map (q i)) ?_
    intro i
    have := (hp (f i) g (hP i)).2
    exact (V.map_isPullback (h i).flip).flip
  have hle : J.toGrothendieck ≤ V.inducedTopology (Scheme.grothendieckTopology P) :=
    Functor.le_inducedTopology_iff.mpr
      (V.isContinuous_toGrothendieck_of_pullbacksPreservedBy J (Scheme.precoverage P) le_rfl)
  rw [Precoverage.comap_comp]
  have := T.isContinuous_toGrothendieck_of_pullbacksPreservedBy (J.comap T) J le_rfl
  refine ⟨fun G ↦ T.op_comp_isSheaf_of_isSheaf_type (J.comap T).toGrothendieck
    (K := J.toGrothendieck) ?_⟩
  exact Presieve.isSheaf_of_le _ hle ((isSheaf_iff_isSheaf_of_type _ _).mp G.property)

local notation "forgetB" => ObjectProperty.ι (smoothBSchemes H) ⋙ Over.forget (specB H)

private theorem smoothBEtale_pullback {U V W : (smoothBSchemes H).FullSubcategory}
    (f : U ⟶ W) (g : V ⟶ W) (hf : Etale ((forgetB).map f)) :
    HasPullback f g ∧ PreservesLimit (cospan f g) forgetB := by
  let f' := (forgetB).map f
  let g' := (forgetB).map g
  let p := pullback.fst f' g'
  let q := pullback.snd f' g'
  have hp : p ≫ U.obj.hom = q ≫ V.obj.hom := by
    rw [← Over.w f.hom, ← Over.w g.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ W.obj.hom) (pullback.condition (f := f') (g := g'))
  have : Etale f' := hf
  have hq : Smooth q := by
    have : Etale (pullback.snd f' g') := inferInstance
    exact (inferInstance : Smooth (pullback.snd f' g'))
  let Q : (smoothBSchemes H).FullSubcategory :=
    ⟨Over.mk (q ≫ V.obj.hom), MorphismProperty.comp_mem (@Smooth) _ _ hq V.property⟩
  let l : Q ⟶ U := ObjectProperty.homMk (Over.homMk p hp)
  let r : Q ⟶ V := ObjectProperty.homMk (Over.homMk q rfl)
  have hsq : l ≫ f = r ≫ g := by
    apply (forgetB).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact pullback.condition (f := f') (g := g')
  have himage : IsPullback ((forgetB).map l) ((forgetB).map r) ((forgetB).map f) ((forgetB).map g) :=
    IsPullback.of_hasPullback f' g'
  let hlim := isLimitOfIsLimitPullbackConeMap forgetB hsq himage.isLimit
  exact ⟨⟨⟨_, hlim⟩⟩, preservesLimit_of_preserves_limit_cone hlim
    ((isLimitMapConePullbackConeEquiv forgetB hsq).symm himage.isLimit)⟩

end SmoothBEtaleContinuity

private theorem smoothBEtaleChart_continuous (X : (smoothBSchemes H).FullSubcategory) :
    (smoothBEtaleChart X).IsContinuous X.obj.left.smallEtaleTopology (smoothBEtaleTopology H) := by
  let T := smoothBEtaleChart X
  let V := (smoothBSchemes H).ι ⋙ Over.forget (specB H)
  have : PreservesLimitsOfShape WalkingCospan (T ⋙ V) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (Scheme.Etale.forget X.obj.left ⋙ Over.forget X.obj.left))
  have : PreservesLimitsOfShape WalkingCospan T :=
    preservesLimitsOfShape_of_reflects_of_preserves T V
  have hsmall : X.obj.left.smallEtaleTopology =
      ((Scheme.precoverage @Etale).comap (T ⋙ V)).toGrothendieck :=
    smallTopology_eq_comap @Etale X.obj.left
  rw [hsmall]
  exact chart_continuous_of_pullbacks @Etale T V smoothBEtale_pullback

/-- Restrict a global étale sheaf to the small étale site of `X`. -/
def restrictSmoothBEtale (Λ : Type) [CommRing Λ] (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ)) ⥤
      Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} Λ)) :=
  letI := smoothBEtaleChart_continuous X
  (smoothBEtaleChart X).sheafPushforwardContinuous _ _ _

private theorem restrictSmoothBEtale_zero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategory) :
    (restrictSmoothBEtale Λ X).PreservesZeroMorphisms where
  map_zero _ _ := InducedCategory.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

local instance instRestrictSmoothBEtaleZero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategory) :
    (restrictSmoothBEtale Λ X).PreservesZeroMorphisms := restrictSmoothBEtale_zero Λ X

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. A global complex of étale sheaves of
`Λ`-modules that is K-injective globally and on each small étale site. Its sections
carry the pullback maps along morphisms of smooth `B`-schemes. -/
structure SmoothBEtaleResolution (H Λ : Type) [Field H] [NumberField H] [CommRing Λ] where
  complex : CochainComplex (Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ))) ℤ
  injective : complex.IsKInjective
  injective_restrict (X : (smoothBSchemes H).FullSubcategory) :
    CochainComplex.IsKInjective
      (((restrictSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj complex)

private def evalSmoothBEtale (Λ : Type) [CommRing Λ] (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :=
  sheafToPresheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} Λ)) ⋙
    (evaluation _ _).obj X

private instance instEvalSmoothBEtaleZero (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    (evalSmoothBEtale Λ X).PreservesZeroMorphisms :=
  inferInstanceAs ((sheafToPresheaf (smoothBEtaleTopology H) _ ⋙
    (evaluation _ _).obj X).PreservesZeroMorphisms)

private def evalSmoothBEtaleMap (Λ : Type) [CommRing Λ]
    {X Y : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    evalSmoothBEtale Λ X ⟶ evalSmoothBEtale Λ Y :=
  Functor.whiskerLeft (sheafToPresheaf (smoothBEtaleTopology H) _) ((evaluation _ _).map f)

private def smoothBEtaleSectionsMap {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    {X Y : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    ((evalSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex ⟶
      ((evalSmoothBEtale Λ Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex :=
  ((evalSmoothBEtaleMap Λ f).mapHomologicalComplex (ComplexShape.up ℤ)).app I.complex

private theorem smoothBEtaleSectionsMap_id {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    smoothBEtaleSectionsMap I (𝟙 X) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ((sheafToPresheaf (smoothBEtaleTopology H) _).obj (I.complex.X n)).map_id X

private theorem smoothBEtaleSectionsMap_comp {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ)
    {X Y Z : (smoothBSchemes H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smoothBEtaleSectionsMap I (f ≫ g) =
      smoothBEtaleSectionsMap I f ≫ smoothBEtaleSectionsMap I g := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ((sheafToPresheaf (smoothBEtaleTopology H) _).obj (I.complex.X n)).map_comp f g

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The cochain-level sections of a global
étale resolution on smooth `B`-schemes, with the maps induced by étale restriction. -/
def smoothBEtaleSectionsComplex {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ) :
    (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} Λ)) ℤ where
  obj X := ((evalSmoothBEtale Λ X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.complex
  map := smoothBEtaleSectionsMap I
  map_id := smoothBEtaleSectionsMap_id I
  map_comp := smoothBEtaleSectionsMap_comp I

/-- Evaluation of a global resolution on smooth schemes in the derived category. Evaluation
agrees with terminal sections of the small-site restrictions. -/
def smoothBEtaleSections {Λ : Type} [CommRing Λ] (I : SmoothBEtaleResolution H Λ) :
    (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} (ULift.{1} Λ)) :=
  smoothBEtaleSectionsComplex I ⋙ DerivedCategory.Q

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. A global deformed de Rham algebra
with a natural quasi-isomorphism to the sections of a global étale resolution. The weak
equivalences on affine presentations compare the actual products and units. -/
structure DeformedDeRhamAlgebraModel where
  G : (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ ChainAlgebra (CommRingCat.of S)
  resolution : SmoothBEtaleResolution H S
  toResolution :
    (G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)) ⟶
    smoothBEtaleSectionsComplex resolution
  toResolution_qi (X : (smoothBSchemes H).FullSubcategory) :
    QuasiIso (toResolution.app (op X))
  underlying (X : (smoothBSchemes H).FullSubcategory) :
    ((G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj (op X))
        ≅ deformedDeRham M X
  common : DeformedPresentation (H := H) ⥤ ChainAlgebra (CommRingCat.of S)
  toConcrete : common ⟶ deformedPresentationAlgebra M
  toGlobal : common ⟶ deformedPresentationRing ⋙ smoothSpecB (H := H) ⋙ G
  concrete_qi (A) : RelativeAlgebra.weakEquivalences S (toConcrete.app A)
  global_qi (A) : RelativeAlgebra.weakEquivalences S (toGlobal.app A)

section Functoriality

open DeformedDeRhamGlobal

local notation "AlgB" => ObjectProperty.FullSubcategory (smoothBAlgebras H)

private theorem deformedDeRham_presentation_comparison (G : DeformedDeRhamAlgebraModel M) :
    let L := (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
    let W := ChainAlgebra.evaluation (CommRingCat.of S) ⋙ L
    let A := (deformedPresentationRing ⋙ smoothSpecB (H := H) ⋙ G.G) ⋙ W
    let C := deformedPresentationRings M ⋙ RelativeAlgebra.cochains S ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙ L
    ∃ e : ∀ P, C.obj P ≅ A.obj P,
      (∀ P, W.map (G.toConcrete.app P) ≫
          L.map ((RelativeAlgebra.κ S).app ((deformedPresentationRings M).obj P)) ≫ (e P).hom =
        W.map (G.toGlobal.app P)) ∧
      ∀ {P Q} (f : P ⟶ Q), C.map f ≫ (e Q).hom = (e P).hom ≫ A.map f := by
  intro L W A C
  let a := Functor.whiskerRight G.toConcrete W
  let b := Functor.whiskerRight G.toGlobal W
  let k := Functor.whiskerRight
    (Functor.whiskerLeft (deformedPresentationRings M) (RelativeAlgebra.κ S)) L
  let U := ChainAlgebra.evaluation (CommRingCat.of S)
  exact comparison_of_span a k b
    (fun P ↦ isIso_lift_Q (U.map (G.toConcrete.app P)) (G.concrete_qi P))
    (fun P ↦ isIso_lift_Q _ (deformedDeRham_concrete_comparison M P))
    (fun P ↦ isIso_lift_Q (U.map (G.toGlobal.app P)) (G.global_qi P))

private def genSets (R : AlgB) : Set (Finset R.obj) :=
  {V | Algebra.adjoin (𝓞 H) (V : Set R.obj) = ⊤}

private theorem genSets_filtered (R : AlgB) : IsFiltered (genSets R) := by
  classical
  let _ : Algebra.Smooth (𝓞 H) R.obj := R.property
  obtain ⟨v, hv⟩ := (inferInstance : Algebra.FiniteType (𝓞 H) R.obj).out
  refine { nonempty := ⟨⟨v, hv⟩⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro V W
    have hle : V.val ⊆ V.val ∪ W.val := Finset.subset_union_left
    have hV : Algebra.adjoin (𝓞 H) (V.val : Set R.obj) = ⊤ := V.property
    let Z : genSets R := ⟨V.val ∪ W.val,
      top_unique (hV.symm.trans_le (Algebra.adjoin_mono hle))⟩
    exact ⟨Z, homOfLE hle, homOfLE Finset.subset_union_right, trivial⟩
  · intro V W f g
    exact ⟨W, 𝟙 W, Subsingleton.elim _ _⟩

attribute [local instance] genSets_filtered

private theorem genSets_target {R T : AlgB} (f : R ⟶ T) (V : genSets R) :
    ∃ W : genSets T, ∀ v ∈ V.val, f.hom.hom v ∈ W.val := by
  classical
  obtain ⟨W⟩ := IsFiltered.nonempty (C := genSets T)
  have hW : Algebra.adjoin (𝓞 H) (W.val : Set T.obj) = ⊤ := W.property
  have hle : (W.val : Set T.obj) ⊆ (W.val ∪ V.val.image f.hom.hom : Finset T.obj) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  exact ⟨⟨W.val ∪ V.val.image f.hom.hom,
    top_unique (hW.symm.trans_le (Algebra.adjoin_mono hle))⟩,
    fun v hv ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem f.hom.hom hv)⟩

private def genIncl (R : AlgB) : genSets R ⥤ DeformedPresentation (H := H) where
  obj V := ⟨R, V.val, V.property⟩
  map i := ⟨𝟙 R, fun _ h ↦ leOfHom i h⟩
  map_id _ := rfl
  map_comp _ _ := DeformedPresentationHom.ext (Category.id_comp (𝟙 R)).symm

section
variable {D : Type*} [Category* D] [HasFilteredColimitsOfSize.{0,0} D]

private def stageMap (A : DeformedPresentation (H := H) ⥤ D) (R : AlgB) (V : genSets R) :
    A.obj ((genIncl R).obj V) ⟶ colimit (genIncl R ⋙ A) :=
  colimit.ι (genIncl R ⋙ A) V

private theorem stageMap_comp (A : DeformedPresentation (H := H) ⥤ D)
    {C : DeformedPresentation (H := H)} {R : AlgB} {W Z : genSets R}
    (g : C ⟶ (genIncl R).obj W) (j : W ⟶ Z) :
    A.map g ≫ stageMap A R W = A.map (g ≫ (genIncl R).map j) ≫ stageMap A R Z := by
  rw [A.map_comp, Category.assoc]
  exact congrArg (A.map g ≫ ·) (colimit.w (genIncl R ⋙ A) j).symm

private theorem stageMap_independent (A : DeformedPresentation (H := H) ⥤ D)
    {C : DeformedPresentation (H := H)} {R : AlgB} {W W' : genSets R}
    (g : C ⟶ (genIncl R).obj W) (g' : C ⟶ (genIncl R).obj W') (h : g.hom = g'.hom) :
    A.map g ≫ stageMap A R W = A.map g' ≫ stageMap A R W' := by
  let j := IsFiltered.leftToMax W W'
  let j' := IsFiltered.rightToMax W W'
  have he : g ≫ (genIncl R).map j = g' ≫ (genIncl R).map j' :=
    DeformedPresentationHom.ext ((Category.comp_id _).trans (h.trans (Category.comp_id _).symm))
  rw [stageMap_comp A g j, stageMap_comp A g' j', he]

private theorem stageMap_exists (A : DeformedPresentation (H := H) ⥤ D) {R T : AlgB} (f : R ⟶ T) :
    ∃ η : colimit (genIncl R ⋙ A) ⟶ colimit (genIncl T ⋙ A),
      ∀ (V : genSets R) (W : genSets T) (h : ∀ v ∈ V.val, f.hom.hom v ∈ W.val),
        stageMap A R V ≫ η =
          A.map (⟨f, h⟩ : (genIncl R).obj V ⟶ (genIncl T).obj W) ≫ stageMap A T W := by
  let W := fun V ↦ (genSets_target f V).choose
  let g (V) : (genIncl R).obj V ⟶ (genIncl T).obj (W V) :=
    ⟨f, (genSets_target f V).choose_spec⟩
  let c : Cocone (genIncl R ⋙ A) :=
    { pt := colimit (genIncl T ⋙ A)
      ι :=
        { app := fun V ↦ A.map (g V) ≫ stageMap A T (W V)
          naturality := fun V V' i ↦ by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ stageMap A T (W V'))
              (A.map_comp ((genIncl R).map i) (g V')).symm).trans ?_
            exact stageMap_independent A ((genIncl R).map i ≫ g V') (g V) (Category.id_comp _) } }
  refine ⟨colimit.desc _ c, fun V Z h ↦ ?_⟩
  exact (colimit.ι_desc c V).trans (stageMap_independent A (W' := Z) (g V) ⟨f, h⟩ rfl)

private def affineExtension (A : DeformedPresentation (H := H) ⥤ D) : AlgB ⥤ D where
  obj R := colimit (genIncl R ⋙ A)
  map f := (stageMap_exists A f).choose
  map_id R := by
    refine colimit.hom_ext fun V ↦ ?_
    refine ((stageMap_exists A (𝟙 R)).choose_spec V V fun _ h ↦ h).trans ?_
    exact (congrArg (· ≫ stageMap A R V) (A.map_id ((genIncl R).obj V))).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp {R T U} f g := by
    refine colimit.hom_ext fun V ↦ ?_
    obtain ⟨W, hW⟩ := genSets_target f V
    obtain ⟨Z, hZ⟩ := genSets_target g W
    let u : (genIncl R).obj V ⟶ (genIncl T).obj W := ⟨f, hW⟩
    let v : (genIncl T).obj W ⟶ (genIncl U).obj Z := ⟨g, hZ⟩
    have h₁ := (stageMap_exists A f).choose_spec V W hW
    have h₂ := (stageMap_exists A g).choose_spec W Z hZ
    have h₃ : stageMap A R V ≫ (stageMap_exists A (f ≫ g)).choose =
        A.map (u ≫ v) ≫ stageMap A U Z :=
      (stageMap_exists A (f ≫ g)).choose_spec V Z (fun x hx ↦ hZ _ (hW x hx))
    refine h₃.trans ?_
    rw [A.map_comp, Category.assoc]
    exact (congrArg (A.map u ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (stageMap_exists A g).choose) h₁.symm).trans (Category.assoc _ _ _)))

private def toAffine (A : DeformedPresentation (H := H) ⥤ D) :
    A ⟶ deformedPresentationRing ⋙ affineExtension A where
  app P := stageMap A P.ring ⟨P.generators, P.generates⟩
  naturality P Q f :=
    ((stageMap_exists A f.hom).choose_spec ⟨P.generators, P.generates⟩
      ⟨Q.generators, Q.generates⟩ f.mapsGenerators).symm

end


private theorem vertex_surjective (R : AlgB) (V : genSets R) (a : SimplexCategory) :
    Function.Surjective (presentationMap H (fun p : Fin (a.len + 1) × V.val ↦ p.2.val)) := by
  let u : Fin (a.len + 1) × V.val → R.obj := fun p ↦ p.2.val
  have hgen : Algebra.adjoin (𝓞 H) (Set.range u) = ⊤ := by
    have hr : Set.range u = (V.val : Set R.obj) :=
      Set.ext fun z ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2.property,
        fun hz ↦ ⟨(0, ⟨z, hz⟩), rfl⟩⟩
    rw [hr]
    exact V.property
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) R.obj) := trivial
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) R.obj).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) R.obj := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

private theorem regular_adams (R : AlgB) (V : genSets R) (n : ℕ) :
    IsSMulRegular ((adamsComplexOfSet M R.obj V.val).X n) (PowerSeries.X : S) := by
  rw [adamsComplexOfSet_X]
  exact (h_isSMulRegular_completions M R.property _ (vertex_surjective R V ⦋n⦌)).2.1

-- Choose the equivalence of (III.4.2.4.3) with its specified projections,
-- and identify module-valued completion with the completion at the extended ideal.
private def chartCompletionDegreeEquiv (R : AlgB) (V : genSets R) (n : ℕ) :
    AdicCompletion (Ideal.span {(PowerSeries.X : S)})
      ((adamsComplexOfSet M R.obj V.val).X n) ≃ₗ[S]
        ((genIncl R ⋙ deformedPresentationRings M ⋙ alt S).obj V).X n := by
  rw [adamsComplexOfSet_X]
  let u : Fin (n + 1) × V.val → R.obj := fun p ↦ p.2.val
  let K := RingHom.ker (presentationMap H u)
  let hh := memH u
  let A := factorialCompletion M K hh
  let I : Ideal S := Ideal.span {PowerSeries.X}
  let e : factorialCompletionHAdic M K hh ≃ₐ[S] concreteDegRing M V.val ⦋n⦌ :=
    (completions_commute_iso M R.property u (vertex_surjective R V ⦋n⦌)).choose
  have hI : I.map (algebraMap S A) = Ideal.span {algebraMap S A PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e' : AdicCompletion I A ≃ₗ[S]
      AdicCompletion (Ideal.span {algebraMap S A PowerSeries.X}) A := by
    rw [← hI]
    exact AdicCompletion.mapAlgebraMapLinearEquiv I A A
  exact e'.trans e.toLinearEquiv

private def chartCompletionDegree (R : AlgB) (V : genSets R) (n : ℕ) :
    (adamsComplexOfSet M R.obj V.val).X n ⟶
      ((genIncl R ⋙ deformedPresentationRings M ⋙ alt S).obj V).X n :=
  ModuleCat.ofHom ((chartCompletionDegreeEquiv M R V n).toLinearMap.comp
    (AdicCompletion.of (Ideal.span {(PowerSeries.X : S)}) _))

section ChartUnits

private theorem diagonal_factor {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (n : ℕ) (x : (diagonalMixedSystem M K hh).limit) :
    diagonalMixedProjection M K hh n n x =
      Ideal.Quotient.factor (diagonalMixedSystem_level M K hh n).le (x.val n) := by
  have h : (diagonalMixedSystem M K hh).level (max n n) ≤
      (modHFactorialSystem M K hh n).level n := by
    rw [max_self, diagonalMixedSystem_level]
  rw [diagonalMixedProjection_apply M K hh n n h]
  have aux (k : ℕ) (hk : k = n) (v : (diagonalMixedSystem M K hh).level k ≤
      (modHFactorialSystem M K hh n).level n) : Ideal.Quotient.factor v (x.val k) =
        Ideal.Quotient.factor (diagonalMixedSystem_level M K hh n).le (x.val n) := by
    subst k
    rfl
  exact aux _ (max_self n) h

private theorem recover_component {A : Type} [CommRing A] {D L U : Ideal A}
    (hu : L = U) (h : D ≤ U) (v : D ≤ L.comap (RingHom.id _)) (x : A ⧸ L) (y : A ⧸ D)
    (he : Ideal.Quotient.factor hu.le x = Ideal.Quotient.factor h y) :
    x = Ideal.quotientMap L (RingHom.id _) v y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at he
  rw [Ideal.quotientMap_mk, RingHom.id_apply]
  subst U
  exact he

private theorem diag_le {ι : Type} (K : Ideal P[ι]) (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (n : ℕ) : (hFactorialSystem M K hh).level n ≤
      ((diagonalMixedSystem M K hh).level n).comap (RingHom.id _) := by
  rw [diagonalMixedSystem_level]
  exact factorial_level_le_mixed M K hh n n

private def chartUnit {R : Type} [CommRing R] [Algebra (𝓞 H) R] (V : Finset R)
    (a : SimplexCategory) :
    factorialCompletion M (RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × V ↦ p.2.val))
      (memH _) →ₐ[S] concreteDegRing M V a :=
  let K := concreteDegKer (H := H) V a
  let D := hFactorialSystem M K (memH _)
  let T := diagonalMixedSystem M K (memH _)
  { __ := D.map T (RingHom.id _) id monotone_id (diag_le M K (memH _))
    commutes' := fun s ↦ D.map_of T (RingHom.id _) id monotone_id (diag_le M K (memH _))
      (algebraMap S (adamsEnvelope M K) s) }

private theorem chartUnit_eq (R : AlgB) (V : genSets R) (n : ℕ) :
    let u : Fin (n + 1) × V.val → R.obj := fun p ↦ p.2.val
    let A := factorialCompletion M (RingHom.ker (presentationMap H u)) (memH u)
    let I := Ideal.span {algebraMap S A PowerSeries.X}
    let e := (completions_commute_iso M R.property u (vertex_surjective R V ⦋n⦌)).choose
    ∀ x : A, e (AdicCompletion.of I A x) = chartUnit M V.val ⦋n⦌ x := by
  intro u A I e x
  let K := RingHom.ker (presentationMap H u)
  obtain ⟨_, _, he, _⟩ :=
    (completions_commute_iso M R.property u (vertex_surjective R V ⦋n⦌)).choose_spec
  apply Subtype.ext
  funext k
  exact recover_component (diagonalMixedSystem_level M K (memH _) k)
    (factorial_level_le_mixed M K (memH _) k k) (diag_le M K (memH _) k) _ _
    ((diagonal_factor M K (memH _) k _).symm.trans
      (he _ x k k (AdicCompletion.evalₐ_of I k x)))

private theorem transport_unit {B : Type} [CommRing B] {X Y Z : ModuleCat.{0} B} (I : Ideal B)
    (h : X = Y) (e : AdicCompletion I Y ≃ₗ[B] Z) :
    ModuleCat.ofHom (((by rw [h]; exact e : AdicCompletion I X ≃ₗ[B] Z)).toLinearMap.comp
      (AdicCompletion.of I X)) = eqToHom h ≫ ModuleCat.ofHom (e.toLinearMap.comp
        (AdicCompletion.of I Y)) := by
  subst X
  rw [eqToHom_refl, Category.id_comp]
  rfl

private theorem extended_unit {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    (I : Ideal B) (J : Ideal A) (h : I.map (algebraMap B A) = J) (x : A) :
    (by rw [← h]; exact AdicCompletion.mapAlgebraMapLinearEquiv I A A :
      AdicCompletion I A ≃ₗ[B] AdicCompletion J A) (AdicCompletion.of I A x) =
      AdicCompletion.of J A x := by
  subst J
  exact AdicCompletion.mapAlgebraMapLinearEquiv_of I A A x

private theorem factor_unit {B A D : Type} [CommRing B] [CommRing A] [Algebra B A]
    [CommRing D] [Algebra B D] {X : ModuleCat.{0} B}
    (I : Ideal B) (J : Ideal A) (h : I.map (algebraMap B A) = J) (p : X = ModuleCat.of B A)
    (e : AdicCompletion J A ≃ₗ[B] D) (u : A →ₐ[B] D)
    (he : ∀ x, e (AdicCompletion.of J A x) = u x) :
    let g : AdicCompletion I A ≃ₗ[B] AdicCompletion J A := by
      rw [← h]
      exact AdicCompletion.mapAlgebraMapLinearEquiv I A A
    ModuleCat.ofHom ((by rw [p]; exact g.trans e :
      AdicCompletion I X ≃ₗ[B] D).toLinearMap.comp (AdicCompletion.of I X)) =
      eqToHom p ≫ ModuleCat.ofHom u.toLinearMap := by
  intro g
  refine (transport_unit (Z := ModuleCat.of B D) I p (g.trans e)).trans ?_
  apply congrArg (eqToHom p ≫ ·)
  ext x
  exact (congrArg e (extended_unit I J h x)).trans (he x)

private theorem chartCompletionDegree_eq (R : AlgB) (V : genSets R) (n : ℕ) :
    chartCompletionDegree M R V n = eqToHom (adamsComplexOfSet_X M R.obj V.val n) ≫
      ModuleCat.ofHom (chartUnit M V.val ⦋n⦌).toLinearMap := by
  let u : Fin (n + 1) × V.val → R.obj := fun p ↦ p.2.val
  let K := RingHom.ker (presentationMap H u)
  let A := factorialCompletion M K (memH u)
  let I : Ideal S := Ideal.span {PowerSeries.X}
  let J : Ideal A := Ideal.span {algebraMap S A PowerSeries.X}
  have h : I.map (algebraMap S A) = J := by rw [Ideal.map_span, Set.image_singleton]
  let e : factorialCompletionHAdic M K (memH u) ≃ₐ[S] concreteDegRing M V.val ⦋n⦌ :=
    (completions_commute_iso M R.property u (vertex_surjective R V ⦋n⦌)).choose
  exact factor_unit I J h (adamsComplexOfSet_X M R.obj V.val n) e.toLinearEquiv
    (chartUnit M V.val ⦋n⦌) (chartUnit_eq M R V n)

private theorem systemMap_square {A B : Type} [CommRing A] [CommRing B]
    (D L : Masullo.System A) (E T : Masullo.System B) (f : A →+* B)
    (hd : ∀ n, D.level n ≤ (L.level n).comap (RingHom.id _))
    (he : ∀ n, E.level n ≤ (T.level n).comap (RingHom.id _))
    (hf : ∀ n, D.level n ≤ (E.level n).comap f)
    (hg : ∀ n, L.level n ≤ (T.level n).comap f) (x : D.limit) :
    E.map T (RingHom.id _) id monotone_id he (D.map E f id monotone_id hf x) =
      L.map T f id monotone_id hg (D.map L (RingHom.id _) id monotone_id hd x) := by
  have h (n) : D.level n ≤ (T.level n).comap f := (hd n).trans (hg n)
  exact (systemMap_comp_same_level D E T f (RingHom.id _) f (fun _ ↦ rfl) hf he h x).symm.trans
    (systemMap_comp_same_level D L T (RingHom.id _) f f (fun _ ↦ rfl) hd hg h x)

private theorem chartUnit_natural {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (h : ∀ x ∈ U, f x ∈ V) {a b : SimplexCategory} (θ : a ⟶ b) :
    let φ : Fin (a.len + 1) × U → Fin (b.len + 1) × V :=
      fun p ↦ (θ.toOrderHom p.1, ⟨f p.2.val, h _ p.2.property⟩)
    let u := fun p : Fin (a.len + 1) × U ↦ p.2.val
    let v := fun p : Fin (b.len + 1) × V ↦ p.2.val
    let hKL := presentationMap_rename_ker_le f u v φ (fun _ ↦ rfl)
    ∀ x, chartUnit M V b (factorialCompletionRename M φ (memH u) (memH v) hKL x) =
      concreteDeformedRingMap M f h θ (chartUnit M U a x) := by
  intro φ u v hKL x
  obtain ⟨ρ, hρ, _, hv, hm⟩ := factorialCompletionRename_map_spec M φ (memH u) (memH v) hKL
  obtain ⟨σ, hσ, _, hw, _, hn⟩ := (exists_concreteDeformedMap M f h θ).exists.choose_spec
  have e : σ = ρ := AlgHom.ext fun y ↦ Subtype.ext ((hw y).trans (hv y).symm)
  subst σ
  exact (congrArg (chartUnit M V b) (RingHom.congr_fun hm x)).trans
    ((systemMap_square _ _ _ _ ρ.toRingHom (diag_le M _ (memH u)) (diag_le M _ (memH v))
      hρ hσ x).trans (RingHom.congr_fun hn (chartUnit M U a x)).symm)

private theorem commute_of_transport {C : Type*} [Category* C]
    {A B A' B' X Y : C} (u : A ⟶ B) (v : A' ⟶ B') (w : X ⟶ Y)
    (e : A = A') (d : B = B') (a : A' ⟶ X) (b : B' ⟶ Y)
    (hu : eqToHom e.symm ≫ u ≫ eqToHom d = v)
    (hv : v ≫ b = a ≫ w) : u ≫ eqToHom d ≫ b = (eqToHom e ≫ a) ≫ w := by
  subst A B
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hu
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, hu, hv]

private def chartNat (R : AlgB) (V : genSets R) :
    adamsCosimplicial M R.obj V.val ⟶ concreteDeformedRings M V.val where
  app a := eqToHom (adamsCosimplicial_obj M R.obj V.val a) ≫
    CommAlgCat.ofHom (chartUnit M V.val a)
  naturality a b θ := by
    let f := AlgHom.id (𝓞 H) R.obj
    let φ := fun p : Fin (a.len + 1) × V.val ↦ (θ.toOrderHom p.1, p.2)
    have h := presentationMap_rename_ker_le f (fun p : Fin (a.len + 1) × V.val ↦ p.2.val)
      (fun p : Fin (b.len + 1) × V.val ↦ p.2.val) φ (fun _ ↦ rfl)
    refine commute_of_transport _ _ _ _ _ _ _ (adamsCosimplicial_map_eq_rename M R.obj V.val θ h) ?_
    ext x
    exact chartUnit_natural M f (U := V.val) (V := V.val) (fun _ hx ↦ hx) θ x

private def chartChain (R : AlgB) (V : genSets R) :
    adamsComplexOfSet M R.obj V.val ⟶ (genIncl R ⋙ deformedPresentationRings M ⋙ alt S).obj V :=
  eqToHom (adamsComplexOfSet_eq M R.obj V.val) ≫ (alt S).map (chartNat M R V)

private theorem chartChain_f (R : AlgB) (V : genSets R) (n : ℕ) :
    (chartChain M R V).f n = chartCompletionDegree M R V n := by
  rw [chartCompletionDegree_eq]
  change (eqToHom (adamsComplexOfSet_eq M R.obj V.val)).f n ≫
    (RelativeAlgebra.underlying S).map
      (eqToHom (adamsCosimplicial_obj M R.obj V.val ⦋n⦌) ≫
        CommAlgCat.ofHom (chartUnit M V.val ⦋n⦌)) = _
  rw [Functor.map_comp, eqToHom_map, HomologicalComplex.eqToHom_f]
  exact eqToHom_trans_assoc _ _ _

end ChartUnits

/-- Paper: Complete Theorem III.4.2.4.1 and Theorem III.4.2.4.2, pp. 321–323.
The specified chart completion units of (III.4.2.4.3) commute with the alternating
coface differential. This is the termwise coface compatibility of the two limits. -/
private theorem deformedDeRham_chartCompletion_comm (R : AlgB) (V : genSets R)
    (i j : ℕ) (hij : (ComplexShape.up ℕ).Rel i j) :
    chartCompletionDegree M R V i ≫ ((genIncl R ⋙ deformedPresentationRings M ⋙ alt S).obj V).d i j =
      (adamsComplexOfSet M R.obj V.val).d i j ≫ chartCompletionDegree M R V j := by
  rw [← chartChain_f, ← chartChain_f]
  exact (chartChain M R V).comm' i j hij

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The specified chart completion units
intertwine the actual generator-inclusion maps in every cochain degree. -/
private theorem deformedDeRham_chartCompletion_substitution (R : AlgB) {V W : genSets R}
    (i : V ⟶ W) (n : ℕ) :
    (adamsComplexOfSetMap M (AlgHom.id (𝓞 H) R.obj)
      (U := V.val) (V := W.val) (fun _ hu ↦ leOfHom i hu)).f n ≫
        chartCompletionDegree M R W n =
      chartCompletionDegree M R V n ≫
        ((genIncl R ⋙ deformedPresentationRings M ⋙ alt S).map i).f n := by
  rw [chartCompletionDegree_eq, chartCompletionDegree_eq]
  let f := AlgHom.id (𝓞 H) R.obj
  let φ := fun p : Fin (n + 1) × V.val ↦
    (p.1, (⟨p.2.val, leOfHom i p.2.property⟩ : W.val))
  have h := presentationMap_rename_ker_le f (fun p : Fin (n + 1) × V.val ↦ p.2.val)
    (fun p : Fin (n + 1) × W.val ↦ p.2.val) φ (fun _ ↦ rfl)
  refine commute_of_transport _ _ _ _ _ _ _
    (adamsComplexOfSetMap_f_eq_rename M f (U := V.val) (V := W.val)
      (fun _ hu ↦ leOfHom i hu) n h) ?_
  ext x
  exact chartUnit_natural M f (U := V.val) (V := W.val) (fun _ hu ↦ leOfHom i hu) (𝟙 ⦋n⦌) x

private def chartCompletionMap (R : AlgB) (V : genSets R) :
    adamsComplexOfSet M R.obj V.val ⟶ (genIncl R ⋙ deformedPresentationRings M ⋙ alt S).obj V where
  f := chartCompletionDegree M R V
  comm' i j hij := deformedDeRham_chartCompletion_comm M R V i j hij

private theorem chartCompletionMap_completes (R : AlgB) (V : genSets R) (n : ℕ) :
    Completes (PowerSeries.X : S) ((chartCompletionMap M R V).f n) :=
  ⟨chartCompletionDegreeEquiv M R V n, fun _ ↦ rfl⟩

private theorem mixed_inclusion (R : AlgB) {V W : genSets R} (i : V ⟶ W) :
    QuasiIso ((alt S).map ((genIncl R ⋙ deformedPresentationRings M).map i)) := by
  let f := adamsComplexOfSetMap M (AlgHom.id (𝓞 H) R.obj)
    (U := V.val) (V := W.val) (fun _ hu ↦ leOfHom i hu)
  let k := (genIncl R ⋙ deformedPresentationRings M ⋙ alt S).map i
  have hs : f ≫ chartCompletionMap M R W = chartCompletionMap M R V ≫ k := by
    apply HomologicalComplex.hom_ext
    intro n
    exact deformedDeRham_chartCompletion_substitution M R i n
  exact quasiIso_complete_square f k _ _ hs
    (adamsComplex_inclusion_quasiIso M R V.val W.val V.property (leOfHom i)).1
    (chartCompletionMap_completes M R V) (chartCompletionMap_completes M R W)
    (regular_adams M R V) (regular_adams M R W)

private def deformedAffineRings : AlgB ⥤ SimplexCategory ⥤ CommAlgCat.{0} S :=
  affineExtension (deformedPresentationRings M)

private theorem toAffine_quasiIso (P : DeformedPresentation (H := H)) :
    QuasiIso ((RelativeAlgebra.cochains S).map
      ((toAffine (deformedPresentationRings M)).app P)) :=
  normalized_colimit_ι S (genIncl P.ring ⋙ deformedPresentationRings M)
    (fun {_ _} i ↦ mixed_inclusion M P.ring i) ⟨P.generators, P.generates⟩

attribute [local instance] smallSmoothB

private def affineSpecFullyFaithful : (smoothSpecB (H := H)).leftOp.FullyFaithful := by
  let U := ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)
  let h : U.FullyFaithful := Functor.FullyFaithful.ofCompFaithful
    (G := (smoothBSchemes H).ι) (specBFullyFaithful H)
  exact h.ofIso (Functor.rightOpLeftOpIso U).symm

private instance instAffineSpecFull : (smoothSpecB (H := H)).leftOp.Full :=
  (affineSpecFullyFaithful (H := H)).full

private instance instAffineSpecFaithful : (smoothSpecB (H := H)).leftOp.Faithful :=
  (affineSpecFullyFaithful (H := H)).faithful

private def deformedGlobalRings :
    (smoothBSchemes H).FullSubcategoryᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} S :=
  globalDiagram (smoothSpecB (H := H)).leftOp (unopUnop AlgB ⋙ deformedAffineRings M)

private def affineToGlobal : deformedAffineRings M ⟶ smoothSpecB (H := H) ⋙ deformedGlobalRings M :=
  Functor.whiskerLeft (opOp AlgB) (globalAugmentation (smoothSpecB (H := H)).leftOp
    (unopUnop AlgB ⋙ deformedAffineRings M))

private theorem affineToGlobal_quasiIso (R : AlgB) :
    QuasiIso ((RelativeAlgebra.cochains S).map ((affineToGlobal M).app R)) :=
  globalAugmentation_quasiIso (smoothSpecB (H := H)).leftOp
    (unopUnop AlgB ⋙ deformedAffineRings M) (op (op R))

section BarDescent

open DeformedDeRhamDescent Pretriangulated

private def normalizedBar :=
  deformedGlobalRings M ⋙ RelativeAlgebra.cochains S ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ (moduleCatLift S).mapHomologicalComplex (.up ℤ)

section ChartComparison
open DeformedDeRhamAffine DeformedDeRhamReduction
local notation "T" => PowerSeries.constantCoeff (R := 𝓞 H)

private local instance instSmallColimits {B : Type 1} [CommRing B] :
    HasColimitsOfSize.{0,0} (CochainComplex (ModuleCat.{1} B) ℤ) := by
  constructor
  intro J _
  have := hasColimitsOfSizeShrink.{0,0,1,1} (ModuleCat.{1} B)
  infer_instance

-- A compatible system of comparisons with a fixed complex descends along the
-- filtered diagram of finite generating sets, naturally in the smooth algebra.
private theorem descend_map {B : Type 1} [CommRing B]
    (A : DeformedPresentation (H := H) ⥤ CochainComplex (ModuleCat.{1} B) ℤ)
    (F : AlgB ⥤ CochainComplex (ModuleCat.{1} B) ℤ) (a : A ⟶ deformedPresentationRing ⋙ F) :
    ∃ b : affineExtension A ⟶ F, ∀ R (V : genSets R),
      colimit.ι (genIncl R ⋙ A) V ≫ b.app R = a.app ((genIncl R).obj V) := by
  let c (R : AlgB) : Cocone (genIncl R ⋙ A) :=
    { pt := F.obj R
      ι := {
        app := fun V ↦ a.app ((genIncl R).obj V)
        naturality := fun V W i ↦ by
          refine (a.naturality ((genIncl R).map i)).trans ?_
          exact congrArg (a.app ((genIncl R).obj V) ≫ ·) (F.map_id R) } }
  refine ⟨{ app := fun R ↦ colimit.desc _ (c R)
            naturality := ?_ }, fun R V ↦ colimit.ι_desc (c R) V⟩
  · intro R R' f
    refine colimit.hom_ext fun V ↦ ?_
    obtain ⟨W, h⟩ := genSets_target f V
    let g : (genIncl R).obj V ⟶ (genIncl R').obj W := ⟨f, h⟩
    have he : stageMap A R V ≫ (affineExtension A).map f = A.map g ≫ stageMap A R' W :=
      (stageMap_exists A f).choose_spec V W h
    refine (Category.assoc (stageMap A R V) ((affineExtension A).map f)
      (colimit.desc _ (c R'))).symm.trans ?_
    refine (congrArg (· ≫ colimit.desc _ (c R')) he).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact (congrArg (A.map g ≫ ·) (colimit.ι_desc (c R') W)).trans
      ((a.naturality g).trans (congrArg (· ≫ F.map f) (colimit.ι_desc (c R) V).symm))

section OrdinaryComparison

private theorem comp_of_transport {D : Type*} [Category* D]
    {A B C X Y Z : D} (i : A = X) (j : B = Y) (k : C = Z)
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (a : X ⟶ Y) (b : Y ⟶ Z) (d : X ⟶ Z)
    (hf : eqToHom i.symm ≫ f ≫ eqToHom j = a)
    (hg : eqToHom j.symm ≫ g ≫ eqToHom k = b)
    (hh : eqToHom i.symm ≫ h ≫ eqToHom k = d) (he : d = a ≫ b) : h = f ≫ g := by
  subst X Y Z
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg hh
  rw [hh, he, hf, hg]

private theorem adams_map_comp {R R' R'' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [CommRing R''] [Algebra (𝓞 H) R'']
    (f : R →ₐ[𝓞 H] R') (g : R' →ₐ[𝓞 H] R'')
    {U : Finset R} {V : Finset R'} {W : Finset R''}
    (hf : ∀ x ∈ U, f x ∈ V) (hg : ∀ y ∈ V, g y ∈ W) :
    adamsComplexOfSetMap M (g.comp f) (U := U) (V := W) (fun x h ↦ hg _ (hf x h)) =
      adamsComplexOfSetMap M f hf ≫ adamsComplexOfSetMap M g hg := by
  apply HomologicalComplex.hom_ext
  intro n
  let φ := fun p : Fin (n+1) × U ↦ (p.1, (⟨f p.2.val, hf _ p.2.property⟩ : V))
  let ψ := fun p : Fin (n+1) × V ↦ (p.1, (⟨g p.2.val, hg _ p.2.property⟩ : W))
  let u := fun p : Fin (n+1) × U ↦ p.2.val
  let v := fun p : Fin (n+1) × V ↦ p.2.val
  let w := fun p : Fin (n+1) × W ↦ p.2.val
  have h := presentationMap_rename_ker_le f u v φ (fun _ ↦ rfl)
  have k := presentationMap_rename_ker_le g v w ψ (fun _ ↦ rfl)
  have l := presentationMap_rename_ker_le (g.comp f) u w (ψ ∘ φ) (fun _ ↦ rfl)
  refine comp_of_transport (adamsComplexOfSet_X M R U n) (adamsComplexOfSet_X M R' V n)
    (adamsComplexOfSet_X M R'' W n) _ _ _ _ _ _
    (adamsComplexOfSetMap_f_eq_rename M f hf n h)
    (adamsComplexOfSetMap_f_eq_rename M g hg n k)
    (adamsComplexOfSetMap_f_eq_rename M (g.comp f) (U := U) (V := W)
      (fun x h ↦ hg _ (hf x h)) n l) ?_
  ext x
  exact AlgHom.congr_fun (factorialCompletionRename_comp M φ ψ (memH u) (memH v) (memH w) h k l) x

private theorem from_set_natural {P Q : DeformedPresentation (H := H)} (f : P ⟶ Q) :
    adamsComplexOfSetMap M f.hom.hom.hom f.mapsGenerators ≫
      adamsComplexFromSet M Q.ring.obj Q.generators =
    adamsComplexFromSet M P.ring.obj P.generators ≫ (adamsComplexFunctor M).map f.hom.hom := by
  classical
  let k := f.hom.hom.hom
  have h : P.generators.image k ⊆ Q.generators := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact f.mapsGenerators _ hx
  have hc := adams_map_comp M k (AlgHom.id (𝓞 H) Q.ring.obj) (U := P.generators)
    (V := P.generators.image k) (W := Q.generators)
    (fun _ hx ↦ Finset.mem_image_of_mem k hx) (fun _ hy ↦ h hy)
  refine (congrArg (· ≫ adamsComplexFromSet M Q.ring.obj Q.generators) hc).trans ?_
  rw [Category.assoc, adamsComplexFromSet_comp]
  exact adamsComplexFromSet_naturality M f.hom.hom P.generators

private def chartMap (P : DeformedPresentation (H := H)) :
    adamsComplexOfSet M P.ring.obj P.generators ⟶ (deformedPresentationRings M ⋙ alt S).obj P :=
  chartCompletionMap M P.ring ⟨P.generators, P.generates⟩

private theorem chart_natural {P Q : DeformedPresentation (H := H)} (f : P ⟶ Q) :
    adamsComplexOfSetMap M f.hom.hom.hom f.mapsGenerators ≫ chartMap M Q =
      chartMap M P ≫ (deformedPresentationRings M ⋙ alt S).map f := by
  let k := f.hom.hom.hom
  let V : genSets P.ring := ⟨P.generators, P.generates⟩
  let W : genSets Q.ring := ⟨Q.generators, Q.generates⟩
  apply HomologicalComplex.hom_ext
  intro n
  change (adamsComplexOfSetMap M k f.mapsGenerators).f n ≫ chartCompletionDegree M Q.ring W n =
    chartCompletionDegree M P.ring V n ≫ _
  rw [chartCompletionDegree_eq, chartCompletionDegree_eq]
  let φ := fun p : Fin (n + 1) × P.generators ↦
    (p.1, (⟨k p.2.val, f.mapsGenerators _ p.2.property⟩ : Q.generators))
  have h := presentationMap_rename_ker_le k (fun p : Fin (n + 1) × P.generators ↦ p.2.val)
    (fun p : Fin (n + 1) × Q.generators ↦ p.2.val) φ (fun _ ↦ rfl)
  refine commute_of_transport _ _ _ _ _ _ _
    (adamsComplexOfSetMap_f_eq_rename M k f.mapsGenerators n h) ?_
  ext x
  exact chartUnit_natural M k f.mapsGenerators (𝟙 ⦋n⦌) x

end OrdinaryComparison

private theorem chart_mod_iso (P : DeformedPresentation (H := H)) :
    IsIso (((ModuleCat.extendScalars T).mapHomologicalComplex (.up ℕ)).map (chartMap M P)) := by
  have : ∀ n, IsIso ((((ModuleCat.extendScalars T).mapHomologicalComplex (.up ℕ)).map
      (chartMap M P)).f n) := fun n ↦
    completion_iso _ (chartCompletionMap_completes M P.ring ⟨P.generators, P.generates⟩ n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem mixed_regular (P : DeformedPresentation (H := H)) (n : ℕ) :
    IsSMulRegular (((deformedPresentationRings M ⋙ alt S).obj P).X n) (PowerSeries.X : S) := by
  let V : genSets P.ring := ⟨P.generators, P.generates⟩
  let e := chartCompletionDegreeEquiv M P.ring V n
  exact IsSMulRegular.of_injective e.symm e.symm.injective
    (regular_adams M P.ring V n).adicCompletion


private theorem id_of_transport {D : Type*} [Category* D] {X Y : D} (i : X = Y)
    (f : X ⟶ X) (g : Y ⟶ Y) (h : eqToHom i.symm ≫ f ≫ eqToHom i = g)
    (hg : g = 𝟙 Y) : f = 𝟙 X := by
  subst Y
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, hg] using h

private theorem adams_id (P : DeformedPresentation (H := H)) :
    adamsComplexOfSetMap M (AlgHom.id (𝓞 H) P.ring.obj)
      (U := P.generators) (V := P.generators) (fun _ h ↦ h) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  let u := fun p : Fin (n + 1) × P.generators ↦ p.2.val
  let i := adamsComplexOfSet_X M P.ring.obj P.generators n
  have h := presentationMap_rename_ker_le (AlgHom.id (𝓞 H) P.ring.obj) u u id (fun _ ↦ rfl)
  rw [HomologicalComplex.id_f]
  refine id_of_transport i _ _ (adamsComplexOfSetMap_f_eq_rename M (AlgHom.id (𝓞 H) P.ring.obj)
    (U := P.generators) (V := P.generators) (fun _ h ↦ h) n h) ?_
  ext x
  exact AlgHom.congr_fun (factorialCompletionRename_id M (memH u) h) x

private def adamsPresentations : DeformedPresentation (H := H) ⥤
    CochainComplex (ModuleCat.{0} S) ℕ where
  obj P := adamsComplexOfSet M P.ring.obj P.generators
  map f := adamsComplexOfSetMap M f.hom.hom.hom f.mapsGenerators
  map_id := adams_id M
  map_comp f g := adams_map_comp M f.hom.hom.hom g.hom.hom.hom f.mapsGenerators g.mapsGenerators

private def liftNat (A : Type) [CommRing A] :=
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} A) ⋙
    (moduleCatLift A).mapHomologicalComplex (.up ℤ)

private theorem liftNat_qi {A : Type} [CommRing A] {K L : CochainComplex (ModuleCat.{0} A) ℕ}
    (f : K ⟶ L) (hf : QuasiIso f) : QuasiIso ((liftNat A).map f) := by
  have := (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr hf
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) (moduleCatLift A)

private theorem cone_qi {B : Type 1} [CommRing B] (t : B)
    {K L : CochainComplex (ModuleCat.{1} B) ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((parameterCone t).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (cone_inverts t f hf)

private theorem cone_comp {B : Type 1} [CommRing B] (t : B)
    {K L N : CochainComplex (ModuleCat.{1} B) ℤ} (f : K ⟶ L) (g : L ⟶ N)
    (hf : QuasiIso ((parameterCone t).map f)) (hg : QuasiIso g) :
    QuasiIso ((parameterCone t).map (f ≫ g)) := by
  rw [Functor.map_comp]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := cone_qi t g hg)

private theorem cone_cancel {B : Type 1} [CommRing B] (t : B)
    {K L N : CochainComplex (ModuleCat.{1} B) ℤ} (f : K ⟶ L) (g : L ⟶ N)
    (hf : QuasiIso f) (h : QuasiIso ((parameterCone t).map (f ≫ g))) :
    QuasiIso ((parameterCone t).map g) := by
  rw [Functor.map_comp] at h
  exact (quasiIso_iff_comp_left _ _ (hφ := cone_qi t f hf)).mp h

private theorem chart_cone_qi (P : DeformedPresentation (H := H)) :
    QuasiIso ((parameterCone (ULift.up PowerSeries.X : ULift.{1} S)).map
      ((liftNat S).map (chartMap M P))) := by
  let E := (ModuleCat.extendScalars T).mapHomologicalComplex (.up ℕ)
  let U := ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := 𝓞 H)))
  let L := ComplexShape.embeddingUpNat.extendFunctor _ ⋙ reduce (𝓞 H)
  obtain ⟨a, ha⟩ := to_ordinary (𝓞 H)
  let f := chartMap M P
  have : IsIso (E.map f) := chart_mod_iso M P
  have hi := ha _ (regular_adams M P.ring ⟨P.generators, P.generates⟩)
  have hj := ha _ (mixed_regular M P)
  have h : QuasiIso (L.map f) := by
    refine (quasiIso_iff_comp_right (L.map f) (a.app _) (hφ' := hj)).mp ?_
    rw [a.naturality]
    exact quasiIso_comp _ _ (hφ := hi) (hφ' := liftNat_qi (E.map f) inferInstance)
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).mp h

private def adamsAffine := (smoothBAlgebras H).ι ⋙ adamsComplexFunctor M ⋙ liftNat S

private theorem presentation_span :
    let K := adamsPresentations M ⋙ liftNat S
    let t : ULift.{1} S := ULift.up PowerSeries.X
    ∃ (a : K ⟶ deformedPresentationRing ⋙ adamsAffine M)
      (b : K ⟶ deformedPresentationRing ⋙ smoothSpecB ⋙ normalizedBar M),
      (∀ P, QuasiIso (a.app P)) ∧ ∀ P, QuasiIso ((parameterCone t).map (b.app P)) := by
  intro K t
  let a : adamsPresentations M ⟶ deformedPresentationRing ⋙
      (smoothBAlgebras H).ι ⋙ adamsComplexFunctor M :=
    { app := fun P ↦ adamsComplexFromSet M P.ring.obj P.generators
      naturality := fun _ _ f ↦ from_set_natural M f }
  let b : adamsPresentations M ⟶ deformedPresentationRings M ⋙ alt S :=
    { app := chartMap M
      naturality := fun _ _ f ↦ chart_natural M f }
  let u := toAffine (deformedPresentationRings M) ≫
    Functor.whiskerLeft deformedPresentationRing (affineToGlobal M)
  let p := Functor.whiskerLeft (deformedPresentationRings M ⋙ RelativeAlgebra.modules S)
    (RelativeTotal.projection S)
  let k := p ≫ Functor.whiskerRight u (RelativeAlgebra.cochains S)
  let d := Functor.whiskerRight k (liftNat S)
  refine ⟨Functor.whiskerRight a (liftNat S), Functor.whiskerRight b (liftNat S) ≫ d,
    fun P ↦ liftNat_qi _ (adamsComplex_inclusion_quasiIso M P.ring P.generators
      P.generators P.generates (Finset.Subset.refl _)).2, fun P ↦ ?_⟩
  have hk : QuasiIso (k.app P) := by
    refine quasiIso_comp (p.app P) ((RelativeAlgebra.cochains S).map (u.app P))
      (hφ := RelativeTotal.projection_quasiIso _) (hφ' := ?_)
    let f := (toAffine (deformedPresentationRings M)).app P
    let g : (deformedPresentationRing ⋙ affineExtension (deformedPresentationRings M)).obj P ⟶
        (smoothSpecB ⋙ deformedGlobalRings M).obj P.ring := (affineToGlobal M).app P.ring
    have hg : QuasiIso ((RelativeAlgebra.cochains S).map g) := affineToGlobal_quasiIso M P.ring
    exact (Functor.map_comp (RelativeAlgebra.cochains S) f g).symm ▸
      quasiIso_comp _ _ (hφ := toAffine_quasiIso M P) (hφ' := hg)
  exact cone_comp t ((liftNat S).map (chartMap M P)) (d.app P) (chart_cone_qi M P) (liftNat_qi _ hk)

private theorem affine_span :
    let t : ULift.{1} S := ULift.up PowerSeries.X
    ∃ (K : AlgB ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} S)) ℤ)
      (a : K ⟶ adamsAffine M) (b : K ⟶ smoothSpecB ⋙ normalizedBar M),
      (∀ R, QuasiIso (a.app R)) ∧ ∀ R, QuasiIso ((parameterCone t).map (b.app R)) := by
  intro t
  obtain ⟨a, b, ha, hb⟩ := presentation_span M
  let D := adamsPresentations M ⋙ liftNat S
  obtain ⟨u, hu⟩ := descend_map D _ a
  obtain ⟨v, hv⟩ := descend_map D _ b
  have h (R) : QuasiIso (u.app R) :=
    quasiIso_desc (genIncl R ⋙ D) _ (fun V ↦ by rw [hu R V]; exact ha _)
  refine ⟨_, u, v, h, fun R ↦ ?_⟩
  obtain ⟨V⟩ := IsFiltered.nonempty (C := genSets R)
  let i := colimit.ι (genIncl R ⋙ D) V
  have hi : QuasiIso i := (quasiIso_iff_comp_right i (u.app R) (hφ' := h R)).mp
    ((hu R V).symm ▸ ha _)
  exact cone_cancel t i (v.app R) hi (by rw [hv R V]; exact hb _)

end ChartComparison

private theorem normalizedBar_nonnegative (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    CochainComplex.IsStrictlyGE ((normalizedBar M).obj X) 0 := by
  let K := (RelativeAlgebra.cochains S).obj ((deformedGlobalRings M).obj X)
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi ↦ (moduleCatLift S).map_isZero (CochainComplex.isZero_of_isStrictlyGE
    (K.extend ComplexShape.embeddingUpNat) 0 i hi)

private theorem restrict_inj (X : (smoothBSchemes H).FullSubcategory)
    (N : Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} S))) (hn : Injective N) :
    Injective ((restrictSmoothBEtale S X).obj N) := by
  let T := smoothBEtaleChart X
  let V := (smoothBSchemes H).ι ⋙ Over.forget (specB H)
  have : T.IsContinuous X.obj.left.smallEtaleTopology (smoothBEtaleTopology H) :=
    smoothBEtaleChart_continuous X
  have : PreservesLimitsOfShape WalkingCospan (T ⋙ V) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (Scheme.Etale.forget X.obj.left ⋙ Over.forget X.obj.left))
  have : PreservesLimitsOfShape WalkingParallelPair (T ⋙ V) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair
      (Scheme.Etale.forget X.obj.left ⋙ Over.forget X.obj.left))
  have : PreservesLimitsOfShape WalkingCospan T :=
    preservesLimitsOfShape_of_reflects_of_preserves T V
  have : PreservesLimitsOfShape WalkingParallelPair T :=
    preservesLimitsOfShape_of_reflects_of_preserves T V
  exact restrict_injective T X.obj.left.smallEtaleTopology (smoothBEtaleTopology H) N hn

private def barResolution
    (I : CochainComplex (Sheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} S))) ℤ)
    (hge : I.IsStrictlyGE 0) (hi : ∀ n, Injective (I.X n)) : SmoothBEtaleResolution H S where
  complex := I
  injective := CochainComplex.isKInjective_of_injective I 0
  injective_restrict X := by
    let U := restrictSmoothBEtale S X
    let K : CochainComplex _ ℤ := (U.mapHomologicalComplex (.up ℤ)).obj I
    have : K.IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]
      exact fun i h ↦ U.map_isZero (I.isZero_of_isStrictlyGE 0 i h)
    have : ∀ n, Injective (K.X n) := fun n ↦ restrict_inj X _ (hi n)
    exact CochainComplex.isKInjective_of_injective K 0

section AffineLocality

local notation "SmoothB" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "V" => unopUnop AlgB ⋙ smoothSpecB

private def specFullyFaithful : (smoothSpecB (H := H)).FullyFaithful := by
  let U := ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)
  let h : U.FullyFaithful := Functor.FullyFaithful.ofCompFaithful
    (G := (smoothBSchemes H).ι) (specBFullyFaithful H)
  exact h.rightOp

/-- Paper: Complete Theorem III.4.2.4.2, p. 323.
Reconstruction: the diagonal bar is right orthogonal to complexes acyclic
on affine schemes. This is a property of the product over chains of affine
charts, independent of the topology and of reduction modulo the parameter. -/
private theorem bar_affine_orthogonal
    (P : DerivedCategory ((SmoothB)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S)))
    (hp : IsZero
      (((Functor.whiskeringLeft _ _ (ModuleCat.{1} (ULift.{1} S))).obj (V)).mapDerivedCategory.obj P))
    (f : P ⟶ DerivedCategory.Q.obj (assemble (normalizedBar M))) : f = 0 := by
  sorry

/-- Paper: Complete Theorem III.4.2.4.2, p. 323.
Reconstruction: affine étale hyperdescent for the uncompleted Adams complex,
tested on restrictions of complexes killed by smooth étale sheafification.
Only the Adams complex enters this assertion, before completion or passage
to the global bar construction. -/
private theorem adams_affine_local :
    let L := presheafToSheaf (smoothBEtaleTopology H) (ModuleCat.{1} (ULift.{1} S))
    letI : L.Additive := Functor.additive_of_preserves_binary_products L
    let W := (Functor.whiskeringLeft _ _ (ModuleCat.{1} (ULift.{1} S))).obj (V)
    ∀ P : DerivedCategory ((SmoothB)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S)),
      IsZero (L.mapDerivedCategory.obj P) → ∀ f : W.mapDerivedCategory.obj P ⟶
        DerivedCategory.Q.obj (assemble (unopUnop AlgB ⋙ adamsAffine M)), f = 0 := by
  sorry

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The scalar cone of the normalized
bar has étale descent. This tests only the reduction, on complexes whose
sheafification is acyclic. -/
private theorem normalizedBar_mod_h_descent :
    ReductionLocal (smoothBEtaleTopology H) (ULift.up PowerSeries.X : ULift.{1} S)
      (normalizedBar M) := by
  have : (smoothSpecB (H := H)).Full := specFullyFaithful.full
  have : (smoothSpecB (H := H)).Faithful := specFullyFaithful.faithful
  obtain ⟨K, a, b, ha, hb⟩ := affine_span M
  let U := unopUnop AlgB
  exact DeformedDeRhamCharts.reduction_local_of_span (V) (smoothBEtaleTopology H)
    (ULift.up PowerSeries.X : ULift.{1} S) (normalizedBar M) (normalizedBar_nonnegative M)
    (bar_affine_orthogonal M) (Functor.whiskerLeft U a) (Functor.whiskerLeft U b)
    (fun i ↦ ha (U.obj i)) (fun i ↦ hb (U.obj i)) (adams_affine_local M)

end AffineLocality

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. Derived completeness of the
normalized diagonal bar at each smooth scheme, before comparing with site sections. -/
private theorem normalizedBar_complete
    [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} S)))]
    (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj ((normalizedBar M).obj X))
      (ULift.up PowerSeries.X : ULift.{1} S) := by
  let U := (smoothSpecB (H := H)).leftOp
  let G := unopUnop AlgB ⋙ deformedAffineRings M
  obtain ⟨Y, hy, he⟩ := globalDiagram_obj U G X
  let t : S := PowerSeries.X
  have h (i) : ∃ (K : CochainComplex (ModuleCat.{0} S) ℕ) (f : K ⟶ (alt S).obj (G.obj i)),
      QuasiIso f ∧ ∀ n, IsAdicComplete (Ideal.span {t}) (K.X n) := by
    let R : AlgB := (unopUnop AlgB).obj i
    obtain ⟨V⟩ := IsFiltered.nonempty (C := genSets R)
    let D := genIncl R ⋙ deformedPresentationRings M
    refine ⟨_, (alt S).map (colimit.ι D V), ?_, fun n ↦ ?_⟩
    · let p := Functor.whiskerLeft (RelativeAlgebra.modules S) (RelativeTotal.projection S)
      let f := colimit.ι D V
      have hf : QuasiIso ((RelativeAlgebra.cochains S).map f) :=
        toAffine_quasiIso M ((genIncl R).obj V)
      have hi : QuasiIso (p.app (D.obj V)) := RelativeTotal.projection_quasiIso _
      have hj : QuasiIso (p.app (colimit D)) := RelativeTotal.projection_quasiIso _
      have hn : (alt S).map f ≫ p.app (colimit D) =
          p.app (D.obj V) ≫ (RelativeAlgebra.cochains S).map f := p.naturality f
      refine (quasiIso_iff_comp_right ((alt S).map f) (p.app (colimit D)) (hφ' := hj)).mp ?_
      rw [hn]
      exact quasiIso_comp _ _ (hφ := hi) (hφ' := hf)
    · obtain ⟨e, _⟩ := chartCompletionMap_completes M R V n
      have : IsAdicComplete (Ideal.span {t}) (AdicCompletion (Ideal.span {t})
          ((adamsComplexOfSet M R.obj V.val).X n)) :=
        AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
      exact IsAdicComplete.of_linearEquiv e
  let L := RelativeAlgebra.cochains S ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    (moduleCatLift S).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q
  change IsDerivedCompleteAt (L.obj ((globalDiagram U G).obj X)) (ULift.up t : ULift.{1} S)
  rw [he]
  exact DeformedDeRhamBar.complete_diagonal G Y hy t h

section ChartSpectra

open DeformationPresentations DeformedDeRhamCharts DeformedDeRhamReduction

private def canonicalSpec (X : (smoothBSchemes H).FullSubcategory) :
    affineAlgebras X ⋙ smoothSpecB ≅
      (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op := by
  let A := affineAlgebras X
  let L := ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)
  let D := Scheme.AffineEtale.Spec X.obj.left ⋙ smoothBEtaleChart X
  let i (U : X.obj.left.AffineEtale) := specBFunctor_obj H (op (A.obj (op U)))
  let j (U : X.obj.left.AffineEtale) :
      (Over.mk (Scheme.Spec.map (CommRingCat.ofHom
        (algebraMap (𝓞 H) (A.obj (op U)).obj)).op) : Over (specB H)) = (D.obj U).obj :=
    congrArg Over.mk (Scheme.Spec.map_preimage (U.hom ≫ X.obj.hom))
  let e (U) : L.obj (op (A.obj (op U))) ≅ D.obj U :=
    (smoothBSchemes H).isoMk (eqToIso ((i U).trans (j U)))
  refine NatIso.ofComponents (fun U ↦ (e U.unop).symm.op) ?_
  intro U V f
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change (e V.unop).inv.hom.left ≫ ((specBFunctor H).map (A.map f).op).left =
    Scheme.Spec.map f.unop.left ≫ (e U.unop).inv.hom.left
  have he (W) : (e W).inv.hom.left = eqToHom (congrArg Comma.left (i W)).symm := by
    change (eqToHom ((i W).trans (j W)).symm).left = _
    rw [Over.eqToHom_left]
    exact congrArg eqToHom (Subsingleton.elim _ _)
  rw [he, he]
  have h := specBFunctor_map_left H (A.map f).op
  exact (Iso.eq_comp_inv (eqToIso (congrArg Comma.left (i U.unop)))).mpr (by
    exact (Category.assoc _ _ _).trans h)

private theorem restricted_bar (X : (smoothBSchemes H).FullSubcategory) :
    let D := (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op
    ∃ (J : CochainComplex (Sheaf X.obj.left.smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} S))) ℤ)
      (b : D ⋙ normalizedBar M ⟶ affineSections X.obj.left J),
      (∀ U, QuasiIso (b.app U)) ∧ J.IsStrictlyGE 0 ∧ (∀ n, Injective (J.X n)) ∧
      Nonempty (DerivedCategory.Q.obj ((normalizedBar M).obj (op X)) ≅
        DerivedCategory.Q.obj (((sections X.obj.left).mapHomologicalComplex (.up ℤ)).obj J)) := by
  intro D
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} S))) :=
    Stacks.DerivedProducts.hasProductsOfShape_nat
  obtain ⟨I, a, hge, hi, ha⟩ := resolve_of_reduction (smoothBEtaleTopology H)
    (ULift.up PowerSeries.X : ULift.{1} S) (normalizedBar M) (normalizedBar_nonnegative M)
    (normalizedBar_complete M) (normalizedBar_mod_h_descent M)
  let R := restrictSmoothBEtale S X
  let J := (R.mapHomologicalComplex (.up ℤ)).obj I
  have h : IsIso (DerivedCategory.Q.map (a.app (op X))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha _)
  refine ⟨J, Functor.whiskerLeft D a, fun U ↦ ha (D.obj U), ?_,
    fun n ↦ restrict_inj X _ (hi n), ⟨?_⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun i h ↦ R.map_isZero (I.isZero_of_isStrictlyGE 0 i h)
  · let e : (smoothBEtaleChart X).obj (Scheme.Etale.mk (𝟙 X.obj.left)) ≅ X :=
      (smoothBSchemes H).isoMk (Over.isoMk (Iso.refl _) rfl)
    exact asIso (DerivedCategory.Q.map (a.app (op X))) ≪≫
      DerivedCategory.Q.mapIso
        ((((sheafToPresheaf (smoothBEtaleTopology H) _).mapHomologicalComplex
          (.up ℤ)).obj I).asFunctor.mapIso e.op)

end ChartSpectra

open DeformationPresentations DeformedDeRhamCharts DeformedDeRhamReduction in
/-- Paper: Complete Theorem III.4.2.4.2, p. 323. The map from uncompleted
Adams hypercohomology to the normalized bar is an equivalence modulo h,
expressed by invertibility of h on its cone. -/
private theorem adams_to_normalizedBar_mod_h (X : (smoothBSchemes H).FullSubcategory) :
    let A := (moduleCatLift S).mapDerivedCategory.obj
      (etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M))
    let B := DerivedCategory.Q.obj ((normalizedBar M).obj (op X))
    ∃ (Z : DerivedCategory (ModuleCat.{1} (ULift.{1} S)))
      (f : A ⟶ B) (g : B ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang _ ∧ IsIso ((ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 Z) := by
  intro A B
  let t : ULift.{1} S := ULift.up PowerSeries.X
  let C := affineAlgebras X
  obtain ⟨K, a, b, ha, hb⟩ := affine_span M
  obtain ⟨I, u, hu, hi, hinj, ⟨e⟩⟩ :=
    lifted_resolution X _ (adamsComplex_etaleHyperdescent M)
  obtain ⟨J, v, hv, hj, hjnj, ⟨e'⟩⟩ := restricted_bar M X
  let d := Functor.isoWhiskerRight (canonicalSpec X) (normalizedBar M)
  refine compare_sections X.obj.left t I J hi hinj hj hjnj (C ⋙ K)
    (Functor.whiskerLeft C a ≫ u) (Functor.whiskerLeft C b ≫ d.hom ≫ v)
    (fun U ↦ ?_) (fun U ↦ ?_) e e'
  · exact quasiIso_comp (a.app (C.obj U)) (u.app U) (hφ := ha _) (hφ' := hu U)
  · exact cone_comp t (b.app (C.obj U)) (d.hom.app U ≫ v.app U) (hb _)
      (quasiIso_comp _ _ (hφ' := hv U))

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. Étale descent of the mixed-completion
bar complex gives a natural quasi-isomorphism from its underlying complex to sections
of a global resolution that remains K-injective on each small étale site. -/
private theorem deformedDeRham_global_resolution :
    ∃ (I : SmoothBEtaleResolution H S)
      (a : deformedGlobalRings M ⋙ RelativeAlgebra.functor S ⋙
        ChainAlgebra.evaluation (CommRingCat.of S) ⋙
        (moduleCatLift S).mapHomologicalComplex (.up ℤ) ⟶ smoothBEtaleSectionsComplex I),
      ∀ X, QuasiIso (a.app (op X)) := by
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} S))) :=
    Stacks.DerivedProducts.hasProductsOfShape_nat
  obtain ⟨I, a, hge, hi, ha⟩ := resolve_of_reduction (smoothBEtaleTopology H)
    (ULift.up PowerSeries.X : ULift.{1} S) (normalizedBar M) (normalizedBar_nonnegative M)
    (normalizedBar_complete M) (normalizedBar_mod_h_descent M)
  let J := barResolution I hge hi
  let b : normalizedBar M ⟶ smoothBEtaleSectionsComplex J := a
  let k := Functor.whiskerRight (Functor.whiskerLeft (deformedGlobalRings M) (RelativeAlgebra.κ S))
    ((moduleCatLift S).mapHomologicalComplex (.up ℤ))
  refine ⟨J, k ≫ b, fun X ↦ ?_⟩
  have := RelativeAlgebra.quasiIso_κ_app S ((deformedGlobalRings M).obj (op X))
  exact quasiIso_comp (k.app (op X)) (b.app (op X))
    (hφ := HomologicalComplex.quasiIso_map_of_preservesHomology
      ((RelativeAlgebra.κ S).app ((deformedGlobalRings M).obj (op X))) (moduleCatLift S))
    (hφ' := ha (op X))

/-- Paper: Complete (III.4.2.4.4)–(III.4.2.4.5) and Theorem III.4.2.4.2,
pp. 322–323. Evaluate the explicitly constructed bar algebra and compare its underlying
object to the derived-completed sections of the deformation site. -/
private theorem deformedDeRham_global_site_comparison (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (((deformedGlobalRings M ⋙ RelativeAlgebra.functor S ⋙
      ChainAlgebra.evaluation (CommRingCat.of S) ⋙
      (moduleCatLift S).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).obj (op X)) ≅
      deformedDeRham M X) := by
  let t : ULift.{1} S := ULift.up PowerSeries.X
  let K := deformationSiteSheafComplex M X (deformationStructureSheaf M X)
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} (ULift.{1} S))) :=
    Stacks.DerivedProducts.hasProductsOfShape_nat
  have : PreservesLimitsOfShape (Discrete ℕ)
      (DerivedCategory.Q (C := ModuleCat.{1} (ULift.{1} S))) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  obtain ⟨e⟩ := deformationSite_comparison M X
  rw [deformationSiteCohomology_def] at e
  obtain ⟨Z, f, g, δ, hd, hi⟩ := adams_to_normalizedBar_mod_h M X
  obtain ⟨b⟩ := DeformedDeRhamCompletion.compare_completion t K e f g δ hd hi
    (normalizedBar_complete M (op X)) (ddr351_completion_complete t K)
  let R := (deformedGlobalRings M).obj (op X)
  have hk := isIso_lift_Q ((RelativeAlgebra.κ S).app R) (RelativeAlgebra.quasiIso_κ_app S R)
  exact ⟨(@asIso _ _ _ _ _ hk) ≪≫ b⟩

end BarDescent

private theorem deformedDeRham_model_exists : Nonempty (DeformedDeRhamAlgebraModel M) := by
  obtain ⟨I, a, ha⟩ := deformedDeRham_global_resolution M
  let u := toAffine (deformedPresentationRings M) ≫
    Functor.whiskerLeft deformedPresentationRing (affineToGlobal M)
  let b := Functor.whiskerRight u (RelativeAlgebra.functor S)
  have : (RelativeAlgebra.weakEquivalences S).IsMultiplicative := by
    rw [RelativeAlgebra.weakEquivalences]
    infer_instance
  refine ⟨{
    G := deformedGlobalRings M ⋙ RelativeAlgebra.functor S
    resolution := I
    toResolution := a
    toResolution_qi := ha
    underlying := fun X ↦ (deformedDeRham_global_site_comparison M X).some
    common := deformedPresentationAlgebra M
    toConcrete := 𝟙 _
    toGlobal := b
    concrete_qi := fun _ ↦ (RelativeAlgebra.weakEquivalences S).id_mem _
    global_qi := fun P ↦ ?_ }⟩
  apply algebra_weak_of_normalized
  change QuasiIso ((RelativeAlgebra.cochains S).map
    (((toAffine (deformedPresentationRings M)).app P) ≫ (affineToGlobal M).app P.ring))
  let f := (toAffine (deformedPresentationRings M)).app P
  let k : (deformedPresentationRing ⋙ affineExtension (deformedPresentationRings M)).obj P ⟶
      (smoothSpecB ⋙ deformedGlobalRings M).obj P.ring := (affineToGlobal M).app P.ring
  have hk : QuasiIso ((RelativeAlgebra.cochains S).map k) := affineToGlobal_quasiIso M P.ring
  exact (Functor.map_comp (RelativeAlgebra.cochains S) f k).symm ▸
    quasiIso_comp _ _ (hφ := toAffine_quasiIso M P) (hφ' := hk)

end Functoriality

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. The global algebra and its natural
comparison on presentations. This comparison intertwines the maps for every affine
algebra homomorphism preserving the chosen generators. -/
theorem deformedDeRham_functorial :
    ∃ G : DeformedDeRhamAlgebraModel M,
      let L := (moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
      let W := ChainAlgebra.evaluation (CommRingCat.of S) ⋙ L
      let A := (deformedPresentationRing ⋙ smoothSpecB (H := H) ⋙ G.G) ⋙ W
      let C := deformedPresentationRings M ⋙ RelativeAlgebra.cochains S ⋙
        ComplexShape.embeddingUpNat.extendFunctor _ ⋙ L
      ∃ e : ∀ P, C.obj P ≅ A.obj P,
        (∀ P, W.map (G.toConcrete.app P) ≫
            L.map ((RelativeAlgebra.κ S).app ((deformedPresentationRings M).obj P)) ≫ (e P).hom =
          W.map (G.toGlobal.app P)) ∧
        ∀ {P Q} (f : P ⟶ Q), C.map f ≫ (e Q).hom = (e P).hom ≫ A.map f := by
  obtain ⟨G⟩ := deformedDeRham_model_exists M
  exact ⟨G, deformedDeRham_presentation_comparison M G⟩

section SpecialFibreHelpers

open CochainComplex DeformedDeRhamReduction CochainComplex.DerivedExtensionScalars

section Resolution

private theorem natural_sections (G : DeformedDeRhamAlgebraModel M) :
    let specializedG := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
      derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ⋙
      (moduleCatLift (𝓞 H)).mapDerivedCategory
    let t : ULift.{1} S := ULift.up PowerSeries.X
    let R := (ModuleCat.restrictScalars.{1} (uliftRingHom
      (PowerSeries.C (R := 𝓞 H)))).mapDerivedCategory
    Nonempty (specializedG ≅ smoothBEtaleSectionsComplex G.resolution ⋙
      parameterCone t ⋙ DerivedCategory.Q ⋙ R) := by
  intro specializedG t R
  obtain ⟨a⟩ := natural_specialization (B := 𝓞 H)
  let e := Functor.isoWhiskerLeft (G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S)) a
  let b := Functor.whiskerRight G.toResolution (parameterCone t ⋙ DerivedCategory.Q)
  have h (X) : IsIso (b.app X) := cone_inverts t _ (G.toResolution_qi X.unop)
  have := NatIso.isIso_of_isIso_app b
  exact ⟨e ≪≫ Functor.isoWhiskerRight (asIso b) R⟩

end Resolution

section GlobalCone

local notation "coeff" => uliftRingHom (PowerSeries.C (R := 𝓞 H))

attribute [local instance] instRestrictSmoothBEtaleZero

private theorem flat_constants (R : Type) [CommRing R] [IsDedekindDomain R] :
    (PowerSeries.C (R := R)).Flat := by
  have : Module.IsTorsionFree R (PowerSeries R) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr PowerSeries.C_injective
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R (PowerSeries R))

private theorem flat_lift {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (hf : f.Flat) : (uliftRingHom f).Flat := RingHom.Flat.ulift_iff.{1,1}.mpr hf

private theorem flat_coeff : (coeff).Flat :=
  flat_lift (PowerSeries.C (R := 𝓞 H)) (flat_constants (𝓞 H))

private instance instRestrictionAdd (Λ : Type) [CommRing Λ]
    (X : (smoothBSchemes H).FullSubcategory) : (restrictSmoothBEtale Λ X).Additive where
  map_add := rfl

private def reducedResolution (I : SmoothBEtaleResolution H S) :
    SmoothBEtaleResolution H (𝓞 H) where
  complex := ((restrictSheafCoefficients (smoothBEtaleTopology H)
    (coeff)).mapHomologicalComplex (.up ℤ)).obj
      (mappingCone ((ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 I.complex))
  injective := flat_restrict_injective (smoothBEtaleTopology H) (coeff) (flat_coeff (H := H)) _
    (cone_injective I.injective ((ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 I.complex))
  injective_restrict X := by
    let f := (ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 I.complex
    let U := restrictSmoothBEtale S X
    let L := U.mapHomologicalComplex (.up ℤ)
    have hi : CochainComplex.IsKInjective (L.obj (mappingCone f)) :=
      (isKInjective_iff_of_iso (mappingCone.mapHomologicalComplexIso f U)).mpr
        (cone_injective (I.injective_restrict X) (L.map f))
    exact flat_restrict_injective X.obj.left.smallEtaleTopology (coeff) (flat_coeff (H := H)) _ hi

-- Naturality in the additive functor, as in StacksFrontier UniformDerivedReduction.
private instance eval_add (X : (smoothBSchemes H).FullSubcategoryᵒᵖ) :
    (evalSmoothBEtale S X).Additive where
  map_add := rfl

private def coneResolution (I : SmoothBEtaleResolution H S) : SmoothBEtaleResolution H S where
  complex := mappingCone ((ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 I.complex)
  injective := cone_injective I.injective _
  injective_restrict X := by
    let f := (ULift.up PowerSeries.X : ULift.{1} S) • 𝟙 I.complex
    let U := restrictSmoothBEtale S X
    exact (isKInjective_iff_of_iso (mappingCone.mapHomologicalComplexIso f U)).mpr
      (cone_injective (I.injective_restrict X) ((U.mapHomologicalComplex (.up ℤ)).map f))

private theorem sections_cone (I : SmoothBEtaleResolution H S) :
    let t : ULift.{1} S := ULift.up PowerSeries.X
    Nonempty (smoothBEtaleSectionsComplex (coneResolution I) ≅
      smoothBEtaleSectionsComplex I ⋙ parameterCone t) := by
  intro t
  let f := t • 𝟙 I.complex
  let E := evalSmoothBEtale (H := H) S
  refine ⟨NatIso.ofComponents (fun X ↦ mappingCone.mapHomologicalComplexIso f (E X)) ?_⟩
  intro X Y g
  exact (mapHomologicalComplexIso_naturality
    (evalSmoothBEtaleMap S g) f).symm

private theorem specialized_resolution (G : DeformedDeRhamAlgebraModel M) :
    Nonempty (G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
      derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ⋙
      (moduleCatLift (𝓞 H)).mapDerivedCategory ≅
      smoothBEtaleSections (reducedResolution G.resolution)) := by
  obtain ⟨a⟩ := natural_sections M G
  obtain ⟨b⟩ := sections_cone G.resolution
  let U := ModuleCat.restrictScalars.{1} (coeff)
  let c₁ := Functor.isoWhiskerRight b.symm (DerivedCategory.Q ⋙ U.mapDerivedCategory)
  let c₂ := Functor.isoWhiskerLeft (smoothBEtaleSectionsComplex
    (coneResolution G.resolution)) U.mapDerivedCategoryFactors
  exact ⟨a ≪≫ c₁ ≪≫ c₂⟩

end GlobalCone

section AffineReduction
attribute [local instance] instRestrictSmoothBEtaleZero

private def reducedG (G : DeformedDeRhamAlgebraModel M) :=
  G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
    (moduleCatLift S).mapHomologicalComplex (.up ℤ) ⋙ parameterCone (ULift.up PowerSeries.X : ULift.{1} S) ⋙
      (ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := 𝓞 H)))).mapHomologicalComplex (.up ℤ)

private theorem reduce_comparison (G : DeformedDeRhamAlgebraModel M) :
    ∃ a : reducedG M G ⟶ smoothBEtaleSectionsComplex (reducedResolution G.resolution),
      ∀ X, QuasiIso (a.app X) := by
  obtain ⟨e⟩ := sections_cone G.resolution
  let t : ULift.{1} S := ULift.up PowerSeries.X
  let L := (ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := 𝓞 H)))).mapHomologicalComplex (.up ℤ)
  let b := Functor.whiskerRight G.toResolution (parameterCone t) ≫ e.inv
  refine ⟨Functor.whiskerRight b L, fun X ↦ ?_⟩
  have h : QuasiIso ((parameterCone t).map (G.toResolution.app X)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
      (cone_inverts t _ (G.toResolution_qi X.unop))
  have hb : QuasiIso (b.app X) := quasiIso_comp ((parameterCone t).map (G.toResolution.app X)) (e.inv.app X) (hφ := h)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (b.app X)
    (ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := 𝓞 H))))

private def affineG (G : DeformedDeRhamAlgebraModel M) (X : (smoothBSchemes H).FullSubcategory) :=
  (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op ⋙ reducedG M G

private theorem restricted_cone_of_affine (G : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory)
    (I : CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ)
    (L : X.obj.left.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ)
    (a : L ⟶ affineG M G X) (b : L ⟶ affineSections X.obj.left I)
    (ha : ∀ U, QuasiIso (a.app U)) (hb : ∀ U, QuasiIso (b.app U)) :
    let res := (restrictSmoothBEtale (𝓞 H) X).mapHomologicalComplex (.up ℤ)
    Nonempty (DerivedCategory.Q.obj (res.obj (reducedResolution G.resolution).complex) ≅
      DerivedCategory.Q.obj I) := by
  intro res
  obtain ⟨u, hu⟩ := reduce_comparison M G
  let T := (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op
  let v : affineG M G X ⟶ affineSections X.obj.left
      (res.obj (reducedResolution G.resolution).complex) := Functor.whiskerLeft T u
  exact compare_affine X.obj.left (res.obj (reducedResolution G.resolution).complex) I L (a ≫ v) b
    (fun U ↦ quasiIso_comp (a.app U) (v.app U) (hφ := ha U) (hφ' := hu (T.obj U))) hb

end AffineReduction

private theorem reduction_site (X : (smoothBSchemes H).FullSubcategory) :
    let φ := PowerSeries.constantCoeff (R := 𝓞 H)
    let D := (derivedExtensionScalarsGeneral.{1,1,1} (uliftRingHom φ)).functor
    Nonempty (D.obj (deformedDeRham M X) ≅ D.obj (deformationSiteCohomology M X)) := by
  intro φ D
  rw [deformationSiteCohomology_def]
  let K := deformationSiteSheafComplex M X (deformationStructureSheaf M X)
  let t : ULift.{1} S := ULift.up PowerSeries.X
  have hi : IsIso (D.map (DerivedCategory.Q.map (derivedElemCompletionMap t K))) :=
    specialization_completion_general (uliftRingHom φ) t
      (congrArg ULift.up PowerSeries.constantCoeff_X) K
  exact ⟨(asIso (D.map (DerivedCategory.Q.map (derivedElemCompletionMap t K)))).symm⟩

private theorem specializedG_objectwise (G : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory) :
    let specializedG := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
      derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ⋙
      (moduleCatLift (𝓞 H)).mapDerivedCategory
    Nonempty (specializedG.obj (op X) ≅ ramifiedCrisCohomology M X.obj) := by
  intro specializedG
  let φ := PowerSeries.constantCoeff (R := 𝓞 H)
  let D := (derivedExtensionScalarsGeneral.{1,1,1} (uliftRingHom φ)).functor
  let K := (G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S)).obj (op X)
  let A := etaleHypercohomology X ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)
  obtain ⟨eK⟩ := special_lift (B := 𝓞 H) (DerivedCategory.Q.obj K)
  obtain ⟨eA⟩ := special_lift (B := 𝓞 H) A
  obtain ⟨e₁⟩ := reduction_site M X
  obtain ⟨e₂⟩ := deformationSite_comparison M X
  obtain ⟨e₃⟩ := ramifiedCris_comparison M X
  exact ⟨eK ≪≫ D.mapIso ((moduleCatLift S).mapDerivedCategoryFactors.app K ≪≫ G.underlying X) ≪≫
    e₁ ≪≫ D.mapIso e₂ ≪≫ eA.symm ≪≫ e₃⟩

section SpecialOnCharts

open DeformedDeRhamAffine DeformedDeRhamGlobal

local notation "AlgB" => ObjectProperty.FullSubcategory (smoothBAlgebras H)
local notation "T" => PowerSeries.constantCoeff (R := 𝓞 H)

attribute [local instance] genSets_filtered

attribute [local instance] instSmallColimits

private theorem descend_comparison {B : Type 1} [CommRing B]
    (A : DeformedPresentation (H := H) ⥤ CochainComplex (ModuleCat.{1} B) ℤ)
    (F : AlgB ⥤ CochainComplex (ModuleCat.{1} B) ℤ) (a : A ⟶ deformedPresentationRing ⋙ F)
    (ha : ∀ P, QuasiIso (a.app P)) :
    ∃ b : affineExtension A ⟶ F, ∀ R, QuasiIso (b.app R) := by
  obtain ⟨b, hb⟩ := descend_map A F a
  refine ⟨b, fun R ↦ quasiIso_desc (genIncl R ⋙ A) (b.app R) (fun V ↦ ?_)⟩
  rw [hb R V]
  exact ha _

private def cechAffine :=
  (smoothBAlgebras H).ι ⋙ specialCechFunctor M ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    (moduleCatLift (𝓞 H)).mapHomologicalComplex (.up ℤ)

section OrdinaryComparison

private theorem intrinsic_regular (R : AlgB) (n : ℕ) :
    IsSMulRegular (((adamsComplexFunctor M).obj R.obj).X n) (PowerSeries.X : S) := by
  classical
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} S)).obj ⦋n⦌
  let D := adamsCosimplicialDiagram M R.obj ⋙ ev
  let ic := preservesColimitIso ev (adamsCosimplicialDiagram M R.obj)
  have hC : ((adamsComplexFunctor M).obj R.obj).X n =
      ModuleCat.of S (ev.obj (colimit (adamsCosimplicialDiagram M R.obj))) := by
    rw [adamsComplexFunctor_obj, adamsCosimplicialFunctor_obj]
    rfl
  rw [hC]
  have hr : IsSMulRegular (↑(colimit D : CommAlgCat.{0} S)) (PowerSeries.X : S) := by
    refine regular_cofinal D _ fun U ↦ ?_
    obtain ⟨V⟩ := IsFiltered.nonempty (C := genSets R)
    have hgen : Algebra.adjoin (𝓞 H) (V.val : Set R.obj) = ⊤ := V.property
    let W : genSets R := ⟨V.val ∪ U,
      top_unique (hgen.symm.trans_le (Algebra.adjoin_mono (Finset.coe_subset.mpr
        Finset.subset_union_left)))⟩
    refine ⟨W.val, homOfLE Finset.subset_union_right, ?_⟩
    have he := congrArg (fun F ↦ F.obj ⦋n⦌) (adamsCosimplicialDiagram_obj M R.obj W.val)
    refine (congrArg (fun A : CommAlgCat S ↦ IsSMulRegular A (PowerSeries.X : S))
      (he.trans (adamsCosimplicial_obj M R.obj W.val ⦋n⦌))).mpr ?_
    exact (h_isSMulRegular_completions M R.property _ (vertex_surjective R W ⦋n⦌)).2.1
  exact IsSMulRegular.of_injective ic.hom.hom.toLinearMap
    (ConcreteCategory.bijective_of_isIso ic.hom).1 hr

end OrdinaryComparison

/-- Paper: Complete (III.4.2.4.2), p. 321, and Theorem III.4.2.4.2, p. 323.
After ordinary reduction of the alternating chart complex, comparison with the
ordinary reduction of the intrinsic Adams complex is natural in presentations.
This assertion only involves nonnegative complexes of small modules. -/
private theorem mixed_mod_h_to_adams :
    let E := (ModuleCat.extendScalars T).mapHomologicalComplex (.up ℕ)
    ∃ u : deformedPresentationRings M ⋙ alt S ⋙ E ⟶
        deformedPresentationRing ⋙ (smoothBAlgebras H).ι ⋙ adamsComplexFunctor M ⋙ E,
      ∀ P, QuasiIso (u.app P) := by
  intro E
  let u (P : DeformedPresentation (H := H)) := E.map (chartMap M P)
  have hu (P) : IsIso (u P) := chart_mod_iso M P
  let v (P : DeformedPresentation (H := H)) :=
    E.map (adamsComplexFromSet M P.ring.obj P.generators)
  refine ⟨{ app := fun P ↦ inv (u P) ≫ v P
            naturality := ?_ }, fun P ↦ ?_⟩
  · intro P Q f
    let g := adamsComplexOfSetMap M f.hom.hom.hom f.mapsGenerators
    let a := (deformedPresentationRings M ⋙ alt S).map f
    let b := (adamsComplexFunctor M).map f.hom.hom
    have ha : u P ≫ E.map a = E.map g ≫ u Q :=
      (E.map_comp _ _).symm.trans ((congrArg E.map (chart_natural M f).symm).trans (E.map_comp _ _))
    have hb : E.map g ≫ v Q = v P ≫ E.map b :=
      (E.map_comp _ _).symm.trans ((congrArg E.map (from_set_natural M f)).trans (E.map_comp _ _))
    change E.map a ≫ inv (u Q) ≫ v Q = (inv (u P) ≫ v P) ≫ E.map b
    rw [← cancel_epi (u P), ← Category.assoc, ha, Category.assoc,
      IsIso.hom_inv_id_assoc, hb, ← Category.assoc, IsIso.hom_inv_id_assoc]
  · have hv : QuasiIso (v P) := regular_mod_qi _
      (regular_adams M P.ring ⟨P.generators, P.generates⟩)
      (intrinsic_regular M P.ring)
      (adamsComplex_inclusion_quasiIso M P.ring P.generators P.generators
        P.generates (Finset.Subset.refl _)).2
    exact quasiIso_comp (inv (u P)) (v P) (hφ' := hv)

private theorem qi_post_iso {B : Type} [CommRing B] {X Y Z : CochainComplex (ModuleCat.{0} B) ℕ}
    (f : X ⟶ Y) (e : Y ≅ Z) (hf : QuasiIso f) : QuasiIso (f ≫ e.hom) :=
  quasiIso_comp f e.hom (hφ := hf)

private theorem chart_to_cech :
    ∃ a : deformedPresentationAlgebra M ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙
          reduce (𝓞 H) ⟶ deformedPresentationRing ⋙ cechAffine M,
      ∀ P, QuasiIso (a.app P) := by
  let Z := ComplexShape.embeddingUpNat
  let L := (moduleCatLift (𝓞 H)).mapHomologicalComplex (.up ℤ)
  let A := deformedPresentationRings M ⋙ alt S
  obtain ⟨p, hp⟩ := to_ordinary (𝓞 H)
  obtain ⟨u, hu⟩ := mixed_mod_h_to_adams M
  obtain ⟨e, _⟩ := adamsComplex_specialFibre_comparison M
  let a := Functor.whiskerRight (Functor.whiskerLeft (deformedPresentationRings M)
    (RelativeAlgebra.toAlternating S)) (reduce (𝓞 H))
  let b := Functor.whiskerLeft A p
  let k := u ≫ Functor.whiskerLeft deformedPresentationRing e.hom
  let d := Functor.whiskerRight k (Z.extendFunctor _ ⋙ L)
  refine ⟨a ≫ b ≫ d, fun P ↦ ?_⟩
  have ha : QuasiIso (a.app P) := reduce_qi _ _
    (RelativeAlgebra.quasiIso_toAlternating_app S ((deformedPresentationRings M).obj P))
  have hb : QuasiIso (b.app P) := hp _ (mixed_regular M P)
  have hk : QuasiIso (k.app P) :=
    qi_post_iso (u.app P) (e.app P.ring) (hu P)
  have := (HomologicalComplex.quasiIso_extendMap_iff (k.app P) Z).mpr hk
  have hd : QuasiIso (d.app P) := HomologicalComplex.quasiIso_map_of_preservesHomology
    (HomologicalComplex.extendMap (k.app P) Z) (moduleCatLift (𝓞 H))
  exact quasiIso_comp (a.app P) (b.app P ≫ d.app P) (hφ := ha)
    (hφ' := quasiIso_comp _ _ (hφ := hb) (hφ' := hd))

private theorem reduced_comparisons (G : DeformedDeRhamAlgebraModel M) :
    ∃ (L : AlgB ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ)
      (a : L ⟶ smoothSpecB (H := H) ⋙ reducedG M G) (b : L ⟶ cechAffine M),
      (∀ R, QuasiIso (a.app R)) ∧ ∀ R, QuasiIso (b.app R) := by
  let V := ChainAlgebra.evaluation (CommRingCat.of S)
  let W := V ⋙ reduce (𝓞 H)
  obtain ⟨d, hd⟩ := chart_to_cech M
  let u := Functor.whiskerRight G.toGlobal W
  let v := Functor.whiskerRight G.toConcrete W
  obtain ⟨a, ha⟩ := descend_comparison (G.common ⋙ W) (smoothSpecB ⋙ reducedG M G) u
    (fun P ↦ reduce_qi _ (V.map (G.toGlobal.app P)) (G.global_qi P))
  obtain ⟨b, hb⟩ := descend_comparison (G.common ⋙ W) (cechAffine M) (v ≫ d)
    (fun P ↦ quasiIso_comp (v.app P) (d.app P)
      (hφ := reduce_qi _ (V.map (G.toConcrete.app P)) (G.concrete_qi P)) (hφ' := hd P))
  exact ⟨_, a, b, ha, hb⟩

private theorem affine_charts (X : (smoothBSchemes H).FullSubcategory) :
    ∃ C : X.obj.left.AffineEtaleᵒᵖ ⥤ AlgB, Nonempty (C ⋙ smoothSpecB ≅
      (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op) := by
  let D := (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op
  let U := ObjectProperty.lift (smoothBSchemes H) (specBFunctor H)
    (fun R ↦ specBFunctor_smooth H R.unop)
  let h : U.FullyFaithful := Functor.FullyFaithful.ofCompFaithful
    (G := (smoothBSchemes H).ι) (specBFullyFaithful H)
  have : (smoothSpecB (H := H)).Full := h.rightOp.full
  have : (smoothSpecB (H := H)).Faithful := h.rightOp.faithful
  have he (V) : (smoothSpecB (H := H)).essImage (D.obj V) := by
    let f := V.unop.hom ≫ X.obj.hom
    let : Algebra (𝓞 H) V.unop.left.unop := (Scheme.Spec.preimage f).unop.hom.toAlgebra
    have : Etale V.unop.hom := V.unop.prop
    have : Smooth X.obj.hom := X.property
    have hs : Smooth (Spec.map (Scheme.Spec.preimage f).unop) := by
      change Smooth (Scheme.Spec.map (Scheme.Spec.preimage f))
      rw [Scheme.Spec.map_preimage f]
      exact (inferInstance : Smooth (V.unop.hom ≫ X.obj.hom))
    let R : AlgB := ⟨CommAlgCat.of (𝓞 H) V.unop.left.unop,
      RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp hs)⟩
    have eq : (specBFunctor H).obj (op R) = Over.mk f := by
      rw [specBFunctor_obj]
      exact congrArg Over.mk (Scheme.Spec.map_preimage f)
    refine ⟨R, ⟨?_⟩⟩
    exact ((smoothBSchemes H).isoMk (X := (D.obj V).unop) (Y := U.obj (op R))
      (eqToIso eq.symm)).op
  exact ⟨_, ⟨Functor.essImage.liftFunctorCompIso D smoothSpecB he⟩⟩

section IdentityEmbedding

open DeformedDeRhamCharts DeformationPresentations Pretriangulated

/-- Paper: Complete (III.4.2.3.4) and (III.4.2.3.9), pp. 317–319.
Reconstruction: on the small étale site, sheafifying the presentation complex
gives the derived limit of the normalized divided diagonals of the identity.
This only compares the two envelope models, without a crystalline pushforward. -/
private theorem cech_identity_limit (X : (smoothBSchemes H).FullSubcategory)
    [HasProduct (fun r : ℕ ↦ (embeddingNormalizedTower M (Y := X) (𝟙 X.obj)
      (isClosedImmersion_id X.obj.left) (ramifiedCrisStructureCrystal M X.obj)).obj (op r))] :
    IsDerivedLimit (embeddingNormalizedTower M (Y := X) (𝟙 X.obj)
      (isClosedImmersion_id X.obj.left) (ramifiedCrisStructureCrystal M X.obj))
      (DerivedCategory.Q.obj (chartSheaf X.obj.left (affineAlgebras X ⋙ cechAffine M))) := by
  sorry

private theorem cech_sheaf_comparison (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (DerivedCategory.Q.obj (chartSheaf X.obj.left (affineAlgebras X ⋙ cechAffine M)) ≅
      ramifiedCrisPushforward M (ramifiedCrisStructureCrystal M X.obj).sheaf) := by
  let K := ramifiedCrisStructureCrystal M X.obj
  let tower := embeddingNormalizedTower M (Y := X) (𝟙 X.obj) (isClosedImmersion_id X.obj.left) K
  obtain ⟨hp, I, h⟩ := ramifiedCris_embedding_hypercohomology M (Y := X)
    (𝟙 X.obj) (isClosedImmersion_id X.obj.left) K
  have : HasProduct (fun r : ℕ ↦ tower.obj (op r)) := hp
  obtain ⟨hi, _, ⟨e⟩, _⟩ := h
  obtain ⟨d⟩ := limit_unique tower (cech_identity_limit M X) hi
  exact ⟨d ≪≫ e.symm⟩

private def identify_charts (X : (smoothBSchemes H).FullSubcategory)
    (C : X.obj.left.AffineEtaleᵒᵖ ⥤ AlgB)
    (e : C ⋙ smoothSpecB ≅ (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op) :
    C ≅ affineAlgebras X := by
  have : (smoothSpecB (H := H)).Full := specFullyFaithful.full
  have : (smoothSpecB (H := H)).Faithful := specFullyFaithful.faithful
  exact Functor.fullyFaithfulCancelRight smoothSpecB (e ≪≫ (canonicalSpec X).symm)

/-- Paper: Complete Theorems III.4.2.3.1–III.4.2.3.2 and III.4.2.4.2, pp. 316–319, 323.
On affine étale charts, the special Čech–Alexander complex computes the
crystalline pushforward of the structure crystal, compatibly with restriction.
This comparison involves only the coefficient ring and the special envelopes. -/
private theorem cech_affine_crystalline (X : (smoothBSchemes H).FullSubcategory)
    (C : X.obj.left.AffineEtaleᵒᵖ ⥤ AlgB)
    (e : C ⋙ smoothSpecB ≅ (Scheme.AffineEtale.Spec X.obj.left).op ⋙ (smoothBEtaleChart X).op) :
    ∃ (I : CochainComplex (Sheaf X.obj.left.smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ)
      (b : C ⋙ cechAffine M ⟶ affineSections X.obj.left I),
      (∀ U, QuasiIso (b.app U)) ∧
        Nonempty (DerivedCategory.Q.obj I ≅ ramifiedCrisPushforward M
          (ramifiedCrisStructureCrystal M X.obj).sheaf) := by
  obtain ⟨I, a, ha, _, _, _⟩ := lifted_resolution X _ (adamsSpecialFibre_etaleHyperdescent M)
  obtain ⟨d⟩ := chartSheaf_iso X.obj.left (affineAlgebras X ⋙ cechAffine M) I a ha
  obtain ⟨k⟩ := cech_sheaf_comparison M X
  let u := Functor.isoWhiskerRight (identify_charts X C e) (cechAffine M)
  exact ⟨I, u.hom ≫ a, fun U ↦ quasiIso_comp (u.hom.app U) (a.app U) (hφ' := ha U),
    ⟨d ≪≫ k⟩⟩

end IdentityEmbedding

end SpecialOnCharts

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. On the affine étale basis of a
smooth X, compare the scalar-cone reduction of its algebra model with a complex
representing the ramified crystalline derived pushforward. The comparison is a
natural span of quasi-isomorphisms of complexes of sections. -/
private theorem deformedDeRham_specialFibre_affine_span (G : DeformedDeRhamAlgebraModel M)
    (X : (smoothBSchemes H).FullSubcategory) :
    ∃ (I : CochainComplex (Sheaf X.obj.left.smallEtaleTopology
        (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ)
      (L : X.obj.left.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℤ)
      (a : L ⟶ affineG M G X) (b : L ⟶ affineSections X.obj.left I),
      (∀ U, QuasiIso (a.app U)) ∧ (∀ U, QuasiIso (b.app U)) ∧
        Nonempty (DerivedCategory.Q.obj I ≅ ramifiedCrisPushforward M
          (ramifiedCrisStructureCrystal M X.obj).sheaf) := by
  obtain ⟨C, ⟨e⟩⟩ := affine_charts X
  obtain ⟨I, d, hd, hi⟩ := cech_affine_crystalline M X C e
  obtain ⟨L, a, b, ha, hb⟩ := reduced_comparisons M G
  let u := Functor.isoWhiskerRight e (reducedG M G)
  refine ⟨I, C ⋙ L, Functor.whiskerLeft C a ≫ u.hom, Functor.whiskerLeft C b ≫ d,
    fun U ↦ ?_, fun U ↦ ?_, hi⟩
  · exact quasiIso_comp (a.app (C.obj U)) (u.hom.app U) (hφ := ha _)
  · exact quasiIso_comp (b.app (C.obj U)) (d.app U) (hφ := hb _) (hφ' := hd U)

end SpecialFibreHelpers

/-- Paper: Complete Theorem III.4.2.4.2, p. 323. Specialization along the constant
coefficient map compares the section functors for the crystalline calculation
and for the normalized tower. Both section functors use pullback on a single
étale resolution and compute the indicated small-site objects on each scheme. -/
theorem deformedDeRham_specialFibre (G : DeformedDeRhamAlgebraModel M) :
    let specializedG := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S) ⋙ DerivedCategory.Q ⋙
      derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ⋙
      (moduleCatLift (𝓞 H)).mapDerivedCategory
    ∃ (Icris Itower : SmoothBEtaleResolution H (𝓞 H)),
      let crisSections := smoothBEtaleSections Icris
      let towerSections := smoothBEtaleSections Itower
      Nonempty (specializedG ≅ crisSections) ∧ Nonempty (crisSections ≅ towerSections) ∧
      ∀ X : (smoothBSchemes H).FullSubcategory,
        let C := ramifiedCrisStructureCrystal M X.obj
        let tower := embeddingNormalizedTower M (Y := X) (𝟙 X.obj)
          (isClosedImmersion_id X.obj.left) C
        let res := (restrictSmoothBEtale (𝓞 H) X).mapHomologicalComplex (ComplexShape.up ℤ)
        Nonempty (DerivedCategory.Q.obj (res.obj Icris.complex) ≅ ramifiedCrisPushforward M C.sheaf) ∧
        Nonempty (crisSections.obj (op X) ≅ ramifiedCrisCohomology M X.obj) ∧
        ∃ hp : HasProduct (fun r : ℕ ↦ tower.obj (op r)),
          letI := hp
          Pretriangulated.IsDerivedLimit tower (DerivedCategory.Q.obj (res.obj Itower.complex)) := by
  intro specializedG
  let I := reducedResolution G.resolution
  obtain ⟨a⟩ := specialized_resolution M G
  refine ⟨I, I, ⟨a⟩, ⟨Iso.refl _⟩, ?_⟩
  intro X C tower res
  obtain ⟨J, L, p, q, hp, hq, ⟨e⟩⟩ := deformedDeRham_specialFibre_affine_span M G X
  obtain ⟨u⟩ := restricted_cone_of_affine M G X J L p q hp hq
  let v := u ≪≫ e
  obtain ⟨e₀⟩ := specializedG_objectwise M G X
  obtain ⟨hprod, J', hJ', _, ⟨eJ'⟩, _⟩ :=
    ramifiedCris_embedding_hypercohomology M (Y := X) (𝟙 X.obj)
      (isClosedImmersion_id X.obj.left) C
  have := hprod
  exact ⟨⟨v⟩, ⟨(a.app (op X)).symm ≪≫ e₀⟩, hprod, hJ'.of_isoObj (v ≪≫ eJ').symm⟩

section RationalQDeRhamComparison

section TaylorUniqueness

private theorem integerPowerSeriesHom_ext {A : Type} [CommRing A]
    {f g : PowerSeries ℤ →+* PowerSeries A}
    (hf : f PowerSeries.X = -PowerSeries.X) (hg : g PowerSeries.X = -PowerSeries.X) :
    f = g := by
  have hpoly : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [show PowerSeries.C a = (a : PowerSeries ℤ) from map_intCast PowerSeries.C a,
        map_intCast, map_intCast]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        hf, hg]
  apply RingHom.ext
  intro s
  apply PowerSeries.ext
  intro n
  let p := PowerSeries.trunc (n + 1) s
  have hd : PowerSeries.X ^ (n + 1) ∣ s - (p : PowerSeries ℤ) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ ?_
    simp only [map_sub, Polynomial.coeff_coe, p, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]
  have hcoeff (k : PowerSeries ℤ →+* PowerSeries A) (hk : k PowerSeries.X = -PowerSeries.X) :
      PowerSeries.coeff n (k s) = PowerSeries.coeff n (k (p : PowerSeries ℤ)) := by
    have h := map_dvd k hd
    rw [map_pow, map_sub, hk] at h
    have hsign : (PowerSeries.X : PowerSeries A) ∣ -PowerSeries.X := dvd_neg.mpr dvd_rfl
    have hdiff := PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hsign (n + 1)).trans h)
      n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hdiff
  rw [hcoeff f hf, hcoeff g hg]
  exact congrArg (PowerSeries.coeff n) (RingHom.congr_fun hpoly p)

end TaylorUniqueness

/-- Existence and uniqueness of the continuous ring isomorphism
`AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ)` identifying
`q = Polynomial.X` with `1 - h` (and hence `Masullo.ADII.h = q - 1` with `-h`). -/
theorem existsUnique_qDeRhamBaseIso :
    ∃! e : AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ),
      e (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X := by
  obtain ⟨t, ht⟩ : ∃ t : AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+*
      PowerSeries ℤ, t (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = PowerSeries.X :=
    Masullo.ADI.completion_base
  let s := PowerSeries.rescale (-1 : ℤ)
  have hs : s.comp s = RingHom.id (PowerSeries ℤ) := by
    rw [show s = PowerSeries.rescale (-1 : ℤ) from rfl, ← PowerSeries.rescale_mul,
      neg_mul_neg, one_mul, PowerSeries.rescale_one]
  let σ := RingEquiv.ofRingHom s s hs hs
  let b := Rat.ringOfIntegersEquiv.symm
  let β : PowerSeries ℤ ≃+* PowerSeries (𝓞 ℚ) :=
    RingEquiv.ofRingHom (PowerSeries.map b.toRingHom) (PowerSeries.map b.symm.toRingHom)
      (by
        rw [← PowerSeries.map_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
        exact RingHom.ext fun p ↦ congrFun PowerSeries.map_id p)
      (by
        rw [← PowerSeries.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
        exact RingHom.ext fun p ↦ congrFun PowerSeries.map_id p)
  let e := (t.trans σ).trans β
  have eh : e (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
    change PowerSeries.map b.toRingHom (s (t (algebraMap (Polynomial ℤ) _ Masullo.ADII.h))) = _
    rw [ht, show s PowerSeries.X = -PowerSeries.X from PowerSeries.rescale_neg_one_X,
      map_neg, PowerSeries.map_X]
  have eq : e (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X := by
    change e (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = _ at eh
    rw [map_sub, map_one, map_sub, map_one] at eh
    linear_combination eh
  refine ⟨e, eq, fun e' he' ↦ ?_⟩
  have hx : t.symm PowerSeries.X = algebraMap (Polynomial ℤ) _ Masullo.ADII.h :=
    t.symm_apply_eq.mpr ht.symm
  have hx' : e' (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
    change e' (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = _
    rw [map_sub, map_one, map_sub, map_one, he']
    ring
  have h : e'.toRingHom.comp t.symm.toRingHom = e.toRingHom.comp t.symm.toRingHom :=
    integerPowerSeriesHom_ext (show e' (t.symm PowerSeries.X) = _ from hx ▸ hx')
      (show e (t.symm PowerSeries.X) = _ from hx ▸ eh)
  apply RingEquiv.ext
  intro x
  have hx'' := RingHom.congr_fun h (t x)
  change e' (t.symm (t x)) = e (t.symm (t x)) at hx''
  exact (congrArg e' (t.symm_apply_apply x)).symm.trans (hx''.trans (congrArg e (t.symm_apply_apply x)))

/-- Paper: Complete Theorem III.4.2.4.2, pp. 322–323. Canonical ring isomorphism between the
completed `q`-de Rham base ring `ℤ⟦q - 1⟧` of Part I and the formal disc `PowerSeries (𝓞 ℚ)`
in the canonical multiplicative parameter `q = 1 - h`. -/
def qDeRhamBaseIso :
    AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ) ≃+* PowerSeries (𝓞 ℚ) :=
  existsUnique_qDeRhamBaseIso.exists.choose

/-- `qDeRhamBaseIso` sends `q = Polynomial.X` to `1 - h`. -/
theorem qDeRhamBaseIso_X :
    qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X :=
  existsUnique_qDeRhamBaseIso.exists.choose_spec

/-- `qDeRhamBaseIso` sends `Masullo.ADII.h = q - 1` to `-h`. -/
theorem qDeRhamBaseIso_h :
    qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X := by
  change qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ (Polynomial.X - 1)) = -PowerSeries.X
  rw [map_sub, map_one, map_sub, map_one, qDeRhamBaseIso_X]
  ring

/-- Canonical isomorphism `Spec ℤ ⟶ Spec (𝓞 ℚ)` induced by `Rat.ringOfIntegersEquiv`. -/
@[expose] def specZToSpecOQ : Scheme.Spec.obj (op (CommRingCat.of ℤ)) ⟶ specB ℚ :=
  Scheme.Spec.map (CommRingCat.ofHom Rat.ringOfIntegersEquiv.toRingHom).op

private theorem smoothSchemeToRatB_smooth (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    AlgebraicGeometry.Smooth
      (specZIsTerminal.from Y.obj ≫ specZToSpecOQ) := by
  have hY : AlgebraicGeometry.Smooth (specZIsTerminal.from Y.obj) :=
    Y.property
  have hIso : AlgebraicGeometry.Smooth specZToSpecOQ := by
    change AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom Rat.ringOfIntegersEquiv.toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
    exact RingHom.Smooth.of_bijective Rat.ringOfIntegersEquiv.bijective
  exact MorphismProperty.comp_mem @AlgebraicGeometry.Smooth _ _ hY hIso

/-- View a smooth `ℤ`-scheme `Y` from Part I as a smooth `Spec (𝓞 ℚ)`-scheme via
`Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ`. -/
def smoothSchemeToRatB (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    (smoothBSchemes ℚ).FullSubcategory :=
  ⟨Over.mk (specZIsTerminal.from Y.obj ≫ specZToSpecOQ),
    smoothSchemeToRatB_smooth Y⟩

/-- Paper: Complete Theorem III.4.2.4.2 (comparison with Part I over `F = ℚ`), pp. 322–323.
For `F = H = ℚ` with the multiplicative choice of generators `c.pi u = u.asIdeal.absNorm`
(giving `groupSeries c = X + Y - X Y`, i.e., `q = 1 - h`), the integral deformed de Rham complex
`GΩ_Y` recovers the formal `q`-de Rham complex `Masullo.ADII.Site.derivedSections Y` of Part I
via `qDeRhamBaseIso`.

Deviation: The proof of Theorem III.4.2.4.2 on p. 323 writes `q = 1 + h` (E-056). In the canonical
parameter of Complete Example III.1.2.2.5 (`groupSeries c = X + Y - X Y`, matching
`DivisionSeries.lean`), `q = 1 - h` (so `Masullo.ADII.h = q - 1 ↦ -h`), and the two choices
differ by the sign involution `h ↦ -h` of `ℤ⟦h⟧`. -/
theorem deformedDeRham_eq_qDeRham_rat {gQ : Ground ℚ ℚ} {cQ : CoherentGenerators gQ}
    (MQ : IntegralModel cQ)
    (hpi : ∀ u : HeightOneSpectrum (𝓞 ℚ), cQ.pi u = (u.asIdeal.absNorm : 𝓞 ℚ))
    (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory) :
    let Sh := AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ)
    let resQ := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom qDeRhamBaseIso.symm.toRingHom)
    Nonempty (deformedDeRham MQ (smoothSchemeToRatB Y) ≅
      resQ.mapDerivedCategory.obj
        ((moduleCatLift Sh).mapDerivedCategory.obj (Masullo.ADII.Site.derivedSections Y))) := by
  sorry

end RationalQDeRhamComparison

end DeformedDeRham

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

section NonzeroDerivedSections

private theorem derived_isZero_of_faithful {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] (F : A ⥤ B) [F.Faithful] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : DerivedCategory A)
    (hX : IsZero (F.mapDerivedCategory.obj X)) : IsZero X := by
  let K := DerivedCategory.Q.objPreimage X
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let e := DerivedCategory.Q.objObjPreimageIso X
  have hL : IsZero (DerivedCategory.Q.obj L) :=
    hX.of_iso ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)
  have hK (n : ℤ) : K.ExactAt n := by
    have h := (DerivedCategory.homologyFunctor B n).map_isZero hL
    have h' : L.ExactAt n := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (h.of_iso ((DerivedCategory.homologyFunctorFactors B n).app L).symm)
    exact (ShortComplex.exact_map_iff_of_faithful (K.sc n) F).mp h'
  let Z : CochainComplex A ℤ := HomologicalComplex.zero
  have hZ : IsZero Z := HomologicalComplex.isZero_zero
  have hZexact : Z.Acyclic := Z.acyclic_of_isZero hZ
  have : QuasiIso (0 : K ⟶ Z) :=
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt' _ n (hZexact n)).mpr (hK n)⟩
  exact ((DerivedCategory.Q (C := A)).map_isZero hZ).of_iso
    (e.symm ≪≫ asIso (DerivedCategory.Q.map (0 : K ⟶ Z)))

end NonzeroDerivedSections

section AffineLineWitness

private def deformedWitnessLine : Masullo.ADII.Descent.smoothSchemes.FullSubcategory :=
  ⟨Spec (CommRingCat.of (Polynomial ℤ)), by
    change Smooth (specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))))
    rw [show specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) from specZIsTerminal.hom_ext _ _,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩⟩

private def rationalBaseTerminal : IsTerminal (specB ℚ) :=
  specZIsTerminal.ofIso (Scheme.Spec.mapIso Rat.ringOfIntegersEquiv.toCommRingCatIso.op)

private theorem deformedWitnessLine_retract (P : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
    (e : P.obj ≅ Spec (CommRingCat.of ℤ)) :
    Nonempty (Retract (smoothSchemeToRatB P) (smoothSchemeToRatB deformedWitnessLine)) := by
  let z := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))
  let a : (smoothSchemeToRatB P).obj.left ⟶ (smoothSchemeToRatB deformedWitnessLine).obj.left :=
    e.hom ≫ z
  let b : (smoothSchemeToRatB deformedWitnessLine).obj.left ⟶ (smoothSchemeToRatB P).obj.left :=
    specZIsTerminal.from _ ≫ e.inv
  have hab : a ≫ b = 𝟙 _ := by
    change (e.hom ≫ z) ≫ specZIsTerminal.from _ ≫ e.inv = _
    rw [Category.assoc, ← Category.assoc z, specZIsTerminal.hom_ext
      (z ≫ specZIsTerminal.from _) (𝟙 _), Category.id_comp, Iso.hom_inv_id]
    rfl
  refine ⟨⟨ObjectProperty.homMk (Over.homMk a (rationalBaseTerminal.hom_ext _ _)),
    ObjectProperty.homMk (Over.homMk b (rationalBaseTerminal.hom_ext _ _)), ?_⟩⟩
  exact ObjectProperty.hom_ext (smoothBSchemes ℚ) (Over.OverMorphism.ext hab)

private theorem deformedWitnessLine_nonzero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (hπ : ∀ v, c.pi v = (v.asIdeal.absNorm : 𝓞 ℚ))
    (G : DeformedDeRhamAlgebraModel M) : ¬ IsZero
      (deformedDeRham M (smoothSchemeToRatB deformedWitnessLine)) := by
  obtain ⟨_, _, _, P, _, e, _, _, hP, _⟩ := Masullo.ADII.Site.point_sections_witness
  let Sh := AdicCompletion (Ideal.span {Masullo.ADII.h}) (Polynomial ℤ)
  let resQ := ModuleCat.restrictScalars.{1, 1, 1} (uliftRingHom qDeRhamBaseIso.symm.toRingHom)
  have : (moduleCatLift Sh).Faithful :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} Sh ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := Sh)).toRingHom).Faithful)
  have hn : ¬ IsZero (deformedDeRham M (smoothSchemeToRatB P)) := by
    intro h
    have h' := h.of_iso (deformedDeRham_eq_qDeRham_rat M hπ P).some.symm
    exact hP (derived_isZero_of_faithful (moduleCatLift Sh) _
      (derived_isZero_of_faithful resQ _ h'))
  let W := G.G ⋙ ChainAlgebra.evaluation (CommRingCat.of (PowerSeries (𝓞 ℚ))) ⋙
    (moduleCatLift (PowerSeries (𝓞 ℚ))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  obtain ⟨r⟩ := deformedWitnessLine_retract P e
  intro h
  exact hn (((h.of_iso (G.underlying _)).of_retract (r.op.map W)).of_iso (G.underlying _).symm)

end AffineLineWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §III.4.2.4.2: over `F = H = ℚ` at
any rational prime `p`, we jointly construct the canonical multiplicative model `M` (with its
explicit cyclotomic division factor `d_{v,1}(h) = ∑_{k<p} (1 - h)^k`), the smooth affine line
`Y = Spec ℤ[x]` transported to `(smoothBSchemes ℚ).FullSubcategory` together with its integral
deformed de Rham object `GΩ_Y`, the base isomorphism `qDeRhamBaseIso` carrying `q ↦ 1 - h` and
`Masullo.ADII.h ↦ -h`, and a finite generating set `{X}` of `𝓞 ℚ[X]`. The same witness
asserts that the global algebra model and a global étale resolution are inhabited. -/
theorem deformedDeRham_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (M : IntegralModel c)
      (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (R : (smoothBAlgebras ℚ).FullSubcategory) (U : Finset R.obj),
      (∀ u : HeightOneSpectrum (𝓞 ℚ), c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧
      M.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k ∧
      Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ ∧
      qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Polynomial.X) = 1 - PowerSeries.X ∧
      qDeRhamBaseIso (algebraMap (Polynomial ℤ) _ Masullo.ADII.h) = -PowerSeries.X ∧
      AlgebraicGeometry.Smooth (smoothSchemeToRatB Y).obj.hom ∧
      Nonempty ((smoothSchemeToRatB Y).obj ≅ (specBFunctor ℚ).obj (op R)) ∧
      (1 : R.obj) ≠ 0 ∧
      𝟙 (deformedDeRham M (smoothSchemeToRatB Y)) ≠ 0 ∧
      Nonempty (DeformedDeRhamAlgebraModel M) ∧
      Nonempty (SmoothBEtaleResolution ℚ (𝓞 ℚ)) := by
  classical
  obtain ⟨g, c, v, _, M, _, _, hπ, _, _, _, _, hd, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  obtain ⟨G, _⟩ := deformedDeRham_functorial M
  obtain ⟨I, _, _⟩ := deformedDeRham_specialFibre M G
  let R : (smoothBAlgebras ℚ).FullSubcategory :=
    ⟨CommAlgCat.of (𝓞 ℚ) (Polynomial (𝓞 ℚ)), (⟨inferInstance, inferInstance⟩ :
      Algebra.Smooth (𝓞 ℚ) (Polynomial (𝓞 ℚ)))⟩
  let x : R.obj := Polynomial.X
  let U : Finset R.obj := {x}
  have hU : Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ := by
    rw [show (U : Set R.obj) = {x} from Finset.coe_singleton x]
    exact Polynomial.adjoin_X
  let e := Scheme.Spec.mapIso (Polynomial.mapEquiv Rat.ringOfIntegersEquiv).toCommRingCatIso.op
  have hR : (smoothSchemeToRatB deformedWitnessLine).obj ≅ (specBFunctor ℚ).obj (op R) := by
    rw [specBFunctor_obj]
    exact Over.isoMk e (rationalBaseTerminal.hom_ext _ _)
  refine ⟨g, c, v, M, deformedWitnessLine, R, U, hπ, hd, hU, qDeRhamBaseIso_X, qDeRhamBaseIso_h,
    (smoothSchemeToRatB deformedWitnessLine).property, ⟨hR⟩, ?_, ?_, ⟨G⟩, ⟨I⟩⟩
  · exact (one_ne_zero : (1 : Polynomial (𝓞 ℚ)) ≠ 0)
  · exact deformedWitnessLine_nonzero M hπ G ∘ (IsZero.iff_id_eq_zero _).mpr

end NonVacuityWitness


section DeformedDeRhamPublicAPI

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Characterizing equality for
`deformedDeRhamComplex`. -/
theorem deformedDeRhamComplex_def (X : (smoothBSchemes H).FullSubcategory) :
    deformedDeRhamComplex M X =
      derivedElemCompletion (ULift.up (PowerSeries.X : S))
        (deformationSiteSheafComplex M X (deformationStructureSheaf M X)) := by
  rfl

/-- Paper: Complete III.4.2.4.2, (III.4.2.4.5), p. 322. Characterizing equality for
`deformedDeRham`. -/
theorem deformedDeRham_def (X : (smoothBSchemes H).FullSubcategory) :
    deformedDeRham M X = DerivedCategory.Q.obj (deformedDeRhamComplex M X) := by
  rfl

end DeformedDeRhamPublicAPI

end Masullo.ADIII
