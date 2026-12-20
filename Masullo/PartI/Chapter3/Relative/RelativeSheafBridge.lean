module

public import Masullo.PartI.Chapter3.Relative.RelativeBridge
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Limits.Connected
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-! The cohomology `Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})` of Complete Theorem I.3.5.5.1 and Corollary
I.3.5.5.2, pp. 107–109, for the printed complex of equation (I.3.5.5.1), p. 107.

* `taylorCompletionComplex` is a strictly functorial model of `K ↦ Rlim_m (K ⊗ᴸ_ℋ S/(hᵐ))`.
* `qOmegaPresheaf F` is the functor `E ↦ qΩ_{E/R} = Rlim_m (C_ℋ(E/A₀) ⊗ᴸ_ℋ S/(hᵐ))` with values in
  complexes; `qOmegaPresheaf_isDerivedLimit` identifies it with the derived limit.
* `zigzagLeft F` and `zigzagRight F` are natural maps of complexes, quasi-isomorphisms for every
  smooth `E`, joining it to the strict `R⟦h⟧`-linear model `relativeComplex F`.
* `qOmegaX F f` is its sheafification on `X_ét`, `printedRelCoh F f j` is the cohomology of the
  derived global sections, and `printedRelCohIso F f j` compares it with the strict model.
* `printedRelCoh_finite_projective` is the global part of the theorem, and
  `printedRelCoh_gaussManin` is the corollary, both on `Hʲ(X_ét, qΩ_{X/R})`. -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits Pretriangulated CochainComplex CountableMilnorTower
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "C" => CochainComplex (ModuleCat Habiro) ℤ
local notation "Q" => DerivedCategory.Q
local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "H" => algebraMap S Habiro h

section TaylorTower

/-- The mapping cone of multiplication by `hⁿ`, a strict model of `K ⊗ᴸ_ℋ ℋ/(hⁿ)`, functorial
in the complex `K`. -/
@[expose] def taylorConeStage (n : ℕ) : C ⥤ C where
  obj K := mappingCone (ι (h ^ n) • 𝟙 K)
  map f := mappingCone.map _ _ f f (by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The square defining the transition of the cones of `hⁿ`. -/
theorem taylorConeStep_square (K : C) (n : ℕ) :
    (ι (h ^ (n + 1)) • 𝟙 K) ≫ 𝟙 K = (H • 𝟙 K) ≫ (ι (h ^ n) • 𝟙 K) := by
  rw [pow_succ', map_mul, Category.comp_id, Linear.comp_smul, Category.comp_id, mul_smul,
    smul_comm]

/-- The transition `cone(hⁿ⁺¹) ⟶ cone(hⁿ)` given by `h` on the source and the identity on the
target. -/
@[expose] def taylorConeStep (n : ℕ) : taylorConeStage (n + 1) ⟶ taylorConeStage n where
  app K := mappingCone.map _ _ (H • 𝟙 K) (𝟙 K) (taylorConeStep_square K n)
  naturality K L f := by
    dsimp only [taylorConeStage]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The tower of the cones of `hⁿ`, functorial in the complex. -/
@[expose] def taylorConeTower : C ⥤ (ℕᵒᵖ ⥤ C) :=
  (Functor.ofOpSequence taylorConeStep).flip

/-- The transitions of the tower of cones are `taylorConeStep`. -/
theorem taylorConeTower_step (K : C) (n : ℕ) :
    (taylorConeTower.obj K).map (homOfLE (Nat.le_succ n)).op = (taylorConeStep n).app K := by
  change ((Functor.ofOpSequence taylorConeStep).map _).app K = _
  rw [Functor.ofOpSequence_map_homOfLE_succ]

private def p28rsb_augmentation (K : C) :
    (Functor.const ℕᵒᵖ).obj K ⟶ taylorConeTower.obj K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (ι (h ^ n) • 𝟙 K)) (fun n => by
    rw [taylorConeTower_step]
    exact (mappingCone.triangleMap _ _ _ _ (taylorConeStep_square K n)).comm₂.symm)

private def p28rsb_scalarTower (K : C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => H • 𝟙 K)

private def p28rsb_projection (K : C) :
    taylorConeTower.obj K ⟶ p28rsb_scalarTower (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (ι (h ^ n) • 𝟙 K)).mor₃) (fun n => by
    rw [taylorConeTower_step]
    unfold p28rsb_scalarTower
    erw [Functor.ofOpSequence_map_homOfLE_succ]
    have he := (mappingCone.triangleMap _ _ _ _ (taylorConeStep_square K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (H • 𝟙 K)⟦(1 : ℤ)⟧' at he
    rw [Functor.map_smul, (CategoryTheory.shiftFunctor C (1 : ℤ)).map_id] at he
    exact he)

private def p28rsb_sequence (K : C) : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk (p28rsb_augmentation K) (p28rsb_projection K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (ι (h ^ n.unop) • 𝟙 K)).zero)

private theorem p28rsb_sequence_exact (K : C) : (p28rsb_sequence K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (ι (h ^ n.unop) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

private def p28rsb_constantUnit (K : C) :
    K ⟶ countableMilnorFunctor.obj ((Functor.const ℕᵒᵖ).obj K) :=
  (TowerAugmentation.ofCone (constCone ℕᵒᵖ K)).augmentationMap

private theorem p28rsb_constantUnit_quasiIso (K : C) : QuasiIso (p28rsb_constantUnit K) := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)

private theorem p28rsb_constantUnit_naturality {K L : C} (f : K ⟶ L) :
    f ≫ p28rsb_constantUnit L =
      p28rsb_constantUnit K ≫ countableMilnorFunctor.map ((Functor.const ℕᵒᵖ).map f) :=
  TowerAugmentation.augmentationMap_naturality (TowerAugmentation.ofCone (constCone ℕᵒᵖ K))
    (TowerAugmentation.ofCone (constCone ℕᵒᵖ L)) f ((Functor.const ℕᵒᵖ).map f) (fun _ =>
    (Category.comp_id f).trans (Category.id_comp f).symm)

private theorem p28rsb_augmentation_naturality {K L : C} (f : K ⟶ L) :
    (Functor.const ℕᵒᵖ).map f ≫ p28rsb_augmentation L =
      p28rsb_augmentation K ≫ taylorConeTower.map f := by
  apply NatTrans.ext
  funext n
  have e : (ι (h ^ n.unop) • 𝟙 K) ≫ f = f ≫ (ι (h ^ n.unop) • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  exact (mappingCone.triangleMap _ _ _ _ e).comm₂.symm

end TaylorTower

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. Strict cochain model of derived `h`-adic
completion `K ↦ Rlim_m (K ⊗ᴸ_ℋ S/(hᵐ))`: the Milnor mapping fibre of the tower of the cones of
`hᵐ`. It is an endofunctor of cochain complexes, so it applies to presheaves of complexes. -/
def taylorCompletionComplex : C ⥤ C :=
  taylorConeTower ⋙ countableMilnorFunctor

/-- The strict completion is the Milnor construction on the tower of cones. -/
theorem taylorCompletionComplex_def :
    taylorCompletionComplex = taylorConeTower ⋙ countableMilnorFunctor := by rfl

/-- The strict augmentation `K ⟶ Rlim_m cone(hᵐ)` induced by the inclusions into the cones. -/
def taylorCompletionComplexUnit : 𝟭 C ⟶ taylorCompletionComplex where
  app K := p28rsb_constantUnit K ≫ countableMilnorFunctor.map (p28rsb_augmentation K)
  naturality K L f := by
    dsimp only [Functor.id_map, taylorCompletionComplex, Functor.comp_map]
    erw [← Category.assoc, p28rsb_constantUnit_naturality, Category.assoc, ← Functor.map_comp,
      p28rsb_augmentation_naturality, Functor.map_comp, Category.assoc]
    rfl

section TaylorComparison

private def p28rsb_shift (X : D) : (∏ᶜ fun _ : ℕ => X) ⟶ ∏ᶜ fun _ : ℕ => X :=
  Pi.lift fun n => Pi.π (fun _ : ℕ => X) (n + 1)

private theorem p28rsb_difference (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    (Pi.lift fun n : ℕ =>
      Pi.π (fun k : ℕ => (Q).obj ((p28rsb_scalarTower K).obj ⟨k⟩)) n -
        Pi.π (fun k : ℕ => (Q).obj ((p28rsb_scalarTower K).obj ⟨k⟩)) (n + 1) ≫
        (Q).map ((p28rsb_scalarTower K).map (homOfLE (Nat.le_succ n)).op)) =
      𝟙 _ - (H • 𝟙 _) ≫ p28rsb_shift ((Q).obj K) := by
  apply Pi.hom_ext
  intro n
  erw [Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp]
  unfold p28rsb_scalarTower p28rsb_shift
  erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.map_smul, (Q).map_id, Linear.comp_smul,
    Category.comp_id, Category.assoc, Pi.lift_comp_π, Linear.smul_comp, Category.id_comp]
  rfl

private theorem p28rsb_difference_invertible (X : D) (G : D ⥤ D) [G.Additive]
    (hz : G.map (H • 𝟙 (∏ᶜ fun _ : ℕ => X)) = 0) :
    IsIso (G.map (𝟙 _ - (H • 𝟙 _) ≫ p28rsb_shift X)) := by
  rw [G.map_sub, G.map_comp, hz, zero_comp, sub_zero, G.map_id]
  infer_instance

private theorem p28rsb_scalar_zero (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (G : D ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ X, G.map (H • 𝟙 X) = 0) :
    IsZero (G.obj ((Q).obj (countableMilnorFunctor.obj (p28rsb_scalarTower K)))) := by
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 (p28rsb_scalarTower K)
  apply (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _ hd)).mpr
  change IsIso (G.map (Pi.lift fun n : ℕ =>
    Pi.π (fun k : ℕ => (Q).obj ((p28rsb_scalarTower K).obj ⟨k⟩)) n -
      Pi.π (fun k : ℕ => (Q).obj ((p28rsb_scalarTower K).obj ⟨k⟩)) (n + 1) ≫
      (Q).map ((p28rsb_scalarTower K).map (homOfLE (Nat.le_succ n)).op)))
  rw [p28rsb_difference]
  exact p28rsb_difference_invertible _ G (hz _)

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. The strict augmentation is an
equivalence modulo `h`, on arbitrary unbounded complexes. -/
theorem taylorCompletionComplexUnit_reduction
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsIso ((derivedReduction H).map ((Q).map (taylorCompletionComplexUnit.app K))) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  have hd := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (p28rsb_sequence_exact K))
  have hi : IsIso (G.map ((Q).map (countableMilnorFunctor.map (p28rsb_augmentation K)))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).mp
      (p28rsb_scalar_zero (K⟦(1 : ℤ)⟧) G (derivedReduction_map_scalar _))
  have := p28rsb_constantUnit_quasiIso K
  change IsIso (G.map ((Q).map (p28rsb_constantUnit K ≫
    countableMilnorFunctor.map (p28rsb_augmentation K))))
  rw [(Q).map_comp, G.map_comp]
  infer_instance

private theorem p28rsb_cone_square_zero {X Y : D} {r : Habiro} {v : X ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (r • 𝟙 X) v w ∈ distTriang D) : (r * r) • 𝟙 Y = 0 := by
  have hv : (r • 𝟙 X) ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have h₃ : w ≫ (r • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hv
  rw [Functor.map_smul, (CategoryTheory.shiftFunctor D (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at h₃
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hd (r • 𝟙 Y) (by
    change (r • 𝟙 Y) ≫ w = 0
    rw [Linear.smul_comp, Category.id_comp, h₃])
  change r • 𝟙 Y = g ≫ v at hg
  rw [mul_smul, hg, ← Linear.comp_smul, hv, comp_zero]

/-- The strict Taylor completion is derived `h`-complete. -/
theorem taylorCompletionComplex_complete (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsDerivedCompleteAt ((Q).obj (taylorCompletionComplex.obj K)) H := by
  obtain ⟨δ, hd⟩ := map_quasiIso_and_milnor_triangle.2 (taylorConeTower.obj K)
  have hterm (n : ℕ) : IsDerivedCompleteAt ((Q).obj ((taylorConeTower.obj K).obj ⟨n⟩)) H := by
    have ht := DerivedCategory.mappingCone_triangle_distinguished (ι (h ^ n) • 𝟙 K)
    have he : ι (h ^ n) • 𝟙 ((Q).obj K) = (Q).map (ι (h ^ n) • 𝟙 K) := by
      rw [Functor.map_smul, (Q).map_id]
    have hz := p28rsb_cone_square_zero (X := (Q).obj K) (r := ι (h ^ n))
      (v := ((Q).mapTriangle.obj (mappingCone.triangle (ι (h ^ n) • 𝟙 K))).mor₂)
      (w := ((Q).mapTriangle.obj (mappingCone.triangle (ι (h ^ n) • 𝟙 K))).mor₃)
      (by rw [he]; exact ht)
    apply isDerivedCompleteAt_of_isNilpotent
    refine ⟨n + n, CategoryTheory.End.ext ?_⟩
    rw [smul_id_pow, pow_add, ← map_pow]
    exact hz
  have hp := isDerivedCompleteAt_pi hterm
  exact isDerivedCompleteAt_of_distTriang hd hp hp

/-- The strict model localizes to the derived completion functor, by an isomorphism carrying
one unit to the other. -/
def taylorCompletionComplexIso (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    taylorCompletionFunctor.obj ((Q).obj K) ≅ (Q).obj (taylorCompletionComplex.obj K) :=
  haveI := isIso_taylorCompletionFunctor_map (taylorCompletionComplexUnit_reduction K)
  haveI := isIso_taylorCompletionUnit_app (taylorCompletionComplex_complete K)
  asIso (taylorCompletionFunctor.map ((Q).map (taylorCompletionComplexUnit.app K))) ≪≫
    (asIso (taylorCompletionUnit.app ((Q).obj (taylorCompletionComplex.obj K)))).symm

/-- The identification with the derived completion carries one unit to the other. -/
theorem taylorCompletionComplexIso_unit (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    taylorCompletionUnit.app ((Q).obj K) ≫ (taylorCompletionComplexIso K).hom =
      (Q).map (taylorCompletionComplexUnit.app K) := by
  have := isIso_taylorCompletionUnit_app (taylorCompletionComplex_complete K)
  have hn := taylorCompletionUnit.naturality ((Q).map (taylorCompletionComplexUnit.app K))
  change (Q).map (taylorCompletionComplexUnit.app K) ≫ taylorCompletionUnit.app _ =
    taylorCompletionUnit.app _ ≫ taylorCompletionFunctor.map _ at hn
  exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).mpr hn.symm)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The strict model computes the derived limit
`Rlim_m (K ⊗ᴸ_ℋ ℋ/(hᵐ))`, by its Milnor triangle over the actual derived quotients. -/
theorem taylorCompletionComplex_isTaylorCompletion
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsTaylorCompletion ((Q).obj K) ((Q).obj (taylorCompletionComplex.obj K)) :=
  Scholze.RelativeTotal.transportLimit (Iso.refl _) (taylorCompletionComplexIso K).symm
    (isTaylorCompletion_obj _)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The strict model computes
`Rlim_m (K ⊗ᴸ_ℋ S/(hᵐ))`, with `ℋ` acting on `S/(hᵐ)` through the finite Taylor maps. -/
theorem taylorCompletionComplex_isDerivedLimit
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsDerivedLimit ((Scholze.RelativeTotal.tensorTower
      Scholze.RelativeTotal.polynomialTower).obj ((Q).obj K))
      ((Q).obj (taylorCompletionComplex.obj K)) :=
  Scholze.RelativeTotal.polynomial_limit (taylorCompletionComplex_isTaylorCompletion K)

/-- The strict completion inverts every map which is an equivalence modulo `h`. -/
theorem taylorCompletionComplex_map_quasiIso {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (f : K ⟶ L) (hf : IsIso ((derivedReduction H).map ((Q).map f))) :
    QuasiIso (taylorCompletionComplex.map f) := by
  have hi := isIso_taylorCompletionFunctor_map hf
  have hc : taylorCompletionFunctor.map ((Q).map f) ≫ (taylorCompletionComplexIso L).hom =
      (taylorCompletionComplexIso K).hom ≫ (Q).map (taylorCompletionComplex.map f) := by
    apply (taylorCompletionUnit_bijective ((Q).obj K)
      (taylorCompletionComplex_complete L)).injective
    have hn := taylorCompletionUnit.naturality ((Q).map f)
    change (Q).map f ≫ taylorCompletionUnit.app _ = taylorCompletionUnit.app _ ≫ _ at hn
    change taylorCompletionUnit.app _ ≫ _ ≫ _ = taylorCompletionUnit.app _ ≫ _ ≫ _
    rw [← Category.assoc, ← hn, Category.assoc, taylorCompletionComplexIso_unit,
      ← Category.assoc, taylorCompletionComplexIso_unit, ← (Q).map_comp, ← (Q).map_comp]
    exact congrArg (Q).map (taylorCompletionComplexUnit.naturality f)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← isIso_comp_left_iff
    (taylorCompletionComplexIso K).hom, ← hc]
  infer_instance

/-- The strict augmentation is a quasi-isomorphism on derived `h`-complete complexes. -/
theorem taylorCompletionComplexUnit_quasiIso {K : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hK : IsDerivedCompleteAt ((Q).obj K) H) : QuasiIso (taylorCompletionComplexUnit.app K) := by
  have := isIso_taylorCompletionUnit_app hK
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← taylorCompletionComplexIso_unit]
  infer_instance

end TaylorComparison

section TaylorBound

private theorem p28rsb_towerProduct_bound (F : ℕᵒᵖ ⥤ C) (b : ℤ)
    (hF : ∀ n : ℕ, (F.obj ⟨n⟩).IsStrictlyGE b) :
    (towerProductObj F).IsStrictlyGE b := by
  rw [isStrictlyGE_iff]
  intro i hi
  have hz (n : ℕ) : Subsingleton ((F.obj ⟨n⟩).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp ((F.obj ⟨n⟩).isZero_of_isStrictlyGE b i hi)
  let e : (towerProductObj F).X i ≅ ModuleCat.of Habiro (∀ n : ℕ, (F.obj ⟨n⟩).X i) :=
    PreservesProduct.iso (HomologicalComplex.eval _ _ i) (fun n : ℕ => F.obj ⟨n⟩) ≪≫
      ModuleCat.piIsoPi _
  exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (∀ n : ℕ, (F.obj ⟨n⟩).X i)))) e

/-- The strict Taylor completion lowers a strict lower bound by at most one. -/
theorem taylorCompletionComplex_isStrictlyGE (K : C) (b : ℤ) [K.IsStrictlyGE b] :
    (taylorCompletionComplex.obj K).IsStrictlyGE (b - 1) := by
  have ht : (towerProductObj (taylorConeTower.obj K)).IsStrictlyGE (b - 1) :=
    p28rsb_towerProduct_bound _ _ (fun n =>
      isStrictlyGE_mappingCone (ι (h ^ n) • 𝟙 K) b b (b - 1))
  let f := oneMinusShift (taylorConeTower.obj K)
  have hc := isStrictlyGE_mappingCone f (b - 1) (b - 1) (b - 2)
  exact (mappingCone f).isStrictlyGE_shift (b - 2) (-1) (b - 1) (by omega)

end TaylorBound

end Masullo.ADII.Hab

namespace Masullo.ADII.Scholze.RelativeSheafBridge

section Hypercohomology

open CategoryTheory Limits HomologicalComplex CochainComplex
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']

/-- Hypercohomology `K ↦ Hʲ(RG(K))` on bounded below complexes indexed by the integers. -/
@[expose] def plusHyper (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ) :
    CochainComplex.Plus C ⥤ D :=
  DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor D j

/-- On nonnegative complexes this is the functor `hyper` used for relative cohomology. -/
theorem hyper_eq_plusHyper (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ) :
    hyper G j = bounded C ⋙ plusHyper G j := by rfl

/-- Hypercohomology inverts quasi-isomorphisms. -/
theorem plusHyper_map_isIso (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ)
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (hf : QuasiIso f.hom) :
    IsIso ((plusHyper G j).map f) := by
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) _ hf
  unfold plusHyper
  simp only [Functor.comp_map]
  infer_instance

/-- The cohomology `Hʲ(G(K))` of the complex obtained by applying `G` termwise. -/
@[expose] def termwiseCohomology (G : C ⥤ D) [G.Additive] (j : ℤ) : CochainComplex.Plus C ⥤ D :=
  G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D upZ j

/-- The canonical map `Hʲ(G(K)) ⟶ Hʲ(RG(K))`. -/
@[expose] def termwiseUnit (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ) :
    termwiseCohomology G j ⟶ plusHyper G j :=
  Functor.whiskerLeft (G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D)
      (DerivedCategory.homologyFunctorFactors D j).inv ≫
    Functor.whiskerRight G.rightDerivedFunctorPlusUnit
      (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j)

/-- Complexes of injectives compute hypercohomology. -/
theorem termwiseUnit_isIso (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ)
    (I : CochainComplex.Plus C) (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso ((termwiseUnit G j).app I) := by
  obtain ⟨I, b, hb⟩ := I
  let L := HomologicalComplex.liftObjectProperty (isInjective C) I hI
  have hL : CochainComplex.IsStrictlyGE L b := by
    rwa [← isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  let K : CochainComplex.Plus (InjectiveObject C) := ⟨L, b, hL⟩
  have h : IsIso (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) := inferInstance
  have h' : IsIso ((DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j).map
      (G.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))) :=
    inferInstance
  have h₀ : IsIso ((DerivedCategory.homologyFunctorFactors D j).inv.app
      ((G.mapHomologicalComplex upZ).obj I)) := inferInstance
  exact IsIso.comp_isIso' h₀ h'

private def p28rsb_RH (G : C ⥤ D) [G.Additive] [EnoughInjectives C] (j : ℤ) :
    DerivedCategory.Plus C ⥤ D :=
  G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor D j

private theorem p28rsb_derives (T : CochainComplex.Plus C ⥤ D')
    (hT : ∀ {K L : CochainComplex.Plus C} (f : K ⟶ L),
      homotopyEquivalences C upZ f.hom → IsIso (T.map f)) :
    (CochainComplex.Plus.localizerMorphism C).Derives T := by
  intro K L f hf
  rw [HomotopyCategory.Plus.inverseImage_quasiIso_mapCochainComplexPlus_injectiveObjectι] at hf
  exact hT _ ((InjectiveObject.ι C).homotopyEquivalences_mapCochainComplexPlus_map _ hf)

private theorem p28rsb_termwise_homotopy (G : C ⥤ D) [G.Additive] (j : ℤ)
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (hf : homotopyEquivalences C upZ f.hom) :
    IsIso ((termwiseCohomology G j).map f) := by
  have hq : QuasiIso (G.mapCochainComplexPlus.map f).hom :=
    homotopyEquivalences_le_quasiIso _ _ _
      (G.homotopyEquivalences_mapCochainComplexPlus_map _ hf)
  exact inferInstanceAs (IsIso (homologyMap (G.mapCochainComplexPlus.map f).hom j))

section Compare

variable (G : C ⥤ D) [G.Additive] [EnoughInjectives C]
  (G' : C' ⥤ D') [G'.Additive] [EnoughInjectives C']
  (V : C ⥤ C') [V.Additive] (U : D ⥤ D') [U.Additive] [U.PreservesHomology]
  (e : G ⋙ U ≅ V ⋙ G') (j : ℤ)

private theorem p28rsb_homology_natural {K L : CochainComplex D ℤ} (g : K ⟶ L) (j : ℤ) :
    U.map (homologyMap g j) ≫ ((L.sc j).mapHomologyIso U).inv =
      ((K.sc j).mapHomologyIso U).inv ≫ homologyMap ((U.mapHomologicalComplex upZ).map g) j :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor D upZ j).map g) U

/-- Termwise cohomology commutes with exact functors. -/
@[expose] def termwiseCompare :
    termwiseCohomology G j ⋙ U ≅ V.mapCochainComplexPlus ⋙ termwiseCohomology G' j :=
  NatIso.ofComponents (fun K =>
    ((((G.mapHomologicalComplex upZ).obj K.obj).sc j).mapHomologyIso U).symm ≪≫
      (HomologicalComplex.homologyFunctor D' upZ j).mapIso
        ((NatIso.mapHomologicalComplex e upZ).app K.obj)) (fun {K L} f => by
    have h := p28rsb_homology_natural U ((G.mapHomologicalComplex upZ).map f.hom) j
    have hn := congrArg (fun g => homologyMap g j)
      ((NatTrans.mapHomologicalComplex e.hom upZ).naturality f.hom)
    simp only [homologyMap_comp] at hn
    have hl : U.map (homologyMap ((G.mapHomologicalComplex upZ).map f.hom) j) =
      (termwiseCohomology G j ⋙ U).map f := rfl
    have hr : homologyMap (((V ⋙ G').mapHomologicalComplex upZ).map f.hom) j =
      (V.mapCochainComplexPlus ⋙ termwiseCohomology G' j).map f := rfl
    have hx (K : CochainComplex.Plus C) :
      homologyMap ((NatTrans.mapHomologicalComplex e.hom upZ).app K.obj) j =
      ((HomologicalComplex.homologyFunctor D' upZ j).mapIso
        ((NatIso.mapHomologicalComplex e upZ).app K.obj)).hom := rfl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) hn)

variable [V.PreservesHomology]

private theorem p28rsb_V_inverts : (CochainComplex.Plus.quasiIso C).IsInvertedBy
    (V.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  have : QuasiIso f.hom := hf
  have hq : QuasiIso ((V.mapHomologicalComplex upZ).map f.hom) := inferInstance
  exact Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C') _
    (show CochainComplex.Plus.quasiIso C' (V.mapCochainComplexPlus.map f) from hq)

private def p28rsb_VD : DerivedCategory.Plus C ⥤ DerivedCategory.Plus C' :=
  Localization.lift (V.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) (p28rsb_V_inverts V)
    DerivedCategory.Plus.Q

private def p28rsb_VDfac : DerivedCategory.Plus.Q ⋙ p28rsb_VD V ≅
    V.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ (p28rsb_V_inverts V) DerivedCategory.Plus.Q

private def p28rsb_α₁ : termwiseCohomology G j ⋙ U ⟶
    DerivedCategory.Plus.Q ⋙ (p28rsb_RH G j ⋙ U) :=
  Functor.whiskerRight (termwiseUnit G j) U

private def p28rsb_α₂ : termwiseCohomology G j ⋙ U ⟶
    DerivedCategory.Plus.Q ⋙ (p28rsb_VD V ⋙ p28rsb_RH G' j) :=
  (termwiseCompare G G' V U e j).hom ≫
    Functor.whiskerLeft V.mapCochainComplexPlus (termwiseUnit G' j) ≫
      Functor.whiskerRight (p28rsb_VDfac V).inv (p28rsb_RH G' j)

private theorem p28rsb_derives₁ :
    (CochainComplex.Plus.localizerMorphism C).Derives (termwiseCohomology G j ⋙ U) :=
  p28rsb_derives _ (fun f hf => by
    have := p28rsb_termwise_homotopy G j f hf
    exact inferInstanceAs (IsIso (U.map ((termwiseCohomology G j).map f))))

private theorem p28rsb_right₁ : (p28rsb_RH G j ⋙ U).IsRightDerivedFunctor
    (p28rsb_α₁ G U j) (CochainComplex.Plus.quasiIso C) :=
  (p28rsb_derives₁ G U j).isRightDerivedFunctor_of_isIso _ (fun K => by
    have : IsIso ((termwiseUnit G j).app
        ((CochainComplex.Plus.localizerMorphism C).functor.obj K)) :=
      termwiseUnit_isIso G j ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)
        (fun n => (K.obj.X n).property)
    exact inferInstanceAs (IsIso (U.map ((termwiseUnit G j).app _))))

private theorem p28rsb_right₂ (hV : ∀ I : C, Injective I → Injective (V.obj I)) :
    (p28rsb_VD V ⋙ p28rsb_RH G' j).IsRightDerivedFunctor
    (p28rsb_α₂ G G' V U e j) (CochainComplex.Plus.quasiIso C) :=
  (p28rsb_derives₁ G U j).isRightDerivedFunctor_of_isIso _ (fun K => by
    have := termwiseUnit_isIso G' j
      (V.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))
      (fun n => hV _ (K.obj.X n).property)
    have h₁ : IsIso ((termwiseCompare G G' V U e j).hom.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)) := inferInstance
    have h₂ : IsIso ((p28rsb_RH G' j).map ((p28rsb_VDfac V).inv.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))) := inferInstance
    exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' this h₂))

/-- Hypercohomology commutes with exact functors `V`, `U` intertwining the two left exact
functors, provided `V` preserves injectives. -/
def plusHyperCompare (hV : ∀ I : C, Injective I → Injective (V.obj I)) :
    plusHyper G j ⋙ U ≅ V.mapCochainComplexPlus ⋙ plusHyper G' j :=
  haveI := p28rsb_right₁ G U j
  haveI := p28rsb_right₂ G G' V U e j hV
  Functor.isoWhiskerLeft DerivedCategory.Plus.Q
      (Functor.rightDerivedUnique (p28rsb_RH G j ⋙ U) (p28rsb_VD V ⋙ p28rsb_RH G' j)
        (p28rsb_α₁ G U j) (p28rsb_α₂ G G' V U e j) (CochainComplex.Plus.quasiIso C)) ≪≫
    Functor.isoWhiskerRight (p28rsb_VDfac V) (p28rsb_RH G' j)

/-- The comparison extends the evident one on termwise cohomology. Both sides being derived
functors, this determines it. -/
theorem plusHyperCompare_unit (hV : ∀ I : C, Injective I → Injective (V.obj I))
    (K : CochainComplex.Plus C) :
    U.map ((termwiseUnit G j).app K) ≫ (plusHyperCompare G G' V U e j hV).hom.app K =
      (termwiseCompare G G' V U e j).hom.app K ≫
        (termwiseUnit G' j).app (V.mapCochainComplexPlus.obj K) := by
  have := p28rsb_right₁ G U j
  have := p28rsb_right₂ G G' V U e j hV
  have h := Functor.rightDerivedNatTrans_app (p28rsb_RH G j ⋙ U) (p28rsb_VD V ⋙ p28rsb_RH G' j)
    (p28rsb_α₁ G U j) (p28rsb_α₂ G G' V U e j) (CochainComplex.Plus.quasiIso C) (𝟙 _) K
  have hf : (p28rsb_VDfac V).inv.app K ≫ (p28rsb_VDfac V).hom.app K = 𝟙 _ :=
    (p28rsb_VDfac V).inv_hom_id_app K
  have hf' := congrArg (p28rsb_RH G' j).map hf
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at hf'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (p28rsb_RH G' j).map
    ((p28rsb_VDfac V).hom.app K)) h).trans ?_)
  rw [NatTrans.id_app, Category.id_comp]
  change (_ ≫ _ ≫ (p28rsb_RH G' j).map ((p28rsb_VDfac V).inv.app K)) ≫ _ = _
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf').trans (Category.comp_id _))

end Compare

end Hypercohomology

section Presheaf

open CategoryTheory Limits Pretriangulated Hab RelativeNerve RelativeTotal
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "emb" => ComplexShape.embeddingUpNat

section Completions

/-- Both strict completions in succession: cyclotomic, then Taylor. -/
@[expose] def completions :
    CochainComplex (ModuleCat.{0} Habiro) ℤ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  cyclotomicCompletionComplex ⋙ taylorCompletionComplex

/-- The unit of the successive strict completions. -/
@[expose] def completionsUnit : 𝟭 (CochainComplex (ModuleCat.{0} Habiro) ℤ) ⟶ completions where
  app K := cyclotomicCompletionComplexUnit.app K ≫
    taylorCompletionComplexUnit.app (cyclotomicCompletionComplex.obj K)
  naturality K L f := by
    have h₁ := cyclotomicCompletionComplexUnit.naturality f
    have h₂ := taylorCompletionComplexUnit.naturality (cyclotomicCompletionComplex.map f)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) h₂

/-- The strict cyclotomic unit is an equivalence modulo `h`. -/
theorem cyclotomicCompletionComplexUnit_mod_h (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsIso ((derivedReduction H).map
      (DerivedCategory.Q.map (cyclotomicCompletionComplexUnit.app K))) := by
  obtain ⟨e, he⟩ := cyclotomicCompletionComplex_comparison.exists
  have h : cyclotomicCompletionUnit.app (DerivedCategory.Q.obj K) ≫ e.hom.app K =
      DerivedCategory.Q.map (cyclotomicCompletionComplexUnit.app K) := NatTrans.congr_app he K
  have hi := (isCyclotomicCompletion_obj (DerivedCategory.Q.obj K)).unit_reduction
    isTaylorOrCyclotomic_h (le_refl 1)
  rw [pow_one, ← cyclotomicCompletionUnit_app] at hi
  rw [← h, Functor.map_comp]
  infer_instance

/-- The strict cyclotomic unit is a quasi-isomorphism on cyclotomically complete complexes. -/
theorem cyclotomicCompletionComplexUnit_quasiIso {K : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hK : IsCyclotomicallyComplete (DerivedCategory.Q.obj K)) :
    QuasiIso (cyclotomicCompletionComplexUnit.app K) := by
  obtain ⟨e, he⟩ := cyclotomicCompletionComplex_comparison.exists
  have h : cyclotomicCompletionUnit.app (DerivedCategory.Q.obj K) ≫ e.hom.app K =
      DerivedCategory.Q.map (cyclotomicCompletionComplexUnit.app K) := NatTrans.congr_app he K
  have := isIso_cyclotomicCompletionUnit_app hK
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← h]
  infer_instance

/-- The successive completions do not change a derived `h`-complete complex. -/
theorem completionsUnit_quasiIso {K : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hK : IsDerivedCompleteAt (DerivedCategory.Q.obj K) H) :
    QuasiIso (completionsUnit.app K) := by
  have h₁ := cyclotomicCompletionComplexUnit_quasiIso (isCyclotomicallyComplete_of_taylor hK)
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h₁
  have h₂ := taylorCompletionComplexUnit_quasiIso
    ((DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (asIso (DerivedCategory.Q.map (cyclotomicCompletionComplexUnit.app K))) H).mp hK)
  exact inferInstanceAs (QuasiIso (cyclotomicCompletionComplexUnit.app K ≫
    taylorCompletionComplexUnit.app (cyclotomicCompletionComplex.obj K)))

/-- The unit of the successive completions is an equivalence modulo `h`. -/
theorem completionsUnit_mod_h (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) :
    IsIso ((derivedReduction H).map (DerivedCategory.Q.map (completionsUnit.app K))) := by
  have h₁ := cyclotomicCompletionComplexUnit_mod_h K
  have h₂ := taylorCompletionComplexUnit_reduction (cyclotomicCompletionComplex.obj K)
  change IsIso ((derivedReduction H).map (DerivedCategory.Q.map
    (cyclotomicCompletionComplexUnit.app K ≫
      taylorCompletionComplexUnit.app (cyclotomicCompletionComplex.obj K))))
  rw [DerivedCategory.Q.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' h₁ h₂

/-- The successive completions invert equivalences modulo `h`. -/
theorem completions_map_quasiIso {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ} (f : K ⟶ L)
    (hf : IsIso ((derivedReduction H).map (DerivedCategory.Q.map f))) :
    QuasiIso (completions.map f) := by
  apply taylorCompletionComplex_map_quasiIso
  have hn := congrArg (fun g => (derivedReduction H).map (DerivedCategory.Q.map g))
    (cyclotomicCompletionComplexUnit.naturality f)
  simp only [Functor.map_comp] at hn
  have h₁ := cyclotomicCompletionComplexUnit_mod_h K
  have h₂ := cyclotomicCompletionComplexUnit_mod_h L
  have h₃ : IsIso ((derivedReduction H).map (DerivedCategory.Q.map
      (cyclotomicCompletionComplexUnit.app K)) ≫ (derivedReduction H).map
        (DerivedCategory.Q.map (cyclotomicCompletionComplex.map f))) := by
    rw [← hn]
    exact IsIso.comp_isIso' hf h₂
  exact IsIso.of_isIso_comp_left ((derivedReduction H).map (DerivedCategory.Q.map
    (cyclotomicCompletionComplexUnit.app K))) _

/-- Each of the two strict completions lowers a strict lower bound by at most one. -/
theorem completions_isStrictlyGE (K : CochainComplex (ModuleCat.{0} Habiro) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] : (completions.obj K).IsStrictlyGE (b - 2) := by
  have := cyclotomicCompletionComplex_isStrictlyGE K b
  have h := taylorCompletionComplex_isStrictlyGE (cyclotomicCompletionComplex.obj K) (b - 1)
  rw [show b - 2 = b - 1 - 1 by ring]
  exact h

end Completions

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The functor
`E ↦ qΩ_{E/R} = Rlim_m (C_ℋ(E/A₀) ⊗ᴸ_ℋ S/(hᵐ))` on smooth `R`-algebras, with values in the category
of cochain complexes of `ℋ`-modules. Here `crystallineComplex F` is the strict model of
`C_ℋ(E/A₀)`. -/
@[expose] def qOmegaPresheaf : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  crystallineComplex F ⋙ taylorCompletionComplex

/-- The unit from the uncompleted totalization. -/
@[expose] def qOmegaPresheafUnit : complex F ⟶ qOmegaPresheaf F :=
  Functor.whiskerLeft (complex F) completionsUnit

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The derived image of `qOmegaPresheaf F` is the
derived functor `taylor F`, that is `C_ℋ(E/A₀)` followed by derived Taylor completion, by a unique
natural isomorphism compatible with the units. -/
theorem qOmegaPresheaf_comparison :
    ∃! e : taylor F ≅ qOmegaPresheaf F ⋙ DerivedCategory.Q,
      (cyclotomicUnit F ≫ taylorUnit F) ≫ e.hom =
        Functor.whiskerRight (qOmegaPresheafUnit F) DerivedCategory.Q :=
  existsUnique_taylorComparisonIso (F := total F)
    (Functor.whiskerRight (qOmegaPresheafUnit F) DerivedCategory.Q)
    (fun E => taylorCompletionComplex_complete ((crystallineComplex F).obj E)) (fun E => by
      exact completionsUnit_mod_h ((complex F).obj E))

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. For every smooth `R`-algebra `E`, the complex
`(qOmegaPresheaf F).obj E` is the derived limit `Rlim_m (C_ℋ(E/A₀) ⊗ᴸ_ℋ S/(hᵐ))`, for the strict
model of `C_ℋ(E/A₀)` and for its derived version. The same holds before the cyclotomic
completion. -/
theorem qOmegaPresheaf_isDerivedLimit (E : Sm) :
    IsDerivedLimit ((tensorTower polynomialTower).obj
        (DerivedCategory.Q.obj ((crystallineComplex F).obj E)))
      (DerivedCategory.Q.obj ((qOmegaPresheaf F).obj E)) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
      (DerivedCategory.Q.obj ((qOmegaPresheaf F).obj E)) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
      (DerivedCategory.Q.obj ((qOmegaPresheaf F).obj E)) := by
  obtain ⟨e, _⟩ := (qOmegaPresheaf_comparison F).exists
  exact ⟨taylorCompletionComplex_isDerivedLimit ((crystallineComplex F).obj E),
    transportLimit (Iso.refl _) (e.symm.app E) (taylor_limit F E),
    transportLimit (Iso.refl _) (e.symm.app E) (direct_polynomial_limit F E)⟩

/-- The terms of `qOmegaPresheaf F` vanish in degrees below `-2`, uniformly in the algebra. -/
theorem qOmegaPresheaf_isStrictlyGE (E : Sm) : ((qOmegaPresheaf F).obj E).IsStrictlyGE (-2) := by
  have : ((complex F).obj E).IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((cochains F).obj E).extend (emb)) 0
    infer_instance
  exact completions_isStrictlyGE ((complex F).obj E) 0

/-! The zigzag of strict natural transformations. -/

/-- The normalized expanded nerve over `ℋ`, extended by zero to all integer degrees. -/
@[expose] def strictInt : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  strict F ⋙ (emb).extendFunctor _

/-- The middle term of the zigzag: both strict completions of the expanded nerve. -/
@[expose] def zigzagMiddle : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  strictInt F ⋙ completions

/-- The first arrow `qΩ_{E/R} ⟶ middle`, induced by the actual Taylor expansion on normalized
cochains. It is a natural transformation of functors to cochain complexes. -/
@[expose] def zigzagLeft : qOmegaPresheaf F ⟶ zigzagMiddle F :=
  Functor.whiskerRight (Functor.whiskerRight (strictUnit F) ((emb).extendFunctor _)) completions

/-- The relative complex `relativeComplex F` over `R⟦h⟧`, with scalars restricted to `ℋ` along the
Taylor map and extended by zero to all integer degrees. -/
@[expose] def relativeInt : Sm ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  (relativeComplex F ⋙ (ModuleCat.restrictScalars (ground R)).mapHomologicalComplex (.up ℕ)) ⋙
    (emb).extendFunctor _

/-- The second arrow `relativeComplex F ⟶ middle`: the identification with the expanded nerve
followed by the completion unit. -/
@[expose] def zigzagRight : relativeInt F ⟶ zigzagMiddle F :=
  Functor.whiskerRight (restrictionIso F).hom ((emb).extendFunctor _) ≫
    Functor.whiskerLeft (strictInt F) completionsUnit

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The first arrow of the zigzag is a quasi-isomorphism
for every smooth `R`-algebra. -/
theorem zigzagLeft_quasiIso (E : Sm) : QuasiIso ((zigzagLeft F).app E) :=
  completions_map_quasiIso _ (modelUnit_mod_h F E)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The second arrow of the zigzag is a
quasi-isomorphism for every smooth `R`-algebra. -/
theorem zigzagRight_quasiIso (E : Sm) : QuasiIso ((zigzagRight F).app E) := by
  have h : QuasiIso (completionsUnit.app ((strictInt F).obj E)) :=
    completionsUnit_quasiIso (model_complete F E)
  let a : (relativeInt F).obj E ⟶ (strictInt F).obj E :=
    ((emb).extendFunctor (ModuleCat.{0} Habiro)).map ((restrictionIso F).hom.app E)
  let b : (strictInt F).obj E ⟶ (zigzagMiddle F).obj E := completionsUnit.app ((strictInt F).obj E)
  have ha : IsIso a := inferInstanceAs (IsIso (((emb).extendFunctor (ModuleCat.{0} Habiro)).map
    ((restrictionIso F).hom.app E)))
  have hb : QuasiIso b := h
  exact (inferInstance : QuasiIso (a ≫ b))

/-- The expanded nerve lives in nonnegative degrees. -/
theorem strictInt_isStrictlyGE (E : Sm) : ((strictInt F).obj E).IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (((strict F).obj E).extend (emb)) 0
  infer_instance

/-- The middle term of the zigzag vanishes below degree `-2`. -/
theorem zigzagMiddle_isStrictlyGE (E : Sm) : ((zigzagMiddle F).obj E).IsStrictlyGE (-2) := by
  have := strictInt_isStrictlyGE F E
  exact completions_isStrictlyGE ((strictInt F).obj E) 0

/-- The relative complex lives in nonnegative degrees. -/
theorem relativeInt_isStrictlyGE (E : Sm) : ((relativeInt F).obj E).IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ (emb)) 0
  infer_instance

/-- The zigzag induces, in the derived category, the comparison of `taylor F` with the relative
complex: it carries the unit of the two completions to the actual expansion `relativeUnit F`. -/
theorem zigzag_unit :
    qOmegaPresheafUnit F ≫ zigzagLeft F =
      (Functor.whiskerRight (strictUnit F ≫ (restrictionIso F).inv) ((emb).extendFunctor _)) ≫
        zigzagRight F := by
  apply NatTrans.ext
  funext E
  have hn := completionsUnit.naturality
    (((emb).extendFunctor _).map ((strictUnit F).app E))
  have hr : ((emb).extendFunctor _).map ((restrictionIso F).inv.app E) ≫
      ((emb).extendFunctor _).map ((restrictionIso F).hom.app E) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  refine hn.symm.trans ?_
  change _ = ((emb).extendFunctor _).map ((strictUnit F).app E ≫ (restrictionIso F).inv.app E) ≫
    ((emb).extendFunctor _).map ((restrictionIso F).hom.app E) ≫ completionsUnit.app _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (((emb).extendFunctor _).map
    ((restrictionIso F).inv.app E)), hr, Category.id_comp]
  rfl

end Presheaf

section Sheaves

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre RelativeNerve
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat

section Flip

variable {J V : Type*} [Category* J] [Category* V] [HasZeroMorphisms V] {I : Type*}
  (c : ComplexShape I)

/-- The complex of presheaves underlying a presheaf of complexes. -/
@[expose] def presheafComplex : (J ⥤ HomologicalComplex V c) ⥤ HomologicalComplex (J ⥤ V) c where
  obj P :=
    { X := fun n => P ⋙ eval _ _ n
      d := fun i j => Functor.whiskerLeft P (dNatTrans _ _ i j)
      shape := fun i j hij => by
        apply NatTrans.ext; funext U; exact (P.obj U).shape i j hij
      d_comp_d' := fun i j k _ _ => by
        apply NatTrans.ext; funext U; exact (P.obj U).d_comp_d i j k }
  map f :=
    { f := fun n => Functor.whiskerRight f (eval _ _ n)
      comm' := fun i j _ => by
        apply NatTrans.ext; funext U; exact (f.app U).comm i j }
  map_id P := by
    ext n : 1; apply NatTrans.ext; funext U; rfl
  map_comp f g := by
    ext n : 1; apply NatTrans.ext; funext U; rfl

end Flip

section ExtendFlip

variable {J V : Type*} [Category* J] [Category* V] [Abelian V]

/-- Extension by zero commutes with evaluation at an object. -/
@[expose] def evalExtend (T : J ⥤ CochainComplex V ℕ) (U : J) :
    (T.obj U).extend extN ≅
      (((evaluation J V).obj U).mapHomologicalComplex upZ).obj
        (((presheafComplex upN).obj T).extend extN) :=
  mapHomologicalComplexExtendIso ((evaluation J V).obj U) ((presheafComplex upN).obj T) extN

/-- Extension by zero to all integer degrees, before and after forming the complex of
presheaves. -/
@[expose] def extendFlip (T : J ⥤ CochainComplex V ℕ) :
    (presheafComplex upZ).obj (T ⋙ (extN).extendFunctor V) ≅
      ((presheafComplex upN).obj T).extend extN :=
  Hom.isoOfComponents (fun m => NatIso.ofComponents
      (fun U => (eval V upZ m).mapIso (evalExtend T U)) (fun {U U'} g => by
        have h := mapHomologicalComplexExtendIso_inv_naturality_functor
          ((evaluation J V).obj U) ((presheafComplex upN).obj T) ((evaluation J V).map g) extN
        have h' : extendMap (T.map g) extN ≫ (evalExtend T U').hom =
            (evalExtend T U).hom ≫ (NatTrans.mapHomologicalComplex ((evaluation J V).map g)
              upZ).app (((presheafComplex upN).obj T).extend extN) := by
          apply (cancel_epi (evalExtend T U).inv).mp
          apply (cancel_mono (evalExtend T U').inv).mp
          rw [Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
          exact h.symm
        exact congr_hom h' m))
    (fun m n _ => by
      apply NatTrans.ext
      funext U
      exact (evalExtend T U).hom.comm m n)

private theorem p28rsb_extendFlip_natural {T T' : J ⥤ CochainComplex V ℕ} (φ : T ⟶ T') :
    (presheafComplex upZ).map (Functor.whiskerRight φ ((extN).extendFunctor V)) ≫
        (extendFlip T').hom =
      (extendFlip T).hom ≫ extendMap ((presheafComplex upN).map φ) extN := by
  ext m : 1
  apply NatTrans.ext
  funext U
  have h := mapHomologicalComplexExtendIso_inv_naturality ((evaluation J V).obj U)
    ((presheafComplex upN).obj T) ((presheafComplex upN).map φ) extN
  have h' : extendMap (φ.app U) extN ≫ (evalExtend T' U).hom =
      (evalExtend T U).hom ≫ (((evaluation J V).obj U).mapHomologicalComplex upZ).map
        (extendMap ((presheafComplex upN).map φ) extN) := by
    apply (cancel_epi (evalExtend T U).inv).mp
    apply (cancel_mono (evalExtend T' U).inv).mp
    rw [Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact h.symm
  exact congr_hom h' m

end ExtendFlip

section Charts

variable {R : Type} [CommRing R]

/-- Presheaves of complexes on smooth `R`-algebras which are uniformly bounded below. -/
@[expose] def boundedPresheaves (R B : Type) [CommRing R] [CommRing B] :
    ObjectProperty ((smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℤ) :=
  fun P => ∃ n : ℤ, ∀ E, (P.obj E).IsStrictlyGE n

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (B : Type) [CommRing B]

/-- The relative chart complex is the complex of presheaves of the diagram on charts. -/
theorem relChartComplex_eq
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    relChartComplex f G = (presheafComplex upN).obj (relChartRings f ⋙ G) := by rfl

/-- Evaluate a presheaf of bounded below complexes on the affine étale charts of `X`. -/
@[expose] def chartsPlus : (boundedPresheaves R B).FullSubcategory ⥤
    CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) :=
  ObjectProperty.lift _ ((boundedPresheaves R B).ι ⋙
      (Functor.whiskeringLeft _ _ _).obj (relChartRings f) ⋙ presheafComplex upZ) (by
    rintro ⟨P, n, hn⟩
    refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => ?_⟩
    exact Functor.isZero _ fun U =>
      have := hn ((relChartRings f).obj U)
      (P.obj ((relChartRings f).obj U)).isZero_of_isStrictlyGE n i hi)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The bounded below complex of étale sheaves on `X`
associated with a presheaf of complexes on smooth `R`-algebras: evaluate on the affine étale charts
of `X` and sheafify. -/
@[expose] def etaleComplex : (boundedPresheaves R B).FullSubcategory ⥤
    CochainComplex.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) :=
  chartsPlus f B ⋙ (sheafify X B).mapCochainComplexPlus

/-- The étale hypercohomology `Hʲ(X_ét, -)` of the sheafification of a presheaf of complexes. -/
@[expose] def etaleHyper (j : ℤ) : (boundedPresheaves R B).FullSubcategory ⥤ ModuleCat.{0} B :=
  etaleComplex f B ⋙ plusHyper (sectionsFunctor X B) j

variable {B}

/-- Natural maps of presheaves of complexes which are quasi-isomorphisms on all smooth algebras
induce quasi-isomorphisms of complexes of étale sheaves. -/
theorem etaleComplex_quasiIso {P P' : (boundedPresheaves R B).FullSubcategory} (φ : P ⟶ P')
    (hφ : ∀ E, QuasiIso (φ.hom.app E)) : QuasiIso ((etaleComplex f B).map φ).hom := by
  have : QuasiIso ((chartsPlus f B).map φ).hom :=
    (quasiIso_iff_evaluation _).mpr fun U => hφ ((relChartRings f).obj U)
  exact inferInstanceAs (QuasiIso (((sheafify X B).mapHomologicalComplex upZ).map
    ((chartsPlus f B).map φ).hom))

/-- They induce isomorphisms on étale hypercohomology. -/
theorem etaleHyper_isIso {P P' : (boundedPresheaves R B).FullSubcategory} (φ : P ⟶ P')
    (hφ : ∀ E, QuasiIso (φ.hom.app E)) (j : ℤ) : IsIso ((etaleHyper f B j).map φ) :=
  plusHyper_map_isIso _ j _ (etaleComplex_quasiIso f φ hφ)

end Charts

section Scalars

variable {A B : Type} [CommRing A] [CommRing B] (X : Scheme.{0})

/-- Multiplication by a scalar on a bounded below complex of presheaves. -/
@[expose] def plusScalar (P : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B)) (b : B) :
    P ⟶ P :=
  ObjectProperty.homMk
    { f := fun n => Functor.whiskerLeft (P.obj.X n) (scalarNat b)
      comm' := fun i j _ => by
        apply NatTrans.ext
        funext V
        exact ((scalarNat b).naturality ((P.obj.d i j).app V)).symm }

private theorem p28rsb_sheafify_scalar (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) (r : B) :
    (sheafify X B).map (Functor.whiskerLeft P (scalarNat r)) =
      (scalarOnSheaves X r).app ((sheafify X B).obj P) := by
  let adj := chartAdj X B
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (Functor.whiskerLeft P (scalarNat r))).symm.trans ?_
  apply NatTrans.ext
  funext V
  exact ((scalarNat r).naturality ((adj.unit.app P).app V)).symm

private theorem p28rsb_homology_scalar (K : CochainComplex (ModuleCat.{0} B) ℤ) (j : ℤ) (r : B) :
    homologyMap (r • 𝟙 K) j = r • 𝟙 (K.homology j) := by
  have h : homologyMap (r • 𝟙 K) j = r • homologyMap (𝟙 K) j := by
    change ShortComplex.homologyMap
      ((shortComplexFunctor (ModuleCat.{0} B) upZ j).map (r • 𝟙 K)) = _
    rw [show (shortComplexFunctor (ModuleCat.{0} B) upZ j).map (r • 𝟙 K) = r •
      (shortComplexFunctor (ModuleCat.{0} B) upZ j).map (𝟙 K) by rfl]
    apply ShortComplex.homologyMap_smul
  rw [h, homologyMap_id]

/-- Scalars act on hypercohomology through their action on the complex of presheaves. -/
theorem plusHyper_scalar (P : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B)) (j : ℤ)
    (b : B) :
    (plusHyper (sectionsFunctor X B) j).map
        ((sheafify X B).mapCochainComplexPlus.map (plusScalar X P b)) =
      b • 𝟙 ((plusHyper (sectionsFunctor X B) j).obj
        ((sheafify X B).mapCochainComplexPlus.obj P)) := by
  let L := (sheafify X B).mapCochainComplexPlus.obj P
  let T := plusHyper (sectionsFunctor X B) j
  let σ : ∀ K : CochainComplex.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)), K ⟶ K :=
    fun K => ObjectProperty.homMk (((scalarOnSheaves X b).mapHomologicalComplex upZ).app K.obj)
  have hσ : (sheafify X B).mapCochainComplexPlus.map (plusScalar X P b) = σ L := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact p28rsb_sheafify_scalar X (P.obj.X n) b
  obtain ⟨n, hn⟩ := L.property
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L n
  let I' := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have hT : IsIso (T.map i) := plusHyper_map_isIso _ j i hi
  have hu : IsIso ((termwiseUnit (sectionsFunctor X B) j).app I') :=
    termwiseUnit_isIso _ j I' (fun n => (I.obj.X n).property)
  have hI : T.map (σ I') = b • 𝟙 (T.obj I') := by
    apply (cancel_epi ((termwiseUnit (sectionsFunctor X B) j).app I')).mp
    refine ((termwiseUnit (sectionsFunctor X B) j).naturality (σ I')).symm.trans ?_
    have h₁ : (termwiseCohomology (sectionsFunctor X B) j).map (σ I') =
        b • 𝟙 ((termwiseCohomology (sectionsFunctor X B) j).obj I') :=
      p28rsb_homology_scalar (((sectionsFunctor X B).mapHomologicalComplex upZ).obj I'.obj) j b
    rw [h₁, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have hc : σ L ≫ i = i ≫ σ I' := by
    apply ObjectProperty.hom_ext
    exact (((scalarOnSheaves X b).mapHomologicalComplex upZ).naturality i.hom).symm
  rw [hσ]
  have hm : Mono (T.map i) := @IsIso.mono_of_iso _ _ _ _ _ hT
  apply (cancel_mono (T.map i)).mp
  rw [← T.map_comp, hc, T.map_comp, hI, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

end Scalars

end Sheaves

section Comparison

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre RelativeNerve
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat

/-- Étale hypercohomology of the sheafification of a bounded below complex of presheaves on the
affine étale charts. -/
@[expose] def chartHyper (X : Scheme.{0}) (B : Type) [CommRing B] (j : ℤ) :
    CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ⥤ ModuleCat.{0} B :=
  (sheafify X B).mapCochainComplexPlus ⋙ plusHyper (sectionsFunctor X B) j

section Squares

variable {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E]
  [Abelian C] [Abelian D] [Abelian D'] [Abelian E]

/-- A square of additive functors induces a square on bounded below complexes. -/
@[expose] def plusSquare {F₁ : C ⥤ D} {F₂ : D ⥤ E} {G₁ : C ⥤ D'} {G₂ : D' ⥤ E}
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive] (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) :
    F₁.mapCochainComplexPlus ⋙ F₂.mapCochainComplexPlus ≅
      G₁.mapCochainComplexPlus ⋙ G₂.mapCochainComplexPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _
    ((NatIso.mapHomologicalComplex e upZ).app K.obj)) (fun {K L} f => by
      apply ObjectProperty.hom_ext
      exact (NatTrans.mapHomologicalComplex e.hom upZ).naturality f.hom)

end Squares

section Restriction

variable (X : Scheme.{0}) {A B : Type} [CommRing A] [CommRing B]

/-- Restriction of scalars on étale sheaves is a left adjoint, hence exact. -/
theorem restrictSheaf_isLeftAdjoint (ι : ℤ →+* A) :
    (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0,0,0} ι)).IsLeftAdjoint := by
  let U := (ModuleCat.restrictScalars.{0,0,0} ι)
  let e := asIso (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{0} ℤ)).counit
  exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify X.smallEtaleTopology U)
    (Functor.isoWhiskerLeft (sheafCompose X.smallEtaleTopology U) e ≪≫ Functor.rightUnitor _)

/-- Restriction of scalars on charts is additive. -/
instance forgetChartScalars_additive (u : B →+* A) : (forgetChartScalars X u).Additive where
  map_add := rfl

/-- Along a flat map `ℤ ⟶ A`, hypercohomology commutes with restriction of scalars. -/
@[expose] def forgetHyper (ι : ℤ →+* A) (hι : ι.Flat) (j : ℤ) :
    chartHyper X A j ⋙ ModuleCat.restrictScalars.{0,0,0} ι ≅
      (forgetChartScalars X ι).mapCochainComplexPlus ⋙ chartHyper X ℤ j :=
  let V := sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{0,0,0} ι)
  haveI : V.IsLeftAdjoint := restrictSheaf_isLeftAdjoint X ι
  haveI : V.Additive := Functor.additive_of_preserves_binary_products _
  Functor.isoWhiskerLeft (sheafify X A).mapCochainComplexPlus
      (plusHyperCompare (sectionsFunctor X A) (sectionsFunctor X ℤ) V
        (ModuleCat.restrictScalars.{0,0,0} ι) (Iso.refl _) j
        (fun I _ => restrict_injective X ι hι I)) ≪≫
    Functor.isoWhiskerRight (plusSquare (forgetSheafIso X ι).symm)
      (plusHyper (sectionsFunctor X ℤ) j)

/-- Restriction of scalars on chart complexes along a composite. -/
@[expose] def forgetComp (u : B →+* A) (ι : ℤ →+* B) :
    (forgetChartScalars X (u.comp ι)).mapCochainComplexPlus ≅
      (forgetChartScalars X u).mapCochainComplexPlus ⋙
        (forgetChartScalars X ι).mapCochainComplexPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (Hom.isoOfComponents
    (fun n => Functor.isoWhiskerLeft (K.obj.X n) (ModuleCat.restrictScalarsComp.{0} ι u))
    (fun i j _ => by apply NatTrans.ext; funext V; rfl))) (fun {K L} f => by
      apply ObjectProperty.hom_ext
      ext n : 1
      apply NatTrans.ext; funext V; rfl)

private def p28rsb_restrictAdd (u : B →+* A) (ι : ℤ →+* B) (hA : (u.comp ι).Flat)
    (hB : ι.Flat) (j : ℤ) :
    chartHyper X A j ⋙ ModuleCat.restrictScalars.{0,0,0} (u.comp ι) ≅
      ((forgetChartScalars X u).mapCochainComplexPlus ⋙ chartHyper X B j) ⋙
        ModuleCat.restrictScalars.{0,0,0} ι :=
  forgetHyper X (u.comp ι) hA j ≪≫
    Functor.isoWhiskerRight (forgetComp X u ι) (chartHyper X ℤ j) ≪≫
    (Functor.isoWhiskerLeft (forgetChartScalars X u).mapCochainComplexPlus
      (forgetHyper X ι hB j)).symm

private theorem p28rsb_forget_scalar (u : B →+* A)
    (P : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A)) (b : B) :
    (forgetChartScalars X u).mapCochainComplexPlus.map (plusScalar X P (u b)) =
      plusScalar X ((forgetChartScalars X u).mapCochainComplexPlus.obj P) b := by
  apply ObjectProperty.hom_ext
  ext n : 1
  apply NatTrans.ext; funext V; rfl

private theorem p28rsb_restrictAdd_smul (u : B →+* A) (ι : ℤ →+* B) (hA : (u.comp ι).Flat)
    (hB : ι.Flat) (j : ℤ) (P : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A)) (b : B)
    (x : (chartHyper X A j).obj P) :
    ((p28rsb_restrictAdd X u ι hA hB j).hom.app P).hom.toFun (u b • x) =
      (b • (show (chartHyper X B j).obj ((forgetChartScalars X u).mapCochainComplexPlus.obj P) from
        ((p28rsb_restrictAdd X u ι hA hB j).hom.app P).hom.toFun x) :
        (chartHyper X B j).obj ((forgetChartScalars X u).mapCochainComplexPlus.obj P)) := by
  have h := ConcreteCategory.congr_hom
    ((p28rsb_restrictAdd X u ι hA hB j).hom.naturality (plusScalar X P (u b))) x
  have h₁ : (chartHyper X A j).map (plusScalar X P (u b)) = u b • 𝟙 _ :=
    plusHyper_scalar X P j (u b)
  have h₂ : (chartHyper X B j).map
      ((forgetChartScalars X u).mapCochainComplexPlus.map (plusScalar X P (u b))) = b • 𝟙 _ := by
    rw [p28rsb_forget_scalar]
    exact plusHyper_scalar X _ j b
  have e₁ : (chartHyper X A j).map (plusScalar X P (u b)) x = u b • x := by
    rw [h₁]; rfl
  have e₂ (y : (chartHyper X B j).obj ((forgetChartScalars X u).mapCochainComplexPlus.obj P)) :
      (chartHyper X B j).map
        ((forgetChartScalars X u).mapCochainComplexPlus.map (plusScalar X P (u b))) y = b • y := by
    rw [h₂]; rfl
  exact ((congrArg ((p28rsb_restrictAdd X u ι hA hB j).hom.app P).hom.toFun e₁).symm.trans h).trans
    (e₂ _)

private def p28rsb_liftIso (u : B →+* A) (ι : ℤ →+* B) {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    (e : (ModuleCat.restrictScalars.{0,0,0} (u.comp ι)).obj M ≅
      (ModuleCat.restrictScalars.{0,0,0} ι).obj N)
    (he : ∀ (b : B) (x : M), (show N from e.hom.hom.toFun (u b • x)) =
      b • (show N from e.hom.hom.toFun x)) :
    (ModuleCat.restrictScalars.{0,0,0} u).obj M ≅ N :=
  let φ : (ModuleCat.restrictScalars.{0,0,0} u).obj M ⟶ N :=
    ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{0,0,0} u).obj M) (Y := N)
      { toFun := fun x => e.hom.hom.toFun x
        map_add' := fun x y => map_add e.hom.hom x y
        map_smul' := fun b x => he b x }
  haveI : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance)
  asIso φ

/-- Hypercohomology on the affine étale charts commutes with restriction of scalars along any ring
map `u : B ⟶ A` between flat `ℤ`-algebras, naturally in the complex of presheaves. The map `u`
itself need not be flat: the comparison is made over `ℤ`, and respects all scalars of `B`. -/
def restrictHyper (u : B →+* A) (hA : (algebraMap ℤ A).Flat) (hB : (algebraMap ℤ B).Flat) (j : ℤ) :
    chartHyper X A j ⋙ ModuleCat.restrictScalars.{0,0,0} u ≅
      (forgetChartScalars X u).mapCochainComplexPlus ⋙ chartHyper X B j :=
  let e := p28rsb_restrictAdd X u (algebraMap ℤ B)
    ((RingHom.ext_int (algebraMap ℤ A) (u.comp (algebraMap ℤ B))) ▸ hA) hB j
  NatIso.ofComponents (fun P => p28rsb_liftIso u (algebraMap ℤ B) (e.app P)
      (fun b x => p28rsb_restrictAdd_smul X u _ _ hB j P b x))
    (fun {P Q} f => by
      ext x
      exact ConcreteCategory.congr_hom (e.hom.naturality f) x)

/-- After restricting scalars to `ℤ`, `restrictHyper` is the composite of the comparisons
`forgetHyper` for `ℤ ⟶ A` and `ℤ ⟶ B`. -/
theorem restrictHyper_apply (u : B →+* A) (hA : (algebraMap ℤ A).Flat)
    (hB : (algebraMap ℤ B).Flat) (j : ℤ)
    (P : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A)) (x : (chartHyper X A j).obj P) :
    (restrictHyper X u hA hB j).hom.app P x =
      (forgetHyper X (algebraMap ℤ B) hB j).inv.app
        ((forgetChartScalars X u).mapCochainComplexPlus.obj P)
          ((chartHyper X ℤ j).map ((forgetComp X u (algebraMap ℤ B)).hom.app P)
            ((forgetHyper X (u.comp (algebraMap ℤ B))
              ((RingHom.ext_int (algebraMap ℤ A) (u.comp (algebraMap ℤ B))) ▸ hA) j).hom.app
                P x)) := by
  rfl

end Restriction

section RelCoh

variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  {A B : Type} [CommRing A] [CommRing B]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ) (j : ℤ)

/-- The relative cohomology `relCoh f G j` is étale hypercohomology of the sheafified chart
complex, linearly over the ring of scalars. -/
@[expose] def relCohIso : relCoh f G j ≅ (chartHyper X A j).obj ((bounded _).obj (relChartComplex f G)) :=
  let I := (exists_relResolution f G).choose
  let i := (exists_relResolution f G).choose_spec.choose
  haveI hi : QuasiIso i := (exists_relResolution f G).choose_spec.choose_spec.1
  haveI hI : ∀ n, Injective (I.X n) := (exists_relResolution f G).choose_spec.choose_spec.2
  let K := (((sectionsFunctor X A).mapHomologicalComplex upN).obj I).extend extN
  let e : relEtaleSections f G ≅ DerivedCategory.Q.obj K := eqToIso (relEtaleSections_choice f G)
  let b : relCoh f G j ≅ K.homology j := (DerivedCategory.homologyFunctor _ j).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ j).app K
  let q : ((sheafify X A).mapHomologicalComplex upN).obj (relChartComplex f G) ⟶ I :=
    (universalIso f G).hom ≫ i
  haveI hq : QuasiIso q := by unfold q; infer_instance
  haveI : IsIso ((hyper (sectionsFunctor X A) j).map q) := hyper_iso _ j q
  b ≪≫ comparison (sectionsFunctor X A) j I ≪≫
    (asIso ((hyper (sectionsFunctor X A) j).map q)).symm ≪≫
    (plusHyper (sectionsFunctor X A) j).mapIso (ObjectProperty.isoMk _
      (mapHomologicalComplexExtendIso (sheafify X A) (relChartComplex f G) extN))

/-- A functor to nonnegative complexes over `A`, with scalars restricted along `u : B ⟶ A` and
extended by zero to all integer degrees. -/
@[expose] def restrictInt (u : B →+* A) : (boundedPresheaves R B).FullSubcategory :=
  ⟨(G ⋙ (ModuleCat.restrictScalars u).mapHomologicalComplex upN) ⋙ (extN).extendFunctor _, 0,
    fun _ => by
      change CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ extN) 0
      infer_instance⟩

/-- Restriction of scalars, evaluation on the charts and extension by zero commute. -/
@[expose] def restrictCharts (u : B →+* A) :
    (forgetChartScalars X u).mapCochainComplexPlus.obj ((bounded _).obj (relChartComplex f G)) ≅
      (chartsPlus f B).obj (restrictInt G u) :=
  ObjectProperty.isoMk _ ((mapHomologicalComplexExtendIso (forgetChartScalars X u)
      (relChartComplex f G) extN).symm ≪≫
    (extendFlip (relChartRings f ⋙
      G ⋙ (ModuleCat.restrictScalars u).mapHomologicalComplex upN)).symm)

/-- Relative cohomology over `A`, with scalars restricted to `B`, is étale hypercohomology of the
complex with restricted scalars. -/
@[expose] def relCohRestrictIso (u : B →+* A) (hA : (algebraMap ℤ A).Flat) (hB : (algebraMap ℤ B).Flat) :
    (ModuleCat.restrictScalars u).obj (relCoh f G j) ≅
      (etaleHyper f B j).obj (restrictInt G u) :=
  (ModuleCat.restrictScalars u).mapIso (relCohIso f G j) ≪≫
    (restrictHyper X u hA hB j).app _ ≪≫
    (chartHyper X B j).mapIso (restrictCharts f G u)

/-- The three steps of `relCohRestrictIso`. -/
theorem relCohRestrictIso_def (u : B →+* A) (hA : (algebraMap ℤ A).Flat)
    (hB : (algebraMap ℤ B).Flat) :
    relCohRestrictIso f G j u hA hB = (ModuleCat.restrictScalars u).mapIso (relCohIso f G j) ≪≫
      (restrictHyper X u hA hB j).app _ ≪≫ (chartHyper X B j).mapIso (restrictCharts f G u) := by
  rfl

end RelCoh

end Comparison

section RestrictedScalars

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre RelativeNerve
open SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "extN" => ComplexShape.embeddingUpNat

variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  {A B : Type} [CommRing A] [CommRing B]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ) (j : ℤ)

/-- Multiplication by `a : A` on the complex `G` with scalars restricted to `B`. -/
@[expose] def restrictIntScalar (u : B →+* A) (a : A) : restrictInt G u ⟶ restrictInt G u :=
  ObjectProperty.homMk (Functor.whiskerRight
    (Functor.whiskerLeft G (NatTrans.mapHomologicalComplex (action a u) upN))
      ((extN).extendFunctor _))

private def p28rsb_chartAction (X : Scheme.{0}) (u : B →+* A) (a : A) :
    forgetChartScalars X u ⟶ forgetChartScalars X u :=
  (Functor.whiskeringRight X.AffineEtaleᵒᵖ _ _).map (action a u)

private theorem p28rsb_restrictCharts_smul (u : B →+* A) (a : A) :
    (forgetChartScalars X u).mapCochainComplexPlus.map
        (plusScalar X ((bounded _).obj (relChartComplex f G)) a) ≫
          (restrictCharts f G u).hom =
      (restrictCharts f G u).hom ≫ (chartsPlus f B).map (restrictIntScalar G u a) := by
  apply ObjectProperty.hom_ext
  let T := relChartRings f ⋙ G ⋙ (ModuleCat.restrictScalars u).mapHomologicalComplex upN
  let φ : T ⟶ T := Functor.whiskerLeft (relChartRings f)
    (Functor.whiskerLeft G (NatTrans.mapHomologicalComplex (action a u) upN))
  have h₁ := mapHomologicalComplexExtendIso_inv_naturality_functor
    (forgetChartScalars X u) (relChartComplex f G) (p28rsb_chartAction X u a) extN
  have h₂ := p28rsb_extendFlip_natural φ
  have h₃ : extendMap ((presheafComplex upN).map φ) extN ≫ (extendFlip T).inv =
      (extendFlip T).inv ≫
        (presheafComplex upZ).map (Functor.whiskerRight φ ((extN).extendFunctor _)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (extendFlip T).inv) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg ((mapHomologicalComplexExtendIso (forgetChartScalars X u)
    (relChartComplex f G) extN).inv ≫ ·) h₃

private theorem p28rsb_squares {C : Type*} [Category* C] {K L M N : C} (c : K ⟶ L) (r : L ⟶ M)
    (k : M ⟶ N) {a₀ : K ⟶ K} {a₁ : L ⟶ L} {a₂ : M ⟶ M} {a₃ : N ⟶ N} (h₁ : a₀ ≫ c = c ≫ a₁)
    (h₂ : a₁ ≫ r = r ≫ a₂) (h₃ : a₂ ≫ k = k ≫ a₃) :
    a₀ ≫ c ≫ r ≫ k = (c ≫ r ≫ k) ≫ a₃ := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc a₁, h₂, Category.assoc, h₃,
    Category.assoc, Category.assoc]

/-- The identification `relCohRestrictIso` carries multiplication by `a : A` on cohomology to the
map induced by multiplication by `a` on the complex, for every `a : A`. -/
theorem relCohRestrictIso_smul (u : B →+* A) (hA : (algebraMap ℤ A).Flat)
    (hB : (algebraMap ℤ B).Flat) (a : A) :
    (ModuleCat.restrictScalars u).map (a • 𝟙 (relCoh f G j)) ≫
        (relCohRestrictIso f G j u hA hB).hom =
      (relCohRestrictIso f G j u hA hB).hom ≫
        (etaleHyper f B j).map (restrictIntScalar G u a) := by
  let P := (bounded (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A)).obj (relChartComplex f G)
  let c := relCohIso f G j
  let r := (restrictHyper X u hA hB j).hom
  let k := (chartHyper X B j).map (restrictCharts f G u).hom
  have h₀ : (a • 𝟙 (relCoh f G j)) ≫ c.hom = c.hom ≫ (chartHyper X A j).map (plusScalar X P a) := by
    have h : (chartHyper X A j).map (plusScalar X P a) = a • 𝟙 _ := plusHyper_scalar X P j a
    rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have h₁ := congrArg (ModuleCat.restrictScalars u).map h₀
  rw [Functor.map_comp, Functor.map_comp] at h₁
  have h₂ := r.naturality (plusScalar X P a)
  have h₃ := congrArg (chartHyper X B j).map (p28rsb_restrictCharts_smul f G u a)
  rw [Functor.map_comp, Functor.map_comp] at h₃
  have e : (relCohRestrictIso f G j u hA hB).hom =
    (ModuleCat.restrictScalars u).map c.hom ≫ r.app P ≫ k := rfl
  rw [e]
  exact p28rsb_squares _ _ _ h₁ h₂ h₃

end RestrictedScalars

section Printed

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre RelativeNerve
open RelativeTotal Hab SpecialComparison.GaussManin
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)
local notation "extN" => ComplexShape.embeddingUpNat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)

/-- The functor `E ↦ qΩ_{E/R}` of (I.3.5.5.1) as a bounded below presheaf of complexes. -/
@[expose] def qOmegaBounded : (boundedPresheaves R Habiro).FullSubcategory :=
  ⟨qOmegaPresheaf F, -2, qOmegaPresheaf_isStrictlyGE F⟩

/-- The middle term of the zigzag as a bounded below presheaf of complexes. -/
@[expose] def middleBounded : (boundedPresheaves R Habiro).FullSubcategory :=
  ⟨zigzagMiddle F, -2, zigzagMiddle_isStrictlyGE F⟩

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The complex `qΩ_{X/R}` of étale sheaves of
`ℋ`-modules on `X`, bounded below: the sheafification, on the affine étale charts `Spec E ⟶ X`, of
`E ↦ qΩ_{E/R} = Rlim_m (C_ℋ(E/A₀) ⊗ᴸ_ℋ S/(hᵐ))`.
Deviation: the print applies `Rlim_m (- ⊗ᴸ S/(hᵐ))` to the hypersheafification `𝒞_ℋ(X/A₀)` of
`E ↦ C_ℋ(E/A₀)`. Here the completion is taken on each affine étale chart before sheafifying. -/
@[expose] def qOmegaX :
    CochainComplex.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{0} Habiro)) :=
  (etaleComplex f Habiro).obj (qOmegaBounded F)

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The complex of sheaves underlying `qΩ_{X/R}`. -/
@[expose] def qOmegaSheaf :
    CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} Habiro)) ℤ := (qOmegaX F f).obj

/-- `qΩ_{X/R}` is the termwise sheafification of the presheaf `qOmegaPresheaf F` on charts. -/
theorem qOmegaSheaf_eq : qOmegaSheaf F f =
    ((sheafify X Habiro).mapHomologicalComplex (.up ℤ)).obj
      ((presheafComplex (.up ℤ)).obj (relChartRings f ⋙ qOmegaPresheaf F)) := by rfl

/-- Paper: Complete Equation (I.3.5.5.1), p. 107. The cohomology
`Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})`: the `j`-th cohomology of the derived global sections of
`qOmegaX F f` on the small étale site. -/
@[expose] def printedRelCoh : ModuleCat.{0} Habiro :=
  (plusHyper (sectionsFunctor X Habiro) j).obj (qOmegaX F f)

/-- Derived global sections of `qΩ_{X/R}`, computed by the right derived functor of sections. -/
theorem printedRelCoh_eq : printedRelCoh F f j =
    (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) j).obj (DerivedCategory.Plus.ι.obj
      ((sectionsFunctor X Habiro).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (qOmegaX F f)))) := by rfl

/-- The first arrow of the zigzag on étale hypercohomology. -/
@[expose] def cohLeft :
    printedRelCoh F f j ⟶ (etaleHyper f Habiro j).obj (middleBounded F) :=
  (etaleHyper f Habiro j).map (X := qOmegaBounded F) (ObjectProperty.homMk (zigzagLeft F))

/-- The first arrow of the zigzag is invertible on étale hypercohomology. -/
theorem cohLeft_isIso : IsIso (cohLeft F f j) :=
  etaleHyper_isIso f _ (zigzagLeft_quasiIso F) j

/-- The second arrow of the zigzag on étale hypercohomology. -/
@[expose] def cohRight : (etaleHyper f Habiro j).obj (restrictInt (relativeComplex F) (ground R)) ⟶
    (etaleHyper f Habiro j).obj (middleBounded F) :=
  (etaleHyper f Habiro j).map (Y := middleBounded F) (ObjectProperty.homMk (zigzagRight F))

/-- The second arrow of the zigzag is invertible on étale hypercohomology. -/
theorem cohRight_isIso : IsIso (cohRight F f j) :=
  etaleHyper_isIso f _ (zigzagRight_quasiIso F) j

include F in
/-- `R⟦h⟧` is flat over `ℤ`, for `R` étale over a polynomial ring. -/
theorem flat_taylorBase : (algebraMap ℤ Ah(R)).Flat := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  have h : ((constIncl R).comp (algebraMap ℤ R)).Flat := RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (flat_constIncl R)
  rwa [RingHom.ext_int ((constIncl R).comp (algebraMap ℤ R)) (algebraMap ℤ Ah(R))] at h

private theorem p28rsb_a_dvd (r : ℕ) {n : ℤ} (hn : n ≠ 0) (w : S) (hw : a r ∣ n • w) : a r ∣ w := by
  induction r generalizing w with
  | zero => rw [a, Finset.prod_range_zero]; exact one_dvd w
  | succ r ih =>
    have ha : a r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr fun h0 => Nat.succ_ne_zero i
        (by simpa using (congrArg Polynomial.natDegree h0).symm)
    rw [a_succ] at hw ⊢
    obtain ⟨v, rfl⟩ := ih w ((Dvd.intro _ rfl).trans hw)
    rw [← mul_smul_comm, mul_dvd_mul_iff_left ha] at hw
    refine mul_dvd_mul_left _ ?_
    have hm := Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero r)
    rw [← neg_sub, neg_dvd, ← map_one Polynomial.C] at hw ⊢
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm] at hw ⊢
    rw [Polynomial.smul_modByMonic] at hw
    exact (smul_eq_zero.mp hw).resolve_left hn

/-- Habiro's ring is flat over `ℤ`: each `a_r` is a unit multiple of a monic polynomial. -/
theorem flat_habiro : (algebraMap ℤ Habiro).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  have : Module.IsTorsionFree ℤ Habiro := ⟨fun n hn => by
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx => ?_
    apply Subtype.ext
    funext r
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (proj r x)
    have h₁ : proj r (n • x) = 0 := (congrArg (proj r) hx).trans (map_zero _)
    rw [map_zsmul, ← hw, ← map_zsmul] at h₁
    have h₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₁)
    refine (proj_apply r x).symm.trans (Eq.trans ?_
      ((map_zero (proj r)).symm.trans (proj_apply r 0)))
    exact hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (p28rsb_a_dvd r hn.ne_zero w h₂)))⟩
  infer_instance

/-- The strict relative model computes the hypercohomology of `relativeInt F`. -/
@[expose] def cohModel :
    (ModuleCat.restrictScalars (ground R)).obj (relCoh f (relativeComplex F) j) ≅
      (etaleHyper f Habiro j).obj (restrictInt (relativeComplex F) (ground R)) :=
  relCohRestrictIso f (relativeComplex F) j (ground R) (flat_taylorBase F) flat_habiro

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The cohomology `Hʲ(X_ét, qΩ_{X/R})` of the printed
complex (I.3.5.5.1) is the cohomology of the strict model `relativeComplex F` over `R⟦h⟧`, by the
isomorphism of `ℋ`-modules induced by the zigzag
`qΩ_{E/R} ⟶ zigzagMiddle F ⟵ relativeComplex F`. -/
@[expose] def printedRelCohIso :
    (ModuleCat.restrictScalars (ground R)).obj (relCoh f (relativeComplex F) j) ≅
      printedRelCoh F f j :=
  haveI := cohLeft_isIso F f j
  haveI := cohRight_isIso F f j
  cohModel F f j ≪≫ asIso (cohRight F f j) ≪≫ (asIso (cohLeft F f j)).symm

/-- The defining equation of `printedRelCohIso`. As the first arrow of the zigzag is invertible on
hypercohomology, it determines the isomorphism. -/
theorem printedRelCohIso_hom :
    (printedRelCohIso F f j).hom ≫ cohLeft F f j = (cohModel F f j).hom ≫ cohRight F f j := by
  have := cohLeft_isIso F f j
  simp only [printedRelCohIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-! The scalars of `R⟦h⟧`. -/

/-- The action of `R⟦h⟧` on the middle term of the zigzag, induced by its action `strictScalars F`
on the normalized expanded nerve. -/
@[expose] def middleScalar (a : Ah(R)) : middleBounded F ⟶ middleBounded F :=
  ObjectProperty.homMk (Functor.whiskerRight
    (Functor.whiskerRight (strictScalars F a).asHom ((extN).extendFunctor _)) completions)

/-- The action on `E ↦ qΩ_{E/R}` of the completed polynomial base of `C_ℋ(E/A₀)`. -/
@[expose] def qOmegaScalar (r : (baseSystem d).limit) : qOmegaBounded F ⟶ qOmegaBounded F :=
  ObjectProperty.homMk (Functor.whiskerRight
    (Functor.whiskerRight (cochainScalars F r).asHom ((extN).extendFunctor _)) completions)

/-- The first arrow of the zigzag is linear for the base of `C_ℋ(E/A₀)`. -/
theorem zigzagLeft_scalar (r : (baseSystem d).limit) :
    (qOmegaScalar F r).hom ≫ zigzagLeft F =
      zigzagLeft F ≫ (middleScalar F (baseTaylor F r)).hom := by
  have h := congrArg (fun φ => Functor.whiskerRight (Functor.whiskerRight φ
    ((extN).extendFunctor _)) completions) (strictUnit_base_linear F r)
  simp only [Functor.whiskerRight_comp] at h
  exact h

/-- The second arrow of the zigzag is linear for the natural action of `R⟦h⟧`. -/
theorem zigzagRight_scalar (a : Ah(R)) :
    (restrictIntScalar (relativeComplex F) (ground R) a).hom ≫ zigzagRight F =
      zigzagRight F ≫ (middleScalar F a).hom := by
  have h₀ : Functor.whiskerLeft (relativeComplex F)
      (NatTrans.mapHomologicalComplex (action a (ground R)) (.up ℕ)) ≫ (restrictionIso F).hom =
      (restrictionIso F).hom ≫ (strictScalars F a).asHom := by
    apply NatTrans.ext
    funext E
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => restrictionIso_smul F E n a x)
  apply NatTrans.ext
  funext E
  have h₁ := congrArg ((extN).extendFunctor (ModuleCat.{0} Habiro)).map
    (congrArg (fun φ => φ.app E) h₀)
  simp only [NatTrans.comp_app, Functor.map_comp] at h₁
  have h₂ := completionsUnit.naturality
    (((extN).extendFunctor (ModuleCat.{0} Habiro)).map ((strictScalars F a).asHom.app E))
  let t := completionsUnit.app ((strictInt F).obj E)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (((extN).extendFunctor (ModuleCat.{0} Habiro)).map
    ((restrictionIso F).hom.app E) ≫ ·) h₂

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Under `printedRelCohIso`, multiplication by
`a : R⟦h⟧` on the cohomology of the model corresponds to the map induced on `Hʲ(X_ét, -)` by the
natural action of `a` on the expanded nerves. -/
theorem printedRelCohIso_smul (a : Ah(R)) :
    (ModuleCat.restrictScalars (ground R)).map (a • 𝟙 (relCoh f (relativeComplex F) j)) ≫
        (printedRelCohIso F f j).hom ≫ cohLeft F f j =
      (printedRelCohIso F f j).hom ≫ cohLeft F f j ≫
        (etaleHyper f Habiro j).map (middleScalar F a) := by
  have h₁ := relCohRestrictIso_smul f (relativeComplex F) j (ground R) (flat_taylorBase F)
    flat_habiro a
  have h₂ : (etaleHyper f Habiro j).map (restrictIntScalar (relativeComplex F) (ground R) a) ≫
      cohRight F f j = cohRight F f j ≫ (etaleHyper f Habiro j).map (middleScalar F a) := by
    refine ((etaleHyper f Habiro j).map_comp _ _).symm.trans (Eq.trans ?_
      ((etaleHyper f Habiro j).map_comp _ _))
    exact congrArg _ (ObjectProperty.hom_ext _ (zigzagRight_scalar F a))
  rw [← Category.assoc (printedRelCohIso F f j).hom, printedRelCohIso_hom, Category.assoc, ← h₂]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cohRight F f j) h₁).trans
    (Category.assoc _ _ _))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The base `A₀` acts functorially on
`E ↦ qΩ_{E/R}`, hence on `Hʲ(X_ét, qΩ_{X/R})`. Under `printedRelCohIso` this is the action of `A₀`
through its Taylor map to `R⟦h⟧`: the `R⟦h⟧`-structure extends the action of the base. -/
theorem printedRelCohIso_base (r : (baseSystem d).limit) :
    (ModuleCat.restrictScalars (ground R)).map
        (baseTaylor F r • 𝟙 (relCoh f (relativeComplex F) j)) ≫ (printedRelCohIso F f j).hom =
      (printedRelCohIso F f j).hom ≫ (etaleHyper f Habiro j).map (qOmegaScalar F r) := by
  have := cohLeft_isIso F f j
  apply (cancel_mono (cohLeft F f j)).mp
  have h : (etaleHyper f Habiro j).map (qOmegaScalar F r) ≫ cohLeft F f j =
      cohLeft F f j ≫ (etaleHyper f Habiro j).map (middleScalar F (baseTaylor F r)) := by
    refine ((etaleHyper f Habiro j).map_comp _ _).symm.trans (Eq.trans ?_
      ((etaleHyper f Habiro j).map_comp _ _))
    exact congrArg _ (ObjectProperty.hom_ext _ (zigzagLeft_scalar F r))
  refine (Category.assoc _ _ _).trans ((printedRelCohIso_smul F f j (baseTaylor F r)).trans ?_)
  exact (congrArg ((printedRelCohIso F f j).hom ≫ ·) h.symm).trans (Category.assoc _ _ _).symm

end Printed

section Transport

open CategoryTheory AlgebraicGeometry GlobalFibre RelativeNerve RelativeTotal Hab
open SpecialComparison.GaussManin RelativeBridge
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (TensorProduct ℤ S R) h}) (TensorProduct ℤ S R)

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "Hm" => relCoh f (relativeComplex F) j
local notation "HdR" => relDeRhamCoh f j

/-- The additive isomorphism underlying `printedRelCohIso`. -/
@[expose] def printedRelCohEquiv : Hm ≃+ printedRelCoh F f j :=
  (printedRelCohIso F f j).toLinearEquiv.toAddEquiv

/-- `printedRelCohEquiv` is the function underlying `printedRelCohIso`. -/
theorem printedRelCohEquiv_apply (x : Hm) :
    printedRelCohEquiv F f j x = (printedRelCohIso F f j).hom x := by rfl

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The `R⟦h⟧`-module structure on
`Hʲ(X_ét, qΩ_{X/R})`. By `printedRelCoh_smul` it is the action induced by the natural action of
`R⟦h⟧` on the expanded nerves, by `printedRelCoh_base_smul` it extends the functorial action of the
base `A₀`, and by `printedRelCoh_ground_smul` it extends the `ℋ`-module structure. -/
@[expose, reducible] def printedModule : Module Ah(R) (printedRelCoh F f j) where
  smul r x := printedRelCohEquiv F f j (r • (printedRelCohEquiv F f j).symm x)
  one_smul _ := (congrArg _ (one_smul _ _)).trans ((printedRelCohEquiv F f j).apply_symm_apply _)
  mul_smul r s _ := (congrArg _ (mul_smul r s _)).trans (congrArg (fun y =>
    printedRelCohEquiv F f j (r • y)) ((printedRelCohEquiv F f j).symm_apply_apply _).symm)
  smul_zero r := (congrArg (fun y => printedRelCohEquiv F f j (r • y)) (map_zero _)).trans
    ((congrArg _ (smul_zero r)).trans (map_zero _))
  smul_add r x y := (congrArg (fun y => printedRelCohEquiv F f j (r • y)) (map_add _ x y)).trans
    ((congrArg _ (smul_add r _ _)).trans (map_add _ _ _))
  add_smul r s _ := (congrArg _ (add_smul r s _)).trans (map_add _ _ _)
  zero_smul _ := (congrArg _ (zero_smul _ _)).trans (map_zero _)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. `Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})` as a module over
`R⟦h⟧`. -/
@[expose] def printedRelModule : ModuleCat.{0} Ah(R) :=
  letI := printedModule F f j
  ModuleCat.of Ah(R) (printedRelCoh F f j)

local notation "Hq" => printedRelModule F f j

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The isomorphism `printedRelCohIso`, linear over
`R⟦h⟧`. -/
@[expose] def printedRelModuleIso : Hm ≅ Hq :=
  { hom := ModuleCat.ofHom (X := Hm) (Y := Hq)
      { toFun := fun x => printedRelCohEquiv F f j x
        map_add' := map_add (printedRelCohEquiv F f j)
        map_smul' := fun r x => congrArg (fun y => printedRelCohEquiv F f j (r • y))
          ((printedRelCohEquiv F f j).symm_apply_apply x).symm }
    inv := ModuleCat.ofHom (X := Hq) (Y := Hm)
      { toFun := fun x => (printedRelCohEquiv F f j).symm x
        map_add' := map_add (printedRelCohEquiv F f j).symm
        map_smul' := fun _ _ => (printedRelCohEquiv F f j).symm_apply_apply _ }
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext (printedRelCohEquiv F f j).symm_apply_apply)
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (printedRelCohEquiv F f j).apply_symm_apply) }

/-- `printedRelModuleIso` is the function underlying `printedRelCohIso`. -/
theorem printedRelModuleIso_hom (x : Hm) :
    (printedRelModuleIso F f j).hom x = (printedRelCohIso F f j).hom x := by rfl

/-- The `R⟦h⟧`-action on `Hʲ(X_ét, qΩ_{X/R})` is induced, through the invertible first arrow of the
zigzag, by the natural action `strictScalars F` on the expanded nerves. -/
theorem printedRelCoh_smul (a : Ah(R)) (x : Hq) :
    cohLeft F f j (a • x : Hq) =
      (etaleHyper f Habiro j).map (middleScalar F a) (cohLeft F f j x) := by
  have h := ConcreteCategory.congr_hom (printedRelCohIso_smul F f j a)
    ((printedRelCohEquiv F f j).symm x)
  exact h.trans (congrArg (fun y => (etaleHyper f Habiro j).map (middleScalar F a)
    (cohLeft F f j y)) ((printedRelCohEquiv F f j).apply_symm_apply x))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The `R⟦h⟧`-structure on `Hʲ(X_ét, qΩ_{X/R})` extends
the action of the completed polynomial base of `C_ℋ(E/A₀)`, which is functorial on
`E ↦ qΩ_{E/R}`. -/
theorem printedRelCoh_base_smul (r : (baseSystem d).limit) (x : Hq) :
    (baseTaylor F r • x : Hq) = (etaleHyper f Habiro j).map (qOmegaScalar F r) x := by
  have h := ConcreteCategory.congr_hom (printedRelCohIso_base F f j r)
    ((printedRelCohEquiv F f j).symm x)
  exact h.trans (congrArg ((etaleHyper f Habiro j).map (qOmegaScalar F r))
    ((printedRelCohEquiv F f j).apply_symm_apply x))

/-- The `R⟦h⟧`-structure extends the `ℋ`-module structure of `Hʲ(X_ét, qΩ_{X/R})`. -/
theorem printedRelCoh_ground_smul (c : Habiro) (x : Hq) :
    ((RelativeTotal.ground R c : Ah(R)) • x : Hq) =
      c • (show printedRelCoh F f j from x) := by
  let y : (ModuleCat.restrictScalars (ground R)).obj (Hm) := (printedRelCohEquiv F f j).symm x
  have h : (printedRelCohIso F f j).hom (c • y) = c • (printedRelCohIso F f j).hom y :=
    map_smul (printedRelCohIso F f j).hom.hom c y
  exact h.trans (congrArg (fun z : printedRelCoh F f j => c • z)
    ((printedRelCohEquiv F f j).apply_symm_apply x))

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The `q`-connection on
`Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})`. -/
@[expose] def printedQConnection : QConnection F (Hq) where
  D i := (printedRelCohEquiv F f j).toAddMonoidHom.comp
    (((qConnection F f j).D i).comp (printedRelCohEquiv F f j).symm.toAddMonoidHom)
  comm i k x := by
    have h := (qConnection F f j).comm i k ((printedRelCohEquiv F f j).symm x)
    have e (i k : Fin d) (y : Hm) : printedRelCohEquiv F f j ((qConnection F f j).D i
        ((printedRelCohEquiv F f j).symm (printedRelCohEquiv F f j ((qConnection F f j).D k y)))) =
      printedRelCohEquiv F f j ((qConnection F f j).D i ((qConnection F f j).D k y)) :=
      congrArg (fun z => printedRelCohEquiv F f j ((qConnection F f j).D i z))
        ((printedRelCohEquiv F f j).symm_apply_apply _)
    exact (e _ _ _).trans ((congrArg (printedRelCohEquiv F f j) h).trans (e _ _ _).symm)
  leibniz i r x := by
    let y := (printedRelCohEquiv F f j).symm x
    have h := (qConnection F f j).leibniz i r y
    have e₁ : (printedRelCohEquiv F f j).symm (printedRelCohEquiv F f j (r • y)) = r • y :=
      (printedRelCohEquiv F f j).symm_apply_apply _
    have e₂ : (printedRelCohEquiv F f j).symm
        (printedRelCohEquiv F f j ((qConnection F f j).D i y)) =
      (qConnection F f j).D i y := (printedRelCohEquiv F f j).symm_apply_apply _
    refine (congrArg (fun z => printedRelCohEquiv F f j ((qConnection F f j).D i z)) e₁).trans ?_
    refine (congrArg (printedRelCohEquiv F f j) h).trans ((map_add _ _ _).trans ?_)
    exact congrArg (fun z => _ + printedRelCohEquiv F f j (F.lift.shift i r • z)) e₂.symm

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The comparison with the strict model carries the
operators of `qConnection` to those of `printedQConnection`. -/
theorem printedQConnection_iso (i : Fin d) (x : Hm) :
    (printedQConnection F f j).D i ((printedRelModuleIso F f j).hom x) =
      (printedRelModuleIso F f j).hom ((qConnection F f j).D i x) :=
  congrArg (fun z => printedRelCohEquiv F f j ((qConnection F f j).D i z))
    ((printedRelCohEquiv F f j).symm_apply_apply x)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Reduction modulo `h`
`Hʲ(X_ét, qΩ_{X/R}) ⟶ Pʲ = Hʲ_dR(X/R)`, linear along `R⟦h⟧ → R`, `h ↦ 0`. -/
@[expose] def printedReduction : Hq ⟶ (ModuleCat.restrictScalars (constAug R)).obj (HdR) :=
  (printedRelModuleIso F f j).inv ≫ deRhamReduction F f j

/-- The comparison with the strict model is compatible with the two reductions. -/
theorem printedReduction_iso :
    (printedRelModuleIso F f j).hom ≫ printedReduction F f j = deRhamReduction F f j :=
  (printedRelModuleIso F f j).hom_inv_id_assoc _

/-- Reduction modulo `h` is linear along `R⟦h⟧ → R`. -/
theorem printedReduction_smul (r : Ah(R)) (x : Hq) :
    (show HdR from printedReduction F f j (r • x)) =
      constAug R r • (show HdR from printedReduction F f j x) :=
  (printedReduction F f j).hom.map_smul r x

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. Reduction modulo `h` carries the `q`-connection on
`Hʲ(X_ét, qΩ_{X/R})` to the Gauss–Manin connection on `Hʲ_dR(X/R)`. -/
theorem printedReduction_qConnection (i : Fin d) (x : Hq) :
    (show HdR from printedReduction F f j ((printedQConnection F f j).D i x)) =
      katzOdaConnection F f j i (printedReduction F f j x) := by
  have e : (printedRelCohEquiv F f j).symm ((printedQConnection F f j).D i x) =
    (qConnection F f j).D i ((printedRelCohEquiv F f j).symm x) :=
    (printedRelCohEquiv F f j).symm_apply_apply _
  exact (congrArg (fun y => (show HdR from deRhamReduction F f j y)) e).trans
    (deRhamReduction_qConnection F f j i ((printedRelCohEquiv F f j).symm x))

section Proper

variable [IsProper f]

/-- For proper `f` with finite projective de Rham cohomology, reduction is surjective. -/
theorem printedReduction_surjective
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    Function.Surjective (printedReduction F f j) := fun y => by
  obtain ⟨x, hx⟩ := deRhamReduction_surjective F f j hp y
  exact ⟨(printedRelModuleIso F f j).hom x,
    (ConcreteCategory.congr_hom (printedReduction_iso F f j) x).trans hx⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For `X` proper and smooth over `R` with every `Pⁿ`
finite projective, reduction modulo `h` identifies `Hʲ(X_ét, qΩ_{X/R}) ⊗_{R⟦h⟧} R` with `Pʲ`. -/
theorem printedReduction_isIso
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (constAug R)).homEquiv (Hq) (HdR)).symm
      (printedReduction F f j)) := by
  have := deRhamReduction_isIso F f j hp
  rw [printedReduction, Adjunction.homEquiv_naturality_left_symm]
  infer_instance

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Let `X` be proper and smooth over `R`, with every
`Pⁿ = Hⁿ_dR(X/R)` finite projective over `R`. Then `Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})` is finite
projective over `R⟦h⟧`, and reduction modulo `h` induces an isomorphism of `Hʲ_q(X/R) ⊗_{R⟦h⟧} R`
with `Pʲ`. Here `qΩ_{X/R}` is `qOmegaX F f`, the complex of étale sheaves built from
`Rlim_m (C_ℋ(E/A₀) ⊗ᴸ_ℋ S/(hᵐ))`. -/
theorem printedRelCoh_finite_projective
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    let η := (ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (Hq)
    Module.Finite Ah(R) (Hq) ∧ Module.Projective Ah(R) (Hq) ∧
      ∃ e : (ModuleCat.extendScalars (constAug R)).obj (Hq) ≅ HdR,
        ∀ x : Hq, e.hom (η x) = printedReduction F f j x := by
  intro η
  obtain ⟨hf, hm, _⟩ := (chainModel_and_properProjective F).2 X f hp j
  let l := (printedRelModuleIso F f j).toLinearEquiv
  have := printedReduction_isIso F f j hp
  let a := ModuleCat.extendRestrictScalarsAdj (constAug R)
  refine ⟨Module.Finite.equiv l, Module.Projective.of_equiv l,
    asIso ((a.homEquiv (Hq) (HdR)).symm (printedReduction F f j)), fun x => ?_⟩
  exact congrArg (fun g : Hq ⟶ (ModuleCat.restrictScalars (constAug R)).obj (HdR) => g x)
    ((a.homEquiv (Hq) (HdR)).apply_symm_apply (printedReduction F f j))

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. Let `X` be proper and smooth over `R`, with every
`Pⁿ = Hⁿ_dR(X/R)` finite projective. The operators `Dᵢ` of `printedQConnection` on
`Hʲ_q(X/R) = Hʲ(X_ét, qΩ_{X/R})` commute and satisfy `Dᵢ(rv) = Dᵢ(r)v + γᵢ(r)Dᵢ(v)` for
`r ∈ R⟦h⟧`. The reduction isomorphism `Hʲ_q(X/R) ⊗_{R⟦h⟧} R ≅ Hʲ_dR(X/R)` carries `Dᵢ` to the
`dtᵢ`-component of the ordinary Gauss–Manin connection `katzOdaConnection`, the connecting map of
the sequence of Katz and Oda. -/
theorem printedRelCoh_gaussManin
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    let η := (ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app (Hq)
    (∀ (i k : Fin d) (x : Hq), (printedQConnection F f j).D i ((printedQConnection F f j).D k x) =
      (printedQConnection F f j).D k ((printedQConnection F f j).D i x)) ∧
    (∀ (i : Fin d) (r : Ah(R)) (x : Hq), (printedQConnection F f j).D i (r • x) =
      F.lift.partialOp i r • x + F.lift.shift i r • (printedQConnection F f j).D i x) ∧
    ∃ e : (ModuleCat.extendScalars (constAug R)).obj (Hq) ≅ HdR,
      (∀ x : Hq, e.hom (η x) = printedReduction F f j x) ∧
      ∀ (i : Fin d) (x : Hq), e.hom (η ((printedQConnection F f j).D i x)) =
        katzOdaConnection F f j i (e.hom (η x)) := by
  intro η
  obtain ⟨_, _, e, he⟩ := printedRelCoh_finite_projective F f j hp
  refine ⟨(printedQConnection F f j).comm, (printedQConnection F f j).leibniz, e, he,
    fun i x => ?_⟩
  exact (he _).trans ((printedReduction_qConnection F f j i x).trans
    (congrArg (katzOdaConnection F f j i) (he x).symm))

end Proper

/-- Paper: Complete Theorem I.3.5.5.1 and Corollary I.3.5.5.2, pp. 107, 109. Non-vacuity witness,
over `R = ℤ[t]` with its identity frame. For `X = Spec R` and `j = 0` all hypotheses hold,
`H⁰(X_ét, qΩ_{X/R})` and `H⁰_dR(X/R)` are nonzero, the reduction between them is surjective, and
both the `q`-connection and the Gauss–Manin connection are nonzero. -/
theorem relativeSheafBridge_witness :
    let R := MvPolynomial (Fin 1) ℤ
    let F := ZFrame.polynomial 1
    let f := 𝟙 (Spec (CommRingCat.of R))
    IsProper f ∧
    (∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) ∧
    Nontrivial (printedRelCoh F f 0) ∧ Nontrivial (relDeRhamCoh f 0) ∧
    Function.Surjective (printedReduction F f 0) ∧
    (printedQConnection F f 0).D 0 ≠ 0 ∧ katzOdaConnection F f 0 0 ≠ 0 := by
  intro R F f
  obtain ⟨hf, hp, hq, hd, _, hk, _⟩ := relativeBridge_witness
  have hs := printedReduction_surjective F f 0 hp
  refine ⟨hf, hp, (printedRelCohEquiv F f 0).symm.toEquiv.nontrivial, hd, hs,
    fun h0 => hk (AddMonoidHom.ext fun v => ?_), hk⟩
  obtain ⟨x, rfl⟩ := hs v
  refine (printedReduction_qConnection F f 0 0 x).symm.trans ?_
  rw [h0]
  exact (printedReduction F f 0).hom.map_zero

end Transport

end Masullo.ADII.Scholze.RelativeSheafBridge
