module

public import Masullo.PartIII.Chapter4.EtaleComparison.RelativeSite
import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison_Imports

/-! Complete, Part III, Chapter 4, §III.4.4.2 ("Comparison with the relative site of Marks"),
Theorem III.4.4.2.1, pp. 338–339.

* `localCompletionAt`: the completion `LΛ_{(w,h)}` of (III.4.4.2.1) and (III.4.4.3.1).
* `relativeSite_comparison`: (III.4.4.2.1), the local comparison of `C_Ad(R)` and `GΩ_R` with
  the relative prismatic cohomology of `𝔛' = Spf((R ⊗_{B,σ_v} D/t)^∧_ϖ)`, for the prism
  `(D, (t))` with its actual Frobenius `φ_w`.

The geometric comparison (III.4.4.2.2), p. 339, over the period prism `𝒫 = W_L(𝒪_ℂ^♭)`, is
not stated: see the `TODO(later)` at the end of this file. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze
open scoped TensorProduct Simplicial

/-! ### Absorption of principal completion by the two-element completion -/

section CompletionAbsorption

open CategoryTheory.Pretriangulated CochainComplex CountableMilnorTower
open CategoryTheory.Preadditive CochainComplex.mappingCone
open DerivedCategory
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "Q" => DerivedCategory.Q

-- The exchange of the two mapping-cone directions follows the component calculation in
-- DeformedDeRhamFiltration.FormalSite_Completion (the doubly shifted term changes sign).
section
variable {C : Type*} [Category* C] [Abelian C]
variable {K L M N : CochainComplex C ℤ} (f : K ⟶ L) (g : M ⟶ N)
  (a : K ⟶ M) (b : L ⟶ N)

private def coneLeft (i : ℤ) : K.X (i+1) ⟶ (mappingCone f).X i :=
  (inl f).v (i+1) i (by omega)
private def coneRight (i : ℤ) : L.X i ⟶ (mappingCone f).X i := (inr f).f i

private theorem coneComponentExt (i : ℤ) {Z : C} {u v : (mappingCone f).X i ⟶ Z}
    (hl : coneLeft f i ≫ u = coneLeft f i ≫ v) (hr : coneRight f i ≫ u = coneRight f i ≫ v) : u = v :=
  ext_from f (i+1) i rfl hl hr

private def coneComponentDesc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    (mappingCone f).X i ⟶ Z :=
  (fst f).val.v i (i+1) rfl ≫ u + (snd f).v i i (add_zero _) ≫ v

@[reassoc] private theorem coneLeft_desc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    coneLeft f i ≫ coneComponentDesc f i u v = u := by
  simp [coneLeft, coneComponentDesc]

@[reassoc] private theorem coneRight_desc (i : ℤ) {Z : C} (u : K.X (i+1) ⟶ Z) (v : L.X i ⟶ Z) :
    coneRight f i ≫ coneComponentDesc f i u v = v := by
  simp [coneRight, coneComponentDesc]

@[reassoc] private theorem coneLeft_diff (i : ℤ) :
    coneLeft f i ≫ (mappingCone f).d i (i+1) =
      f.f (i+1) ≫ coneRight f (i+1) - K.d (i+1) (i+1+1) ≫ coneLeft f (i+1) :=
  inl_v_d f (i+1) i (i+1+1) (by omega) (by omega)

@[reassoc] private theorem coneRight_diff (i : ℤ) :
    coneRight f i ≫ (mappingCone f).d i (i+1) = L.d i (i+1) ≫ coneRight f (i+1) := inr_f_d f _ _

@[reassoc] private theorem coneLeft_map (h : f ≫ b = a ≫ g) (i : ℤ) :
    coneLeft f i ≫ ((mappingCone.map f g a b h)).f i = a.f (i+1) ≫ coneLeft g i := by
  simp [coneLeft, mappingCone.map]

@[reassoc] private theorem coneRight_map (h : f ≫ b = a ≫ g) (i : ℤ) :
    coneRight f i ≫ ((mappingCone.map f g a b h)).f i = b.f i ≫ coneRight g i := by
  simp [coneRight, mappingCone.map]

/-- Exchange the two cone directions. The doubly shifted summand changes sign. -/
private def swapX (h : f ≫ b = a ≫ g) (i : ℤ) : (mappingCone (mappingCone.map f g a b h)).X i ⟶ (mappingCone (mappingCone.map a b f g h.symm)).X i :=
  coneComponentDesc (mappingCone.map f g a b h) i
    (coneComponentDesc f (i+1) (-(coneLeft a (i+1) ≫ coneLeft (mappingCone.map a b f g h.symm) i)) (coneLeft b i ≫ coneRight (mappingCone.map a b f g h.symm) i))
    (coneComponentDesc g i (coneRight a (i+1) ≫ coneLeft (mappingCone.map a b f g h.symm) i) (coneRight b i ≫ coneRight (mappingCone.map a b f g h.symm) i))

private theorem swap_comm (h : f ≫ b = a ≫ g) (i : ℤ) :
    swapX f g a b h i ≫ (mappingCone (mappingCone.map a b f g h.symm)).d i (i+1) =
    (mappingCone (mappingCone.map f g a b h)).d i (i+1) ≫ swapX f g a b h (i+1) := by
  apply coneComponentExt
  · apply coneComponentExt
    all_goals
      simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
        coneLeft_diff_assoc, coneRight_diff_assoc, coneLeft_diff, coneRight_diff, coneLeft_map_assoc, coneRight_map_assoc,
        sub_comp, comp_sub, neg_comp, comp_neg, Category.assoc]
    abel
  · apply coneComponentExt
    all_goals
      simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
        coneLeft_diff_assoc, coneRight_diff_assoc, coneLeft_diff, coneRight_diff, coneRight_map_assoc,
        sub_comp, comp_sub, Category.assoc]

private theorem swap_square (h : f ≫ b = a ≫ g) (i : ℤ) :
    swapX f g a b h i ≫ swapX a b f g h.symm i = 𝟙 _ := by
  apply coneComponentExt <;> apply coneComponentExt <;>
    simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc, coneLeft_desc, coneRight_desc,
      Category.comp_id, neg_comp, Category.assoc, neg_neg]

private def swap (h : f ≫ b = a ≫ g) : mappingCone (mappingCone.map f g a b h) ≅ mappingCone (mappingCone.map a b f g h.symm) where
  hom := { f := swapX f g a b h
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm f g a b h i }
  inv := { f := swapX a b f g h.symm
           comm' := fun i j hij => by
             obtain rfl : i + 1 = j := hij
             exact swap_comm a b f g h.symm i }
  hom_inv_id := HomologicalComplex.Hom.ext (funext fun i => swap_square f g a b h i)
  inv_hom_id := HomologicalComplex.Hom.ext (funext fun i => swap_square a b f g h.symm i)

end

section
variable {C : Type*} [Category* C] [Abelian C] {Λ : Type*} [CommRing Λ] [Linear Λ C]
variable {K L K' L' : CochainComplex C ℤ}

private theorem scalar_comm (t : Λ) {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (t • 𝟙 K) ≫ f = f ≫ (t • 𝟙 L) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem cone_map_smul {f : K ⟶ L} {g : K' ⟶ L'} {a : K ⟶ K'} {b : L ⟶ L'}
    (h : f ≫ b = a ≫ g) (t : Λ) :
    t • mappingCone.map f g a b h = mappingCone.map f g (t • a) (t • b)
      (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

private theorem cone_map_scalar (t : Λ) (f : K ⟶ L) :
    mappingCone.map f f (t • 𝟙 K) (t • 𝟙 L) (scalar_comm t f).symm = t • 𝟙 (mappingCone f) := by
  rw [← cone_map_smul (by rw [Category.comp_id, Category.id_comp]), mappingCone.map_id]

private def scalarCone (t : Λ) (K : CochainComplex C ℤ) := mappingCone (t • 𝟙 K)

private def scalarMap (t : Λ) (f : K ⟶ L) : scalarCone t K ⟶ scalarCone t L :=
  mappingCone.map _ _ f f (scalar_comm t f)

private def scalarSwap (t : Λ) (f : K ⟶ L) : mappingCone (scalarMap t f) ≅ scalarCone t (mappingCone f) :=
  swap (t • 𝟙 K) (t • 𝟙 L) f f (scalar_comm t f) ≪≫
    eqToIso (congrArg (fun d : mappingCone f ⟶ mappingCone f => mappingCone d) (cone_map_scalar t f))


end

section
variable {A : Type} [CommRing A]
variable {K L : CochainComplex (ModuleCat.{0} A) ℤ}
private theorem coneMap_quasiIso {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat.{0} A) ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map φ₁ φ₂ a b comm) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap φ₁ φ₂ a b comm))
    (DerivedCategory.mappingCone_triangle_distinguished φ₁)
    (DerivedCategory.mappingCone_triangle_distinguished φ₂)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map b)))

private theorem scalarMap_qi (a : A) (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (scalarMap a f) := by
  exact coneMap_quasiIso _ _ f f _

private theorem elemStep_naturality (a : A) (f : K ⟶ L) (m : ℕ) :
    derivedElemStep a K m ≫ scalarMap (a ^ (m + 1)) f =
      scalarMap (a ^ (m + 2)) f ≫ derivedElemStep a L m := by
  rw [derivedElemStep_def, derivedElemStep_def]
  dsimp only [scalarMap, scalarCone, derivedElemStage]
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private def elemStageMap (a : A) (f : K ⟶ L) (n : ℕ) :
    derivedElemStage a K n ⟶ derivedElemStage a L n :=
  scalarMap (a ^ (n + 1)) f

private theorem elemStageMap_qi (a : A) (f : K ⟶ L) (n : ℕ) [QuasiIso f] :
    QuasiIso (elemStageMap a f n) := scalarMap_qi _ _

private def pairStageMap (a b : A) (f : K ⟶ L) (n : ℕ) :
    derivedPairStage a b K n ⟶ derivedPairStage a b L n :=
  scalarMap (b ^ (n + 1)) (elemStageMap a f n)

private theorem pairStep_naturality (a b : A) (f : K ⟶ L) (m : ℕ) :
    derivedPairStep a b K m ≫ pairStageMap a b f m =
      pairStageMap a b f (m + 1) ≫ derivedPairStep a b L m := by
  rw [derivedPairStep_def, derivedPairStep_def]
  dsimp only [pairStageMap, scalarMap, scalarCone, derivedPairStage]
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [Linear.smul_comp, Linear.comp_smul]
  have h : derivedElemStep a K m ≫ elemStageMap a f m =
      elemStageMap a f (m + 1) ≫ derivedElemStep a L m :=
    elemStep_naturality a f m
  simp only [h]

private theorem milnor_iso_of_stage_quasiIso
    {X Y : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (s : ∀ n, X (n + 1) ⟶ X n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (f : ∀ n, X n ⟶ Y n) (hf : ∀ n, QuasiIso (f n))
    (h : ∀ n, s n ≫ f n = f (n + 1) ≫ t n) :
    Nonempty (DerivedCategory.Q.obj (mappingCocone (Pi.lift fun n =>
      Pi.π X n - Pi.π X (n + 1) ≫ s n)) ≅
      DerivedCategory.Q.obj (mappingCocone (Pi.lift fun n =>
      Pi.π Y n - Pi.π Y (n + 1) ≫ t n))) := by
  let px : (∏ᶜ X) ⟶ ∏ᶜ X := Pi.lift fun n => Pi.π X n - Pi.π X (n + 1) ≫ s n
  let py : (∏ᶜ Y) ⟶ ∏ᶜ Y := Pi.lift fun n => Pi.π Y n - Pi.π Y (n + 1) ≫ t n
  let p : (∏ᶜ X) ⟶ ∏ᶜ Y := Limits.Pi.map f
  have hp : QuasiIso p := by
    let := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
      (A := ModuleCat.{0} A) (I := ℕ)
    let nt : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans fun j => f j.as
    exact MorphismProperty.limMap
      (W := HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ))
      nt (fun j => hf j.as)
  have hc : px ≫ p = p ≫ py := by
    apply Pi.hom_ext
    intro n
    simp only [px, py, p, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc,
      Preadditive.comp_sub, Preadditive.sub_comp, Pi.lift_comp_π, Limits.Pi.map_π_assoc, h n]
  let g := mappingCone.map px py p p hc
  have hg : QuasiIso g := coneMap_quasiIso px py p p hc
  have hshift : QuasiIso (g⟦(-1 : ℤ)⟧') := inferInstance
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ (g⟦(-1 : ℤ)⟧')).mpr hshift
  exact ⟨@asIso _ _ _ _ (DerivedCategory.Q.map (g⟦(-1 : ℤ)⟧')) hi⟩

end

-- The following triangulated calculation is adapted from StacksFrontier's
-- FilteredCompletionModel.lean.
section
private lemma isIso_smul_of_distTriang {A : Type} [CommRing A] (f : A)
    {X Y : DerivedCategory (ModuleCat.{0} A)}
    (Dm : X ⟶ X) (g : X ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧) (hT : Triangle.mk Dm g h ∈ distTriang _)
    (s : X ⟶ X) (hs : f • s = 𝟙 X - Dm) (hDs : Dm ≫ s = s ≫ Dm) : IsIso (f • 𝟙 Y) := by
  obtain ⟨σ, h₂, h₃⟩ := complete_distinguished_triangle_morphism _ _ hT hT s s hDs
  change Y ⟶ Y at σ
  change g ≫ σ = s ≫ g at h₂
  change h ≫ s⟦(1 : ℤ)⟧' = σ ≫ h at h₃
  have hDg : Dm ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hhD : h ≫ Dm⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  let N : Y ⟶ Y := f • σ - 𝟙 Y
  have hgN : g ≫ N = 0 := by
    simp only [N, Preadditive.comp_sub, Linear.comp_smul, h₂, ← Linear.smul_comp, hs,
      Preadditive.sub_comp, hDg, Category.id_comp, Category.comp_id, sub_zero, sub_self]
  have hNh : N ≫ h = 0 := by
    have : (f • s)⟦(1 : ℤ)⟧' = 𝟙 _ - Dm⟦(1 : ℤ)⟧' := by
      rw [hs, Functor.map_sub, CategoryTheory.Functor.map_id]
    rw [Functor.map_smul] at this
    simp only [N, Preadditive.sub_comp, Linear.smul_comp, ← h₃, ← Linear.comp_smul, this,
      Preadditive.comp_sub, hhD, Category.id_comp, Category.comp_id, sub_zero, sub_self]
  have hNN : N ≫ N = 0 := by
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ _ hT N hgN
    change N = h ≫ a at ha
    rw [ha, ← Category.assoc, ← ha, hNh, zero_comp]
  have hfσ : f • σ = 𝟙 Y + N := by simp [N]
  clear_value N
  have key : f • (σ ≫ (𝟙 Y - N)) = 𝟙 Y := by
    rw [← Linear.smul_comp, hfσ, Preadditive.add_comp, Category.id_comp, Preadditive.comp_sub]
    simp only [Category.comp_id, hNN]
    abel
  refine ⟨σ ≫ (𝟙 Y - N), ?_, ?_⟩
  · rw [Linear.smul_comp, Category.id_comp, key]
  · rw [Linear.comp_smul, Category.comp_id, key]


end

section
variable {A : Type} [CommRing A]
private def completionTower (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (derivedElemStep t K)

private def scalarTower (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)

private theorem completionTower_step (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (completionTower t K).map (homOfLE (Nat.le_succ n)).op = derivedElemStep t K n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem scalarTower_step (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (scalarTower t K).map (homOfLE (Nat.le_succ n)).op = t • 𝟙 K :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem step_square (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1), mul_comm]

private def completionAugment (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (Functor.const ℕᵒᵖ).obj K ⟶ completionTower t K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) (fun n => by
    rw [completionTower_step, derivedElemStep_def]
    exact ((mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)).symm)

private def completionProjection (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    completionTower t K ⟶ scalarTower t (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (t ^ (n + 1) • 𝟙 K)).mor₃) (fun n => by
    rw [completionTower_step, scalarTower_step, derivedElemStep_def]
    have he := (mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (t • 𝟙 K)⟦(1 : ℤ)⟧' at he
    have hs : (t • 𝟙 K)⟦(1 : ℤ)⟧' = t • 𝟙 (K⟦(1 : ℤ)⟧) := by
      apply HomologicalComplex.hom_ext
      intro i
      rfl
    rw [hs] at he
    exact he)

-- The degreewise split sequence of towers divides each cone into its two terms.
private def completionSequence (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    ShortComplex (Tower (A := A)) :=
  ShortComplex.mk (completionAugment t K) (completionProjection t K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K)).zero)

private theorem completionSequence_exact (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (completionSequence t K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

private def constantAugment (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    TowerAugmentation (A := A) ((Functor.const ℕᵒᵖ).obj K) :=
  TowerAugmentation.ofCone (constCone ℕᵒᵖ K)

private theorem constantAugment_quasiIso (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    QuasiIso (constantAugment K).augmentationMap := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)


end

section
variable {A : Type} [CommRing A]

private theorem scalar_iso_transport {X Y : DerivedCategory (ModuleCat.{0} A)}
    (t : A) (e : X ≅ Y) (h : IsIso (t • 𝟙 X)) : IsIso (t • 𝟙 Y) := by
  have hEq : t • 𝟙 Y = e.inv ≫ (t • 𝟙 X) ≫ e.hom := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  rw [hEq]
  infer_instance

private theorem scalar_power_iso {X : DerivedCategory (ModuleCat.{0} A)}
    (t : A) (h : IsIso (t • 𝟙 X)) (n : ℕ) : IsIso (t ^ n • 𝟙 X) := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; infer_instance
  | succ n ih =>
    have he : t ^ (n + 1) • 𝟙 X = (t ^ n • 𝟙 X) ≫ (t • 𝟙 X) := by
      rw [pow_succ, mul_smul, Linear.smul_comp, Category.id_comp]
    rw [he]
    infer_instance

private theorem scalar_milnor_iso (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    IsIso (t • 𝟙 (Q.obj (countableMilnorFunctor.obj (scalarTower t K)))) := by
  let X := ∏ᶜ (fun _ : ℕ => K)
  let d : X ⟶ X := oneMinusShift (scalarTower t K)
  let s : X ⟶ X := Pi.lift fun n : ℕ => Pi.π (fun _ : ℕ => K) (n + 1)
  have hd : d = 𝟙 X - t • s := by
    apply Pi.hom_ext
    intro n
    have hs := oneMinusShift_π (scalarTower t K) n
    rw [scalarTower_step] at hs
    change d ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) n -
      Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) at hs
    rw [hs, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, Pi.lift_comp_π,
      Linear.comp_smul, Category.comp_id]
  have hds : d ≫ s = s ≫ d := by
    rw [hd]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id]
  have h : IsIso (t • 𝟙 (Q.obj (mappingCone d))) := isIso_smul_of_distTriang t _ _ _ (DerivedCategory.mappingCone_triangle_distinguished d)
    (Q.map s) (by
      change t • Q.map s = 𝟙 (Q.obj X) - Q.map d
      rw [← Functor.Linear.map_smul, hd, Functor.map_sub, CategoryTheory.Functor.map_id]
      abel) (by
      change Q.map d ≫ Q.map s = Q.map s ≫ Q.map d
      rw [← Functor.map_comp, ← Functor.map_comp, hds])
  change IsIso (t • 𝟙 (Q.obj (mappingCocone d)))
  let e := (Q.commShiftIso (-1 : ℤ)).app (mappingCone d)
  have hi : IsIso ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).map (t • 𝟙 (Q.obj (mappingCone d)))) := inferInstance
  rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id] at hi
  exact scalar_iso_transport t e.symm hi

private theorem completion_triangle (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    ∃ T : Triangle (DerivedCategory (ModuleCat.{0} A)), T ∈ distTriang _ ∧
      Nonempty (Q.obj K ≅ T.obj₁) ∧ Nonempty (Q.obj (derivedElemCompletion t K) ≅ T.obj₂) ∧
      IsIso (t • 𝟙 T.obj₃) := by
  let S := (completionSequence t K).map countableMilnorFunctor
  have hS : S.ShortExact := countableMilnorFunctor_map_shortExact _ (completionSequence_exact t K)
  let T := DerivedCategory.triangleOfSES hS
  have hconst : IsIso (Q.map (constantAugment K).augmentationMap) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (constantAugment_quasiIso K)
  have hd : derivedElemOneMinusShift t K = oneMinusShift (completionTower t K) := by
    apply Pi.hom_ext
    intro n
    exact (derivedElemOneMinusShift_π t K n).trans
      (((oneMinusShift_π (completionTower t K) n).trans
        (congrArg (fun g : derivedElemStage t K (n + 1) ⟶ derivedElemStage t K n =>
          Pi.π (derivedElemStage t K) n - Pi.π (derivedElemStage t K) (n + 1) ≫ g)
            (completionTower_step t K n))).symm)
  refine ⟨T, DerivedCategory.triangleOfSES_distinguished hS, ⟨@asIso _ _ _ _ (Q.map (constantAugment K).augmentationMap) hconst⟩,
    ⟨Q.mapIso (eqToIso (congrArg (fun d : (∏ᶜ derivedElemStage t K) ⟶ _ => mappingCocone d) hd))⟩, ?_⟩
  exact scalar_milnor_iso t (K⟦(1 : ℤ)⟧)

end

section
variable {A B : Type} [CommRing A] [CommRing B]

private theorem derived_baseChange_scalar_on_complex (f : A →+* B) (a : A)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (derivedBaseChangeFunctor f).map (a • 𝟙 (Q.obj K)) = f a • 𝟙 ((derivedBaseChangeFunctor f).obj (Q.obj K)) := by
  let E := derivedExtensionScalarsGeneral.{0,0,0} f
  let G := Q ⋙ E.functor
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} K
  have hi := E.comparison_isIso_of_kFlat P hP
  have : IsIso (G.map p) := inferInstanceAs (IsIso (E.functor.map (Q.map p)))
  have he : ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (a • 𝟙 P) =
      f a • 𝟙 (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P) := by
    apply HomologicalComplex.hom_ext
    intro i
    let : Algebra A B := f.toAlgebra
    apply ModuleCat.hom_ext
    change (a • (LinearMap.id : P.X i →ₗ[A] P.X i)).baseChange B = _
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id]
    rfl
  have hmap : G.map (a • 𝟙 P) = f a • 𝟙 (G.obj P) := by
    apply (cancel_mono (E.comparison.app P)).mp
    rw [E.comparison.naturality]
    change E.comparison.app P ≫ Q.map (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (a • 𝟙 P)) = _
    let c : G.obj P ⟶ Q.obj (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P) := E.comparison.app P
    change c ≫ Q.map (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (a • 𝟙 P)) = (f a • 𝟙 (G.obj P)) ≫ c
    rw [he, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]
  rw [← Q.map_id, ← Functor.Linear.map_smul]
  change G.map (a • 𝟙 K) = f a • 𝟙 (G.obj K)
  apply (cancel_epi (G.map p)).mp
  rw [← G.map_comp, show p ≫ (a • 𝟙 K) = (a • 𝟙 P) ≫ p by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id],
    G.map_comp, hmap, Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

private theorem derived_baseChange_scalar_iso (f : A →+* B) (a : A)
    (X : DerivedCategory (ModuleCat.{0} A)) (h : IsIso (a • 𝟙 X)) :
    IsIso (f a • 𝟙 ((derivedBaseChangeFunctor f).obj X)) := by
  let e := Q.objObjPreimageIso X
  have h' := scalar_iso_transport a e.symm h
  have hmap := (derivedBaseChangeFunctor f).map_isIso (a • 𝟙 (Q.obj (Q.objPreimage X)))
  rw [derived_baseChange_scalar_on_complex] at hmap
  exact scalar_iso_transport (f a) ((derivedBaseChangeFunctor f).mapIso e) hmap

end

section
variable {A : Type} [CommRing A]
variable {K L : CochainComplex (ModuleCat.{0} A) ℤ}

private theorem scalarMap_qi_of_cone_iso (t : A) (f : K ⟶ L)
    (h : IsIso (t • 𝟙 (Q.obj (mappingCone f)))) : QuasiIso (scalarMap t f) := by
  have hz := (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished
    (t • 𝟙 (mappingCone f)))).mpr (by
      change IsIso (Q.map (t • 𝟙 (mappingCone f)))
      rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
      exact h)
  have hz' := hz.of_iso (Q.mapIso (scalarSwap t f))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished (scalarMap t f))).mp hz')

private theorem scalar_iso_on_scalarCone (t b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (h : IsIso (t • 𝟙 (Q.obj K))) : IsIso (t • 𝟙 (Q.obj (scalarCone b K))) := by
  let f := b • 𝟙 K
  let s := t • 𝟙 K
  let m := Q.mapTriangle.map (mappingCone.triangleMap f f s s (scalar_comm t f).symm)
  have hs : IsIso (Q.map s) := by rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]; exact h
  have hm := isIso₃_of_isIso₁₂ m (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished f) hs hs
  change IsIso (Q.map (mappingCone.map f f s s (scalar_comm t f).symm)) at hm
  rw [show mappingCone.map f f s s (scalar_comm t f).symm = t • 𝟙 (mappingCone f) from cone_map_scalar t f,
    Functor.Linear.map_smul, CategoryTheory.Functor.map_id] at hm
  exact hm

private theorem pair_map_qi_of_cone_iso (a b : A) (f : K ⟶ L) (n : ℕ)
    (h : IsIso (b • 𝟙 (Q.obj (mappingCone f)))) : QuasiIso (pairStageMap a b f n) := by
  let r := a ^ (n + 1)
  have hs := scalar_iso_on_scalarCone b r (mappingCone f) h
  have hs' := scalar_iso_transport b (Q.mapIso (scalarSwap r f)).symm hs
  have hp := scalar_power_iso b hs' (n + 1)
  exact scalarMap_qi_of_cone_iso (b ^ (n + 1)) (scalarMap r f) hp

private theorem pair_completion_iso_of_stage_qi (a b : A) (f : K ⟶ L)
    (h : ∀ n, QuasiIso (pairStageMap a b f n)) :
    Nonempty (Q.obj (derivedPairCompletion a b K) ≅ Q.obj (derivedPairCompletion a b L)) := by
  have he (J : CochainComplex (ModuleCat.{0} A) ℤ) :
      derivedPairOneMinusShift a b J = Pi.lift (fun n =>
        Pi.π (derivedPairStage a b J) n - Pi.π (derivedPairStage a b J) (n + 1) ≫ derivedPairStep a b J n) := by
    apply Pi.hom_ext
    intro n
    rw [derivedPairOneMinusShift_π, Pi.lift_comp_π]
  simp only [derivedPairCompletion, he]
  exact milnor_iso_of_stage_quasiIso (derivedPairStep a b K) (derivedPairStep a b L)
    (pairStageMap a b f) h (pairStep_naturality a b f)

-- A change of cochain representative for the input preserves pair completion.
private theorem pair_completion_derived_iso (a b : A) (e : Q.obj K ≅ Q.obj L) :
    Nonempty (Q.obj (derivedPairCompletion a b K) ≅ Q.obj (derivedPairCompletion a b L)) := by
  obtain ⟨Z, f, s, hs, he⟩ := DerivedCategory.left_fac e.hom
  have hf : IsIso (Q.map f) := by
    have eqf : Q.map f = e.hom ≫ Q.map s := by
      rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [eqf]
    infer_instance
  have hqf := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mp hf
  have hqs := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨i⟩ := pair_completion_iso_of_stage_qi a b f (fun n =>
    have := elemStageMap_qi a f n
    scalarMap_qi _ _)
  obtain ⟨j⟩ := pair_completion_iso_of_stage_qi a b s (fun n =>
    have := elemStageMap_qi a s n
    scalarMap_qi _ _)
  exact ⟨i ≪≫ j.symm⟩

private theorem pair_completion_iso_of_triangle (a b : A)
    (T : Triangle (DerivedCategory (ModuleCat.{0} A))) (hT : T ∈ distTriang _)
    (eK : Q.obj K ≅ T.obj₁) (eL : Q.obj L ≅ T.obj₂) (ht : IsIso (b • 𝟙 T.obj₃)) :
    Nonempty (Q.obj (derivedPairCompletion a b K) ≅ Q.obj (derivedPairCompletion a b L)) := by
  let u := eK.hom ≫ T.mor₁ ≫ eL.inv
  obtain ⟨Z, f, s, hs, he⟩ := DerivedCategory.left_fac u
  let Ts := Q.mapTriangle.obj (mappingCone.triangle f)
  have hh : T.mor₁ ≫ (eL.inv ≫ Q.map s) = eK.inv ≫ Ts.mor₁ := by
    have hf : Q.map f = u ≫ Q.map s := by rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    change _ = eK.inv ≫ Q.map f
    rw [hf]
    simp only [u, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨m, hm₂, hm₃⟩ := complete_distinguished_triangle_morphism T Ts hT
    (DerivedCategory.mappingCone_triangle_distinguished f) eK.inv (eL.inv ≫ Q.map s) hh
  let k : T ⟶ Ts := Triangle.homMk _ _ eK.inv (eL.inv ≫ Q.map s) m hh hm₂ hm₃
  have hi := isIso₃_of_isIso₁₂ k hT (DerivedCategory.mappingCone_triangle_distinguished f)
    (inferInstanceAs (IsIso eK.inv)) (inferInstanceAs (IsIso (eL.inv ≫ Q.map s)))
  have hm : IsIso m := hi
  have hf := scalar_iso_transport b (asIso m) ht
  obtain ⟨i⟩ := pair_completion_iso_of_stage_qi a b f (fun n => pair_map_qi_of_cone_iso a b f n hf)
  have hsq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨j⟩ := pair_completion_iso_of_stage_qi a b s (fun n =>
    have := elemStageMap_qi a s n
    scalarMap_qi _ _)
  exact ⟨i ≪≫ j.symm⟩

end

section
variable {A B : Type} [CommRing A] [CommRing B]

/-- Paper: Complete (III.4.4.2.1), p. 338. Completing along `(b,f(a))` after derived
scalar extension absorbs principal completion at `a`. -/
private theorem pair_completion_absorption (f : A →+* B) (a : A) (b : B)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Nonempty (Q.obj (derivedPairCompletion b (f a) (Q.objPreimage ((derivedBaseChangeFunctor f).obj (Q.obj K)))) ≅
      Q.obj (derivedPairCompletion b (f a) (Q.objPreimage ((derivedBaseChangeFunctor f).obj (Q.obj (derivedElemCompletion a K)))))) := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ht⟩ := completion_triangle a K
  let G := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let U := G.mapTriangle.obj T
  have hU : U ∈ distTriang _ := G.map_distinguished T hT
  have h : IsIso (f a • 𝟙 U.obj₃) := derived_baseChange_scalar_iso f a T.obj₃ ht
  exact pair_completion_iso_of_triangle b (f a) U hU
    (Q.objObjPreimageIso _ ≪≫ G.mapIso e₁) (Q.objObjPreimageIso _ ≪≫ G.mapIso e₂) h

end

end CompletionAbsorption

/-! ### Theorem III.4.4.2.1: the local and period comparisons -/

section RelativeCover

attribute [local instance] HasDerivedCategory.standard

variable {VL : Type} [CommRing VL] {ϖ : VL} {Q : ℕ} {A₀ : Type} [CommRing A₀]
  {ι₀ : VL →+* A₀} {I₀ : Ideal A₀} {base : IsLTypicalPrism VL ϖ Q A₀ ι₀ I₀}
  {T : Type} [CommRing T] [Algebra (A₀ ⧸ I₀) T]

local notation "Site" => RelativePrismObj VL ϖ Q A₀ ι₀ I₀ base T
local notation "J" => relativePrismTopology VL ϖ Q A₀ ι₀ I₀ base T
local notation "O" => prismStructurePresheaf VL ϖ Q A₀ ι₀ I₀ base T

/-- The Čech nerve of a single object over the final sheaf, using its nonempty finite powers.
This construction only needs products of copies of the given object. -/
private def relativePrismNerve (E : Site)
    [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)] : SimplicialObject Site where
  obj n := ∏ᶜ fun _ : Fin (n.unop.len + 1) => E
  map f := Pi.lift fun i => Pi.π _ (f.unop.toOrderHom i)
  map_id n := by
    apply Pi.hom_ext
    intro i
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro i
    simp

section LiftProducts

variable {I : Type} (x : I → T)

private def liftEquation (C : Site) (i : I) (y : C.carrier) : Prop :=
  C.prism.deltaRing.delta y = 0 ∧ Ideal.Quotient.mk C.ideal (y ^ Q) = C.struct (x i)

private theorem liftEquation_map {C D : Site} (f : D ⟶ C) {i : I} {y : C.carrier}
    (hy : liftEquation x C i y) : liftEquation x D i (f.hom y) := by
  refine ⟨by rw [← f.delta_comm, hy.1, map_zero], ?_⟩
  rw [← map_pow, ← f.struct_comm, ← hy.2]
  rfl

-- A presentation of a list of lifts. No products in the site are assumed.
private structure liftPresentation (a : SimplexCategory) where
  obj : Site
  coord : Fin (a.len + 1) → I → obj.carrier
  valid : ∀ j i, liftEquation x obj i (coord j i)
  universal : ∀ (C : Site) (y : Fin (a.len + 1) → I → C.carrier),
    (∀ j i, liftEquation x C i (y j i)) →
      ∃! f : C ⟶ obj, ∀ j i, f.hom (coord j i) = y j i

variable {x} {a b : SimplexCategory}

private theorem liftPresentation.ext_hom (A : liftPresentation (base := base) x a)
    {C : Site} {f g : C ⟶ A.obj} (h : ∀ j i, f.hom (A.coord j i) = g.hom (A.coord j i)) :
    f = g :=
  (A.universal C (fun j i => g.hom (A.coord j i))
    (fun j i => liftEquation_map x g (A.valid j i))).unique h (fun _ _ => rfl)

private def liftProjection (E : liftPresentation (base := base) x ⦋0⦌)
    (A : liftPresentation (base := base) x a) (j : Fin (a.len + 1)) : A.obj ⟶ E.obj :=
  (E.universal A.obj (fun _ => A.coord j) (fun _ => A.valid j)).choose

private theorem liftProjection_coord (E : liftPresentation (base := base) x ⦋0⦌)
    (A : liftPresentation (base := base) x a) (j : Fin (a.len + 1)) (k : Fin 1) (i : I) :
    (liftProjection E A j).hom (E.coord k i) = A.coord j i :=
  (E.universal A.obj (fun _ => A.coord j) (fun _ => A.valid j)).choose_spec.1 k i

private def liftPower (E : liftPresentation (base := base) x ⦋0⦌)
    (A : liftPresentation (base := base) x a) :
    LimitCone (Discrete.functor (fun _ : Fin (a.len + 1) => E.obj)) := by
  let t := Fan.mk (f := fun _ : Fin (a.len + 1) => E.obj) A.obj (liftProjection E A)
  let y (s : Fan (fun _ : Fin (a.len + 1) => E.obj)) (j : Fin (a.len + 1)) (i : I) :=
    (s.proj j).hom (E.coord 0 i)
  have h (s : Fan (fun _ : Fin (a.len + 1) => E.obj)) :=
    A.universal s.pt (y s) (fun j i => liftEquation_map x (s.proj j) (E.valid 0 i))
  refine ⟨t, Fan.IsLimit.mk t (fun s => (h s).choose) ?_ ?_⟩
  · intro s j
    apply E.ext_hom
    intro k i
    have hk : k = 0 := Fin.eq_zero (show Fin 1 from k)
    subst k
    change (h s).choose.hom ((liftProjection E A j).hom (E.coord 0 i)) = _
    rw [liftProjection_coord]
    exact (h s).choose_spec.1 j i
  · intro s m hm
    apply (h s).unique _ (h s).choose_spec.1
    intro j i
    have eq : m ≫ liftProjection E A j = s.proj j := hm j
    change m.hom (A.coord j i) = (s.proj j).hom (E.coord 0 i)
    rw [← eq, ← liftProjection_coord E A j 0]
    rfl

private theorem liftPower_natural (E : liftPresentation (base := base) x ⦋0⦌)
    [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E.obj)]
    (A : liftPresentation (base := base) x a) (B : liftPresentation (base := base) x b)
    (θ : a ⟶ b) (f : B.obj ⟶ A.obj) (hf : ∀ j i, f.hom (A.coord j i) = B.coord (θ.toOrderHom j) i) :
    (limit.isoLimitCone (liftPower E B)).hom ≫ f =
      (relativePrismNerve E.obj).map θ.op ≫ (limit.isoLimitCone (liftPower E A)).hom := by
  apply (liftPower E A).isLimit.hom_ext
  rintro ⟨j⟩
  have hj : f ≫ liftProjection E A j = liftProjection E B (θ.toOrderHom j) := by
    apply E.ext_hom
    intro k i
    change f.hom ((liftProjection E A j).hom (E.coord k i)) = _
    rw [liftProjection_coord, hf, liftProjection_coord]
  change (_ ≫ f) ≫ liftProjection E A j = (_ ≫ _) ≫ (liftPower E A).cone.π.app ⟨j⟩
  erw [Category.assoc, hj, Category.assoc, limit.isoLimitCone_hom_π]
  erw [limit.isoLimitCone_hom_π]
  exact (Pi.lift_comp_π (fun i => Pi.π (fun _ : Fin (b.len + 1) => E.obj) (θ.toOrderHom i)) j).symm

private theorem presentationNerve (D : CosimplicialObject (ModuleCat.{1} (ULift.{1} A₀)))
    (L : ∀ a, liftPresentation (base := base) x a)
    (e : ∀ a, D.obj a ≅ (O).obj (op (L a).obj))
    (reindex : ∀ {a b : SimplexCategory} (θ : a ⟶ b),
      ∀ f : (L b).obj ⟶ (L a).obj, (∀ j i, f.hom ((L a).coord j i) =
        (L b).coord (θ.toOrderHom j) i) → D.map θ ≫ (e b).hom = (e a).hom ≫ (O).map f.op) :
    ∃ E : Site, ∃ hp : ∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E),
      letI := hp
      (∃ Y : I → E.carrier, ∀ (C : Site) (y : I → C.carrier),
        (∀ i, liftEquation x C i (y i)) ↔ ∃! f : C ⟶ E, ∀ i, f.hom (Y i) = y i) ∧
      Nonempty (D ≅ (relativePrismNerve E).rightOp ⋙ O) := by
  let E := L ⦋0⦌
  have hp (n : ℕ) : HasProduct (fun _ : Fin (n + 1) => E.obj) :=
    ⟨⟨liftPower E (L ⦋n⦌)⟩⟩
  refine ⟨E.obj, hp, ⟨E.coord 0, ?_⟩, ?_⟩
  · intro C y
    constructor
    · intro hy
      obtain ⟨f, hf, hu⟩ := E.universal C (fun _ => y) (fun _ => hy)
      refine ⟨f, hf 0, fun g hg => hu g ?_⟩
      intro k
      have hk : k = 0 := Fin.eq_zero (show Fin 1 from k)
      subst k
      exact hg
    · rintro ⟨f, hf, _⟩ i
      rw [← hf]
      exact liftEquation_map x f (E.valid 0 i)
  · let p (a : SimplexCategory) : (relativePrismNerve E.obj).obj (op a) ≅ (L a).obj :=
      limit.isoLimitCone (liftPower E (L a))
    refine ⟨NatIso.ofComponents (fun a => e a ≪≫ (O).mapIso (p a).op) ?_⟩
    intro a b θ
    obtain ⟨f, hf, _⟩ := (L a).universal (L b).obj
      (fun j => (L b).coord (θ.toOrderHom j)) (fun j => (L b).valid (θ.toOrderHom j))
    have he := reindex θ f hf
    have h : (p b).hom ≫ f = (relativePrismNerve E.obj).map θ.op ≫ (p a).hom :=
      liftPower_natural E _ _ θ f hf
    change D.map θ ≫ (e b).hom ≫ (O).map (p b).hom.op =
      ((e a).hom ≫ (O).map (p a).hom.op) ≫ (O).map ((relativePrismNerve E.obj).map θ.op).op
    rw [← Category.assoc, he, Category.assoc, Category.assoc, ← (O).map_comp, ← (O).map_comp,
      ← op_comp, ← op_comp, h]

end LiftProducts

section LiftFlatness

open RingTheory.TorIndependence MonoidalCategory CochainComplex.DerivedExtensionScalars

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]

-- Adapted from StacksFrontier's ExtendScalarsSingleTor: use a projective
-- resolution in nonnegative homological degrees and extend it to ℤ.
private theorem resolution_reduction (φ : R →+* S) (N : ModuleCat.{0} R)
    (P : ProjectiveResolution N)
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{0} R) n).obj
      ((ModuleCat.restrictScalars φ).obj (ModuleCat.of S S))).obj N)) :
    QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (.down ℕ)).map P.π) := by
  let E := ModuleCat.extendScalars φ
  let U := ModuleCat.restrictScalars φ
  let V := U.obj (ModuleCat.of S S)
  have ht := quasiIso_tensor_map_projectiveResolution_of_isZero_Tor V N P h
  let e : E ⋙ U ≅ tensorLeft V := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let k := Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ U)) (.down ℕ) ≪≫
    NatIso.mapHomologicalComplex e (.down ℕ)
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (k.app _) (k.app _) (k.hom.naturality P.π).symm)).mpr ht

private theorem discreteFlat_of_tor [Algebra R S] (I : Ideal R)
    (h : TorIndependent R S (R ⧸ I)) : discreteFlat S I := by
  let φ := Ideal.Quotient.mk I
  let N := ModuleCat.of R S
  let P := projectiveResolution N
  let E := ModuleCat.extendScalars φ
  let D := derivedExtensionScalarsGeneral.{0,0,0} φ
  let K := P.complex.extend ComplexShape.embeddingDownNat
  let q : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj N :=
    HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat N 0 0 rfl).hom
  have hq : QuasiIso q := by
    have : QuasiIso (HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr P.quasiIso
    exact quasiIso_comp _ _
  have hπ : QuasiIso ((E.mapHomologicalComplex (.down ℕ)).map P.π) := by
    apply resolution_reduction
    rw [torIndependent_iff_isZero_tor] at h
    intro n hn
    obtain ⟨e⟩ := tor_symm_canonically_iso R n
    exact (h n hn).of_iso ((e.app (ModuleCat.of R (R ⧸ I))).app N)
  have hE : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map q) := by
    have : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat)) :=
      (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (HomologicalComplex.mapHomologicalComplexExtendIso E P.complex
          ComplexShape.embeddingDownNat).symm
          (HomologicalComplex.mapHomologicalComplexExtendIso E _ ComplexShape.embeddingDownNat).symm
          (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E _ P.π
            ComplexShape.embeddingDownNat).symm)).mpr
        ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hπ)
    dsimp only [q]
    rw [Functor.map_comp]
    infer_instance
  have hP (i : ℤ) : Projective (K.X i) := by
    by_cases hi : ∃ m, ComplexShape.embeddingDownNat.f m = i
    · obtain ⟨m, hm⟩ := hi
      exact Projective.of_iso (P.complex.extendXIso ComplexShape.embeddingDownNat hm).symm
        (P.projective m)
    · exact (P.complex.isZero_extend_X ComplexShape.embeddingDownNat i
        (fun m hm => hi ⟨m, hm⟩)).projective
  have h₁ := D.comparison_isIso_of_projective K 0
  have h₂ : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) :=
    inferInstanceAs (IsIso (D.functor.map (DerivedCategory.Q.map q)))
  have h₃ : IsIso ((extensionOfScalarsComplexGeneral.{0,0,0} φ).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hE
  have h₄ := IsIso.comp_isIso' h₁ h₃
  rw [← D.comparison.naturality q] at h₄
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) (D.comparison.app _)

private def flatMod (f : R →+* S) (K : Ideal R) : Prop :=
  (Ideal.quotientMap (K.map f) f Ideal.le_comap_map).FaithfullyFlat

private def flatLift (f : R →+* S) (I : Ideal R) : Prop :=
  (letI := f.toAlgebra; TorIndependent R S (R ⧸ I)) ∧
    ∀ n : ℕ, flatMod f (I ^ (n + 1))

private theorem flatLift_comp (f : R →+* S) (g : S →+* B) {I : Ideal R} {L : Ideal S}
    (e : I.map f = L) (hf : flatLift f I) (hg : flatLift g L) : flatLift (g.comp f) I := by
  subst L
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · refine torIndependent_of_torIndependent_tensorProduct hf.1 ?_
    have h : TorIndependent S B (S ⧸ I.map f) := hg.1
    rw [torIndependent_iff_isZero_tor] at h ⊢
    intro n hn
    let i := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.toModuleIso
    exact (h n hn).of_iso (((Tor (ModuleCat S) n).obj (ModuleCat.of S B)).mapIso i.symm)
  · intro n
    have hh := hg.2 n
    rw [← Ideal.map_pow] at hh
    let K := I ^ (n + 1)
    have h := RingHom.FaithfullyFlat.stableUnderComposition _ _ (hf.2 n) hh
    have aux (L : Ideal B) (hL : K.map (g.comp f) = L) :
        (Ideal.quotientMap L (g.comp f) (Ideal.map_le_iff_le_comap.mp hL.le)).FaithfullyFlat →
          flatMod (g.comp f) K := by
      subst L
      exact id
    apply aux _ (Ideal.map_map f g).symm
    convert h using 1
    ext x
    rfl

private theorem flatLift_id (I : Ideal R) : flatLift (RingHom.id R) I := by
  constructor
  · change TorIndependent R R (R ⧸ I)
    rw [torIndependent_iff_isZero_tor]
    rintro (_|n) hn
    · omega
    exact isZero_Tor_succ_of_flat (ModuleCat.of R R) _ n
  · intro n
    apply RingHom.FaithfullyFlat.of_bijective
    exact (Ideal.quotientEquiv (I ^ (n + 1)) _ (RingEquiv.refl R) rfl).bijective

end LiftFlatness

section LocalRoots

/-- Paper: Complete Theorem III.4.4.2.1, pp. 338–339. One-coordinate algebra
calculation. For a lift a, the completed algebra with Y^Q = a + tZ and
δ^j(a + tZ) = 0 for j ≥ 1 gives a bounded extension with vanishing positive
Tor on the closed fibre and faithfully flat reductions at each precision.
This statement does not involve a relative site or its structural map. -/
private theorem prism_singleRoot {R : Type} [CommRing R] {ι : VL →+* R} {I : Ideal R}
    (P : IsLTypicalPrism VL ϖ Q R ι I) (a : R) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S)
      (P' : IsLTypicalPrism VL ϖ Q S (f.comp ι) (I.map f)),
      flatLift f (Ideal.span {ι ϖ} ⊔ I) ∧
      (∀ z, f (P.deltaRing.delta z) = P'.deltaRing.delta (f z)) ∧
      ∃ y, P'.deltaRing.delta y = 0 ∧ y ^ Q - f a ∈ I.map f := by
  sorry

private def rootIdeal (C : Site) : Ideal C.carrier :=
  Ideal.span {algebraMap A₀ C.carrier (ι₀ ϖ)} ⊔ C.ideal

private theorem rootIdeal_map {C D : Site} (f : D ⟶ C) :
    (rootIdeal C).map f.hom = rootIdeal D := by
  have e : f.hom.comp (algebraMap A₀ C.carrier) = algebraMap A₀ D.carrier :=
    RingHom.ext f.base_comm
  unfold rootIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, f.base_comm,
    ← C.relative, Ideal.map_map, e, D.relative]

private theorem liftRoot (C : Site) (x : T) :
    ∃ D : Site, ∃ f : D ⟶ C, flatLift f.hom (rootIdeal C) ∧
      ∃ y, D.prism.deltaRing.delta y = 0 ∧ Ideal.Quotient.mk D.ideal (y ^ Q) = D.struct x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (C.struct x)
  obtain ⟨S, r, f, P, hf, hδ, y, hy, hq⟩ := prism_singleRoot C.prism a
  let : Algebra A₀ S := (f.comp (algebraMap A₀ C.carrier)).toAlgebra
  have hφ (z) : f (C.prism.deltaRing.frob z) = P.deltaRing.frob (f z) := by
    rw [C.prism.deltaRing.frob_apply, P.deltaRing.frob_apply, map_add, map_mul, map_pow, hδ]
    rfl
  let q := Ideal.quotientMap (C.ideal.map f) f Ideal.le_comap_map
  let D : Site := {
    carrier := S
    ideal := C.ideal.map f
    prism := P
    relative := (Ideal.map_map _ _).symm.trans (congrArg (Ideal.map f) C.relative)
    frobBase := fun z => (hφ _).symm.trans (congrArg f (C.frobBase z))
    deltaBase := fun z => (hδ _).symm.trans (congrArg f (C.deltaBase z))
    struct := q.comp C.struct
    structBase := fun z => congrArg q (C.structBase z) }
  let g : D ⟶ C := ⟨f, fun _ => rfl, hφ, hδ, Ideal.le_comap_map, fun _ => rfl⟩
  refine ⟨D, g, hf, y, hy, ?_⟩
  change Ideal.Quotient.mk (C.ideal.map f) (y ^ Q) = q (C.struct x)
  rw [← ha]
  exact Ideal.Quotient.eq.mpr hq

end LocalRoots

/-- Paper: Complete Theorem III.4.4.2.1, pp. 338–339. The local lifting construction: on a
completely faithfully flat cover of an arbitrary relative prism, a finite family of specified
residue coordinates has `Q`-th roots lifted to elements with zero divided Frobenius.
The printed construction adjoins `Y`, `Z`, and imposes `Y^Q = a + tZ` and all iterated
relations `δ^j(a+tZ)=0` before completing. -/
private theorem relativePrism_liftFamily (C : Site) {I : Type} [Finite I] (x : I → T) :
    ∃ C' : Site, ∃ f : C' ⟶ C, IsCompletelyFaithfullyFlat f ∧
      ∃ y : I → C'.carrier, ∀ i, C'.prism.deltaRing.delta (y i) = 0 ∧
        Ideal.Quotient.mk C'.ideal (y i ^ Q) = C'.struct (x i) := by
  classical
  let := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ D : Site, ∃ f : D ⟶ C, flatLift f.hom (rootIdeal C) ∧
      ∀ i ∈ s, ∃ y, liftEquation x D i y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨C, 𝟙 C, flatLift_id _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨D, f, hf, h⟩ := ih
      obtain ⟨E, g, hg, y, hy⟩ := liftRoot D (x i)
      refine ⟨E, g ≫ f, flatLift_comp _ _ (rootIdeal_map f) hf hg, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨y, hy⟩
      obtain ⟨z, hz⟩ := h j hj
      exact ⟨_, liftEquation_map x g hz⟩
  obtain ⟨D, f, hf, h⟩ := aux Finset.univ
  choose y hy using fun i => h i (Finset.mem_univ i)
  refine ⟨D, f, ?_, y, hy⟩
  let := f.hom.toAlgebra
  exact ⟨discreteFlat_of_tor _ hf.1, fun n => ⟨RingHom.FaithfullyFlat.flat (hf.2 n), hf.2 n⟩⟩

-- The local lifting property turns the representing prism into a cover of the final sheaf.
private theorem relativePrism_coversTop_of_lifts (E : Site) {I : Type} [Finite I]
    (x : I → T) (Y : I → E.carrier)
    (hrep : ∀ (C : Site) (y : I → C.carrier),
      (∀ i, C.prism.deltaRing.delta (y i) = 0 ∧
        Ideal.Quotient.mk C.ideal (y i ^ Q) = C.struct (x i)) ↔
      ∃! f : C ⟶ E, ∀ i, f.hom (Y i) = y i) :
    GrothendieckTopology.CoversTop J (fun _ : Unit => E) := by
  intro C
  change Sieve.ofObjects (fun _ : Unit => E) C ∈ J C
  rw [relativePrismTopology, GrothendieckTopology.mem_sInf]
  intro J' hJ'
  apply hJ'
  obtain ⟨C', f, hf, y, hy⟩ := relativePrism_liftFamily C x
  obtain ⟨g, _, _⟩ := (hrep C' y).mp hy
  exact ⟨C', f, ⟨(), ⟨g⟩⟩, hf⟩

section CechTotal

-- The two total-complex maps follow RamifiedCrystallineSite.Total. Here one
-- resolution suffices and the sheaf complex fixes that resolution by choice.
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasCoproducts.{0} B] [HasDerivedCategory B]

private theorem negative_zero (K : CochainComplex A ℕ) (p : ℤ) (hp : p < 0) :
    IsZero ((K.extend embeddingUpNat).X p) :=
  K.isZero_extend_X embeddingUpNat p (fun n => by change (n : ℤ) ≠ p; omega)

private theorem extend_evaluation (G : A ⥤ B) [G.PreservesZeroMorphisms]
    {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (extendMap f embeddingUpNat)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G K embeddingUpNat).symm
      (mapHomologicalComplexExtendIso G L embeddingUpNat).symm
      (mapHomologicalComplexExtendIso_inv_naturality G K f embeddingUpNat).symm)).mpr
    ((quasiIso_extendMap_iff _ _).mpr hf)

private theorem resolve_columns (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i)) {K L : CochainComplex A ℕ} (f : K ⟶ L)
    (hf : ∀ q, QuasiIso (((F ⋙ eval B (.up ℤ) q).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso (HomologicalComplex₂.total.map
      ((F.mapHomologicalComplex (.up ℤ)).map (extendMap f embeddingUpNat)) (.up ℤ)) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let g := G.map (extendMap f embeddingUpNat)
  have h := StacksDraft.TotalRowComparison.quasiIso_total_map_flip g
    (fun _ _ h => hF _ _ h) (fun _ h => F.map_isZero (negative_zero K _ h))
    (fun _ _ h => hF _ _ h) (fun _ h => F.map_isZero (negative_zero L _ h))
    (fun q => extend_evaluation (F ⋙ eval B (.up ℤ) q) f (hf q))
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (HomologicalComplex₂.totalFlipIso (G.obj (K.extend embeddingUpNat)) (.up ℤ))
    (HomologicalComplex₂.totalFlipIso (G.obj (L.extend embeddingUpNat)) (.up ℤ))
    (totalFlipIso_naturality g).symm)).mp h

private theorem cech_of_rows_columns
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.PreservesZeroMorphisms] (ε : Γ ⋙ single B (.up ℤ) 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (X : A) (K : CochainComplex A ℕ) (ι : (CochainComplex.single₀ _).obj X ⟶ K)
    (hi : ∀ n, Injective (K.X n))
    (hc : ∀ q, QuasiIso (((F ⋙ eval B (.up ℤ) q).mapHomologicalComplex (.up ℕ)).map ι)) :
    Nonempty (DerivedCategory.Q.obj (F.obj X) ≅ DerivedCategory.Q.obj
      (((Γ.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat)) := by
  let L := K.extend embeddingUpNat
  let G := F.mapHomologicalComplex (.up ℤ)
  let H := Γ.mapHomologicalComplex (.up ℤ)
  let tot := HomologicalComplex₂.totalFunctor B (up ℤ) (up ℤ) (up ℤ)
  have hinj (p : ℤ) : Injective (L.X p) := by
    by_cases hp : p < 0
    · exact (negative_zero K p hp).injective
    have h : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (le_of_not_gt hp)
    exact Injective.of_iso (K.extendXIso embeddingUpNat h).symm (hi _)
  let a := (NatTrans.mapHomologicalComplex ε (.up ℤ)).app L
  have ha : QuasiIso (tot.map a) :=
    quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun _ h => (Γ ⋙ single B (.up ℤ) 0).map_isZero (negative_zero K _ h))
      (fun _ _ h => hF _ _ h) (fun _ h => F.map_isZero (negative_zero K _ h))
      (fun p => hε _ (hinj p))
  let b := G.map (extendMap ι embeddingUpNat)
  have hb : QuasiIso (tot.map b) := resolve_columns F hF ι hc
  let r := @asIso _ _ _ _ (totalSingleRowZeroUnit (H.obj L)) (isIso_totalSingleRowZeroUnit _)
  let c := (shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj X) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj X) 0) (isIso_totalSingleColumnUnit _ _)
  let e := G.mapIso (extendSingleIso embeddingUpNat X 0 0 rfl) ≪≫
    (singleMapHomologicalComplex F (.up ℤ) 0).app X
  exact ⟨DerivedCategory.Q.mapIso (c ≪≫ tot.mapIso e.symm) ≪≫
    asIso (DerivedCategory.Q.map (tot.map b)) ≪≫
    (asIso (DerivedCategory.Q.map (tot.map a))).symm ≪≫
    DerivedCategory.Q.mapIso (r.symm ≪≫ (mapHomologicalComplexExtendIso Γ K embeddingUpNat).symm)⟩

end CechTotal

section CechRows
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso AlgebraicTopology

private def cechSingleExtend (C : Type*) [Category* C] [Abelian C] :
    CochainComplex.single₀ C ⋙ embeddingUpNat.extendFunctor C ≅ single C (.up ℤ) 0 := by
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  refine NatIso.ofComponents (fun X ↦ extendSingleIso embeddingUpNat X 0 0 h) ?_
  intro X Y f
  apply to_single_hom_ext
  change (extendMap ((single C (.up ℕ) 0).map f) embeddingUpNat ≫
    (extendSingleIso embeddingUpNat Y 0 0 h).hom).f 0 =
    ((extendSingleIso embeddingUpNat X 0 0 h).hom ≫ (single C (.up ℤ) 0).map f).f 0
  rw [comp_f, comp_f, extendMap_f _ embeddingUpNat h, extendSingleIso_hom_f,
    extendSingleIso_hom_f, single_map_f_self, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private def prismCech (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    : Sheaf J (ModuleCat.{1} (ULift.{1} A₀)) ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} A₀)) ℕ :=
  sheafToPresheaf J (ModuleCat.{1} (ULift.{1} A₀)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (relativePrismNerve E).rightOp ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{1} (ULift.{1} A₀))

private instance prismCech_zero (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    : (prismCech E).PreservesZeroMorphisms where
  map_zero _ _ := by apply HomologicalComplex.hom_ext; intro i; rfl

private def prismAugmentation (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    : (sheafToPresheaf J (ModuleCat.{1} (ULift.{1} A₀)) ⋙ lim) ⋙
      CochainComplex.single₀ _ ⟶ prismCech E where
  app F := mkHomFromSingle (limit.π F.obj ((relativePrismNerve E).rightOp.obj ⦋0⦌)) (by
    intro k hk
    obtain rfl : 0 + 1 = k := hk
    let D := (relativePrismNerve E).rightOp
    have hd : ((prismCech E).obj F).d 0 1 = (D ⋙ F.obj).map (SimplexCategory.δ (0 : Fin 2)) -
        (D ⋙ F.obj).map (SimplexCategory.δ (1 : Fin 2)) := by
      have h := Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (D ⋙ F.obj) 0
      erw [h, AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, sub_eq_add_neg]
      rfl
    rw [hd]
    change limit.π F.obj (D.obj ⦋0⦌) ≫
      (F.obj.map (D.map (SimplexCategory.δ (0 : Fin 2))) -
       F.obj.map (D.map (SimplexCategory.δ (1 : Fin 2)))) = 0
    rw [Preadditive.comp_sub, limit.w, limit.w, sub_self])
  naturality {F G} f := by
    apply from_single_hom_ext
    rw [comp_f, comp_f]
    change ((CochainComplex.single₀ _).map (lim.map f.hom)).f 0 ≫ _ = _
    rw [CochainComplex.single₀_map_f_zero]
    erw [mkHomFromSingle_f, mkHomFromSingle_f]
    change lim.map f.hom ≫ 𝟙 _ ≫ limit.π G.obj _ = (𝟙 _ ≫ limit.π F.obj _) ≫ f.hom.app _
    rw [Category.id_comp, Category.id_comp, lim_map, limMap_π]

-- Over a test prism with a point of E, prepend a fixed such point.
private def extraVertex (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (n : ℕ) (Y : (Site)ᵒᵖ)
    (f : (relativePrismNerve E).rightOp.obj ⦋n⦌ ⟶ Y) :
    (relativePrismNerve E).rightOp.obj ⦋n+1⦌ ⟶ Y :=
  let p : Nonempty (Y.unop ⟶ E) := ⟨f.unop ≫ Pi.π (fun _ : Fin (n+1) => E) 0⟩
  (Pi.lift (f := fun _ : Fin (n+2) => E)
    (Fin.cases (Classical.choice p) (fun i => f.unop ≫ Pi.π _ i))).op

private theorem faceIndex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    (SimplexCategory.δ i).toOrderHom j = i.succAbove j := rfl

private theorem extraVertex_zero (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (n : ℕ) (Y : (Site)ᵒᵖ)
    (f : (relativePrismNerve E).rightOp.obj ⦋n⦌ ⟶ Y) :
    (relativePrismNerve E).rightOp.map (SimplexCategory.δ 0) ≫ extraVertex E n Y f = f := by
  apply Quiver.Hom.unop_inj
  apply Pi.hom_ext
  intro i
  simp only [extraVertex, Functor.rightOp_map, unop_comp,
    Quiver.Hom.unop_op, relativePrismNerve, Category.assoc, Pi.lift_comp_π,
    faceIndex, Fin.zero_succAbove, Fin.cases_succ]

private theorem extraVertex_succ (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (n : ℕ) (Y : (Site)ᵒᵖ)
    (f : (relativePrismNerve E).rightOp.obj ⦋n+1⦌ ⟶ Y) (i : Fin (n+2)) :
    (relativePrismNerve E).rightOp.map (SimplexCategory.δ i.succ) ≫ extraVertex E (n+1) Y f =
      extraVertex E n Y ((relativePrismNerve E).rightOp.map (SimplexCategory.δ i) ≫ f) := by
  apply Quiver.Hom.unop_inj
  apply Pi.hom_ext
  intro j
  cases j using Fin.cases <;>
    simp only [extraVertex, Functor.rightOp_map, unop_comp,
      Quiver.Hom.unop_op, relativePrismNerve, Category.assoc, Pi.lift_comp_π,
      faceIndex, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.cases_zero, Fin.cases_succ]
  erw [unop_comp, Quiver.Hom.unop_op, Category.assoc, Pi.lift_comp_π]

private theorem prismEdges (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (Y : (Site)ᵒᵖ)
    (f g : (relativePrismNerve E).rightOp.obj ⦋0⦌ ⟶ Y) :
    ∃ u : (relativePrismNerve E).rightOp.obj ⦋1⦌ ⟶ Y,
      (relativePrismNerve E).rightOp.map (SimplexCategory.δ 0) ≫ u = f ∧
      (relativePrismNerve E).rightOp.map (SimplexCategory.δ 1) ≫ u = g := by
  let z : Fin 2 → (Y.unop ⟶ E) := Fin.cases (g.unop ≫ Pi.π _ 0) (fun _ => f.unop ≫ Pi.π _ 0)
  refine ⟨(Pi.lift (f := fun _ : Fin 2 => E) z).op, ?_, ?_⟩
  all_goals
    apply Quiver.Hom.unop_inj
    apply Pi.hom_ext
    intro j
    have hj : j = 0 := Fin.eq_zero (show Fin 1 from j)
    subst j
    simp only [Functor.rightOp_map, unop_comp,
      Quiver.Hom.unop_op, relativePrismNerve, Category.assoc, Pi.lift_comp_π]
    rfl

/-- Paper: Complete Theorem III.4.4.2.1, p. 339. The ordinary augmented Čech
complex of an injective sheaf is exact for the single object covering the
final sheaf. The augmentation is the restriction of global sections. -/
private theorem prismAugmentation_injective (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (hE : GrothendieckTopology.CoversTop J (fun _ : Unit => E))
    (F : Sheaf J (ModuleCat.{1} (ULift.{1} A₀))) (hF : Injective F) :
    QuasiIso ((prismAugmentation E).app F) := by
  let D := (relativePrismNerve E).rightOp
  have h : (J).CoversTop (fun _ : Unit => (D.obj ⦋0⦌).unop) := by
    intro X
    apply (J).superset_covering _ (hE X)
    rintro Y f ⟨_, ⟨g⟩⟩
    exact ⟨(), ⟨Pi.lift (f := fun _ : Fin 1 => E) (fun _ => g)⟩⟩
  apply FinalCover.augmentation D (extraVertex E) (extraVertex_zero E) (extraVertex_succ E)
    h (prismEdges E) F
  unfold prismAugmentation
  dsimp only
  erw [mkHomFromSingle_f, Category.id_comp]

/-- Paper: Complete Theorem III.4.4.2.1, p. 339. Acyclicity of a representable
for the structure sheaf: evaluating its resolution on one prism preserves
the quasi-isomorphism. This is the ramified complete flat descent assertion. -/
private theorem prism_evaluation_acyclic (C : Site)
    (K : CochainComplex (Sheaf J (ModuleCat.{1} (ULift.{1} A₀))) ℕ)
    (ι : (CochainComplex.single₀ _).obj (prismStructureSheaf VL ϖ Q A₀ ι₀ I₀ base T) ⟶ K)
    (hι : QuasiIso ι) (hi : ∀ n, Injective (K.X n)) :
    QuasiIso (((sheafToPresheaf J (ModuleCat.{1} (ULift.{1} A₀)) ⋙
      (evaluation _ _).obj (op C)).mapHomologicalComplex
      (.up ℕ)).map ι) := by
  sorry

private theorem prismCech_column (E : Site) [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (K : CochainComplex (Sheaf J (ModuleCat.{1} (ULift.{1} A₀))) ℕ)
    (ι : (CochainComplex.single₀ _).obj (prismStructureSheaf VL ϖ Q A₀ ι₀ I₀ base T) ⟶ K)
    (hι : QuasiIso ι) (hi : ∀ n, Injective (K.X n)) (q : ℤ) :
    QuasiIso ((((prismCech E ⋙ embeddingUpNat.extendFunctor _) ⋙
      eval (ModuleCat.{1} (ULift.{1} A₀)) (.up ℤ) q).mapHomologicalComplex (.up ℕ)).map ι) := by
  by_cases hq : q < 0
  · let G := (prismCech E ⋙ embeddingUpNat.extendFunctor _) ⋙ eval (ModuleCat.{1} (ULift.{1} A₀)) (.up ℤ) q
    have hzero (X : CochainComplex (Sheaf J (ModuleCat.{1} (ULift.{1} A₀))) ℕ) :
        IsZero ((G.mapHomologicalComplex (.up ℕ)).obj X) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex.hom_ext
      intro n
      exact (negative_zero ((prismCech E).obj (X.X n)) q hq).eq_of_src _ _
    have := isIso_of_isZero_of_isZero ((G.mapHomologicalComplex (.up ℕ)).map ι)
      (hzero _) (hzero _)
    exact inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map ι))
  · have he : embeddingUpNat.f q.toNat = q := Int.toNat_of_nonneg (le_of_not_gt hq)
    let a := Functor.isoWhiskerLeft (prismCech E)
      (embeddingUpNat.extendFunctorCompEvalIso (ModuleCat.{1} (ULift.{1} A₀)) he)
    let e := NatIso.mapHomologicalComplex a (.up ℕ)
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality ι).symm)).mpr
        (prism_evaluation_acyclic ((relativePrismNerve E).obj (op ⦋q.toNat⦌)) K ι hι hi)

end CechRows

/-- Paper: Complete Theorem III.4.4.2.1, p. 339. Representable acyclicity for the completely
faithfully flat topology gives the Čech computation of structure-sheaf derived sections on a
cover of the final sheaf. Here the cofaces and codegeneracies come from the actual finite
products of the covering prism; the coefficient complex is the specified structure presheaf. -/
private theorem relativePrism_cechCohomology (E : Site)
    [∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E)]
    (hE : GrothendieckTopology.CoversTop J (fun _ : Unit => E)) :
    Nonempty (DerivedCategory.Q.obj
        (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{1} (ULift.{1} A₀))).obj
          ((relativePrismNerve E).rightOp ⋙ O)).extend ComplexShape.embeddingUpNat) ≅
      relativePrismCohomology VL ϖ Q A₀ ι₀ I₀ base T) := by
  let X := prismStructureSheaf VL ϖ Q A₀ ι₀ I₀ base T
  let r := exists_relativePrismSite_injectiveResolution VL ϖ Q A₀ ι₀ I₀ base T X
  obtain ⟨ι, hι, hi⟩ := r.choose_spec
  let F := prismCech E ⋙ ComplexShape.embeddingUpNat.extendFunctor _
  let Γ := sheafToPresheaf J (ModuleCat.{1} (ULift.{1} A₀)) ⋙ lim
  let ε := (Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv ≫
      Functor.whiskerRight (prismAugmentation E) (ComplexShape.embeddingUpNat.extendFunctor _)
  exact cech_of_rows_columns F (fun _ => negative_zero _) Γ ε
    (fun Y hY => (quasiIso_iff_comp_left ((Functor.isoWhiskerLeft Γ (cechSingleExtend _)).inv.app Y) _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
        (prismAugmentation_injective E hE Y hY))) X r.choose ι hi (prismCech_column E _ ι hι hi)

end RelativeCover

section Comparisons

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Sdisc" => PowerSeries (𝓞 H)
local notation "Dw" => PowerSeries (w.adicCompletionIntegers H)

attribute [local instance] HasDerivedCategory.standard

local notation "bch" => derivedBaseChangeFunctor

/-- Paper: Complete (III.4.4.2.1) and (III.4.4.3.1), pp. 338, 339. The completion
`LΛ_{(w,h)} K` of a complex of `S`-modules at the prime `(w, h)`, formed after extension to
`D_w = V_w⟦h⟧` by the two simultaneous Koszul towers for `ϖ` and `h`.

Deviation: the ideal `(w, h)` of `S = B⟦h⟧` need not be generated by two elements, since `w`
need not be principal in `B`. As in the local factor of Complete IV.2.5.2 (1), p. 424, we
extend to `D_w` first, where `w V_w = ϖ V_w` is principal, and complete at `(ϖ, h)`. -/
@[expose] def localCompletionAt (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (K : DerivedCategory (ModuleCat.{0} Sdisc)) : DerivedCategory (ModuleCat.{0} Dw) :=
  DerivedCategory.Q.obj (derivedPairCompletion (localUniformizerSeries s ϖ)
    (PowerSeries.X : Dw) (DerivedCategory.Q.objPreimage ((bch (localDiscMap w)).obj K)))

/-- Paper: Complete (III.4.4.2.1), p. 338. The canonical map from ordinary derived extension of
scalars to the completion at `(w, h)`. -/
@[expose] def toLocalCompletionAt (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (K : DerivedCategory (ModuleCat.{0} Sdisc)) :
    (bch (localDiscMap w)).obj K ⟶ localCompletionAt (g := g) s ϖ K :=
  (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
    (derivedPairCompletionMap (localUniformizerSeries s ϖ) (PowerSeries.X : Dw) _)

section LocalDiagrams

-- The ordinary adic completion on modules, with its functorial linear maps.
private def completeModules {A : Type} [CommRing A] (I : Ideal A) :
    ModuleCat.{0} A ⥤ ModuleCat.{0} A where
  obj N := ModuleCat.of A (AdicCompletion I N)
  map f := ModuleCat.ofHom ((AdicCompletion.map I f.hom).restrictScalars A)
  map_id N := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (AdicCompletion.map_id I N) x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicCompletion.map_comp_apply I f.hom g.hom x).symm

/-- The ordinary `(ϖ,h)`-completed finite Adams cosimplicial diagram over `D_w`, viewed as
modules in the universe of the relative site. The completion is applied after extension of
scalars, degree by degree, to the actual finite presentation diagram. -/
private def localAdamsDiagram (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CosimplicialObject (ModuleCat.{1} (ULift.{1} Dw)) :=
  adamsCosimplicial M R U ⋙ forget₂ (CommAlgCat.{0} Sdisc) (AlgCat.{0} Sdisc) ⋙
    forget₂ (AlgCat.{0} Sdisc) (ModuleCat.{0} Sdisc) ⋙ ModuleCat.extendScalars (localDiscMap w) ⋙
    completeModules (Ideal.span {localUniformizerSeries s ϖ, (PowerSeries.X : Dw)}) ⋙ moduleCatLift Dw

/-- The image of a coordinate of `R` in the `ϖ`-adically completed twisted special fibre. -/
private def formalFibreCoordinate (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] (r : R) : twistedFormalFibre M v w s ϖ R :=
  AdicCompletion.of (twistedFormalFibreIdeal M v w s ϖ R) (twistedLocalFibreAlgebra M v w R)
    (Algebra.TensorProduct.includeRight (R := 𝓞 H) (A := TwistedBase (localFibreTwist M v w)) r)

section Presentations

/-- Paper: Complete Theorem III.4.4.2.1, p. 338, using (III.4.2.1.7), p. 311.
The completed presentation for a list of vertices represents lists of lifts. Its
module is the completed Adams term. A prism map reindexing coordinates
induces the corresponding completed polynomial substitution. This is the algebraic calculation before
constructing any products or identifying a nerve in the site. -/
private theorem localAdams_presentations (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (U : Finset R.obj)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤)
    (P : IsLTypicalPrism (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}))
    (hP : P.deltaRing.frob = M.localFrobenius s) :
    let D := localAdamsDiagram M s ϖ R.obj U
    let O' := prismStructurePresheaf (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}) P (twistedFormalFibre M v w s ϖ R.obj)
    let x := fun i : U => formalFibreCoordinate M s ϖ R.obj i.val
    ∃ (L : ∀ a, liftPresentation (base := P) x a) (e : ∀ a, D.obj a ≅ O'.obj (op (L a).obj)),
      ∀ {a b : SimplexCategory} (θ : a ⟶ b),
        ∀ f : (L b).obj ⟶ (L a).obj, (∀ j i, f.hom ((L a).coord j i) =
          (L b).coord (θ.toOrderHom j) i) → D.map θ ≫ (e b).hom = (e a).hom ≫ O'.map f.op := by
  sorry

end Presentations

/-- Paper: Complete Theorem III.4.4.2.1, pp. 338–339. Construction and identification of the
finite polynomial presentation prism and its nonempty powers. Its maps into relative prisms
are the tuples of divided-Frobenius-zero lifts of the `Q`-th roots of the specified coordinates.
The finite-stage presentations of the successive diagonal ideals identify the entire completed
Adams cosimplicial diagram with the nerve of the representing prism. -/
private theorem relativePrism_adamsNerve (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (U : Finset R.obj)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤)
    (P : IsLTypicalPrism (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}))
    (hP : P.deltaRing.frob = M.localFrobenius s) :
    let T := twistedFormalFibre M v w s ϖ R.obj
    let Site := RelativePrismObj (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}) P T
    ∃ E : Site, ∃ hp : ∀ n : ℕ, HasProduct (fun _ : Fin (n + 1) => E),
      letI := hp
      (∃ Y : U → E.carrier, ∀ (C : Site) (y : U → C.carrier),
        (∀ i, C.prism.deltaRing.delta (y i) = 0 ∧
          Ideal.Quotient.mk C.ideal (y i ^ v.asIdeal.absNorm) =
            C.struct (formalFibreCoordinate M s ϖ R.obj i.val)) ↔
        ∃! f : C ⟶ E, ∀ i, f.hom (Y i) = y i) ∧
      Nonempty (localAdamsDiagram M s ϖ R.obj U ≅ (relativePrismNerve E).rightOp ⋙
        prismStructurePresheaf (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
          (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}) P T) := by
  obtain ⟨L, e, hr⟩ := localAdams_presentations M hw s ϖ hϖ R U hU P hP
  exact presentationNerve _ L e hr

section FiniteRegularity

open Module RingTheory.Sequence CochainComplex.DerivedExtensionScalars

local notation "single₀[" A "]" => DerivedCategory.singleFunctor (ModuleCat A) 0

-- As in HodgeTateFibre_Regularity, compare reduction by t to the underived tensor.
-- Here we need regularity on each presentation before taking the filtered colimit.
private theorem pair_of_reduction {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (t h : A) (ht : _root_.IsRegular t)
    (hB : IsSMulRegular B t) (Y : ModuleCat.{0} (A ⧸ Ideal.span {t}))
    (e : (derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).obj
          (single₀[A].obj (ModuleCat.of A B)) ≅ single₀[A ⧸ Ideal.span {t}].obj Y)
    (hr : IsSMulRegular Y (Ideal.Quotient.mk (Ideal.span {t}) h)) :
    IsWeaklyRegular B [t, h] := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let D := derivedExtensionScalarsGeneral.{0,0,0} q
  let X := ModuleCat.of A B
  let U := ModuleCat.extendScalars q
  let K := (CochainComplex.singleFunctor (ModuleCat A) 0).obj X
  have hi : IsIso (D.comparison.app K) := by
    apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht
    intro i
    by_cases hj : i = 0
    · subst i
      let l := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).toLinearEquiv
      exact IsSMulRegular.of_injective l l.injective hB
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hj)
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  let j := @asIso _ _ _ _ (D.comparison.app K) hi
  let i := (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app X
  let k : single₀[A ⧸ I].obj (U.obj X) ≅ single₀[A ⧸ I].obj Y :=
    (j ≪≫ DerivedCategory.Q.mapIso i).symm ≪≫ e
  let u := (single₀[A ⧸ I]).preimageIso k
  have hs : IsSMulRegular ((A ⧸ I) ⊗[A] B) (q h) := IsSMulRegular.of_injective u.hom.hom
    (ConcreteCategory.bijective_of_isIso u.hom).1 hr
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  let l := QuotSMulTop.equivQuotTensor t B
  refine ⟨hB, IsSMulRegular.of_injective l l.injective ?_⟩
  intro x y hxy
  exact hs ((IsScalarTower.algebraMap_smul (A ⧸ I) h x).trans
    (hxy.trans (IsScalarTower.algebraMap_smul (A ⧸ I) h y).symm))

variable (v : HeightOneSpectrum (𝓞 F))
local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem coeff_ne : (M.divisionFactor v 1).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ 0)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem envelope_saturated {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)]
    (hX : IsSMulRegular (adamsEnvelope M K) (PowerSeries.X : S)) :
    ∀ x : adamsEnvelope M K,
      algebraMap S (adamsEnvelope M K) (M.divisionFactor v 1) ∣ (PowerSeries.X : S) • x →
      algebraMap S (adamsEnvelope M K) (M.divisionFactor v 1) ∣ x := by
  let q := toSpecialFibreEnvelope M K
  let a := algebraMap S (adamsEnvelope M K)
  let t := M.divisionFactor v 1
  have he : q (a t) = algebraMap (𝓞 H) (specialFibreEnvelope M K) t.constantCoeff := by
    have hd : PowerSeries.X ∣ t - PowerSeries.C t.constantCoeff := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    suffices q (a t) = q (a (PowerSeries.C t.constantCoeff)) from this
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    exact map_dvd a hd
  rintro x ⟨y, hy⟩
  rw [Algebra.smul_def] at hy
  have hz : q (a t * y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
  rw [map_mul, he, ← Algebra.smul_def] at hz
  have hy' : q y = 0 := (smul_eq_zero.mp hz).resolve_left (coeff_ne M v)
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy')
  have hcancel : (PowerSeries.X : S) • x = (PowerSeries.X : S) • (a t * z) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hy.trans (mul_left_comm _ _ _)
  exact ⟨z, hX hcancel⟩

private theorem modPow_regular {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)]
    (hX : IsSMulRegular (adamsEnvelope M K) (PowerSeries.X : S)) :
    IsSMulRegular (adamsEnvelopeModPow M K v 1 1)
      (Ideal.Quotient.mk (Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1}) PowerSeries.X) := by
  let t := M.divisionFactor v (1 : ℕ+).val ^ 1
  have hs : ∀ x : adamsEnvelope M K, algebraMap S (adamsEnvelope M K) t ∣ (PowerSeries.X : S) • x →
      algebraMap S (adamsEnvelope M K) t ∣ x := by
    simp only [t, pow_one]
    exact envelope_saturated M v K hX
  let p := Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) t})
  let q := Ideal.Quotient.mk (Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1})
  have hm : algebraMap (S ⧸ Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1})
      (adamsEnvelopeModPow M K v 1 1) (q PowerSeries.X) =
      p (algebraMap S (adamsEnvelope M K) PowerSeries.X) := by rfl
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  rw [Algebra.smul_def, hm] at hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span
    {algebraMap S (adamsEnvelope M K) t}) x
  have h : p ((PowerSeries.X : S) • b) = 0 := by
    rw [Algebra.smul_def]
    exact hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (hs b (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))))

private theorem completion_pair {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    IsWeaklyRegular (factorialCompletion M (RingHom.ker (presentationMap H u))
      (presentationMap_ker_mem_h (H := H) u)) [PowerSeries.X, M.divisionFactor v 1] := by
  let K := RingHom.ker (presentationMap H u)
  let hh := presentationMap_ker_mem_h (H := H) u
  let t := M.divisionFactor v (1 : ℕ+).val
  have ht : _root_.IsRegular (t ^ 1) :=
    IsRegular.of_ne_zero (pow_ne_zero _ (fun h => coeff_ne M v
      ((congrArg PowerSeries.constantCoeff h).trans (map_zero _))))
  have hr : IsSMulRegular (factorialCompletion M K hh) (t ^ 1) := by
    rw [pow_one]
    exact LubinTateRegularity.factorialCompletion_divisionFactor_regular M K hh v 1
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  obtain ⟨e⟩ := (factorialCompletion_derivedMod_divisionFactor_pow M hR u hu v 1 1 le_rfl).2
  have h := pair_of_reduction (t ^ 1) PowerSeries.X ht hr
    (ModuleCat.of (S ⧸ Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1}) (adamsEnvelopeModPow M K v 1 1)) e
    (modPow_regular M v K (h_isSMulRegular_completions M hR u hu).1)
  rw [pow_one] at h
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨(h_isSMulRegular_completions M hR u hu).2.1, by
    have hp := h.isSMulRegular_quotSMulTop_pow_swap 1 1
    rw [pow_one, pow_one] at hp
    exact hp⟩

private theorem vertices_surjective {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (hu : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) (n : ℕ) :
    Function.Surjective (presentationMap H fun p : Fin (n + 1) × U ↦ p.2.val) := by
  let u := fun p : Fin (n + 1) × U ↦ p.2.val
  have hgen : Algebra.adjoin (𝓞 H) (Set.range u) = ⊤ :=
    top_unique (hu ▸ Algebra.adjoin_mono (fun x hx => ⟨(0, ⟨x, hx⟩), rfl⟩ :
      (U : Set R) ⊆ Set.range u))
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) R) := trivial
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) R).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) R := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

private theorem regular_flat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
    (N : ModuleCat.{0} A) (h t : A) (hr : IsWeaklyRegular N [h,t]) :
    IsWeaklyRegular ((ModuleCat.extendScalars f).obj N) [f h, f t] := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  have i : IsBaseChange B (TensorProduct.mk A B N 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl B _) (fun _ => rfl)
  exact hr.of_flat_of_isBaseChange i

private theorem regular_mod_span {A : Type} [CommRing A] (N : ModuleCat.{0} A) (h t π : A)
    (hr : IsWeaklyRegular N [h,t]) (ht : t ∈ Ideal.span {π,h}) :
    IsWeaklyRegular N [h,π] := by
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ht
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    TauCeti.isSMulRegular_quotSMulTop_iff] at hr ⊢
  refine ⟨hr.1, fun m z hz => hr.2 m (a • z + b • m) ?_⟩
  rw [smul_add, smul_comm h a, smul_comm h b, hz, add_smul, mul_smul, mul_smul]

end FiniteRegularity

section LocalRegularity

open RingTheory.Sequence

private theorem localFactor_mem (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (hϖ : Irreducible ϖ) : localDiscMap w (M.divisionFactor v 1) ∈
      Ideal.span {localUniformizerSeries s ϖ, (PowerSeries.X : Dw)} := by
  let t := localDiscMap w (M.divisionFactor v 1)
  have hc : s.intMap ϖ ∣ t.constantCoeff := by
    rw [← Ideal.mem_span_singleton, ← localUniformizer_span_eq_pi (c := c) s ϖ hϖ]
    dsimp only [t, localDiscMap]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, M.divisionFactor_constantCoeff, pow_zero]
    exact Ideal.mem_span_singleton_self (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v))
  obtain ⟨a, ha⟩ := map_dvd PowerSeries.C hc
  have hd : PowerSeries.X ∣ t - PowerSeries.C t.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨b, hb⟩ := hd
  apply Ideal.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  rw [mul_comm a, mul_comm b, ← hb, localUniformizerSeries, ← ha, add_sub_cancel]

private theorem localAdams_regular (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    (hϖ : Irreducible ϖ) (R : (smoothBAlgebras H).FullSubcategory) (U : Finset R.obj)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) (n : ℕ) :
    IsWeaklyRegular ((ModuleCat.extendScalars (localDiscMap w)).obj
      ((adamsComplexOfSet M R.obj U).X n)) [PowerSeries.X, localUniformizerSeries s ϖ] := by
  have hf : (localDiscMap w).Flat :=
    LubinTateScalar.powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hr : IsWeaklyRegular ((adamsComplexOfSet M R.obj U).X n)
      [PowerSeries.X, M.divisionFactor v 1] := by
    rw [adamsComplexOfSet_X]
    exact completion_pair M v R.property _ (vertices_surjective U hU n)
  have hr' := regular_flat _ hf _ _ _ hr
  rw [localDiscMap, PowerSeries.map_X] at hr'
  exact regular_mod_span _ _ _ _ hr' (localFactor_mem M s ϖ hϖ)

end LocalRegularity

section PairStages

open CochainComplex CochainComplex.mappingCone CategoryTheory.Preadditive CountableMilnorTower

variable {A : Type} [CommRing A]
variable {K L M N : CochainComplex (ModuleCat.{0} A) ℤ}

private def projectCone (u : K ⟶ K) (p : K ⟶ L) (h : u ≫ p = 0) : mappingCone u ⟶ L :=
  descShortComplex (ShortComplex.mk u p h)

@[reassoc] private theorem left_project (u : K ⟶ K) (p : K ⟶ L) (h : u ≫ p = 0) (i : ℤ) :
    coneLeft u i ≫ (projectCone u p h).f i = 0 :=
  inl_v_descShortComplex_f (ShortComplex.mk u p h) _ _ (by omega)

@[reassoc] private theorem right_project (u : K ⟶ K) (p : K ⟶ L) (h : u ≫ p = 0) (i : ℤ) :
    coneRight u i ≫ (projectCone u p h).f i = p.f i :=
  inr_f_descShortComplex_f (ShortComplex.mk u p h) _

private theorem project_natural {u : K ⟶ K} {v : M ⟶ M} {p : K ⟶ L} {q : M ⟶ N}
    {hp : u ≫ p = 0} {hq : v ≫ q = 0} {f g : K ⟶ M} (h : u ≫ g = f ≫ v)
    (k : L ⟶ N) (hk : g ≫ q = p ≫ k) :
    mappingCone.map u v f g h ≫ projectCone v q hq = projectCone u p hp ≫ k :=
  descShortComplex_naturality (ShortComplex.homMk (S₁ := ShortComplex.mk u p hp)
    (S₂ := ShortComplex.mk v q hq) f g k h.symm hk)

private theorem scalar_project_zero (a : A) (u : K ⟶ K) (p : K ⟶ L)
    (hp : u ≫ p = 0) (h : (a • 𝟙 K) ≫ p = 0) :
    (a • 𝟙 (mappingCone u)) ≫ projectCone u p hp = 0 := by
  rw [Linear.smul_comp, Category.id_comp] at h ⊢
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.zero_f_apply]
  apply coneComponentExt
  · rw [Linear.comp_smul, left_project, smul_zero, comp_zero]
  · rw [Linear.comp_smul, right_project, comp_zero]
    exact congrArg (fun f : K ⟶ L => f.f i) h

-- Only the unshifted summand survives the projection. In particular
-- projection is unchanged by interchanging the two cones.
private theorem swap_project (u v : K ⟶ K) (h : u ≫ v = v ≫ u)
    (p : K ⟶ L) (hu : u ≫ p = 0) (hv : v ≫ p = 0)
    (huv : mappingCone.map u u v v h ≫ projectCone u p hu = 0)
    (hvu : mappingCone.map v v u u h.symm ≫ projectCone v p hv = 0) :
    (swap u u v v h).hom ≫ projectCone _ _ hvu = projectCone _ _ huv := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f]
  change swapX u u v v h i ≫ _ = _
  apply coneComponentExt <;> apply coneComponentExt <;>
    simp only [swapX, coneLeft_desc_assoc, coneRight_desc_assoc,
      neg_comp, Category.assoc, left_project, right_project, comp_zero, neg_zero]

private theorem swap_project_qi (u v : K ⟶ K) (h : u ≫ v = v ≫ u)
    (p : K ⟶ L) (hu : u ≫ p = 0) (hv : v ≫ p = 0)
    (r : mappingCone u ⟶ mappingCone u) (s : mappingCone v ⟶ mappingCone v)
    (er : mappingCone.map u u v v h = r) (es : mappingCone.map v v u u h.symm = s)
    (hr : r ≫ projectCone u p hu = 0) (hs : s ≫ projectCone v p hv = 0)
    (hq : QuasiIso (projectCone s _ hs)) : QuasiIso (projectCone r _ hr) := by
  subst r s
  rw [← swap_project u v h p hu hv hr hs]
  exact quasiIso_comp _ _

private def projectPair (a b : A) (p : K ⟶ L) (ha : (a • 𝟙 K) ≫ p = 0)
    (hb : (b • 𝟙 K) ≫ p = 0) : scalarCone b (scalarCone a K) ⟶ L :=
  projectCone _ _ (scalar_project_zero b _ p ha hb)

private theorem projectPair_exact (a b : A) (p : K ⟶ L) (f : K ⟶ M) (g : M ⟶ L)
    (hp : f ≫ g = p) (wf : (b • 𝟙 K) ≫ f = 0) (wg : (a • 𝟙 M) ≫ g = 0)
    (hf : (ShortComplex.mk _ _ wf).ShortExact) (hg : (ShortComplex.mk _ _ wg).ShortExact) :
    ∃ (ha : (a • 𝟙 K) ≫ p = 0) (hb : (b • 𝟙 K) ≫ p = 0), QuasiIso (projectPair a b p ha hb) := by
  subst p
  have ha : (a • 𝟙 K) ≫ f ≫ g = 0 := by
    rw [← Category.assoc, scalar_comm a f, Category.assoc, wg, comp_zero]
  have hb : (b • 𝟙 K) ≫ f ≫ g = 0 := by rw [← Category.assoc, wf, zero_comp]
  refine ⟨ha, hb, ?_⟩
  apply swap_project_qi _ _ (scalar_comm a (b • 𝟙 K)) _ ha hb _ _
    (cone_map_scalar b _) (cone_map_scalar a _) _ (scalar_project_zero a _ _ hb ha)
  let q := projectCone _ f wf
  have eq : q ≫ g = projectCone _ _ hb := by
    apply HomologicalComplex.hom_ext
    intro i
    dsimp only [q]
    rw [HomologicalComplex.comp_f]
    apply coneComponentExt
    · rw [left_project_assoc, zero_comp, left_project]
    · rw [right_project_assoc, right_project, HomologicalComplex.comp_f]
  have hq : QuasiIso q := quasiIso_descShortComplex hf
  have hq' := scalarMap_qi a q
  have hg' : QuasiIso (projectCone _ g wg) := quasiIso_descShortComplex hg
  have hw := scalar_project_zero a _ _ hb ha
  have hn := project_natural (hp := hw) (hq := wg) (scalar_comm a q) (𝟙 L)
    (eq.trans (Category.comp_id _).symm)
  rw [Category.comp_id] at hn
  rw [← hn]
  exact quasiIso_comp _ _ (hφ := hq') (hφ' := hg')

private theorem tower_projection (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (V : Tower.{0,0} (A := A)) (p : ∀ n : ℕ, K ⟶ V.obj (op n))
    (hp : ∀ n, p (n+1) ≫ V.map (homOfLE n.le_succ).op = p n)
    (ha : ∀ n, (a^(n+1) • 𝟙 K) ≫ p n = 0)
    (hb : ∀ n, (b^(n+1) • 𝟙 K) ≫ p n = 0)
    (hq : ∀ n, QuasiIso (projectPair _ _ _ (ha n) (hb n))) :
    Nonempty (DerivedCategory.Q.obj (derivedPairCompletion a b K) ≅
      DerivedCategory.Q.obj (countableMilnorObj V)) := by
  let U := Functor.ofOpSequence (X := derivedPairStage a b K) (derivedPairStep a b K)
  have tr (n : ℕ) : U.map (homOfLE n.le_succ).op = derivedPairStep a b K n :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  let f : U ⟶ V := NatTrans.ofOpSequence (F := U) (G := V)
    (fun n => projectPair _ _ _ (ha n) (hb n)) (fun n => by
      rw [tr, derivedPairStep_def]
      apply project_natural
      rw [derivedElemStep_def]
      apply project_natural
      rw [Category.id_comp, hp])
  have h := map_quasiIso_and_milnor_triangle.1 f hq
  have hd : derivedPairOneMinusShift a b K = oneMinusShift U := by
    apply Pi.hom_ext
    intro n
    have he := oneMinusShift_π U n
    rw [tr] at he
    exact (derivedPairOneMinusShift_π a b K n).trans he.symm
  simp only [derivedPairCompletion, hd]
  let j := asIso (DerivedCategory.Q.map (countableMilnorFunctor.map f))
  exact ⟨j⟩

end PairStages

section FlatComparison

open CochainComplex.DerivedExtensionScalars

private instance completeModules_additive {A : Type} [CommRing A] (I : Ideal A) :
    (completeModules I).Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (map_add (AdicCompletion.map I (M := X) (N := Y)) f.hom g.hom) x

private theorem flat_base_change {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Nonempty ((derivedBaseChangeFunctor f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj K)) := by
  let D := totalDerivedExtensionScalars.{0,0,0} f
  let U := ModuleCat.extendScalars f
  have : IsIso D.comparison := by
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    let : U.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
    let : U.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
    have : U.PreservesHomology := Functor.preservesHomologyOfExact _
    have hinv : (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)).IsInvertedBy
        (extensionOfScalarsComplexGeneral.{0,0,0} f) := by
      intro Y Z p hp
      have : QuasiIso p := hp
      exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        (HomologicalComplex.quasiIso_map_of_preservesHomology p U)
    exact Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hinv
  let j := asIso (D.comparison.app K)
  exact ⟨j⟩

/-- Paper: Complete Theorem III.4.4.2.1, p. 338. For a complex with a weakly
regular pair in each degree, simultaneous Koszul completion agrees with
ordinary termwise completion. The finite quotients by the two powers are
cofinal with the powers of the pair ideal. -/
private theorem regular_pair_completion {A : Type} [CommRing A] (a b : A)
    (K : CochainComplex (ModuleCat.{0} A) ℕ)
    (hr : ∀ n, RingTheory.Sequence.IsWeaklyRegular (K.X n) [b,a]) :
    Nonempty (DerivedCategory.Q.obj (derivedPairCompletion a b
      (K.extend ComplexShape.embeddingUpNat)) ≅ DerivedCategory.Q.obj
      ((((completeModules (Ideal.span {a,b})).mapHomologicalComplex (.up ℕ)).obj K).extend
        ComplexShape.embeddingUpNat)) := by
  let e := ComplexShape.embeddingUpNat
  let X := K.extend e
  have hX (i : ℤ) : RingTheory.Sequence.IsWeaklyRegular (X.X i) [b,a] := by
    by_cases h : ∃ n, e.f n = i
    · obtain ⟨n, hn⟩ := h
      exact ((K.extendXIso e hn).toLinearEquiv.isWeaklyRegular_congr _).mpr (hr n)
    · have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e i (fun n hn => h ⟨n,hn⟩))
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  let C := completeModules (Ideal.span {a,b})
  let Y := (C.mapHomologicalComplex (.up ℤ)).obj X
  obtain ⟨V, p, ⟨j⟩, hp, h⟩ := PairQuotients.quotientTower a b X Y hX
    (fun _ => LinearEquiv.refl A _) (fun _ _ _ => rfl)
  have qi (n : ℕ) : ∃ (ha : (a^(n+1) • 𝟙 X) ≫ p n = 0) (hb : (b^(n+1) • 𝟙 X) ≫ p n = 0),
      QuasiIso (projectPair _ _ _ ha hb) := by
    obtain ⟨U, f, g, hfg, ⟨wf, hf⟩, ⟨wg, hg⟩⟩ := h n
    exact projectPair_exact _ _ _ f g hfg wf wg hf hg
  choose ha hb hq using qi
  obtain ⟨i⟩ := tower_projection a b X V p hp ha hb hq
  exact ⟨i ≪≫ j ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.mapHomologicalComplexExtendIso C K e).symm⟩

end FlatComparison

/-- Paper: Complete Theorem III.4.4.2.1, p. 338, using Lemma III.4.2.1.2, p. 311. The
`(ϖ,h)`-completion of the finite presentation cochain complex is computed by the ordinary
completed local presentation rings degree by degree, with the alternating coface maps.
The comparison uses complete flatness of the local presentations and the cofinality of
`(ϖ,t)` and `(ϖ,h)`. -/
private theorem finiteAdams_localCompletion (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (U : Finset R.obj)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    Nonempty ((moduleCatLift Dw).mapDerivedCategory.obj
        (localCompletionAt (g := g) s ϖ (DerivedCategory.Q.obj
          ((adamsComplexOfSet M R.obj U).extend ComplexShape.embeddingUpNat))) ≅
      DerivedCategory.Q.obj (((AlgebraicTopology.alternatingCofaceMapComplex
        (ModuleCat.{1} (ULift.{1} Dw))).obj (localAdamsDiagram M s ϖ R.obj U)).extend
          ComplexShape.embeddingUpNat)) := by
  -- The local ground already records the lying-over condition.
  let K := adamsComplexOfSet M R.obj U
  let E := ModuleCat.extendScalars (localDiscMap w)
  let : E.Additive := (ModuleCat.extendRestrictScalarsAdj _).left_adjoint_additive
  let L := (E.mapHomologicalComplex (.up ℕ)).obj K
  let π := localUniformizerSeries s ϖ
  let C := completeModules (Ideal.span {π, (PowerSeries.X : Dw)})
  let G := moduleCatLift Dw
  let e := ComplexShape.embeddingUpNat
  have hf : (localDiscMap w).Flat :=
    LubinTateScalar.powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨i⟩ := flat_base_change _ hf (K.extend e)
  obtain ⟨j⟩ := pair_completion_derived_iso π PowerSeries.X
    (DerivedCategory.Q.objObjPreimageIso _ ≪≫ i ≪≫
      DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso E K e).symm)
  obtain ⟨k⟩ := regular_pair_completion π PowerSeries.X L (localAdams_regular M s ϖ hϖ R U hU)
  let W := E ⋙ C ⋙ G
  let D := adamsCosimplicial M R.obj U ⋙ forget₂ (CommAlgCat.{0} Sdisc) (AlgCat.{0} Sdisc) ⋙
      forget₂ (AlgCat.{0} Sdisc) (ModuleCat.{0} Sdisc)
  let l := (W.mapHomologicalComplex (.up ℕ)).mapIso (eqToIso (adamsComplexOfSet_eq M R.obj U)) ≪≫
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso W).app D
  exact ⟨G.mapDerivedCategory.mapIso (j ≪≫ k) ≪≫ G.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.mapHomologicalComplexExtendIso G _ e).symm ≪≫
      (e.extendFunctor _).mapIso l)⟩

end LocalDiagrams

section ComparisonHelpers

private theorem localCompletionAt_iso (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F)
    {K L : DerivedCategory (ModuleCat.{0} Sdisc)} (e : K ≅ L) :
    Nonempty (localCompletionAt (g := g) s ϖ K ≅ localCompletionAt (g := g) s ϖ L) := by
  let G := bch (localDiscMap w)
  let e' := (DerivedCategory.Q.objObjPreimageIso (G.obj K)) ≪≫ G.mapIso e ≪≫
    (DerivedCategory.Q.objObjPreimageIso (G.obj L)).symm
  exact pair_completion_derived_iso (localUniformizerSeries s ϖ) (PowerSeries.X : Dw) e'

private theorem finiteAdams_localCompletion_iso (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (R : (smoothBAlgebras H).FullSubcategory)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    Nonempty (localCompletionAt (g := g) s ϖ (DerivedCategory.Q.obj
        ((adamsComplexOfSet M R.obj U).extend ComplexShape.embeddingUpNat)) ≅
      localCompletionAt (g := g) s ϖ ((adamsDerivedFunctor M).obj R.obj)) := by
  have h := (adamsComplex_inclusion_quasiIso M R U U hU (Finset.Subset.refl U)).2
  let f := HomologicalComplex.extendMap (adamsComplexFromSet M R.obj U) ComplexShape.embeddingUpNat
  have hf : QuasiIso f := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr h
  let e := @asIso _ _ _ _ (DerivedCategory.Q.map f) ((DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf)
  exact localCompletionAt_iso s ϖ e

/-- Paper: Complete Theorem III.4.4.2.1, (III.4.4.2.1), p. 338, first comparison. Derived
completion along `(ϖ,h)` absorbs the initial derived `h`-adic completion of the Adams complex. -/
private theorem relativeSite_completionComparison (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (R : (smoothBAlgebras H).FullSubcategory) :
    Nonempty (localCompletionAt (g := g) s ϖ ((adamsDerivedFunctor M).obj R.obj) ≅
      localCompletionAt (g := g) s ϖ (DerivedCategory.Q.obj
        (derivedElemCompletion (PowerSeries.X : Sdisc) ((adamsComplexExtFunctor M).obj R.obj)))) := by
  let K := (adamsComplexExtFunctor M).obj R.obj
  have e := pair_completion_absorption (localDiscMap w) (PowerSeries.X : Sdisc)
    (localUniformizerSeries s ϖ) K
  have hX : localDiscMap w (PowerSeries.X : Sdisc) = (PowerSeries.X : Dw) := PowerSeries.map_X _
  simpa only [hX, localCompletionAt, adamsDerivedFunctor, CategoryTheory.Functor.comp_obj] using e

end ComparisonHelpers

/-- Paper: Complete Theorem III.4.4.2.1, (III.4.4.2.1), p. 338. On the relative site of bounded
`L`-typical prisms over `(D, (t))`, with the completely faithfully flat topology,

`LΛ_{(w,h)} C_Ad(R) ≃ LΛ_{(w,h)} GΩ_R ≃ RΓ((𝔛'/D)_{Δ_L}, 𝒪_Δ)`,

where `𝔛' = Spf((R ⊗_{B,σ_v} D/t)^∧_ϖ)`. The distinction between `C_Ad(R)` and its derived
`h`-adic completion `GΩ_R` disappears on completing at `(w, h)`.

The prism structure `P` on `(D, (t))` over `𝒪_L` is required to carry the actual Frobenius
`φ_w = M.localFrobenius s` (`σ_v` on coefficients and `h ↦ Φ_v(h)`): without this, any other
Frobenius lift on `D` (e.g. `h ↦ h^p` in the rational case) would be admitted.

Affine special case: this is the comparison for the affine chart `R`; the printed global
comparison of Proposition III.4.4.3.1 would be deduced from it by naturality and descent, which
is not yet formalized (see `EtaleRealization.lean`). -/
theorem relativeSite_comparison (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (P : IsLTypicalPrism (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
      (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}))
    (hP : P.deltaRing.frob = M.localFrobenius s) :
    Nonempty (localCompletionAt (g := g) s ϖ ((adamsDerivedFunctor M).obj R.obj) ≅
          localCompletionAt (g := g) s ϖ (DerivedCategory.Q.obj
            (derivedElemCompletion (PowerSeries.X : Sdisc)
              ((adamsComplexExtFunctor M).obj R.obj)))) ∧
      Nonempty ((moduleCatLift Dw).mapDerivedCategory.obj
            (localCompletionAt (g := g) s ϖ ((adamsDerivedFunctor M).obj R.obj)) ≅
          relativePrismCohomology (v.adicCompletionIntegers F) ϖ v.asIdeal.absNorm Dw
            (localCoeff s) (Ideal.span {M.localDivisionFactor v w 1}) P
            (twistedFormalFibre M v w s ϖ R.obj)) := by
  constructor
  · exact relativeSite_completionComparison M s ϖ R
  · have hSmooth : Algebra.Smooth (𝓞 H) R.obj := R.property
    obtain ⟨U, hU⟩ := (inferInstance : Algebra.FiniteType (𝓞 H) R.obj).out
    obtain ⟨eFinite⟩ := finiteAdams_localCompletion_iso M s ϖ R U hU
    obtain ⟨eComplete⟩ := finiteAdams_localCompletion M hw s ϖ hϖ R U hU
    obtain ⟨E, hp, hrep, ⟨eNerve⟩⟩ := relativePrism_adamsNerve M hw s ϖ hϖ R U hU P hP
    let := hp
    obtain ⟨Y, hY⟩ := hrep
    have hcover := relativePrism_coversTop_of_lifts E (fun i : U => formalFibreCoordinate M s ϖ R.obj i.val) Y hY
    obtain ⟨eCech⟩ := relativePrism_cechCohomology E hcover
    let e := (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{1} (ULift.{1} Dw))).mapIso eNerve)
    exact ⟨(moduleCatLift Dw).mapDerivedCategory.mapIso eFinite.symm ≪≫ eComplete ≪≫
      DerivedCategory.Q.mapIso e ≪≫ eCech⟩

-- TODO(later): construct W_L(𝒪_ℂ^♭), θ and η for each primitive sequence (III.4.4.2.2).
-- The geometric comparison (III.4.4.2.2), p. 339, over `𝒫 = W_L(𝒪_ℂ^♭)` takes `𝒪_ℂ` the
-- integers of the completion of an algebraic closure of `w.adicCompletion H`, the strict
-- `ϖ`-ring of its tilt with its Witt lift and Fontaine's map `θ`, and quantifies over primitive
-- sequences of division points *before* constructing `η`, which must satisfy
-- `eta_frob (x) : frob (eta x) = eta (M.localFrobenius s x)` and
-- `coeff_fixed (a : v.adicCompletionIntegers F) :
--    frob (eta (PowerSeries.C (s.intMap a))) = eta (PowerSeries.C (s.intMap a))`.
-- A structure recording only a domain `𝒪_ℂ`, a perfect prism `𝒫` and a principal quotient (even
-- with these two equations) also admits the arithmetic perfected tower `D_∞` of
-- `DivisionTower` (totally ramified, finite residue field), so no such abstract period datum
-- and no geometric theorem built on it is declared.

end Comparisons

end Masullo.ADIII
