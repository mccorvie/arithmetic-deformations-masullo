module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import StacksFrontier.Homology.DerivedComplete
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Masullo.PartIII.Chapter4.DeformedDeRham_Descent
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.CategoryTheory.Triangulated.DerivedLimitOfAHomotopyColimit

/-! Universal property of the Milnor model used in Complete (III.4.2.4.5).
The short exact sequence of towers is the one used for specialization in
`DeformedDeRham_Reduction`. Here we keep track of the action on its last term. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamCompletion
open CategoryTheory Limits Opposite Pretriangulated CochainComplex CountableMilnorTower

attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A]
local notation "Q" => DerivedCategory.Q

section Milnor

private def completionTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (derivedElemStep t K)

private def scalarTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)

private theorem completionTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (completionTower t K).map (homOfLE (Nat.le_succ n)).op = derivedElemStep t K n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem scalarTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (scalarTower t K).map (homOfLE (Nat.le_succ n)).op = t • 𝟙 K :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem step_square (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1), mul_comm]

private def completionAugment (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Functor.const ℕᵒᵖ).obj K ⟶ completionTower t K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) (fun n => by
    rw [completionTower_step, derivedElemStep_def]
    exact ((mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)).symm)

private def completionProjection (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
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
private def completionSequence (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ShortComplex (Tower (A := A)) :=
  ShortComplex.mk (completionAugment t K) (completionProjection t K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K)).zero)

private theorem completionSequence_exact (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (completionSequence t K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

private def constantAugment (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    TowerAugmentation (A := A) ((Functor.const ℕᵒᵖ).obj K) :=
  TowerAugmentation.ofCone (constCone ℕᵒᵖ K)

private theorem constantAugment_quasiIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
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

-- As in StacksFrontier.Homology.DerivedComplete.TriangulatedReflection,
-- the error of a fill-in of 1 - d factors through the connecting morphism
-- and kills it, so the error has square zero.
private theorem invertible_fill {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C] {Y P : C}
    (i : Y ⟶ P) (d : P ⟶ P) (δ : P ⟶ Y⟦(1 : ℤ)⟧)
    (hd : Triangle.mk i d δ ∈ distTriang C) (a : Y ⟶ Y)
    (ha : i ≫ (𝟙 P - d) = a ≫ i) (hb : δ ≫ a⟦(1 : ℤ)⟧' = (𝟙 P - d) ≫ δ) :
    IsIso a := by
  let n := 𝟙 Y - a
  have hi : i ≫ d = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hδ : d ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
  have h₁ : n ≫ i = 0 := by
    dsimp only [n]
    rw [Preadditive.sub_comp, Category.id_comp, ← ha,
      Preadditive.comp_sub, Category.comp_id, hi, sub_zero, sub_self]
  have h₂ : δ ≫ n⟦(1 : ℤ)⟧' = 0 := by
    dsimp only [n]
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.comp_sub,
      Category.comp_id, hb, Preadditive.sub_comp, Category.id_comp, hδ, sub_zero, sub_self]
  have hn : n ≫ n = 0 := by
    apply (CategoryTheory.shiftFunctor C (1 : ℤ)).map_injective
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hd (n⟦(1 : ℤ)⟧')
      (by
        change n⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, h₁, Functor.map_zero])
    change n⟦(1 : ℤ)⟧' = g ≫ δ at hg
    rw [Functor.map_comp, Functor.map_zero]
    exact (congrArg (· ≫ n⟦(1 : ℤ)⟧') hg).trans (by rw [Category.assoc, h₂, comp_zero])
  have he : a = 𝟙 Y - n := (sub_sub_cancel _ _).symm
  refine ⟨𝟙 Y + n, ?_, ?_⟩
  · rw [he, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_add,
      Category.comp_id, hn, add_zero, add_sub_cancel_right]
  · rw [he, Preadditive.comp_sub, Category.comp_id, Preadditive.add_comp,
      Category.id_comp, hn, add_zero, add_sub_cancel_right]

-- The shift lifts to the fibre. Its multiple by t is a fill-in of 1 minus
-- the middle differential, hence invertible by the square-zero argument.
private theorem invertible_on_fibre {C : Type*} [Category* C] [Preadditive C] [Linear A C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear A] {Y P : C} (t : A)
    {i : Y ⟶ P} {d : P ⟶ P} {δ : P ⟶ Y⟦(1 : ℤ)⟧}
    (hd : Triangle.mk i d δ ∈ distTriang C) (s : P ⟶ P) (e : d = 𝟙 P - t • s) :
    IsIso (t • 𝟙 Y) := by
  have hs : d ≫ s = s ≫ d := by
    rw [e, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  obtain ⟨a, ha, hb⟩ : ∃ a : Y ⟶ Y, i ≫ s = a ≫ i ∧ δ ≫ a⟦(1 : ℤ)⟧' = s ≫ δ :=
    complete_distinguished_triangle_morphism₁ _ _ hd hd s s hs
  have he : 𝟙 P - d = t • s := by rw [e, sub_sub_cancel]
  have hta : IsIso (t • a) := by
    refine invertible_fill i d δ hd _ ?_ ?_
    · rw [he, Linear.comp_smul, Linear.smul_comp, ha]
    · rw [he, Functor.Linear.map_smul, Linear.comp_smul, Linear.smul_comp, hb]
  have : IsSplitEpi (t • 𝟙 Y) :=
    ⟨⟨{ section_ := inv (t • a) ≫ a
        id := by rw [Category.assoc, Linear.comp_smul, Category.comp_id, IsIso.inv_hom_id] }⟩⟩
  have : Mono (t • 𝟙 Y) := by
    have : Mono ((t • 𝟙 Y) ≫ a) := by rw [Linear.smul_comp, Category.id_comp]; infer_instance
    exact mono_of_mono _ a
  exact isIso_of_mono_of_isSplitEpi _

private theorem scalar_invertible (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso (t • 𝟙 ((Q).obj (countableMilnorFunctor.obj (scalarTower t K)))) := by
  let X := ∏ᶜ (fun _ : ℕ => K)
  let d : X ⟶ X := oneMinusShift (scalarTower t K)
  let s : X ⟶ X := Pi.lift fun n : ℕ => Pi.π (fun _ : ℕ => K) (n + 1)
  have hd : d = 𝟙 X - t • s := by
    apply Pi.hom_ext
    intro n
    have hπ : d ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) n -
        Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) :=
      (oneMinusShift_π (scalarTower t K) n).trans
        (congrArg (fun g : K ⟶ K => Pi.π (fun _ : ℕ => K) n -
          Pi.π (fun _ : ℕ => K) (n + 1) ≫ g) (scalarTower_step t K n))
    have hs : s ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) (n + 1) :=
      Pi.lift_comp_π _ _
    rw [hπ, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, hs,
      Linear.comp_smul, Category.comp_id]
  refine invertible_on_fibre t (DerivedCategory.mappingCocone_triangle_distinguished d)
    ((Q).map s) ?_
  change (Q).map d = _
  rw [hd, Functor.map_sub, CategoryTheory.Functor.map_id, Functor.Linear.map_smul]
  rfl

private theorem completion_eq (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    derivedElemCompletion t K = countableMilnorFunctor.obj (completionTower t K) := by
  have hd : derivedElemOneMinusShift t K = oneMinusShift (completionTower t K) := by
    apply Pi.hom_ext
    intro n
    exact (derivedElemOneMinusShift_π t K n).trans
      (((oneMinusShift_π (completionTower t K) n).trans
        (congrArg (fun g : derivedElemStage t K (n + 1) ⟶ derivedElemStage t K n =>
          Pi.π (derivedElemStage t K) n - Pi.π (derivedElemStage t K) (n + 1) ≫ g)
            (completionTower_step t K n))).symm)
  exact congrArg (fun d ↦ mappingCocone d) hd

end Milnor

section Universal

variable {D : Type*} [Category* D] [Preadditive D] [Linear A D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Linear A] [HasProductsOfShape ℕ D]

private theorem orthogonal {C : Type*} [Category* C] [Preadditive C] [Linear A C]
    [HasProductsOfShape ℕ C] {P E : C} {t : A} [IsIso (t • 𝟙 P)]
    (he : IsDerivedCompleteAt E t) (f : P ⟶ E) : f = 0 := by
  refine DeformedDeRhamDescent.eq_zero_of_surjective t he ?_ f
  intro g
  refine ⟨inv (t • 𝟙 P) ≫ g, ?_⟩
  have h : g ≫ (t • 𝟙 E) = (t • 𝟙 P) ≫ g := by
    rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
  change (inv (t • 𝟙 P) ≫ g) ≫ (t • 𝟙 E) = g
  rw [Category.assoc, h, IsIso.inv_hom_id_assoc]

private theorem precomp_bijective (t : A) (T : Triangle D) (hd : T ∈ distTriang D)
    (hi : IsIso (t • 𝟙 T.obj₃)) (E : D) (he : IsDerivedCompleteAt E t) :
    Function.Bijective (fun f : T.obj₂ ⟶ E ↦ T.mor₁ ≫ f) := by
  constructor
  · intro g g' h
    rw [← sub_eq_zero]
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ T hd (g - g')
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact h)
    rw [hk, orthogonal he k, comp_zero]
  · intro k
    have : IsIso (t • 𝟙 T.invRotate.obj₁) := by
      change IsIso (t • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧))
      rw [← CategoryTheory.Functor.map_id (CategoryTheory.shiftFunctor D (-1 : ℤ)),
        ← Functor.Linear.map_smul]
      infer_instance
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) k
      (orthogonal he _)
    exact ⟨g, hg.symm⟩

private theorem compare_triangles (t : A) (T U : Triangle D) (e : T.obj₁ ≅ U.obj₁)
    (ht : T ∈ distTriang D) (hu : U ∈ distTriang D)
    (it : IsIso (t • 𝟙 T.obj₃)) (iu : IsIso (t • 𝟙 U.obj₃))
    (ct : IsDerivedCompleteAt T.obj₂ t) (cu : IsDerivedCompleteAt U.obj₂ t) :
    Nonempty (T.obj₂ ≅ U.obj₂) := by
  obtain ⟨f, hf⟩ := (precomp_bijective t T ht it _ cu).2 (e.hom ≫ U.mor₁)
  obtain ⟨g, hg⟩ := (precomp_bijective t U hu iu _ ct).2 (e.inv ≫ T.mor₁)
  change T.mor₁ ≫ f = _ at hf
  change U.mor₁ ≫ g = _ at hg
  refine ⟨⟨f, g, (precomp_bijective t T ht it _ ct).1 ?_,
    (precomp_bijective t U hu iu _ cu).1 ?_⟩⟩
  · change T.mor₁ ≫ f ≫ g = T.mor₁ ≫ 𝟙 _
    rw [← Category.assoc, hf, Category.assoc, hg, e.hom_inv_id_assoc, Category.comp_id]
  · change U.mor₁ ≫ g ≫ f = U.mor₁ ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, hf, e.inv_hom_id_assoc, Category.comp_id]

end Universal

variable [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]

/-- A map out of the uncompleted complex to a derived complete object identifies
its target with the Milnor completion if its cone has invertible parameter. -/
theorem compare_completion (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y Z : (DerivedCategory (ModuleCat.{u} A))} (e : (Q).obj K ≅ X)
    (f : X ⟶ Y) (g : Y ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hd : Triangle.mk f g δ ∈ distTriang (DerivedCategory (ModuleCat.{u} A))) (hi : IsIso (t • 𝟙 Z))
    (hy : IsDerivedCompleteAt Y t)
    (hc : IsDerivedCompleteAt ((Q).obj (derivedElemCompletion t K)) t) :
    Nonempty (Y ≅ (Q).obj (derivedElemCompletion t K)) := by
  rw [completion_eq] at hc ⊢
  have hu := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (completionSequence_exact t K))
  have hi₀ : IsIso ((Q).map (constantAugment K).augmentationMap) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (constantAugment_quasiIso K)
  let e₀ := @asIso _ _ _ _ ((Q).map (constantAugment K).augmentationMap) hi₀
  refine compare_triangles t (Triangle.mk f g δ) _ ?_
    hd hu hi (scalar_invertible t (K⟦(1 : ℤ)⟧)) hy hc
  exact e.symm ≪≫ e₀

end Masullo.ADIII.DeformedDeRhamCompletion
