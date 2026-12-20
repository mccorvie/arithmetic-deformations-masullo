module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import StacksFrontier.Homology.DerivedComplete
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence
import StacksFrontier.Homology.DerivedComplete.CompleteIdeal
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.CountableMilnorTower
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.RingTheory.Localization.Glueing.IdealPowerTorsion
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.RingTheory.Flat.Pi
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! The single- and two-element Milnor completions, and their behavior under a finite
Chinese-remainder decomposition of the coefficients. Used in Complete III.4.4.3.1, pp. 339–340. -/

public section

noncomputable section

namespace Masullo.ADIII.PrimeCompletionAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CountableMilnorTower CochainComplex Masullo.ADIII

attribute [local instance 0] HasDerivedCategory.standard
local instance primeCountableDerivedProducts (A : Type) [CommRing A] :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory


section Reflection
variable {A : Type} [CommRing A]

private theorem yoneda_exact₁' {X Y Z W : (DerivedCategory (ModuleCat.{0} A))} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk a b c ∈ distTriang (DerivedCategory (ModuleCat.{0} A))) (u : X⟦(1 : ℤ)⟧ ⟶ W) (hu : c ≫ u = 0) :
    ∃ v : Y⟦(1 : ℤ)⟧ ⟶ W, u = a⟦(1 : ℤ)⟧' ≫ v := by
  obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ h) u hu
  refine ⟨-v, ?_⟩
  have hv' : u = (-(a⟦(1 : ℤ)⟧')) ≫ (v : Y⟦(1 : ℤ)⟧ ⟶ W) := hv
  rw [hv']
  exact (Preadditive.neg_comp _ _).trans (Preadditive.comp_neg _ _).symm

/-- **A fill-in of `1 - φ` is invertible.** Let `X ⟶ P ⟶ P ⟶ X⟦1⟧` be a distinguished triangle
with middle map `φ`, and let `α` be an endomorphism of `X` completing `(1 - φ, 1 - φ)` to an
endomorphism of the triangle. Then `(α - 1)² = 0`, so `α` is invertible. -/
-- Argument of StacksFrontier.Homology.DerivedComplete.TriangulatedReflection,
-- specialized here to avoid importing its sheaf-theoretic dependencies.
private theorem isIso_of_fillIn_one_sub {X P : (DerivedCategory (ModuleCat.{0} A))} (ι : X ⟶ P) (φ : P ⟶ P) (δ : P ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ι φ δ ∈ distTriang (DerivedCategory (ModuleCat.{0} A))) (α : X ⟶ X) (h₁ : ι ≫ (𝟙 P - φ) = α ≫ ι)
    (h₃ : δ ≫ α⟦(1 : ℤ)⟧' = (𝟙 P - φ) ≫ δ) : IsIso α := by
  have hιφ : ι ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hφδ : φ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  obtain ⟨n, hn⟩ : ∃ n : X ⟶ X, n = α - 𝟙 X := ⟨_, rfl⟩
  have hα : α = 𝟙 X + n := by
    rw [hn]
    abel
  have hn₁ : n ≫ ι = 0 := by
    rw [hn, Preadditive.sub_comp, ← h₁, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, hιφ, sub_zero, sub_self]
  have hn₃ : δ ≫ n⟦(1 : ℤ)⟧' = 0 := by
    rw [hn, Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.comp_sub, h₃,
      Category.comp_id, Preadditive.sub_comp, Category.id_comp, hφδ, sub_zero, sub_self]
  obtain ⟨g, hg⟩ := yoneda_exact₁' hT (n⟦(1 : ℤ)⟧') hn₃
  have hnn : n ≫ n = 0 := by
    apply (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_zero]
    nth_rw 2 [hg]
    rw [← Category.assoc, ← Functor.map_comp, hn₁, Functor.map_zero, zero_comp]
  refine ⟨𝟙 X - n, ?_, ?_⟩
  · rw [hα]
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      hnn]
    abel
  · rw [hα]
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      hnn]
    abel

-- The recurrence proof of orthogonality from
-- StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.GlobalSectionsCompletionComparison.
private theorem complete_eq_zero {N M : (DerivedCategory (ModuleCat.{0} A))} {b : A} [IsIso (b • 𝟙 N)]
    (hM : IsDerivedCompleteAt M b) (g : N ⟶ M) : g = 0 := by
  let v : N ⟶ N := inv (b • 𝟙 N)
  let p : ℕ → (N ⟶ N) := fun n ↦ Nat.rec (𝟙 N) (fun _ q ↦ v ≫ q) n
  have hv : b • v = 𝟙 N := by
    rw [← Category.id_comp v, ← Linear.smul_comp, IsIso.hom_inv_id]
  let Φ : N ⟶ ∏ᶜ fun _ : ℕ ↦ M := Pi.lift fun n ↦ p n ≫ g
  have hΦ : Φ ≫ oneSubSmulShift M b = 0 := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, zero_comp]
    change p n ≫ g - b • ((v ≫ p n) ≫ g) = 0
    rw [Category.assoc, ← Linear.smul_comp, hv, Category.id_comp, sub_self]
  rw [isDerivedCompleteAt_iff_isIso] at hM
  have h0 : Φ = 0 := by
    rw [← cancel_mono (oneSubSmulShift M b), hΦ, zero_comp]
  simpa [Φ, p] using congrArg (· ≫ Pi.π (fun _ : ℕ ↦ M) 0) h0


private theorem isIso_smul_shift {N : (DerivedCategory (ModuleCat.{0} A))} {b : A} [IsIso (b • 𝟙 N)] (n : ℤ) :
    IsIso (b • 𝟙 (N⟦n⟧)) := by
  rw [← CategoryTheory.Functor.map_id (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n), ← Functor.Linear.map_smul]
  infer_instance

private theorem weighted_fiber_invertible {X P : (DerivedCategory (ModuleCat.{0} A))}
    (i : X ⟶ P) (δ : P ⟶ X⟦(1 : ℤ)⟧)
    (b : A) (s : P ⟶ P)
    (hT : Triangle.mk i (𝟙 P - b • s) δ ∈ distTriang (DerivedCategory (ModuleCat.{0} A))) :
    IsIso (b • 𝟙 X) := by
  let T := Triangle.mk i (𝟙 P - b • s) δ
  have comm : (𝟙 P - b • s) ≫ s = s ≫ (𝟙 P - b • s) := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul]
  obtain ⟨a, ha₁, ha₃⟩ := complete_distinguished_triangle_morphism₁ T T hT hT s s comm
  have he : 𝟙 P - (𝟙 P - b • s) = b • s := sub_sub_cancel _ _
  have hba : IsIso (b • a) := by
    refine isIso_of_fillIn_one_sub i (𝟙 P - b • s) δ hT (b • a) ?_ ?_
    · rw [he, Linear.comp_smul, Linear.smul_comp]; exact congrArg (b • ·) ha₁
    · rw [he, Functor.Linear.map_smul, Linear.comp_smul, Linear.smul_comp]
      exact congrArg (b • ·) ha₃
  have h₁ : (b • 𝟙 X) ≫ a = b • a := by rw [Linear.smul_comp, Category.id_comp]
  have h₂ : a ≫ (b • 𝟙 X) = b • a := by
    rw [Linear.comp_smul]
    exact congrArg (b • ·) (Category.comp_id a)
  have : IsSplitEpi (b • 𝟙 X) :=
    ⟨⟨{ section_ := inv (b • a) ≫ a, id := by rw [Category.assoc, h₂, IsIso.inv_hom_id] }⟩⟩
  have : Mono (b • 𝟙 X) := by
    have : Mono ((b • 𝟙 X) ≫ a) := by rw [h₁]; infer_instance
    exact mono_of_mono _ a
  exact isIso_of_mono_of_isSplitEpi _

private theorem weighted_milnor_invertible {X : ℕ → (CochainComplex (ModuleCat.{0} A) ℤ)}
    (d : ∀ n, X (n + 1) ⟶ X n) (b : A) :
    IsIso (b • 𝟙 ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj ((countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence (fun n => b • d n))))) := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
    (Functor.ofOpSequence (fun n => b • d n))
  let P := ∏ᶜ fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (X n)
  let s : P ⟶ P := Pi.lift fun n => Pi.π (fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (X n)) (n + 1) ≫ (DerivedCategory.Q (C := ModuleCat.{0} A)).map (d n)
  have he : milnorMap (fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (X n)) (fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).map (b • d n)) = 𝟙 P - b • s := by
    apply Pi.hom_ext
    intro n
    simp only [milnorMap, Pi.lift_comp_π, Preadditive.sub_comp, Linear.smul_comp,
      Functor.Linear.map_smul, Linear.comp_smul, s]
    rw [Category.id_comp]
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  change Triangle.mk _ (milnorMap (fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (X n)) (fun n => (DerivedCategory.Q (C := ModuleCat.{0} A)).map (b • d n))) δ ∈ distTriang (DerivedCategory (ModuleCat.{0} A)) at hδ
  rw [he] at hδ
  exact weighted_fiber_invertible _ δ b s hδ

private theorem precomp_of_invertible_third (T : Triangle (DerivedCategory (ModuleCat.{0} A))) (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{0} A)))
    (b : A) (hb : IsIso (b • 𝟙 T.obj₃)) (N : (DerivedCategory (ModuleCat.{0} A))) (hN : IsDerivedCompleteAt N b) :
    Function.Bijective (fun f : T.obj₂ ⟶ N => T.mor₁ ≫ f) := by
  let := hb
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨j, hj⟩ := T.yoneda_exact₂ hT (f - g) (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr h)
    rw [hj, complete_eq_zero hN j, comp_zero]
  · have : IsIso (b • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)) := isIso_smul_shift (-1 : ℤ)
    let T' := T.invRotate
    have : IsIso (b • 𝟙 T'.obj₁) := inferInstanceAs (IsIso (b • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)))
    obtain ⟨j, hj⟩ := T'.yoneda_exact₂ (inv_rot_of_distTriang _ hT) f
      (complete_eq_zero hN (T'.mor₁ ≫ f))
    exact ⟨j, hj.symm⟩

-- The degreewise split short exact sequence of cone towers, as in
-- Masullo.PartIV.Chapter2.LubinTateCohomology.
private theorem milnor_tower_cone_shortExact
    {X Y : ℕ → (CochainComplex (ModuleCat.{0} A) ℤ)}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (b : A) (u : ∀ n, X n ⟶ Y n)
    (hu : ∀ n, u (n + 1) ≫ dy n = (b • dx n) ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (hdz : ∀ n, dz n = mappingCone.map _ _ (b • dx n) (dy n) (hu n)) :
    let YT := Functor.ofOpSequence dy
    let ZT := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
    let XT := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧)
      (fun n => b • (dx n)⟦(1 : ℤ)⟧')
    ∃ (i : YT ⟶ ZT) (p : ZT ⟶ XT) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  dsimp only
  let i := NatTrans.ofOpSequence (F := Functor.ofOpSequence dy)
    (G := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (fun n => mappingCone.inr (u n)) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).symm)
  let p := NatTrans.ofOpSequence
    (F := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (G := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧)
      (fun n => b • (dx n)⟦(1 : ℤ)⟧'))
    (fun n => (mappingCone.triangle (u n)).mor₃) (fun n => by
      simp only [Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      rw [← Functor.Linear.map_smul]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₃).symm)
  let S := ShortComplex.mk i p (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (u n.unop)).zero)
  have h (n : ℕᵒᵖ) : (S.map ((evaluation _ _).obj n)).ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j =>
      (mappingCone.triangleRotateShortComplexSplitting (u n.unop) j).shortExact)
  have hmono (n : ℕᵒᵖ) : Mono (S.f.app n) := (h n).mono_f
  have hepi (n : ℕᵒᵖ) : Epi (S.g.app n) := (h n).epi_g
  let : Mono S.f := NatTrans.mono_of_mono_app S.f
  let : Epi S.g := NatTrans.epi_of_epi_app S.g
  have hS : S.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext n
    exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h n).exact)
      (S.mapHomologyIso ((evaluation _ _).obj n)).symm).eq_of_src _ _
  exact ⟨i, p, S.zero, hS⟩

private def towerLimit {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n + 1) ⟶ X n) : DerivedCategory (ModuleCat.{0} A) :=
  DerivedCategory.Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d))

private def precompBijective {P Q : DerivedCategory (ModuleCat.{0} A)} (η : P ⟶ Q)
    (N : DerivedCategory (ModuleCat.{0} A)) : Prop :=
  Function.Bijective fun f : Q ⟶ N => η ≫ f

private theorem milnor_shortExact_precomp
    {F G H : Tower.{0,0} (A := A)} (i : F ⟶ G) (p : G ⟶ H) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact)
    (b : A) (hb : IsIso (b • 𝟙 (DerivedCategory.Q.obj (countableMilnorFunctor.obj H))))
    (N : DerivedCategory (ModuleCat.{0} A)) (hN : IsDerivedCompleteAt N b) :
    precompBijective (DerivedCategory.Q.map (countableMilnorFunctor.map i)) N := by
  let hT := countableMilnorFunctor_map_shortExact (ShortComplex.mk i p w) hS
  exact precomp_of_invertible_third _ (DerivedCategory.triangleOfSES_distinguished hT) b hb N hN

private theorem milnor_tower_cone_precomp
    {X Y : ℕ → (CochainComplex (ModuleCat.{0} A) ℤ)}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (b : A) (u : ∀ n, X n ⟶ Y n)
    (hu : ∀ n, u (n + 1) ≫ dy n = (b • dx n) ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (hdz : ∀ n, dz n = mappingCone.map _ _ (b • dx n) (dy n) (hu n)) :
    ∃ η : towerLimit (X := Y) dy ⟶ towerLimit (X := fun n => mappingCone (u n)) dz,
      ∀ N : DerivedCategory (ModuleCat.{0} A), IsDerivedCompleteAt N b →
        precompBijective η N := by
  obtain ⟨i, p, w, hS⟩ := milnor_tower_cone_shortExact dx dy b u hu dz hdz
  have hb := weighted_milnor_invertible (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧') b
  exact ⟨DerivedCategory.Q.map (countableMilnorFunctor.map i),
    fun N hN => milnor_shortExact_precomp i p w hS b hb N hN⟩

end Reflection

section Completeness
variable {A : Type} [CommRing A]

-- The scalar-cone argument of DeformedDeRham shows the square of the defining scalar acts by zero.
private theorem scalar_cone_smul_zero (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (a ^ ((n + 1) + (n + 1))) • 𝟙 (DerivedCategory.Q.obj (derivedElemStage a K n)) = 0 := by
  let b := a ^ (n + 1)
  let T := (DerivedCategory.Q (C := ModuleCat.{0} A)).mapTriangle.obj (mappingCone.triangle (b • 𝟙 K))
  have hT := DerivedCategory.mappingCone_triangle_distinguished (b • 𝟙 K)
  have h₁ : T.mor₁ = b • 𝟙 T.obj₁ := by
    change (DerivedCategory.Q (C := ModuleCat.{0} A)).map (b • 𝟙 K) = b • 𝟙 _
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : b • T.mor₂ = 0 := by
    have h₀ := comp_distTriang_mor_zero₁₂ T hT
    rw [h₁, Linear.smul_comp, Category.id_comp] at h₀
    exact h₀
  have h₃ : b • T.mor₃ = 0 := by
    have h₀ := comp_distTriang_mor_zero₃₁ T hT
    rw [h₁, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h₀
    exact h₀
  obtain ⟨s, hs⟩ := T.coyoneda_exact₃ hT (b • 𝟙 T.obj₃)
    (by rw [Linear.smul_comp, Category.id_comp, h₃])
  rw [pow_add]
  change (b * b) • 𝟙 T.obj₃ = 0
  rw [mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem scalar_cone_complete (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemStage a K n)) a := by
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨(n + 1) + (n + 1), End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom]
  exact scalar_cone_smul_zero a K n

private theorem cone_preserves_complete (b : A) {K L : (CochainComplex (ModuleCat.{0} A) ℤ)} (f : K ⟶ L)
    (hK : IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj K) b) (hL : IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj L) b) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (mappingCone f)) b := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
    (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)) _ b hK)
    (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)) _ b hL)

private theorem milnor_preserves_complete {X : ℕ → (CochainComplex (ModuleCat.{0} A) ℤ)} (d : ∀ n, X (n+1) ⟶ X n)
    (b : A) (h : ∀ n, IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (X n)) b) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj ((countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence d))) b := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (Functor.ofOpSequence d)
  exact isDerivedCompleteAt_of_distTriang hδ (isDerivedCompleteAt_pi h) (isDerivedCompleteAt_pi h)

private theorem milnor_elem_eq (a : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    (countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence (derivedElemStep a K)) = derivedElemCompletion a K := by
  change mappingCocone (oneMinusShift _) = mappingCocone (derivedElemOneMinusShift a K)
  congr 1
  apply Pi.hom_ext
  intro n
  rw [oneMinusShift_π, Functor.ofOpSequence_map_homOfLE_succ]
  exact (derivedElemOneMinusShift_π a K n).symm

private theorem milnor_pair_eq (a b : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    (countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence (derivedPairStep a b K)) = derivedPairCompletion a b K := by
  change mappingCocone (oneMinusShift _) = mappingCocone (derivedPairOneMinusShift a b K)
  congr 1
  apply Pi.hom_ext
  intro n
  rw [oneMinusShift_π, Functor.ofOpSequence_map_homOfLE_succ]
  exact (derivedPairOneMinusShift_π a b K n).symm

/-- The elementary Milnor completion is derived complete at its defining scalar. -/
theorem elem_complete (a : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (derivedElemCompletion a K)) a := by
  rw [← milnor_elem_eq]
  exact milnor_preserves_complete _ _ (scalar_cone_complete a K)

/-- Elementary completion preserves derived completeness at any other scalar. -/
private theorem elem_preserves_complete (a b : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ))
    (hK : IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj K) b) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (derivedElemCompletion a K)) b := by
  rw [← milnor_elem_eq]
  exact milnor_preserves_complete _ _ (fun n => cone_preserves_complete b _ hK hK)

private theorem pair_complete (a b : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (derivedPairCompletion a b K)) a ∧
      IsDerivedCompleteAt ((DerivedCategory.Q (C := ModuleCat.{0} A)).obj (derivedPairCompletion a b K)) b := by
  rw [← milnor_pair_eq]
  exact ⟨milnor_preserves_complete _ _ (fun n =>
      cone_preserves_complete a _ (scalar_cone_complete a K n) (scalar_cone_complete a K n)),
    milnor_preserves_complete _ _ (fun n => scalar_cone_complete b (derivedElemStage a K n) n)⟩

private theorem precomp_iso {P Q : DerivedCategory (ModuleCat.{0} A)}
    (η : P ⟶ Q) [IsIso η] (N : DerivedCategory (ModuleCat.{0} A)) :
    precompBijective η N := by
  constructor
  · intro f g h
    exact (cancel_epi η).mp h
  · intro f
    exact ⟨inv η ≫ f, by dsimp only; rw [IsIso.hom_inv_id_assoc]⟩

private theorem precomp_comp {P Q R : DerivedCategory (ModuleCat.{0} A)}
    (f : P ⟶ Q) (g : Q ⟶ R) (N : DerivedCategory (ModuleCat.{0} A))
    (hf : precompBijective f N) (hg : precompBijective g N) :
    precompBijective (f ≫ g) N := by
  unfold precompBijective at *
  simpa only [Function.comp_def, Category.assoc] using hf.comp hg

private theorem elem_reflection (a : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    ∃ η : (DerivedCategory.Q (C := ModuleCat.{0} A)).obj K ⟶ (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (derivedElemCompletion a K),
      ∀ N : (DerivedCategory (ModuleCat.{0} A)), IsDerivedCompleteAt N a →
        precompBijective η N := by
  let F := Functor.ofOpSequence (X := fun _ : ℕ => K) (fun _ => 𝟙 K)
  let u (n : ℕ) : K ⟶ K := a ^ (n + 1) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Category.comp_id, Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
  obtain ⟨i, hi⟩ := milnor_tower_cone_precomp (X := fun _ => K) (Y := fun _ => K)
    (fun _ => 𝟙 K) (fun _ => 𝟙 K) a u hu (derivedElemStep a K) (derivedElemStep_def a K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]; rfl)
  have qz := map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hc := quasiIso_augmentationMap_ofCone (constCone ℕᵒᵖ K) (isLimitConstCone ℕᵒᵖ K)
  let f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (countableMilnorFunctor.obj ((Functor.const ℕᵒᵖ).obj K)) :=
    DerivedCategory.Q.map ((TowerAugmentation.ofCone (constCone ℕᵒᵖ K)).augmentationMap)
  let g := (DerivedCategory.Q (C := ModuleCat.{0} A)).map ((countableMilnorFunctor (A := A)).map z)
  have : IsIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hc
  have : IsIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr qz
  let e := eqToIso (congrArg (DerivedCategory.Q (C := ModuleCat.{0} A)).obj (milnor_elem_eq a K))
  refine ⟨f ≫ g ≫ i ≫ e.hom, fun N hN => ?_⟩
  exact precomp_comp f _ N (precomp_iso f N)
    (precomp_comp g _ N (precomp_iso g N)
      (precomp_comp i e.hom N (hi N hN) (precomp_iso e.hom N)))

end Completeness

section ReflectionConsequences
variable {A : Type} [CommRing A]

private theorem pair_reflection (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    ∃ η : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (derivedPairCompletion a b K),
      ∀ N : DerivedCategory (ModuleCat.{0} A), IsDerivedCompleteAt N a →
        IsDerivedCompleteAt N b → precompBijective η N := by
  let X := derivedElemStage a K
  let d := derivedElemStep a K
  let u (n : ℕ) : X n ⟶ X n := b ^ (n + 1) • 𝟙 (X n)
  have hu (n : ℕ) : u (n + 1) ≫ d n = (b • d n) ≫ u n := by
    simp only [u, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, pow_succ]
    rw [Category.comp_id]
  obtain ⟨i, hi⟩ := milnor_tower_cone_precomp d d b u hu
    (derivedPairStep a b K) (derivedPairStep_def a b K)
  let e := eqToIso (congrArg DerivedCategory.Q.obj (milnor_elem_eq a K))
  let e' := eqToIso (congrArg DerivedCategory.Q.obj (milnor_pair_eq a b K))
  obtain ⟨j, hj⟩ := elem_reflection a K
  refine ⟨j ≫ e.inv ≫ i ≫ e'.hom, fun N ha hb => ?_⟩
  exact precomp_comp j _ N (hj N ha)
    (precomp_comp e.inv _ N (precomp_iso e.inv N)
      (precomp_comp i e'.hom N (hi N hb) (precomp_iso e'.hom N)))

private theorem iso_of_reflection_maps {P L R : DerivedCategory (ModuleCat.{0} A)}
    (f : P ⟶ L) (g : P ⟶ R)
    (hfL : precompBijective f L) (hfR : precompBijective f R)
    (hgL : precompBijective g L) (hgR : precompBijective g R) :
    Nonempty (L ≅ R) := by
  obtain ⟨u, hu⟩ := hfR.surjective g
  obtain ⟨v, hv⟩ := hgL.surjective f
  change f ≫ u = g at hu
  change g ≫ v = f at hv
  refine ⟨⟨u, v, hfL.injective ?_, hgR.injective ?_⟩⟩
  · rw [← Category.assoc, hu, hv, Category.comp_id]
  · rw [← Category.assoc, hv, hu, Category.comp_id]

/-- If the first elementary completion is already complete at the second scalar,
performing the second completion before the first has the same result. -/
theorem elem_after_elem_iso (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hb : IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemCompletion a K)) b) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
      DerivedCategory.Q.obj (derivedElemCompletion a (derivedElemCompletion b K))) := by
  obtain ⟨f, hf⟩ := elem_reflection a K
  obtain ⟨g, hg⟩ := elem_reflection b K
  obtain ⟨j, hj⟩ := elem_reflection a (derivedElemCompletion b K)
  have ha := elem_complete a K
  have ha' := elem_complete a (derivedElemCompletion b K)
  have hb' := elem_preserves_complete a b (derivedElemCompletion b K) (elem_complete b K)
  exact iso_of_reflection_maps f (g ≫ j) (hf _ ha) (hf _ ha')
    (precomp_comp g j _ (hg _ hb) (hj _ ha))
    (precomp_comp g j _ (hg _ hb') (hj _ ha'))

private theorem elem_pair_iso_of_complete (a a' b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hspan : Ideal.span {a} = Ideal.span {a'})
    (hb : IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemCompletion a K)) b) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
      DerivedCategory.Q.obj (derivedPairCompletion a' b K)) := by
  have h₁ : a ∣ a' := Ideal.mem_span_singleton.mp
    (hspan.symm ▸ Ideal.mem_span_singleton_self a')
  have h₂ : a' ∣ a := Ideal.mem_span_singleton.mp
    (hspan ▸ Ideal.mem_span_singleton_self a)
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨s, hs⟩ := h₂
  have hc (N : DerivedCategory (ModuleCat.{0} A)) :
      IsDerivedCompleteAt N a ↔ IsDerivedCompleteAt N a' := by
    constructor
    · intro h
      rw [hr, mul_comm]
      exact isDerivedCompleteAt_smul r h
    · intro h
      rw [hs, mul_comm]
      exact isDerivedCompleteAt_smul s h
  obtain ⟨f, hf⟩ := elem_reflection a K
  obtain ⟨g, hg⟩ := pair_reflection a' b K
  have ha := elem_complete a K
  obtain ⟨ha', hb'⟩ := pair_complete a' b K
  exact iso_of_reflection_maps f g (hf _ ha) (hf _ ((hc _).mpr ha'))
    (hg _ ((hc _).mp ha) hb) (hg _ ha' hb')

end ReflectionConsequences

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CountableMilnorTower CochainComplex
open Masullo.ADIII

section MilnorTriangle
variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasProductsOfShape ℕ C]

private def IsMilnorFiber (X : ℕ → C) (d : ∀ n, X (n + 1) ⟶ X n) (L : C) : Prop :=
  ∃ (p : L ⟶ ∏ᶜ X) (δ : (∏ᶜ X) ⟶ L⟦(1 : ℤ)⟧), Triangle.mk p (milnorMap X d) δ ∈ distTriang C

private theorem fiber_transport {L P P' : C} (d : P ⟶ P) (d' : P' ⟶ P')
    (p : L ⟶ P) (δ : P ⟶ L⟦(1 : ℤ)⟧) (hT : Triangle.mk p d δ ∈ distTriang C)
    (e : P ≅ P') (he : d ≫ e.hom = e.hom ≫ d') :
    Triangle.mk (p ≫ e.hom) d' (e.inv ≫ δ) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)
  · simp only [Triangle.mk_mor₁, Iso.refl_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change d' ≫ e.inv = e.inv ≫ d
    rw [Iso.comp_inv_eq, Category.assoc, he, e.inv_hom_id_assoc]
  · change (e.inv ≫ δ) ≫ (𝟙 L)⟦(1 : ℤ)⟧' = e.inv ≫ δ
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem fiber_of_stageIso {X Y : ℕ → C} {d : ∀ n, X (n+1) ⟶ X n}
    {t : ∀ n, Y (n+1) ⟶ Y n} (e : ∀ n, X n ≅ Y n)
    (h : ∀ n, d n ≫ (e n).hom = (e (n+1)).hom ≫ t n) {L : C}
    (hL : IsMilnorFiber X d L) : IsMilnorFiber Y t L := by
  obtain ⟨p, δ, hT⟩ := hL
  let E := Pi.mapIso e
  have he : milnorMap X d ≫ E.hom = E.hom ≫ milnorMap Y t := by
    apply Pi.hom_ext
    intro n
    simp only [milnorMap, E, Category.assoc, Pi.mapIso_hom_π, Preadditive.comp_sub,
      Preadditive.sub_comp, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.mapIso_hom_π_assoc, h]
  exact ⟨_, _, fiber_transport _ _ _ _ hT E he⟩

private theorem fiber_ext {X : ℕ → C} {d : ∀ n, X (n+1) ⟶ X n} {L M : C}
    (hL : IsMilnorFiber X d L) (hM : IsMilnorFiber X d M) : Nonempty (L ≅ M) := by
  obtain ⟨p, δ, hT⟩ := hL
  obtain ⟨q, ε, hU⟩ := hM
  obtain ⟨f, hf₁, hf₃⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hU
    (𝟙 (∏ᶜ X)) (𝟙 (∏ᶜ X)) ((Category.comp_id (milnorMap X d)).trans (Category.id_comp _).symm)
  let φ := Triangle.homMk _ _ f (𝟙 (∏ᶜ X)) (𝟙 (∏ᶜ X))
    hf₁ ((Category.comp_id (milnorMap X d)).trans (Category.id_comp _).symm) hf₃
  have : IsIso f := isIso₁_of_isIso₂₃ φ hT hU (IsIso.id _) (IsIso.id _)
  exact ⟨asIso f⟩

private theorem fiber_map {D : Type*} [Category D] [HasZeroObject D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    [HasProductsOfShape ℕ D] (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    (X : ℕ → C) [PreservesLimit (Discrete.functor X) G]
    (d : ∀ n, X (n+1) ⟶ X n) (L : C) (hL : IsMilnorFiber X d L) :
    IsMilnorFiber (fun n => G.obj (X n)) (fun n => G.map (d n)) (G.obj L) := by
  obtain ⟨p, δ, hT⟩ := hL
  let e := PreservesProduct.iso G X
  have he : G.map (milnorMap X d) ≫ e.hom = e.hom ≫
      milnorMap (fun n => G.obj (X n)) (fun n => G.map (d n)) := by
    apply Pi.hom_ext
    intro n
    dsimp only [e]
    rw [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, ← G.map_comp]
    simp only [milnorMap, Pi.lift_comp_π, G.map_sub, G.map_comp]
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, piComparison_comp_π,
      ← Category.assoc, piComparison_comp_π]
  have hT' := G.map_distinguished _ hT
  exact ⟨_, _, fiber_transport _ _ _ _ hT' e he⟩

end MilnorTriangle

section MilnorProduct
variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
variable {J : Type} [HasProductsOfShape J C] [HasProductsOfShape ℕ C]

private def productSwap (X : J → ℕ → C) :
    (∏ᶜ fun i => ∏ᶜ X i) ≅ (∏ᶜ fun n => ∏ᶜ fun i => X i n) where
  hom := Pi.lift fun n => Pi.lift fun i => Pi.π _ i ≫ Pi.π _ n
  inv := Pi.lift fun i => Pi.lift fun n => Pi.π _ n ≫ Pi.π _ i
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]

private theorem fiber_product (X : J → ℕ → C) (d : ∀ i n, X i (n+1) ⟶ X i n)
    (L : J → C) (hL : ∀ i, IsMilnorFiber (X i) (d i) (L i)) :
    IsMilnorFiber (fun n => ∏ᶜ fun i => X i n)
      (fun n => Limits.Pi.map (fun i => d i n)) (∏ᶜ L) := by
  classical
  choose p δ hT using hL
  let T (i : J) := Triangle.mk (p i) (milnorMap (X i) (d i)) (δ i)
  let e := productSwap X
  have hd : (productTriangle T).mor₂ ≫ e.hom =
      e.hom ≫ milnorMap (fun n => ∏ᶜ fun i => X i n) (fun n => Limits.Pi.map (fun i => d i n)) := by
    apply Pi.hom_ext
    intro n
    apply Pi.hom_ext
    intro i
    simp only [productTriangle_mor₂, Triangle.mk_mor₂, T, e, productSwap, milnorMap,
      Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Preadditive.comp_sub, Preadditive.sub_comp, Pi.map_π]
    rw [← Category.assoc, show (Limits.Pi.map (fun j => Pi.lift (fun n =>
      Pi.π (X j) n - Pi.π (X j) (n+1) ≫ d j n))) ≫
        Pi.π (fun j => ∏ᶜ X j) i = Pi.π (fun j => ∏ᶜ X j) i ≫
          Pi.lift (fun n => Pi.π (X i) n - Pi.π (X i) (n+1) ≫ d i n) from
      Limits.Pi.map_π _ _, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub]
  exact ⟨_, _, fiber_transport _ _ _ _ (productTriangle_distinguished T hT) e hd⟩

private theorem complete_product_factor {A : Type} [CommRing A] [Linear A C]
    (X : J → C) (a : A) (h : IsDerivedCompleteAt (∏ᶜ X) a) (i : J) :
    IsDerivedCompleteAt (X i) a := by
  classical
  let s : X i ⟶ ∏ᶜ X := Pi.lift fun j => if h : i = j then eqToHom (congrArg X h) else 0
  have hs : s ≫ Pi.π X i = 𝟙 (X i) := by
    rw [Pi.lift_comp_π]
    simp only [dite_eq_left, eqToHom_refl]
  rw [isDerivedCompleteAt_iff_isIso] at h ⊢
  let a₁ := Limits.Pi.map (fun _ : ℕ => s)
  let a₂ := Limits.Pi.map (fun _ : ℕ => Pi.π X i)
  have ha : a₁ ≫ a₂ = 𝟙 _ := by
    rw [Limits.Pi.map_comp_map]
    simp only [hs, Limits.Pi.map_id]
  let v := a₁ ≫ inv (oneSubSmulShift (∏ᶜ X) a) ≫ a₂
  have h₁ := oneSubSmulShift_naturality a s
  have h₂ := oneSubSmulShift_naturality a (Pi.π X i)
  change oneSubSmulShift (X i) a ≫ a₁ = a₁ ≫ oneSubSmulShift (∏ᶜ X) a at h₁
  change oneSubSmulShift (∏ᶜ X) a ≫ a₂ = a₂ ≫ oneSubSmulShift (X i) a at h₂
  refine ⟨v, ?_, ?_⟩
  · dsimp only [v]
    rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc, ha]
  · dsimp only [v]
    rw [Category.assoc, Category.assoc, ← h₂, IsIso.inv_hom_id_assoc, ha]

end MilnorProduct

section ElemMilnor
variable {A : Type} [CommRing A]
private theorem elem_milnor (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    IsMilnorFiber (fun n => DerivedCategory.Q.obj (derivedElemStage a K n))
      (fun n => DerivedCategory.Q.map (derivedElemStep a K n))
      (DerivedCategory.Q.obj (derivedElemCompletion a K)) := by
  let T := Functor.ofOpSequence (derivedElemStep a K)
  have he : countableMilnorFunctor.obj T = derivedElemCompletion a K := by
    change mappingCocone (oneMinusShift T) = mappingCocone (derivedElemOneMinusShift a K)
    congr 1
    apply Pi.hom_ext
    intro n
    rw [oneMinusShift_π, Functor.ofOpSequence_map_homOfLE_succ]
    exact (derivedElemOneMinusShift_π a K n).symm
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 T
  have h : IsMilnorFiber (fun n => DerivedCategory.Q.obj (derivedElemStage a K n))
      (fun n => DerivedCategory.Q.map (derivedElemStep a K n))
      (DerivedCategory.Q.obj (countableMilnorFunctor.obj T)) := by
    refine ⟨Pi.lift (fun n => DerivedCategory.Q.map ((projection n).app T)), δ, ?_⟩
    simp only [T, Functor.ofOpSequence_map_homOfLE_succ] at hδ
    exact hδ
  exact he ▸ h
end ElemMilnor

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

section QuotientProduct
variable {J : Type} {B : J → Type} [∀ i, CommRing (B i)]

-- The explicit quotient-of-products construction of
-- StacksFrontier.RingTheory.Ideal.FiniteProductQuotient.
private def productQuotient (I : ∀ i, Ideal (B i)) :
    ((∀ i, B i) ⧸ Ideal.pi I) ≃+* ∀ i, B i ⧸ I i := by
  refine RingEquiv.ofBijective
    (Ideal.Quotient.lift (Ideal.pi I)
      (RingHom.pi fun i ↦ (Ideal.Quotient.mk (I i)).comp (Pi.evalRingHom B i))
      (fun a ha ↦ ?_)) ⟨?_, ?_⟩
  · ext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha i)
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Ideal.Quotient.eq_zero_iff_mem.mpr fun i ↦ ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
  · intro z
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (z i)
    exact ⟨Ideal.Quotient.mk (Ideal.pi I) a, funext ha⟩

private theorem productQuotient_mk (I : ∀ i, Ideal (B i)) (a : ∀ i, B i) (i : J) :
    productQuotient I (Ideal.Quotient.mk _ a) i = Ideal.Quotient.mk (I i) (a i) := rfl

end QuotientProduct

section CRTUnit
variable {A : Type} [CommRing A] {J : Type} [Fintype J]
variable {B : J → Type} [∀ i, CommRing (B i)]

private theorem crt_unit_bijective (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat)
    (M : ModuleCat.{0} A) (hM : IsIPowerTorsion A M (Ideal.span {a})) :
    Function.Bijective (fun m : M => fun i =>
      (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M m) := by
  classical
  let : ∀ i, Algebra A (B i) := fun i => (f i).toAlgebra
  let : ∀ i, Module.Flat A (B i) := fun i => (RingHom.flat_algebraMap_iff.mp (hf i))
  let I : Ideal A := Ideal.span {a}
  let S := ∀ i, B i
  have hI : I.map (algebraMap A S) = Ideal.pi (fun i => Ideal.span {f i a}) := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, Ideal.pi_span]
    rfl
  let q := (Ideal.quotEquivOfEq hI).trans (productQuotient _)
  let r := Ideal.quotientMap (I.map (algebraMap A S)) (algebraMap A S) Ideal.le_comap_map
  have hqr : q ∘ r = e := by
    funext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    funext i
    rw [Function.comp_apply, he, show r (Ideal.Quotient.mk I x) = Ideal.Quotient.mk _ (algebraMap A S x) from rfl]
    dsimp only [q]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, productQuotient_mk]
    rfl
  have hr : Function.Bijective r :=
    ⟨fun x y h => (hqr ▸ e.injective : Function.Injective (q ∘ r)) (congrArg q h),
      fun y => by
        obtain ⟨x, hx⟩ := (hqr ▸ e.surjective : Function.Surjective (q ∘ r)) (q y)
        exact ⟨x, q.injective hx⟩⟩
  have hu := (IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective.{0,0,0}
    A S I (inferInstance : Module.Flat A S)).mpr hr M hM
  let E := (TensorProduct.comm A M S).trans (TensorProduct.piLeft A M B)
  have hE : (fun m : M => fun i => (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M m) =
      E ∘ ((TensorProduct.mk A M S).flip 1) := by
    funext m i
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
    simp only [Function.comp_apply, E, LinearEquiv.trans_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.comm_tmul, TensorProduct.piLeft,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      LinearEquiv.piCongrRight_apply]
    rfl
  rw [hE]
  exact E.bijective.comp hu

end CRTUnit


section DerivedCRTUnit
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence

variable {A : Type} [CommRing A] {J : Type} [Fintype J]
variable {B : J → Type} [∀ i, CommRing (B i)]

local instance crtDerivedProducts : HasProductsOfShape J (DerivedCategory (ModuleCat.{0} A)) :=
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

@[reducible] private def localExtension (f : ∀ i, A →+* B i) (i : J) :
    DerivedCategory (ModuleCat.{0} A) ⥤ DerivedCategory (ModuleCat.{0} A) :=
  (derivedExtensionScalarsGeneral.{0,0,0} (f i)).functor ⋙
    (ModuleCat.restrictScalars (f i)).mapDerivedCategory

private def crtDerivedUnit (f : ∀ i, A →+* B i) (K : DerivedCategory (ModuleCat.{0} A)) :
    K ⟶ ∏ᶜ (fun i => (localExtension f i).obj K) :=
  Pi.lift fun i => (derivedExtensionScalarsGeneral.{0,0,0} (f i)).adjunction.unit.app K

private theorem crtDerivedUnit_π (f : ∀ i, A →+* B i) (K : DerivedCategory (ModuleCat.{0} A)) (i : J) :
    crtDerivedUnit f K ≫ Pi.π (fun i => (localExtension f i).obj K) i =
      (derivedExtensionScalarsGeneral.{0,0,0} (f i)).adjunction.unit.app K :=
  Pi.lift_comp_π _ _

private theorem crtModuleUnit_iso (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat)
    (M : ModuleCat.{0} A) (hM : IsIPowerTorsion A M (Ideal.span {a})) :
    IsIso (Pi.lift (fun i => (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M)) := by
  let N (i : J) := (ModuleCat.extendScalars (f i) ⋙ ModuleCat.restrictScalars (f i)).obj M
  let u : M ⟶ ∏ᶜ N := Pi.lift fun i => (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M
  let g := ModuleCat.ofHom (LinearMap.pi fun i => ((ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M).hom)
  have hg : Function.Bijective g := crt_unit_bijective f a e he hf M hM
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr hg
  have h : u = g ≫ (ModuleCat.piIsoPi N).inv := by
    apply Pi.hom_ext
    intro i
    simp only [u, Pi.lift_comp_π, Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
    rfl
  rw [show Pi.lift (fun i => (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app M) = u from rfl, h]
  infer_instance

private theorem crtDerivedUnit_iso (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat)
    (K : DerivedCategory (ModuleCat.{0} A))
    (hK : ∀ n, IsIPowerTorsion A ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) n).obj K)
      (Ideal.span {a})) :
    IsIso (crtDerivedUnit f K) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) n
  let D (i : J) := derivedExtensionScalarsGeneral.{0,0,0} (f i)
  let R (i : J) := ModuleCat.restrictScalars (f i)
  let X (i : J) := (localExtension f i).obj K
  let N (i : J) := (ModuleCat.extendScalars (f i) ⋙ R i).obj (H.obj K)
  let E (i : J) : H.obj (X i) ≅ N i :=
    ((R i).mapDerivedCategoryHomologyIso n).app ((D i).functor.obj K) ≪≫
      (R i).mapIso ((flatDerivedHomologyIso (f i) (hf i) n).app K)
  have hproj (i : J) :
      H.map ((D i).adjunction.unit.app K) ≫ (E i).hom =
        (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app (H.obj K) := by
    dsimp only [E, Iso.trans_hom, Functor.mapIso_hom]
    exact homology_derivedUnit_comp_flatDerivedHomologyIso_hom (f i) (hf i) n K
  have hpc : IsIso (piComparison H X) :=
    Stacks.DerivedProducts.isIso_piComparison_homologyFunctor X n
  have hEq : H.map (crtDerivedUnit f K) ≫ piComparison H X ≫ (Pi.mapIso E).hom =
      Pi.lift (fun i => (ModuleCat.extendRestrictScalarsAdj (f i)).unit.app (H.obj K)) := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, Pi.mapIso_hom_π, piComparison_comp_π_assoc,
      ← H.map_comp_assoc, Pi.lift_comp_π]
    rw [show crtDerivedUnit f K ≫ Pi.π X i = (D i).adjunction.unit.app K from crtDerivedUnit_π f K i]
    exact hproj i
  have hU := crtModuleUnit_iso f a e he hf (H.obj K) (hK n)
  have : IsIso (H.map (crtDerivedUnit f K) ≫ piComparison H X ≫ (Pi.mapIso E).hom) := hEq ▸ hU
  exact IsIso.of_isIso_comp_right _ (piComparison H X ≫ (Pi.mapIso E).hom)

end DerivedCRTUnit

open CategoryTheory CategoryTheory.Limits
open CochainComplex Masullo.ADIII
open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
open scoped TensorProduct ChangeOfRings

section Stage
variable {A B : Type} [CommRing A] [CommRing B]
variable (φ : A →+* B)
local notation "F" => (ModuleCat.extendScalars φ)
local notation "L" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ))

private theorem extend_module_scalar (t : A) (M : ModuleCat.{0} A) :
    (F).map (t • 𝟙 M) = φ t • 𝟙 ((F).obj M) := by
  let := φ.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (1 : B) ⊗ₜ[A] (t • m) = φ t • ((1 : B) ⊗ₜ[A] m)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rfl

private theorem extend_scalar (K : CochainComplex (ModuleCat.{0} A) ℤ) (t : A) :
    (L).map (t • 𝟙 K) = φ t • 𝟙 ((L).obj K) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact extend_module_scalar φ t (K.X n)

private theorem extend_scalar_pow (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (t : A) (n : ℕ) : (L).map (t ^ n • 𝟙 K) = (φ t) ^ n • 𝟙 ((L).obj K) := by
  rw [extend_scalar, map_pow]

-- Naturality of the cone comparison used also in EtaleRealization.
private theorem map_cone_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {K : CochainComplex C ℤ} (s t x y : K ⟶ K)
    (w : s ≫ y = x ≫ t)
    (v : (G.mapHomologicalComplex (.up ℤ)).map s ≫ (G.mapHomologicalComplex (.up ℤ)).map y =
      (G.mapHomologicalComplex (.up ℤ)).map x ≫ (G.mapHomologicalComplex (.up ℤ)).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private def stageIso (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    derivedElemStage (φ t) ((L).obj K) n ≅ (L).obj (derivedElemStage t K n) :=
  eqToIso (congrArg (fun f : (L).obj K ⟶ (L).obj K => mappingCone f)
    (extend_scalar_pow φ K t (n + 1)).symm) ≪≫
    (mappingCone.mapHomologicalComplexIso (t ^ (n + 1) • 𝟙 K) F).symm

private theorem cone_transport {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} {s t x y s' t' x' y' : K ⟶ K}
    (w : s ≫ y = x ≫ t) (w' : s' ≫ y' = x' ≫ t')
    (hs : s = s') (ht : t = t') (hx : x = x') (hy : y = y') :
    mappingCone.map s t x y w ≫ eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) ht) =
      eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) hs) ≫ mappingCone.map s' t' x' y' w' := by
  subst s' t' x' y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem stageIso_natural (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    derivedElemStep (φ t) ((L).obj K) n ≫ (stageIso φ t K n).hom =
      (stageIso φ t K (n + 1)).hom ≫ (L).map (derivedElemStep t K n) := by
  rw [derivedElemStep_def, derivedElemStep_def]
  have w : (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
    simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1)]
  have v := congrArg (L).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  simp only [stageIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, derivedElemStage]
  rw [← Category.assoc, cone_transport _ v (extend_scalar_pow φ K t (n + 2)).symm
      (extend_scalar_pow φ K t (n + 1)).symm (extend_scalar φ K t).symm ((L).map_id K).symm,
      Category.assoc, map_cone_square F _ _ _ _ w v, Category.assoc]


private def flatExtensionIso (hφ : φ.Flat) :
    DerivedCategory.Q ⋙ (derivedExtensionScalarsGeneral.{0,0,0} φ).functor ≅
      (L) ⋙ DerivedCategory.Q := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  exact Functor.isoWhiskerLeft _ (flatDerivedExtensionScalarsIso φ hφ) ≪≫
    (F).mapDerivedCategoryFactors

private def extensionStageIso (hφ : φ.Flat)
    (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (derivedExtensionScalarsGeneral.{0,0,0} φ).functor.obj
      (DerivedCategory.Q.obj (derivedElemStage a K n)) ≅
        DerivedCategory.Q.obj (derivedElemStage (φ a) ((L).obj K) n) :=
  (flatExtensionIso φ hφ).app (derivedElemStage a K n) ≪≫
    DerivedCategory.Q.mapIso (stageIso φ a K n).symm

private theorem extensionStageIso_natural (hφ : φ.Flat)
    (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (derivedExtensionScalarsGeneral.{0,0,0} φ).functor.map
        (DerivedCategory.Q.map (derivedElemStep a K n)) ≫ (extensionStageIso φ hφ a K n).hom =
      (extensionStageIso φ hφ a K (n+1)).hom ≫
        DerivedCategory.Q.map (derivedElemStep (φ a) ((L).obj K) n) := by
  have h := (flatExtensionIso φ hφ).hom.naturality (derivedElemStep a K n)
  change (derivedExtensionScalarsGeneral.{0,0,0} φ).functor.map
        (DerivedCategory.Q.map (derivedElemStep a K n)) ≫
      ((flatExtensionIso φ hφ).app (derivedElemStage a K n)).hom =
    ((flatExtensionIso φ hφ).app (derivedElemStage a K (n+1))).hom ≫
      DerivedCategory.Q.map ((L).map (derivedElemStep a K n)) at h
  have hs : (L).map (derivedElemStep a K n) ≫ (stageIso φ a K n).inv =
      (stageIso φ a K (n+1)).inv ≫ derivedElemStep (φ a) ((L).obj K) n := by
    rw [Iso.comp_inv_eq, Category.assoc, stageIso_natural φ a K n, Iso.inv_hom_id_assoc]
  simp only [extensionStageIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, Category.assoc]

end Stage


section CRTCompletion

attribute [local instance] derivedHomologyFunctorLinear
variable {A : Type} [CommRing A] {J : Type} [Fintype J]
variable {B : J → Type} [∀ i, CommRing (B i)]

local instance crtCompletionProducts : HasProductsOfShape J (DerivedCategory (ModuleCat.{0} A)) :=
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem stage_torsion (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) (p : ℤ) :
    IsIPowerTorsion A
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) p).obj
        (DerivedCategory.Q.obj (derivedElemStage a K n))) (Ideal.span {a}) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) p
  let L := DerivedCategory.Q.obj (derivedElemStage a K n)
  have h := congrArg H.map (scalar_cone_smul_zero a K n)
  rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  intro x
  refine ⟨(n + 1) + (n + 1), by omega, fun r hr => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
  obtain ⟨s, rfl⟩ := hr
  have h' : a ^ ((n + 1) + (n + 1)) • x = 0 :=
    congrArg (fun u : H.obj L ⟶ H.obj L => u.hom x) h
  rw [mul_comm, mul_smul, h', smul_zero]

@[reducible] private def crtStage (f : ∀ i, A →+* B i) (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : J) (n : ℕ) :
    DerivedCategory (ModuleCat.{0} A) :=
  ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).obj (DerivedCategory.Q.obj (derivedElemStage (f i a) (((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n))

private def crtStep (f : ∀ i, A →+* B i) (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : J) (n : ℕ) :
    crtStage f a K i (n + 1) ⟶ crtStage f a K i n :=
  ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).map (DerivedCategory.Q.map (derivedElemStep (f i a) (((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n))

private def crtStageIso (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    DerivedCategory.Q.obj (derivedElemStage a K n) ≅ ∏ᶜ (fun i => crtStage f a K i n) := by
  let u := crtDerivedUnit f (DerivedCategory.Q.obj (derivedElemStage a K n))
  have : IsIso u := crtDerivedUnit_iso f a e he hf _ (stage_torsion a K n)
  exact asIso u ≪≫ Pi.mapIso fun i =>
    ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).mapIso (extensionStageIso (f i) (hf i) a K n)

private theorem crtStageIso_π (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) (i : J) :
    (crtStageIso f a e he hf K n).hom ≫ Pi.π (fun i => crtStage f a K i n) i =
      (derivedExtensionScalarsGeneral.{0,0,0} (f i)).adjunction.unit.app
        (DerivedCategory.Q.obj (derivedElemStage a K n)) ≫
      ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).map (extensionStageIso (f i) (hf i) a K n).hom := by
  simp only [crtStageIso, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [Pi.mapIso_hom_π, ← Category.assoc, crtDerivedUnit_π, Functor.mapIso_hom]

private theorem crtStageIso_natural (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    DerivedCategory.Q.map (derivedElemStep a K n) ≫ (crtStageIso f a e he hf K n).hom =
      (crtStageIso f a e he hf K (n+1)).hom ≫ Limits.Pi.map (fun i => crtStep f a K i n) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, crtStageIso_π, Category.assoc, Limits.Pi.map_π,
    ← Category.assoc (crtStageIso f a e he hf K (n+1)).hom
      (Pi.π (fun j => crtStage f a K j (n+1)) i) (crtStep f a K i n), crtStageIso_π]
  dsimp only [crtStep]
  let D := derivedExtensionScalarsGeneral.{0,0,0} (f i)
  have h := D.adjunction.unit.naturality (DerivedCategory.Q.map (derivedElemStep a K n))
  change DerivedCategory.Q.map (derivedElemStep a K n) ≫ D.adjunction.unit.app
      (DerivedCategory.Q.obj (derivedElemStage a K n)) =
    D.adjunction.unit.app (DerivedCategory.Q.obj (derivedElemStage a K (n+1))) ≫
      ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).map
        (D.functor.map (DerivedCategory.Q.map (derivedElemStep a K n))) at h
  dsimp only [D] at h
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, extensionStageIso_natural,
    Functor.map_comp, ← Category.assoc]

private theorem local_elem_milnor (f : ∀ i, A →+* B i) (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : J) :
    IsMilnorFiber (crtStage f a K i) (crtStep f a K i)
      (((ModuleCat.restrictScalars (f i)).mapDerivedCategory).obj (DerivedCategory.Q.obj (derivedElemCompletion (f i a) (((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))) := by
  have : ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).IsRightAdjoint := (derivedExtensionScalarsGeneral.{0,0,0} (f i)).adjunction.isRightAdjoint
  exact fiber_map ((ModuleCat.restrictScalars (f i)).mapDerivedCategory) _ _ _ (elem_milnor (f i a) (((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))

private theorem elementary_product (f : ∀ i, A →+* B i) (a : A)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
      ∏ᶜ (fun i => ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).obj
        (DerivedCategory.Q.obj (derivedElemCompletion (f i a) (((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))))) := by
  have h₁ := fiber_of_stageIso (crtStageIso f a e he hf K) (crtStageIso_natural f a e he hf K)
    (elem_milnor a K)
  have h₂ := fiber_product (crtStage f a K) (crtStep f a K) _
    (local_elem_milnor f a K)
  exact fiber_ext h₁ h₂

/-- The CRT comparison for the derived completion of a complex already complete along
a second scalar. The local factors are computed after flat base change, using any generator
of the extended principal ideal. -/
theorem completion_product (f : ∀ i, A →+* B i) (a b : A) (a' : ∀ i, B i)
    (e : (A ⧸ Ideal.span {a}) ≃+* ∀ i, B i ⧸ Ideal.span {f i a})
    (he : ∀ x i, e (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk _ (f i x))
    (hf : ∀ i, (f i).Flat) (ha : ∀ i, Ideal.span {f i a} = Ideal.span {a' i})
    (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hK : IsDerivedCompleteAt (DerivedCategory.Q.obj K) b) :
    ∃ L : ∀ i, CochainComplex (ModuleCat.{0} (B i)) ℤ,
      (∀ i, Nonempty ((derivedBaseChangeFunctor (f i)).obj (DerivedCategory.Q.obj K) ≅
        DerivedCategory.Q.obj (L i))) ∧
      Nonempty (DerivedCategory.Q.obj (derivedElemCompletion a K) ≅
        ∏ᶜ (fun i => ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).obj
          (DerivedCategory.Q.obj (derivedPairCompletion (a' i) (f i b) (L i))))) := by
  obtain ⟨e₀⟩ := elementary_product f a e he hf K
  let L (i : J) := ((ModuleCat.extendScalars (f i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let V (i : J) := ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).obj (DerivedCategory.Q.obj (derivedElemCompletion (f i a) (L i)))
  have h₀ : IsDerivedCompleteAt (∏ᶜ V) b :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e₀ b).mp
      (elem_preserves_complete a b K hK)
  have h₁ (i : J) : IsDerivedCompleteAt
      (DerivedCategory.Q.obj (derivedElemCompletion (f i a) (L i))) (f i b) :=
    (isIso_oneSubSmulShift_derived_restrictScalars_iff A (B i) (f i)
      (DerivedCategory.Q.obj (derivedElemCompletion (f i a) (L i))) b).mp
      (complete_product_factor V b h₀ i)
  let ei (i : J) := Classical.choice (elem_pair_iso_of_complete (f i a) (a' i) (f i b) (L i) (ha i) (h₁ i))
  refine ⟨L, fun i => ⟨(flatExtensionIso (f i) (hf i)).app K⟩, ⟨?_⟩⟩
  exact e₀ ≪≫ Pi.mapIso fun i => ((ModuleCat.restrictScalars (f i)).mapDerivedCategory).mapIso (ei i)

end CRTCompletion

section CompleteStages
variable {A : Type} [CommRing A]

/-- Derived completeness of every finite reduction passes to the elementary Milnor completion. -/
theorem elem_complete_of_stages (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (h : ∀ n, IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemStage a K n)) b) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemCompletion a K)) b := by
  rw [← milnor_elem_eq]
  exact milnor_preserves_complete _ _ h

end CompleteStages

end Masullo.ADIII.PrimeCompletionAlgebra
