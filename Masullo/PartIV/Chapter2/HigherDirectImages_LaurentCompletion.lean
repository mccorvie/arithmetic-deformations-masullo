module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsCompGeneral
public import StacksFrontier.Homology.DerivedComplete
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Masullo.PartIV.Chapter2.HigherDirectImages_LaurentCompletion_Imports

/-! Complete III.4.4.2.2 and IV.2.5.3.2. Universal properties for the
specified completion units, and their effect on global classes. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Laurent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CountableMilnorTower CochainComplex Masullo.ADIII
open CochainComplex.DerivedExtensionScalars StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
local notation "bc" => derivedBaseChangeFunctor

section
variable {A : Type} [CommRing A]

/-- Mapping property of a specified arrow into the derived complete subcategory. -/
public structure Completes (I : Ideal A) {X Y : DerivedCategory (ModuleCat.{0} A)}
    (u : X ⟶ Y) : Prop where
  complete : IsDerivedComplete I Y
  universal (N : DerivedCategory (ModuleCat.{0} A)) : IsDerivedComplete I N →
    Function.Bijective fun k : Y ⟶ N => u ≫ k

-- Adapt the weighted tower argument of EtaleRealization_PrimeAlgebra,
-- keeping the components of the tower inclusions for the augmentation.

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
    IsIso (b • 𝟙 (Q.obj ((countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence (fun n => b • d n))))) := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
    (Functor.ofOpSequence (fun n => b • d n))
  let P := ∏ᶜ fun n => Q.obj (X n)
  let s : P ⟶ P := Pi.lift fun n => Pi.π (fun n => Q.obj (X n)) (n + 1) ≫ Q.map (d n)
  have he : milnorMap (fun n => Q.obj (X n)) (fun n => Q.map (b • d n)) = 𝟙 P - b • s := by
    apply Pi.hom_ext
    intro n
    simp only [milnorMap, Pi.lift_comp_π, Preadditive.sub_comp, Linear.smul_comp,
      Functor.Linear.map_smul, Linear.comp_smul, s]
    rw [Category.id_comp]
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  change Triangle.mk _ (milnorMap (fun n => Q.obj (X n)) (fun n => Q.map (b • d n))) δ ∈ distTriang (DerivedCategory (ModuleCat.{0} A)) at hδ
  rw [he] at hδ
  exact weighted_fiber_invertible _ δ b s hδ

private theorem vanishes {X Y : DerivedCategory (ModuleCat.{0} A)} {b : A}
    (h : IsDerivedCompleteAt Y b) [IsIso (b • 𝟙 X)] (u : X ⟶ Y) : u = 0 := by
  apply DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective h _ u
  refine ⟨fun _ _ e => (cancel_epi _).mp e, fun f => ⟨inv (b • 𝟙 X) ≫ f, ?_⟩⟩
  exact IsIso.hom_inv_id_assoc _ _

private theorem precomp_of_invertible_third (T : Triangle (DerivedCategory (ModuleCat.{0} A))) (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{0} A)))
    (b : A) (hb : IsIso (b • 𝟙 T.obj₃)) (N : (DerivedCategory (ModuleCat.{0} A))) (hN : IsDerivedCompleteAt N b) :
    Function.Bijective (fun f : T.obj₂ ⟶ N => T.mor₁ ≫ f) := by
  let := hb
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨j, hj⟩ := T.yoneda_exact₂ hT (f - g) (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr h)
    rw [hj, vanishes hN j, comp_zero]
  · have : IsIso (b • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)) := by
      let F := CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (-1 : ℤ)
      have e : F.map (b • 𝟙 T.obj₃) = b • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧) := by
        rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
      rw [← e]
      infer_instance
    let T' := T.invRotate
    have : IsIso (b • 𝟙 T'.obj₁) := inferInstanceAs (IsIso (b • 𝟙 (T.obj₃⟦(-1 : ℤ)⟧)))
    obtain ⟨j, hj⟩ := T'.yoneda_exact₂ (inv_rot_of_distTriang _ hT) f
      (vanishes hN (T'.mor₁ ≫ f))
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
      (ShortComplex.mk i p w).ShortExact ∧ (∀ n : ℕ, i.app (op n) = mappingCone.inr (u n)) := by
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
  exact ⟨i, p, S.zero, hS, fun _ => rfl⟩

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
    ∃ i : Functor.ofOpSequence dy ⟶ Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz,
      (∀ n : ℕ, i.app (op n) = mappingCone.inr (u n)) ∧
      ∀ N : DerivedCategory (ModuleCat.{0} A), IsDerivedCompleteAt N b →
        precompBijective (Q.map (countableMilnorFunctor.map i)) N := by
  obtain ⟨i, p, w, hS, hi⟩ := milnor_tower_cone_shortExact dx dy b u hu dz hdz
  have hb := weighted_milnor_invertible (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧') b
  exact ⟨i, hi,
    fun N hN => milnor_shortExact_precomp i p w hS b hb N hN⟩
-- The scalar-cone argument of DeformedDeRham shows the square of the defining scalar acts by zero.
private theorem scalar_cone_smul_zero (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) (n : ℕ) :
    (a ^ ((n + 1) + (n + 1))) • 𝟙 (DerivedCategory.Q.obj (derivedElemStage a K n)) = 0 := by
  let b := a ^ (n + 1)
  let T := Q.mapTriangle.obj (mappingCone.triangle (b • 𝟙 K))
  have hT := DerivedCategory.mappingCone_triangle_distinguished (b • 𝟙 K)
  have h₁ : T.mor₁ = b • 𝟙 T.obj₁ := by
    change Q.map (b • 𝟙 K) = b • 𝟙 _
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
    (hK : IsDerivedCompleteAt (Q.obj K) b) (hL : IsDerivedCompleteAt (Q.obj L) b) :
    IsDerivedCompleteAt (Q.obj (mappingCone f)) b := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  exact isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hT))
    (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)) _ b hK)
    (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)) _ b hL)

private theorem milnor_preserves_complete {X : ℕ → (CochainComplex (ModuleCat.{0} A) ℤ)} (d : ∀ n, X (n+1) ⟶ X n)
    (b : A) (h : ∀ n, IsDerivedCompleteAt (Q.obj (X n)) b) :
    IsDerivedCompleteAt (Q.obj ((countableMilnorFunctor (A := A)).obj (Functor.ofOpSequence d))) b := by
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
private theorem elem_complete (a : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    IsDerivedCompleteAt (Q.obj (derivedElemCompletion a K)) a := by
  rw [← milnor_elem_eq]
  exact milnor_preserves_complete _ _ (scalar_cone_complete a K)

private theorem pair_complete (a b : A) (K : (CochainComplex (ModuleCat.{0} A) ℤ)) :
    IsDerivedCompleteAt (Q.obj (derivedPairCompletion a b K)) a ∧
      IsDerivedCompleteAt (Q.obj (derivedPairCompletion a b K)) b := by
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

private theorem compare_units {P L R : DerivedCategory (ModuleCat.{0} A)}
    (f : P ⟶ L) (g : P ⟶ R)
    (hfL : precompBijective f L) (hfR : precompBijective f R)
    (hgL : precompBijective g L) (hgR : precompBijective g R) :
    ∃ e : L ≅ R, f ≫ e.hom = g := by
  obtain ⟨u, hu⟩ := hfR.surjective g
  obtain ⟨v, hv⟩ := hgL.surjective f
  change f ≫ u = g at hu
  change g ≫ v = f at hv
  refine ⟨⟨u, v, hfL.injective ?_, hgR.injective ?_⟩, hu⟩
  · rw [← Category.assoc, hu, hv, Category.comp_id]
  · rw [← Category.assoc, hv, hu, Category.comp_id]

-- Identify the literal Milnor lift, including its zero null-homotopy.
private theorem universal_lift (K : CochainComplex (ModuleCat.{0} A) ℤ)
    {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ} (d : ∀ n, X (n+1) ⟶ X n)
    (m : (∏ᶜ X) ⟶ (∏ᶜ X)) (hm : ∀ n, m ≫ Pi.π X n = Pi.π X n - Pi.π X (n+1) ≫ d n)
    (u : ∀ n, K ⟶ X n)
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (Pi.lift u ≫ m) = 0)
    (i : (Functor.const ℕᵒᵖ).obj K ⟶ Functor.ofOpSequence d) (hi : ∀ n, i.app (op n) = u n)
    (N : DerivedCategory (ModuleCat.{0} A))
    (hN : precompBijective (Q.map (countableMilnorFunctor.map i)) N) :
    precompBijective (Q.map (mappingCocone.lift m (Pi.lift u) 0 h)) N := by
  have hd : m = oneMinusShift (Functor.ofOpSequence d) := by
    apply Pi.hom_ext
    intro n
    refine (hm n).trans ?_
    simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
      (oneMinusShift_π (Functor.ofOpSequence d) n).symm
  subst m
  have e : (fun n ↦ i.app (op n)) = u := funext hi
  subst u
  let B := TowerAugmentation.ofCone (⟨K, i⟩ : Cone (Functor.ofOpSequence d))
  let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hc : QuasiIso C.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have hic : IsIso (Q.map C.augmentationMap) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hc
  have he : B.augmentationMap = C.augmentationMap ≫ countableMilnorFunctor.map i :=
    (Category.id_comp _).symm.trans (C.augmentationMap_naturality B (𝟙 K) i (fun _ => rfl))
  change precompBijective (Q.map B.augmentationMap) N
  erw [he, Q.map_comp]
  exact precomp_comp _ _ N (@precomp_iso _ _ _ _ _ hic _) hN

private theorem first_cone (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    ∃ i : (Functor.const ℕᵒᵖ).obj K ⟶ Functor.ofOpSequence (derivedElemStep a K),
      (∀ n : ℕ, i.app (op n) = mappingCone.inr (a ^ (n+1) • 𝟙 K)) ∧
      ∀ N : DerivedCategory (ModuleCat.{0} A), IsDerivedCompleteAt N a →
        precompBijective (Q.map (countableMilnorFunctor.map i)) N := by
  let F := Functor.ofOpSequence (X := fun _ : ℕ => K) (fun _ => 𝟙 K)
  let u (n : ℕ) : K ⟶ K := a ^ (n + 1) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Category.comp_id, Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
  obtain ⟨i, hi, qi⟩ := milnor_tower_cone_precomp (X := fun _ => K) (Y := fun _ => K)
    (fun _ => 𝟙 K) (fun _ => 𝟙 K) a u hu (derivedElemStep a K) (derivedElemStep_def a K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]; rfl)
  have qz := map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  have : IsIso (Q.map (countableMilnorFunctor.map z)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr qz
  refine ⟨z ≫ i, fun n => (Category.id_comp _).trans (hi n), fun N hN => ?_⟩
  erw [countableMilnorFunctor.map_comp, Q.map_comp]
  exact precomp_comp _ _ N (precomp_iso _ _) (qi N hN)

private theorem complete_span (s : Set A) (M : DerivedCategory (ModuleCat.{0} A))
    (h : ∀ a ∈ s, IsDerivedCompleteAt M a) : IsDerivedComplete (Ideal.span s) M := by
  obtain ⟨I, _, e⟩ := exists_isRadical_ideal_isDerivedCompleteAt A M
  have hs : Ideal.span s ≤ I := Ideal.span_le.mpr (fun a ha => (e a).mpr (h a ha))
  exact fun a ha => (e a).mp (hs ha)

private theorem pair_universal (a b : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Completes (Ideal.span {a,b}) (Q.map (derivedPairCompletionMap a b K)) := by
  constructor
  · apply complete_span
    simpa only [Set.forall_mem_insert, Set.forall_mem_singleton] using pair_complete a b K
  intro N hN
  let X := derivedElemStage a K
  let d := derivedElemStep a K
  let u (n : ℕ) : X n ⟶ X n := b ^ (n + 1) • 𝟙 (X n)
  have hu (n : ℕ) : u (n + 1) ≫ d n = (b • d n) ≫ u n := by
    simp only [u, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, pow_succ]
    rw [Category.comp_id]
  obtain ⟨i, hi, qi⟩ := milnor_tower_cone_precomp d d b u hu
    (derivedPairStep a b K) (derivedPairStep_def a b K)
  obtain ⟨j, hj, qj⟩ := first_cone a K
  obtain ⟨h, he⟩ := derivedPairCompletionMap_lift a b K
  rw [he]
  apply universal_lift K (derivedPairStep a b K) _ (derivedPairOneMinusShift_π a b K) _ h (j ≫ i)
    (fun n => congrArg₂ (· ≫ ·) (hj n) (hi n))
  erw [countableMilnorFunctor.map_comp, Q.map_comp]
  exact precomp_comp _ _ N (qj N (hN a (Ideal.subset_span (by simp))))
    (qi N (hN b (Ideal.subset_span (by simp))))

private theorem elem_universal (a : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Completes (Ideal.span {a}) (Q.map (derivedElemCompletionMap a K)) := by
  constructor
  · apply complete_span
    simpa only [Set.forall_mem_singleton] using elem_complete a K
  intro N hN
  obtain ⟨i, hi, qi⟩ := first_cone a K
  obtain ⟨h, he⟩ := derivedElemCompletionMap_lift a K
  rw [he]
  exact universal_lift K (derivedElemStep a K) _ (derivedElemOneMinusShift_π a K) _ h i hi N
    (qi N (hN a (Ideal.mem_span_singleton_self _)))

end

section
variable {A B : Type} [CommRing A] [CommRing B]
variable {I : Ideal A} {J : Ideal B}

/-- Precomposing a completion unit by an isomorphism of the source. -/
public theorem before_iso {X Y Z : DerivedCategory (ModuleCat.{0} A)}
    (e : X ≅ Y) {f : Y ⟶ Z} (h : Completes I f) : Completes I (e.hom ≫ f) :=
  ⟨h.complete, fun N hN => precomp_comp _ _ N (precomp_iso _ _) (h.universal N hN)⟩

/-- Uniqueness of the completion with its unit. -/
public theorem Completes.compare {X Y Z : DerivedCategory (ModuleCat.{0} A)}
    {f : X ⟶ Y} {g : X ⟶ Z} (hf : Completes I f) (hg : Completes I g) :
    ∃ e : Y ≅ Z, f ≫ e.hom = g :=
  compare_units f g (hf.universal _ hf.complete) (hf.universal _ hg.complete)
    (hg.universal _ hf.complete) (hg.universal _ hg.complete)

/-- The unit from a derived object to the specified two-parameter model. -/
public theorem pair_arrow (a b : A) (K : DerivedCategory (ModuleCat.{0} A)) :
    Completes (Ideal.span {a,b}) ((Q.objObjPreimageIso K).inv ≫
      Q.map (derivedPairCompletionMap a b _)) :=
  before_iso (Q.objObjPreimageIso K).symm (pair_universal a b _)

/-- The unit from a derived object to the specified principal model. -/
public theorem elem_arrow (a : A) (K : DerivedCategory (ModuleCat.{0} A)) :
    Completes (Ideal.span {a}) ((Q.objObjPreimageIso K).inv ≫
      Q.map (derivedElemCompletionMap a _)) :=
  before_iso (Q.objObjPreimageIso K).symm (elem_universal a _)

/-- Transport the target of a completion. -/
public theorem Completes.after {X Y Z : DerivedCategory (ModuleCat.{0} A)}
    {f : X ⟶ Y} (hf : Completes I f) (e : Y ≅ Z) : Completes I (f ≫ e.hom) := by
  refine ⟨?_, fun N hN => precomp_comp _ _ N (hf.universal N hN) (precomp_iso _ _)⟩
  intro a ha
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e a).mp (hf.complete a ha)

-- Extending an arrow already universal into complete objects does not
-- change the next completion when the parameters become topologically nilpotent.
private theorem extend_unit (u : A →+* B) (h : I.map u ≤ J.radical)
    {X Y : DerivedCategory (ModuleCat.{0} A)} {Z : DerivedCategory (ModuleCat.{0} B)}
    {f : X ⟶ Y} (hf : Completes I f)
    {g : (bc u).obj Y ⟶ Z} (hg : Completes J g) :
    Completes J ((bc u).map f ≫ g) := by
  refine ⟨hg.complete, fun N hN => precomp_comp _ _ N ?_ (hg.universal N hN)⟩
  let R := (ModuleCat.restrictScalars u).mapDerivedCategory
  have hR : IsDerivedComplete I (R.obj N) := by
    apply (isDerivedComplete_restrictScalars_iff A B u I N).mpr
    obtain ⟨L, hL, e⟩ := exists_isRadical_ideal_isDerivedCompleteAt B N
    have hl : J ≤ L := fun a ha => (e a).mpr (hN _ ha)
    intro a ha
    exact (e a).mp (hL.radical_le_iff.mpr hl (h ha))
  let adj : bc u ⊣ R := (derivedExtensionScalarsGeneral.{0,0,0} u).adjunction
  have he : (fun k => (bc u).map f ≫ k) =
      (adj.homEquiv X N).symm ∘ (fun k => f ≫ k) ∘ (adj.homEquiv Y N) := by
    funext k
    exact (adj.homEquiv X N).eq_symm_apply.mpr (adj.homEquiv_naturality_left f k)
  rw [precompBijective, he]
  exact (adj.homEquiv X N).symm.bijective.comp
    ((hf.universal _ hR).comp (adj.homEquiv Y N).bijective)

end
section CohomologyUnits

open CochainComplex.DerivedExtensionScalars

local notation "HC" => DerivedCategory.homologyFunctor
variable {A B : Type} [CommRing A] [CommRing B]

private theorem unit_map (p : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {L L' : DerivedCategory (ModuleCat.{0} B)}
    (a : K' ⟶ K) (m : (bc p).obj K ⟶ L) (b : L ⟶ L') (i : ℤ) (x : coh K' i) :
    cohomologyUnit p ((bc p).map a ≫ m ≫ b) i x =
      (HC (ModuleCat.{0} B) i).map b (cohomologyUnit p m i ((HC (ModuleCat.{0} A) i).map a x)) := by
  let E := ModuleCat.restrictScalars.{0} p
  let adj : bc p ⊣ E.mapDerivedCategory := (derivedExtensionScalarsGeneral.{0,0,0} p).adjunction
  let F := HC (ModuleCat.{0} A) i
  let H := HC (ModuleCat.{0} B) i
  let W := E.mapDerivedCategoryHomologyIso i
  have h : F.map (adj.homEquiv K' L' ((bc p).map a ≫ m ≫ b)) ≫ W.hom.app L' =
      F.map a ≫ (F.map (adj.homEquiv K L m) ≫ W.hom.app L) ≫ E.map (H.map b) := by
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
      F.map_comp, F.map_comp, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (fun t => F.map a ≫ F.map (adj.homEquiv K L m) ≫ t) (W.hom.naturality b)
  simp only [cohomologyUnit_eq]
  exact ConcreteCategory.congr_hom h x


private theorem unit_post (p : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {L L' : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc p).obj K ⟶ L) (b : L ⟶ L') (i : ℤ) (x : coh K i) :
    cohomologyUnit p (m ≫ b) i x =
      (HC (ModuleCat.{0} B) i).map b (cohomologyUnit p m i x) := by
  have h := unit_map p (𝟙 K) m b i x
  rw [(bc p).map_id, Category.id_comp, (HC (ModuleCat.{0} A) i).map_id] at h
  exact h

private theorem unit_pre (p : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {L : DerivedCategory (ModuleCat.{0} B)}
    (a : K' ⟶ K) (m : (bc p).obj K ⟶ L) (i : ℤ) (x : coh K' i) :
    cohomologyUnit p ((bc p).map a ≫ m) i x =
      cohomologyUnit p m i ((HC (ModuleCat.{0} A) i).map a x) := by
  have h := unit_map p a m (𝟙 L) i x
  rw [Category.comp_id, (HC (ModuleCat.{0} B) i).map_id] at h
  exact h

end CohomologyUnits
section UnitComposition

open CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars CochainComplex.KFlat
open scoped TensorProduct ChangeOfRings

local notation "HC" => DerivedCategory.homologyFunctor

private theorem restrict_homology_at_complex
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (P : CochainComplex C ℤ) (i : ℤ) :
    (HC D i).map (R.mapDerivedCategoryFactors.inv.app P) ≫
        (R.mapDerivedCategoryHomologyIso i).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctorFactors D i).hom.app
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        ((P.sc i).mapHomologyIso R).hom ≫
          R.map ((DerivedCategory.homologyFunctorFactors C i).inv.app P) := by
  have h : (R.mapDerivedCategoryHomologyIso i).hom.app (DerivedCategory.Q.obj P) =
      (HC D i).map (R.mapDerivedCategoryFactors.hom.app P) ≫
        (DerivedCategory.homologyFunctorFactors D i).hom.app
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        ((P.sc i).mapHomologyIso R).hom ≫
          R.map ((DerivedCategory.homologyFunctorFactors C i).inv.app P) := by
    simp only [Functor.mapDerivedCategoryHomologyIso, Functor.mapDerivedCategoryHomologyIsoAux,
      Localization.liftNatIso_hom, Localization.liftNatTrans_app,
      Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
      Localization.Lifting.compRight_iso]
    rfl
  rw [h, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    (HC D i).map_id, Category.id_comp]

local notation "extC[" f "]" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation "cmp[" f "]" =>
  TotalDerivedExtensionScalars.comparison (derivedExtensionScalarsGeneral f)
local notation "hQ" => DerivedCategory.homologyFunctorFactors

/-- On a representative, the comparison sends the class of a cycle to the class
of its image under the degreewise unit. -/
private theorem unit_at_cycle {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ)
    (x : P.cycles i) (y : (extC[p].obj P).cycles i)
    (hxy : (extC[p].obj P).iCycles i y =
      (ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x)) :
    cohomologyUnit p (cmp[p].app P) i ((hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)) =
      (hQ (ModuleCat.{0} B) i).inv.app (extC[p].obj P) ((extC[p].obj P).homologyπ i y) := by
  let D := derivedExtensionScalarsGeneral.{0,0,0} p
  let R := ModuleCat.restrictScalars.{0} p
  let E := extC[p].obj P
  let c : (bc p).obj (DerivedCategory.Q.obj P) ⟶ DerivedCategory.Q.obj E := D.comparison.app P
  let adj : bc p ⊣ R.mapDerivedCategory := D.adjunction
  let u := ((ModuleCat.extendRestrictScalarsAdj p).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P
  let FA := HC (ModuleCat.{0} A) i
  let V := R.mapDerivedCategoryHomologyIso i
  have ha : adj.homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj E) c =
      DerivedCategory.Q.map u ≫ R.mapDerivedCategoryFactors.inv.app E :=
    (adj.homEquiv_unit _ _ c).trans (@derivedExtensionScalarsAdjunction_unit_app
      A B _ _ p _ _ D.functor D.comparison D.isLeftDerived P)
  have hnat : FA.map (DerivedCategory.Q.map u) ≫ (hQ (ModuleCat.{0} A) i).hom.app
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E) =
      (hQ (ModuleCat.{0} A) i).hom.app P ≫ HomologicalComplex.homologyMap u i :=
    (hQ (ModuleCat.{0} A) i).hom.naturality u
  have he : FA.map (adj.homEquiv _ _ c) ≫ V.hom.app (DerivedCategory.Q.obj E) =
      (hQ (ModuleCat.{0} A) i).hom.app P ≫
        HomologicalComplex.homologyMap u i ≫ ((E.sc i).mapHomologyIso R).hom ≫
        R.map ((hQ (ModuleCat.{0} B) i).inv.app E) := by
    rw [ha, FA.map_comp, Category.assoc]
    exact (congrArg (FA.map (DerivedCategory.Q.map u) ≫ ·)
      (restrict_homology_at_complex R E i)).trans ((reassoc_of% hnat) _)
  have hc : ((E.sc i).mapCyclesIso R).hom (HomologicalComplex.cyclesMap u i x) = y := by
    apply ((ModuleCat.mono_iff_injective (E.iCycles i)).mp inferInstance)
    have h₁ := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_hom_iCycles (E.sc i) R) (HomologicalComplex.cyclesMap u i x)
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i u i) x
    exact h₁.trans (h₂.trans hxy.symm)
  have hh : ((E.sc i).mapHomologyIso R).hom
      (HomologicalComplex.homologyMap u i (P.homologyπ i x)) = E.homologyπ i y := by
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality u i) x
    have h₂ := ConcreteCategory.congr_hom (ShortComplex.homologyπ_comp_mapHomologyIso_hom
      (E.sc i) R) (HomologicalComplex.cyclesMap u i x)
    exact (congrArg ((E.sc i).mapHomologyIso R).hom h₁).trans
      (h₂.trans (congrArg (E.homologyπ i) hc))
  have hz := ConcreteCategory.congr_hom he ((hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x))
  have hπ := ConcreteCategory.congr_hom (Iso.inv_hom_id_app (hQ (ModuleCat.{0} A) i) P)
    (P.homologyπ i x)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hz hπ
  let m : coh (DerivedCategory.Q.obj P) i := (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)
  exact (congrArg (fun f => f m) (cohomologyUnit_eq p c i)).trans <|
    hz.trans ((congrArg (fun z => (hQ (ModuleCat.{0} B) i).inv.app E
      (((E.sc i).mapHomologyIso R).hom (HomologicalComplex.homologyMap u i z))) hπ).trans
        (congrArg ((hQ (ModuleCat.{0} B) i).inv.app E) hh))

private theorem exists_extended_cycle {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ) (x : P.cycles i) :
    ∃ y : (extC[p].obj P).cycles i,
      (extC[p].obj P).iCycles i y =
        (ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x) := by
  let R := ModuleCat.restrictScalars.{0} p
  let E := extC[p].obj P
  let u := ((ModuleCat.extendRestrictScalarsAdj p).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P
  let z := HomologicalComplex.cyclesMap u i x
  refine ⟨((E.sc i).mapCyclesIso R).hom z, ?_⟩
  exact (ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (E.sc i) R) z).trans
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i u i) x)

private theorem unit_comp_at_complex {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (p : A →+* B) (q : B →+* D) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hP : P.KFlat) (i : ℤ) (m : coh (DerivedCategory.Q.obj P) i) :
    cohomologyUnit q ((derivedExtensionScalarsCompIsoGeneral p q).hom.app (DerivedCategory.Q.obj P))
        i (cohomologyUnit p (𝟙 ((bc p).obj (DerivedCategory.Q.obj P))) i m) =
      cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj (DerivedCategory.Q.obj P))) i m := by
  let J := DerivedCategory.Q.obj P
  let E := extC[p].obj P
  let L := extC[q].obj E
  let M := extC[q.comp p].obj P
  let v := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp p q).symm
    (ComplexShape.up ℤ)).hom.app P
  let d : (bc q).obj ((bc p).obj J) ⟶ (bc (q.comp p)).obj J :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.app J
  let HD := HC (ModuleCat.{0} D) i
  let HB := HC (ModuleCat.{0} B) i
  let cp : (bc p).obj J ⟶ DerivedCategory.Q.obj E := cmp[p].app P
  let cq : (bc q).obj (DerivedCategory.Q.obj E) ⟶ DerivedCategory.Q.obj L := cmp[q].app E
  let cr : (bc (q.comp p)).obj J ⟶ DerivedCategory.Q.obj M := cmp[q.comp p].app P
  let dv : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj M := DerivedCategory.Q.map v
  have hcmp : d ≫ cr = (bc q).map cp ≫ cq ≫ dv :=
    derivedExtensionScalarsCompIsoGeneral_hom_app_comp_comparison p q P
  have : IsIso cr :=
    (derivedExtensionScalarsGeneral.{0,0,0} (q.comp p)).comparison_isIso_of_kFlat P hP
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x : P.cycles i =>
      (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)) from
    (ConcreteCategory.bijective_of_isIso ((hQ (ModuleCat.{0} A) i).inv.app P)).surjective.comp
      ((ModuleCat.epi_iff_surjective (P.homologyπ i)).mp inferInstance)) m
  let m := (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)
  let j := cohomologyUnit p (𝟙 ((bc p).obj J)) i
  let k := cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj J)) i
  have hright : HD.map cr (k m) = cohomologyUnit (q.comp p) cr i m :=
    (unit_post (q.comp p) (𝟙 _) cr i m).symm.trans
      (congrArg (fun d => cohomologyUnit (q.comp p) d i m) (Category.id_comp cr))
  have hp : HB.map cp (j m) = cohomologyUnit p cp i m :=
    (unit_post p (𝟙 _) cp i m).symm.trans
      (congrArg (fun d => cohomologyUnit p d i m) (Category.id_comp cp))
  have hleft : HD.map cr (cohomologyUnit q d i (j m)) =
      HD.map dv (cohomologyUnit q cq i (cohomologyUnit p cp i m)) :=
    (unit_post q d cr i (j m)).symm.trans <|
      (congrArg (fun d => cohomologyUnit q d i (j m)) hcmp).trans <|
        (unit_pre q cp (cq ≫ dv) i (j m)).trans <|
          (congrArg (cohomologyUnit q (cq ≫ dv) i) hp).trans (unit_post q cq dv i _)
  refine (ConcreteCategory.bijective_of_isIso (HD.map cr)).injective
    (hleft.trans (Eq.trans ?_ hright.symm))
  obtain ⟨y, hy⟩ := exists_extended_cycle p P i x
  obtain ⟨z, hz⟩ := exists_extended_cycle q E i y
  let w := HomologicalComplex.cyclesMap v i z
  have hw : M.iCycles i w =
      (ModuleCat.extendRestrictScalarsAdj (q.comp p)).unit.app (P.X i) (P.iCycles i x) := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i v i) z).trans ?_
    have hv : v.f i = (ModuleCat.extendScalarsComp p q).inv.app (P.X i) := by rfl
    let a := (ModuleCat.extendScalarsComp p q).app (P.X i)
    have hzy : L.iCycles i z = (ModuleCat.extendRestrictScalarsAdj q).unit.app (E.X i)
        ((ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x)) :=
      hz.trans (congrArg ((ModuleCat.extendRestrictScalarsAdj q).unit.app (E.X i)) hy)
    exact (congrArg₂ (fun k t => k t) hv hzy).trans <|
      (congrArg a.inv (ModuleCat.extendScalarsComp_hom_app_one_tmul p q (P.X i)
        (P.iCycles i x))).symm.trans (ConcreteCategory.congr_hom a.hom_inv_id _)
  let my := (hQ (ModuleCat.{0} B) i).inv.app E (E.homologyπ i y)
  let mz := (hQ (ModuleCat.{0} D) i).inv.app L (L.homologyπ i z)
  let mw := (hQ (ModuleCat.{0} D) i).inv.app M (M.homologyπ i w)
  have hz' : HD.map dv mz = mw := by
    have hn := (hQ (ModuleCat.{0} D) i).inv.naturality v
    exact (ConcreteCategory.congr_hom hn (L.homologyπ i z)).symm.trans
      (congrArg ((hQ (ModuleCat.{0} D) i).inv.app M)
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality v i) z))
  have hu : cohomologyUnit p cp i m = my := unit_at_cycle p P i x y hy
  have hv : cohomologyUnit q cq i my = mz := unit_at_cycle q E i y z hz
  exact (congrArg (HD.map dv) ((congrArg (cohomologyUnit q cq i) hu).trans hv)).trans
    (hz'.trans (unit_at_cycle (q.comp p) P i x w hw).symm)

private theorem unit_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (p : A →+* B) (q : B →+* D) (r : A →+* D) (hr : q.comp p = r)
    (K : DerivedCategory (ModuleCat.{0} A)) (i : ℤ) (m : coh K i) :
    let d : (bc q).obj ((bc p).obj K) ⟶ (bc (q.comp p)).obj K :=
      (derivedExtensionScalarsCompIsoGeneral p q).hom.app K
    cohomologyUnit q (d ≫ eqToHom (congrArg (fun f => (bc f).obj K) hr)) i
        (cohomologyUnit p (𝟙 ((bc p).obj K)) i m) =
      cohomologyUnit r (𝟙 ((bc r).obj K)) i m := by
  intro d
  subst r
  rw [eqToHom_refl, Category.comp_id]
  obtain ⟨P, b, hP, _, hb, _⟩ := exists_kFlat_resolution.{0,0} (DerivedCategory.Q.objPreimage K)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hb
  let a := asIso (DerivedCategory.Q.map b) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((HC (ModuleCat.{0} A) i).map a.hom)).surjective m
  have hp := unit_map p a.hom (𝟙 ((bc p).obj K)) (𝟙 ((bc p).obj K)) i x
  have h'p := unit_post p (𝟙 ((bc p).obj (DerivedCategory.Q.obj P))) ((bc p).map a.hom) i x
  have hr := unit_map (q.comp p) a.hom
    (𝟙 ((bc (q.comp p)).obj K)) (𝟙 ((bc (q.comp p)).obj K)) i x
  have h'r := unit_post (q.comp p) (𝟙 ((bc (q.comp p)).obj (DerivedCategory.Q.obj P)))
    ((bc (q.comp p)).map a.hom) i x
  simp only [Category.comp_id, Category.id_comp, (HC (ModuleCat.{0} B) i).map_id,
    (HC (ModuleCat.{0} D) i).map_id] at hp h'p hr h'r
  have hp₀ : cohomologyUnit p ((bc p).map a.hom) i x =
      cohomologyUnit p (𝟙 ((bc p).obj K)) i ((HC (ModuleCat.{0} A) i).map a.hom x) := hp
  have hr₀ : cohomologyUnit (q.comp p) ((bc (q.comp p)).map a.hom) i x =
      cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj K)) i
        ((HC (ModuleCat.{0} A) i).map a.hom x) := hr
  rw [← hp₀, h'p, ← unit_pre, ← hr₀, h'r]
  let dP : (bc q).obj ((bc p).obj (DerivedCategory.Q.obj P)) ⟶
      (bc (q.comp p)).obj (DerivedCategory.Q.obj P) :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.app (DerivedCategory.Q.obj P)
  have hn : (bc q).map ((bc p).map a.hom) ≫ d = dP ≫ (bc (q.comp p)).map a.hom :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.naturality a.hom
  rw [hn, unit_post]
  exact congrArg ((HC (ModuleCat.{0} D) i).map ((bc (q.comp p)).map a.hom))
    (unit_comp_at_complex p q P hP i x)

end UnitComposition

section

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
local notation "HC" => DerivedCategory.homologyFunctor

/-- The cohomology map for a composite agrees with the iterated unit. -/
public theorem unit_trans (f : A →+* B) (g : B →+* C)
    {K : DerivedCategory (ModuleCat.{0} A)} {L : DerivedCategory (ModuleCat.{0} B)}
    {M : DerivedCategory (ModuleCat.{0} C)}
    (s : (bc f).obj K ⟶ L) (t : (bc g).obj L ⟶ M) (u : (bc (g.comp f)).obj K ⟶ M)
    (h : (bc g).map s ≫ t = (derivedExtensionScalarsCompIsoGeneral f g).hom.app K ≫ u)
    (i : ℤ) (m : coh K i) :
    cohomologyUnit g t i (cohomologyUnit f s i m) = cohomologyUnit (g.comp f) u i m := by
  have he := unit_comp f g (g.comp f) rfl K i m
  dsimp only at he
  erw [eqToHom_refl, Category.comp_id] at he
  have hf := unit_post f (𝟙 ((bc f).obj K)) s i m
  rw [Category.id_comp] at hf
  have hu := unit_post (g.comp f) (𝟙 ((bc (g.comp f)).obj K)) u i m
  rw [Category.id_comp] at hu
  erw [hf, ← unit_pre, h, unit_post, he, hu]
  rfl

/-- Extension along a second ring map and completion can absorb a
previous completion when its ideal maps into the radical. The comparison
sends the unit on classes to the two successive units. -/
public theorem completed_change (f : A →+* B) (g : B →+* C)
    (I : Ideal B) (J : Ideal C) (h : I.map g ≤ J.radical)
    {K : DerivedCategory (ModuleCat.{0} A)} {L : DerivedCategory (ModuleCat.{0} B)}
    {M N : DerivedCategory (ModuleCat.{0} C)}
    (s : (bc f).obj K ⟶ L) (t : (bc g).obj L ⟶ M) (u : (bc (g.comp f)).obj K ⟶ N)
    (hs : Completes I s) (ht : Completes J t) (hu : Completes J u) :
    ∃ e : N ≅ M, ∀ i (m : coh K i),
      (HC _ i).map e.hom (cohomologyUnit (g.comp f) u i m) =
        cohomologyUnit g t i (cohomologyUnit f s i m) := by
  let d := (derivedExtensionScalarsCompIsoGeneral f g).app K
  obtain ⟨e, he⟩ := (before_iso d hu).compare (extend_unit g h hs ht)
  refine ⟨e, fun i m => ?_⟩
  erw [Category.assoc] at he
  rw [← unit_post]
  exact (unit_trans f g s t _ he.symm i m).symm

/-- Transport a completed extension across an isomorphism of the source. -/
public theorem completed_transport (g : B →+* C) (J : Ideal C)
    {K L : DerivedCategory (ModuleCat.{0} B)} {M N : DerivedCategory (ModuleCat.{0} C)}
    (e : K ≅ L) (t : (bc g).obj L ⟶ M) (u : (bc g).obj K ⟶ N)
    (ht : Completes J t) (hu : Completes J u) :
    ∃ d : N ≅ M, ∀ i (m : coh K i),
      (HC _ i).map d.hom (cohomologyUnit g u i m) =
        cohomologyUnit g t i ((HC _ i).map e.hom m) := by
  obtain ⟨d, hd⟩ := hu.compare (before_iso ((bc g).mapIso e) ht)
  refine ⟨d, fun i m => ?_⟩
  change u ≫ d.hom = (bc g).map e.hom ≫ t at hd
  rw [← unit_post, hd, unit_pre]

/-- Postcomposition can equivalently be applied on cohomology. -/
public theorem unit_after (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {L M : DerivedCategory (ModuleCat.{0} B)}
    (u : (bc f).obj K ⟶ L) (v : L ⟶ M) (i : ℤ) (m : coh K i) :
    cohomologyUnit f (u ≫ v) i m = (HC _ i).map v (cohomologyUnit f u i m) :=
  unit_post f u v i m

end

end Masullo.PartIV.Shtukas.DirectImage.Laurent
