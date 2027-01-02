module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralExtend
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Change

/-!
# Comparison of the two rows presenting the twisted Frobenius relation
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
open NearbyRoof

variable {D : Type*} [Category* D] [Abelian D]
    {F G : D ⥤ CochainComplex B ℤ} [F.Additive] [G.Additive]

open NearbyTotal
open ComplexShape (embeddingUpNat)
local notation "N" => ComplexShape.up ℕ

section Pairs

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (H : C ⥤ E) [H.Additive] (x y : C)

theorem pair_isIso : IsIso (H.biprodComparison x y) := by
  let b : H.obj x ⊞ H.obj y ⟶ H.obj (x ⊞ y) := biprod.desc (H.map biprod.inl) (H.map biprod.inr)
  refine ⟨b, ?_, ?_⟩
  · unfold CategoryTheory.Functor.biprodComparison
    rw [biprod.lift_desc, ← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [b, ← H.map_comp]

private theorem pair_quasi (L : C ⥤ CochainComplex B ℤ) [L.Additive] :
    QuasiIso (L.biprodComparison x y) := by
  have := pair_isIso L x y
  infer_instance

variable {x y} in
private theorem pair_relation {z : C} (v : y ⟶ x) (w : y ⟶ z) (d : x ⟶ z) :
    H.map (biprod.lift (biprod.fst - biprod.snd ≫ v)
        (biprod.snd ≫ w - biprod.fst ≫ d) : x ⊞ y ⟶ x ⊞ z) ≫ H.biprodComparison x z =
      H.biprodComparison x y ≫ biprod.lift
        (biprod.fst - biprod.snd ≫ H.map v) (biprod.snd ≫ H.map w - biprod.fst ≫ H.map d) := by
  apply biprod.hom_ext
  · rw [assoc, Functor.biprodComparison_fst, ← H.map_comp, biprod.lift_fst, H.map_sub, H.map_comp,
      assoc, biprod.lift_fst, comp_sub, Functor.biprodComparison_fst, Functor.biprodComparison_snd_assoc]
  · rw [assoc, Functor.biprodComparison_snd, ← H.map_comp, biprod.lift_snd, H.map_sub, H.map_comp,
      H.map_comp, assoc, biprod.lift_snd, comp_sub, Functor.biprodComparison_fst_assoc,
      Functor.biprodComparison_snd_assoc]

private theorem pair_change {H₁ H₂ : C ⥤ E} (k : H₁ ⟶ H₂) :
    k.app (x ⊞ y) ≫ H₂.biprodComparison x y =
      H₁.biprodComparison x y ≫ biprod.map (k.app x) (k.app y) := by
  apply biprod.hom_ext
  · rw [assoc, Functor.biprodComparison_fst, assoc, biprod.map_fst, Functor.biprodComparison_fst_assoc,
      k.naturality]
  · rw [assoc, Functor.biprodComparison_snd, assoc, biprod.map_snd, Functor.biprodComparison_snd_assoc,
      k.naturality]

end Pairs

variable {A : Type*} [Category* A] [Abelian A]
    {P : A ⥤ D} [P.Additive]
    {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {M : A} (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
    (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
local notation "S" => Functor.mapHomologicalComplex P N
local notation "Δ" => fixedDifferential T I J P u φ

theorem additive_totalOf (F : D ⥤ CochainComplex B ℤ) [F.Additive] : (totalOf F).Additive :=
  inferInstanceAs (F.mapHomologicalComplex N ⋙ embeddingUpNat.extendFunctor _ ⋙
    totalFunctor B Z Z Z).Additive

theorem relation_total (F : D ⥤ CochainComplex B ℤ) [F.Additive] :
    (totalOf F).map (Δ) ≫ (totalOf F).biprodComparison ((S).obj I.cocomplex) ((S).obj J.cocomplex) =
      (totalOf F).biprodComparison ((S).obj I.cocomplex)
        ((S).obj ((T.mapHomologicalComplex N).obj I.cocomplex)) ≫
        totalDifferential (P ⋙ F) (Functor.whiskerRight u F) φ I J := by
  have := additive_totalOf F
  exact pair_relation (totalOf F) (untwistTerms u I.cocomplex)
    ((S).map (twistComparison T I J)) ((S).map (InjectiveResolution.desc φ J I))

theorem relation_change (η : F ⟶ G) (X Y : CochainComplex A ℕ) :
    totalChange η ((S).obj X ⊞ (S).obj Y) ≫ (totalOf G).biprodComparison ((S).obj X) ((S).obj Y) =
      (totalOf F).biprodComparison ((S).obj X) ((S).obj Y) ≫ totalPair (Functor.whiskerLeft P η) X Y := by
  let k : totalOf F ⟶ totalOf G :=
    { app := totalChange η, naturality := fun _ _ g => totalChange_naturality η g }
  exact pair_change ((S).obj X) ((S).obj Y) k

/-- The augmentation on the fixed presheaf is a quasi-isomorphism exactly
when its map of totalized twisted relations is one. -/
theorem relation_iff (η : F ⟶ G) (m : ℕ) :
    QuasiIso ((transform η).app (finiteFibre m (extendMap (Δ) embeddingUpNat))) ↔
      QuasiIso (middleChange (Functor.whiskerLeft P η) (Functor.whiskerRight u F)
        (Functor.whiskerRight u G) φ I J (fun X => η.naturality (u.app X)) m) := by
  have := additive_totalOf F
  have := additive_totalOf G
  rw [transform_extend_iff]
  let W := (T.mapHomologicalComplex N).obj I.cocomplex
  exact change_fibre_iff m _ (totalPair_square (Functor.whiskerLeft P η) (Functor.whiskerRight u F)
      (Functor.whiskerRight u G) φ I J (fun X => η.naturality (u.app X)))
    (relation_total u φ I J F) (relation_total u φ I J G)
    (relation_change (P := P) η I.cocomplex W)
    (relation_change (P := P) η I.cocomplex J.cocomplex)
    (pair_quasi ((S).obj I.cocomplex) ((S).obj W) (totalOf F))
    (pair_quasi ((S).obj I.cocomplex) ((S).obj J.cocomplex) (totalOf F))
    (pair_quasi ((S).obj I.cocomplex) ((S).obj W) (totalOf G))
    (pair_quasi ((S).obj I.cocomplex) ((S).obj J.cocomplex) (totalOf G))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
