module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPairs
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Evaluate

/-!
# The row augmentation for a twisted Frobenius fibre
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

section Unit

variable {A : Type*} [Category* A] [Abelian A] {E : A ⥤ B} [E.Additive]
    {R : A ⥤ A} [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {U : A} (v : R ⋙ E ⟶ E) (ψ : U ⟶ R.obj U)
    (I : InjectiveResolution U) (J : InjectiveResolution (R.obj U))

private theorem section_id (K L : CochainComplex A ℕ) :
    sectionPair (𝟙 E) K L = 𝟙 _ := by
  have h (X : CochainComplex A ℕ) : (NatTrans.mapHomologicalComplex (𝟙 E) N).app X = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun _ => rfl
  unfold sectionPair
  rw [h, h]
  apply biprod.hom_ext <;> simp

theorem left_id (h : ∀ X, v.app X ≫ 𝟙 (E.obj X) =
    𝟙 (E.obj (R.obj X)) ≫ v.app X) (m : ℕ) :
    leftChange (𝟙 E) v v ψ I J h m = 𝟙 _ := by
  unfold leftChange
  simp only [section_id, extendMap_id]
  exact fibreSquare_id _ _ _

variable {W : A ⥤ CochainComplex B ℤ} [W.Additive]
    (δ : E ⋙ single B Z 0 ⟶ W) (w : R ⋙ W ⟶ W)

private theorem roof_iff
    (h : ∀ X, δ.app (R.obj X) ≫ w.app X = (single B Z 0).map (v.app X) ≫ δ.app X)
    (m : ℕ) :
    QuasiIso (middleChange δ (Functor.whiskerRight v (single B Z 0)) w ψ I J
      (fun X => (h X).symm) m) ↔ QuasiIso (roofLeft δ v w ψ I J h m) := by
  let F₀ := E ⋙ single B Z 0
  let i : E ⋙ single B Z 0 ⟶ F₀ := 𝟙 _
  let t := Functor.whiskerRight v (single B Z 0)
  have hv (X) : v.app X ≫ 𝟙 (E.obj X) = 𝟙 (E.obj (R.obj X)) ≫ v.app X :=
    (comp_id _).trans (id_comp _).symm
  have hi (X) : i.app (R.obj X) ≫ t.app X = (single B Z 0).map (v.app X) ≫ i.app X :=
    (id_comp _).trans (comp_id _).symm
  have hc (X) : i.app X ≫ δ.app X = (single B Z 0).map (𝟙 (E.obj X)) ≫ δ.app X := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  have q (K : CochainComplex A ℕ) : QuasiIso (rowComparison i K) :=
    quasiIso_rowComparison (F := F₀) (P := E) (fun X j hz => isZero_single_obj_X Z 0 (E.obj X) j (ne_of_lt hz))
      i K (fun n => inferInstanceAs (QuasiIso (𝟙 (F₀.obj (K.X n)))))
  have eq := roofLeft_change (𝟙 E) δ i δ v v t w ψ I J hv (fun X => (h X).symm) hi h hc m
  rw [left_id, id_comp] at eq
  have := quasiIso_roofLeft i v t ψ I J hi m (q _) (q _) (q _)
  rw [eq, quasiIso_iff_comp_left]

end Unit

variable {A : Type*} [Category* A] [Abelian A]
    {P : A ⥤ D} [P.Additive]
    {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {M : A} (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
    (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
local notation "S" => Functor.mapHomologicalComplex P N
local notation "Δ" => fixedDifferential T I J P u φ

variable {E : D ⥤ B} [E.Additive] (ε : E ⋙ single B Z 0 ⟶ G)

/-- A descent calculation for the specified fixed complex reduces exactly
to the left leg of the augmented roof on the chosen resolution. -/
theorem augmentation_iff (m : ℕ) :
    QuasiIso ((transform ε).app (finiteFibre m (extendMap (Δ) embeddingUpNat))) ↔
    QuasiIso (roofLeft (P := P ⋙ E) (F := P ⋙ G) (Functor.whiskerLeft P ε) (evalUntwist E u)
      (Functor.whiskerRight u G) φ I J (fun X => (ε.naturality (u.app X)).symm) m) :=
  (relation_iff u φ I J ε m).trans
    (roof_iff (E := P ⋙ E) (W := P ⋙ G) (evalUntwist E u) φ I J (Functor.whiskerLeft P ε)
      (Functor.whiskerRight u G) (fun X => (ε.naturality (u.app X)).symm) m)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
