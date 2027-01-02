module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralAugment

/-!
# Transfer of the left leg along isomorphisms of alternating complexes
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

variable {E : D ⥤ B} [E.Additive]
    {T : D ⥤ D} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {U : D} (v : T ⋙ E ⟶ E) (ψ : U ⟶ T.obj U)
    (I : InjectiveResolution U) (J : InjectiveResolution (T.obj U))
    (ε : E ⋙ single B Z 0 ⟶ F) (δ : E ⋙ single B Z 0 ⟶ G)
    (t : T ⋙ F ⟶ F) (w : T ⋙ G ⟶ G) (η : F ⟶ G)

private theorem totalChange_iso [IsIso η] (K : CochainComplex D ℕ) :
    IsIso (totalChange η K) := by
  let i := NatIso.mapHomologicalComplex (asIso η) N
  exact ((totalize B).mapIso (i.app K)).isIso_hom

theorem change_iff [IsIso η]
    (h : ∀ X, ε.app (T.obj X) ≫ t.app X = (single B Z 0).map (v.app X) ≫ ε.app X)
    (k : ∀ X, δ.app (T.obj X) ≫ w.app X = (single B Z 0).map (v.app X) ≫ δ.app X)
    (hη : ∀ X, t.app X ≫ η.app X = η.app (T.obj X) ≫ w.app X)
    (hu : ∀ X, ε.app X ≫ η.app X = δ.app X) (m : ℕ) :
    QuasiIso (roofLeft ε v t ψ I J h m) ↔ QuasiIso (roofLeft δ v w ψ I J k m) := by
  have hv (X) : v.app X ≫ 𝟙 (E.obj X) = 𝟙 (E.obj (T.obj X)) ≫ v.app X :=
    (comp_id _).trans (id_comp _).symm
  have hc (X) : ε.app X ≫ η.app X = (single B Z 0).map (𝟙 (E.obj X)) ≫ δ.app X := by
    rw [CategoryTheory.Functor.map_id, id_comp, hu]
  have ht (K : CochainComplex D ℕ) : IsIso (totalChange η K) := totalChange_iso η K
  have hp (K L : CochainComplex D ℕ) : IsIso (totalPair η K L) := by
    exact (biprod.mapIso (asIso (totalChange η K)) (asIso (totalChange η L))).isIso_hom
  have hm : QuasiIso (middleChange η t w ψ I J hη m) :=
    quasiIso_fibreSquare _ _ _ _ inferInstance inferInstance
  have eq := roofLeft_change (𝟙 E) η ε δ v v t w ψ I J hv hη h k hc m
  rw [left_id, id_comp] at eq
  rw [eq, quasiIso_iff_comp_right]

theorem change_right_iff
    (h : ∀ X, ε.app (T.obj X) ≫ t.app X = (single B Z 0).map (v.app X) ≫ ε.app X)
    (k : ∀ X, δ.app (T.obj X) ≫ w.app X = (single B Z 0).map (v.app X) ≫ δ.app X)
    (hη : ∀ X, t.app X ≫ η.app X = η.app (T.obj X) ≫ w.app X)
    (hu : ∀ X, ε.app X ≫ η.app X = δ.app X) (m : ℕ)
    (h₁ : QuasiIso (roofRight t ψ I J m)) (h₂ : QuasiIso (roofRight w ψ I J m))
    (h₃ : QuasiIso (rightChange η t w ψ hη m)) :
    QuasiIso (roofLeft ε v t ψ I J h m) ↔ QuasiIso (roofLeft δ v w ψ I J k m) := by
  have hv (X) : v.app X ≫ 𝟙 (E.obj X) = 𝟙 (E.obj (T.obj X)) ≫ v.app X :=
    (comp_id _).trans (id_comp _).symm
  have hc (X) : ε.app X ≫ η.app X = (single B Z 0).map (𝟙 (E.obj X)) ≫ δ.app X := by
    rw [CategoryTheory.Functor.map_id, id_comp, hu]
  have hm : QuasiIso (middleChange η t w ψ I J hη m) := by
    rw [← quasiIso_iff_comp_left (roofRight t ψ I J m), ← roofRight_change]
    exact quasiIso_comp _ _
  have eq := roofLeft_change (𝟙 E) η ε δ v v t w ψ I J hv hη h k hc m
  rw [left_id, id_comp] at eq
  rw [eq, quasiIso_iff_comp_right]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
