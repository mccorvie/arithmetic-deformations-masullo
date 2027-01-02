module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRows
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The descent criterion for a finite fibre on a nonnegative resolution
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

section Squares

variable {U V U₁ V₁ W Y W₁ Y₁ : CochainComplex B ℤ}
    {u : U ⟶ V} {v : U₁ ⟶ V₁} {x : W ⟶ Y} {y : W₁ ⟶ Y₁}
    {a : U ⟶ U₁} {b : V ⟶ V₁} {c : W ⟶ W₁} {d : Y ⟶ Y₁}

/-- A square can be computed after changing its source and target by
quasi-isomorphisms of arrows. -/
theorem change_fibre_iff (m : ℕ) (h : u ≫ b = a ≫ v) (k : x ≫ d = c ≫ y)
    {i : U ⟶ W} {j : V ⟶ Y} {l : U₁ ⟶ W₁} {r : V₁ ⟶ Y₁}
    (e : u ≫ j = i ≫ x) (z : v ≫ r = l ≫ y)
    (ha : a ≫ l = i ≫ c) (hb : b ≫ r = j ≫ d)
    (hi : QuasiIso i) (hj : QuasiIso j) (hl : QuasiIso l) (hr : QuasiIso r) :
    QuasiIso (fibreSquare m a b h) ↔ QuasiIso (fibreSquare m c d k) := by
  have := quasiIso_fibreSquare m _ _ e hi hj
  have := quasiIso_fibreSquare m _ _ z hl hr
  rw [← quasiIso_iff_comp_right _ (fibreSquare m l r z),
    fibreSquare_comm m h z e k ha hb, quasiIso_iff_comp_left]

end Squares

variable (η : F ⟶ G) {U V : CochainComplex D ℕ} (f : U ⟶ V)

local notation "𝕋" => totalFunctor B Z Z Z

/-- The row construction commutes with extension by zero. -/
@[expose] def rowsExtend (F : D ⥤ CochainComplex B ℤ) [F.Additive]
    (U : CochainComplex D ℕ) :
    (rows F).obj (U.extend embeddingUpNat) ≅ (totalOf F).obj U :=
  (𝕋).mapIso (mapHomologicalComplexExtendIso F U embeddingUpNat).symm

theorem rowsExtend_naturality :
    (rows F).map (extendMap f embeddingUpNat) ≫ (rowsExtend F V).hom =
      (rowsExtend F U).hom ≫ (totalOf F).map f := by
  have h := mapHomologicalComplexExtendIso_inv_naturality F U f embeddingUpNat
  exact ((𝕋).map_comp _ _).symm.trans ((congrArg (𝕋).map h).trans ((𝕋).map_comp _ _))

theorem rowsExtend_transform (U : CochainComplex D ℕ) :
    (transform η).app (U.extend embeddingUpNat) ≫ (rowsExtend G U).hom =
      (rowsExtend F U).hom ≫ totalChange η U := by
  have h := mapHomologicalComplexExtendIso_inv_naturality_functor F U η embeddingUpNat
  exact ((𝕋).map_comp _ _).symm.trans ((congrArg (𝕋).map h).trans ((𝕋).map_comp _ _))

/-- Reduction to the two rows of the chain map before taking the fibre. -/
theorem transform_extend_iff (m : ℕ) :
    QuasiIso ((transform η).app (finiteFibre m (extendMap f embeddingUpNat))) ↔
      QuasiIso (fibreSquare m (totalChange η U) (totalChange η V) (totalChange_naturality η f)) := by
  rw [transform_finite_iff]
  exact change_fibre_iff m _ _ (rowsExtend_naturality (F := F) f)
    (rowsExtend_naturality (F := G) f) (rowsExtend_transform η U)
    (rowsExtend_transform η V) inferInstance inferInstance inferInstance inferInstance

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
