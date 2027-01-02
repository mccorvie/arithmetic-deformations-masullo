module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralConeMap
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Fibre
import StacksFrontier.Algebra.Homology.TotalComplexShortExact

/-!
# Totalization of the two successive cones for the fixed points
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
variable {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)

open NearbyRoof

section Change

variable {U V U₁ V₁ : CochainComplex B ℤ}

/-- The cone functor on a square with invertible sides. -/
@[expose] def changeCone (u : U ⟶ V) (v : U₁ ⟶ V₁) (s : U ≅ U₁) (t : V ≅ V₁)
    (h : u ≫ t.hom = s.hom ≫ v) : mappingCone u ≅ mappingCone v where
  hom := mappingCone.map u v s.hom t.hom h
  inv := mappingCone.map v u s.inv t.inv (by
    rw [Iso.eq_inv_comp, ← assoc, ← h, assoc, Iso.hom_inv_id, comp_id])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.hom_inv_id]
    exact mappingCone.map_id _
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.inv_hom_id]
    exact mappingCone.map_id _

private theorem cone_comm {U₂ V₂ U₃ V₃ : CochainComplex B ℤ}
    {u : U ⟶ V} {v : U₁ ⟶ V₁} {x : U₂ ⟶ V₂} {y : U₃ ⟶ V₃}
    {a : U ⟶ U₁} {b : V ⟶ V₁} {c : U₁ ⟶ U₃} {d : V₁ ⟶ V₃}
    {e : U ⟶ U₂} {j : V ⟶ V₂} {l : U₂ ⟶ U₃} {k : V₂ ⟶ V₃}
    (h : u ≫ b = a ≫ v) (i : v ≫ d = c ≫ y)
    (h₁ : u ≫ j = e ≫ x) (i₁ : x ≫ k = l ≫ y) (he : a ≫ c = e ≫ l) (hj : b ≫ d = j ≫ k) :
    mappingCone.map _ _ _ _ h ≫ mappingCone.map _ _ _ _ i =
      mappingCone.map _ _ _ _ h₁ ≫ mappingCone.map _ _ _ _ i₁ := by
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [he, hj]

end Change

private theorem mapped_square {M N : HomologicalComplex₂ B (.up ℤ) (.up ℤ)}
    {g : M ⟶ N} {a : K ⟶ M} {b : L ⟶ N} (w : f ≫ b = a ≫ g) :
    total.map f Z ≫ total.map b Z = total.map a Z ≫ total.map g Z := by
  rw [← total.map_comp, ← total.map_comp, w]

theorem scalar_total (m : ℕ) (X : HomologicalComplex₂ B (.up ℤ) (.up ℤ)) :
    total.map (m • 𝟙 X) Z ≫ (Iso.refl (X.total Z)).hom =
      (Iso.refl (X.total Z)).hom ≫ (m • 𝟙 (X.total Z)) := by
  let T := totalFunctor B Z Z Z
  have h : T.map (m • 𝟙 X) = m • 𝟙 (T.obj X) := by rw [Functor.map_nsmul, T.map_id]
  exact (comp_id _).trans (h.trans (id_comp _).symm)

/-- Reduction by the integral scalar commutes with the total complex. -/
@[expose] def reduceIso (m : ℕ) (X : HomologicalComplex₂ B (.up ℤ) (.up ℤ)) :
    total (mappingCone (m • 𝟙 X)) Z ≅ mappingCone (m • 𝟙 (X.total Z)) :=
  (coneIso (m • 𝟙 X)).symm ≪≫
    changeCone _ _ (Iso.refl _) (Iso.refl _) (scalar_total m X)

private theorem scalar_nat {C : Type*} [Category* C] [Preadditive C] {c d : C}
    (m : ℕ) (u : c ⟶ d) : (m • 𝟙 c) ≫ u = u ≫ (m • 𝟙 d) := by
  rw [nsmul_comp, comp_nsmul, id_comp, comp_id]

theorem reduceIso_square (m : ℕ) :
    total.map (reduceMap m f) Z ≫ (reduceIso m L).hom =
      (reduceIso m K).hom ≫ reduceMap m (total.map f Z) := by
  have h := scalar_nat m f
  have w := mapped_square _ h
  have e := (comp_id (total.map f Z)).trans (id_comp _).symm
  exact (assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (cone_square_inv _ _ _ _ h w)).trans
      ((assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (cone_comm w (scalar_total m L) (scalar_total m K) (scalar_nat _ _) e e)).trans (assoc _ _ _).symm)))

/-- The cone of the reduced map, prior to the final shift. -/
@[expose] def doubleIso (m : ℕ) :
    total (mappingCone (reduceMap m f)) Z ≅ mappingCone (reduceMap m (total.map f Z)) :=
  (coneIso (reduceMap m f)).symm ≪≫
    changeCone _ _ (reduceIso m K) (reduceIso m L) (reduceIso_square f m)

variable {K₁ L₁ : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (g : K₁ ⟶ L₁)
    (a : K ⟶ K₁) (b : L ⟶ L₁)

theorem doubleIso_square (m : ℕ)
    (h : reduceMap m f ≫ reduceMap m b = reduceMap m a ≫ reduceMap m g)
    (k : reduceMap m (total.map f Z) ≫ reduceMap m (total.map b Z) =
      reduceMap m (total.map a Z) ≫ reduceMap m (total.map g Z)) :
    total.map (mappingCone.map _ _ _ _ h) Z ≫ (doubleIso g m).hom =
      (doubleIso f m).hom ≫ mappingCone.map _ _ _ _ k := by
  have w := mapped_square _ h
  exact (assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (cone_square_inv _ _ _ _ h w)).trans
      ((assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (cone_comm w (reduceIso_square g m) (reduceIso_square f m) k
          (reduceIso_square a m) (reduceIso_square b m))).trans (assoc _ _ _).symm)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
