module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCone
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Naturality of the cone comparison for total complexes
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
variable {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)

section Entries

variable {E : Type*} [Category* E] [Abelian E] {U V U₁ V₁ : CochainComplex E ℤ}
  (u : U ⟶ V) (v : U₁ ⟶ V₁) (s : U ⟶ U₁) (t : V ⟶ V₁)

@[reassoc]
theorem map_left (h : u ≫ t = s ≫ v) (n : ℤ) :
    (mappingCone.inl u).v (n+1) n (by omega) ≫ (mappingCone.map u v s t h).f n =
      s.f (n+1) ≫ (mappingCone.inl v).v (n+1) n (by omega) := by
  simp [mappingCone.map]

@[reassoc]
theorem map_right (h : u ≫ t = s ≫ v) (n : ℤ) :
    (mappingCone.inr u).f n ≫ (mappingCone.map u v s t h).f n =
      t.f n ≫ (mappingCone.inr v).f n := by
  simp [mappingCone.map]

end Entries

variable {K₁ L₁ : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (g : K₁ ⟶ L₁)
    (a : K ⟶ K₁) (b : L ⟶ L₁)

private theorem left_natural (h : f ≫ b = a ≫ g) (n : ℤ) :
    left f (n+1) n (by omega) ≫ (total.map (mappingCone.map f g a b h) Z).f n =
      (total.map a Z).f (n+1) ≫ left g (n+1) n (by omega) := by
  apply total.hom_ext
  intro p q e
  change p + q = n+1 at e
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, p = i+1 := ⟨p-1, by omega⟩
  rw [inc_left_assoc f (i+1) q _ _ e _ i (by omega), ιTotal_map, ιTotal_map_assoc,
    inc_left g (i+1) q _ _ e _ i (by omega), ← assoc, ← assoc, ← comp_f, ← comp_f, map_left]

private theorem right_natural (h : f ≫ b = a ≫ g) (n : ℤ) :
    (right f).f n ≫ (total.map (mappingCone.map f g a b h) Z).f n =
      (total.map b Z).f n ≫ (right g).f n := by
  apply total.hom_ext
  intro p q e
  rw [inc_right_assoc, ιTotal_map, ιTotal_map_assoc, inc_right,
    ← assoc, ← assoc, ← comp_f, map_right, comp_f]

/-- A commutative square of double complexes induces a commutative
square of the specified totalization isomorphisms. -/
theorem cone_square (h : f ≫ b = a ≫ g)
    (w : total.map f Z ≫ total.map b Z = total.map a Z ≫ total.map g Z) :
    (coneIso f).hom ≫ total.map (mappingCone.map f g a b h) Z =
      mappingCone.map (total.map f Z) (total.map g Z) (total.map a Z) (total.map b Z) w ≫
        (coneIso g).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [comp_f, comp_f]
  change assemble f n ≫ _ = _ ≫ assemble g n
  apply mappingCone.ext_from _ (n+1) n rfl
  · rw [inl_assemble_assoc, map_left_assoc, inl_assemble, left_natural]
  · rw [inr_assemble_assoc, map_right_assoc, inr_assemble, right_natural]

/-- The square in the direction from totalized cones to cones of totals. -/
theorem cone_square_inv (h : f ≫ b = a ≫ g)
    (w : total.map f Z ≫ total.map b Z = total.map a Z ≫ total.map g Z) :
    total.map (mappingCone.map f g a b h) Z ≫ (coneIso g).inv =
      (coneIso f).inv ≫
        mappingCone.map (total.map f Z) (total.map g Z) (total.map a Z) (total.map b Z) w := by
  rw [← cancel_epi (coneIso f).hom, Iso.hom_inv_id_assoc, ← assoc, cone_square f g a b h w,
    assoc, Iso.hom_inv_id, comp_id]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
