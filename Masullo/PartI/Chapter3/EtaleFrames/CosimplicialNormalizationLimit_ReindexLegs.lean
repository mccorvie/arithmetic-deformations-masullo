module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexShape
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Transport

/-!
# Projections of a transported limit

Paper: Complete I.2.1.2.1, pp. 55–56. The comparison with a strict resolution controls
the projections of the transported cone at every object.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


open HomotopyCategory

/-- Evaluation of the cone itself at its added vertex. -/
@[expose] def tip (c : join Δ[0] K ⟶ Y) := c.app (op ⦋0⦌) (joinApex K)

/-- The actual edge from the vertex to an object of the fixed base diagram. -/
@[expose] def proj {q : K ⟶ Y} (c : join Δ[0] K ⟶ Y) (h : join.inr _ _ ≫ c = q) (z : K _⦋0⦌) :
    Edge (tip c) (q.app _ z) :=
  ((joinLeg z).map c).ofEq rfl (congrArg (fun a : K ⟶ Y => a.app _ z) h)

theorem hom_proj {q : K ⟶ Y} (c : join Δ[0] K ⟶ Y) (h : join.inr _ _ ≫ c = q) (z : K _⦋0⦌) :
    homMk (proj c h z) = homMk ((joinLeg z).map c) ≫
      eqToHom (congrArg (fun a : K ⟶ Y => HomotopyCategory.mk (a.app _ z)) h) := by
  subst q
  rw [eqToHom_refl, Category.comp_id]
  exact congrArg homMk (Edge.ext (Edge.ofEq_edge ((joinLeg z).map c) rfl rfl))

theorem move [Quasicategory Y] {p q : K ⟶ Y} (c : join Δ[0] K ⟶ Y)
    (hc : IsLimitCone c) (hp : join.inr _ _ ≫ c = p) (t : Components q p)
    (ht : Comparison q p t) :
    ∃ (d : join Δ[0] K ⟶ Y) (hd : join.inr _ _ ≫ d = q)
      (φ : HomotopyCategory.mk (tip c) ⟶ HomotopyCategory.mk (tip d)),
      IsLimitCone d ∧ IsIso φ ∧
        ∀ z, φ ≫ homMk (proj d hd z) ≫ t z = homMk (proj c hp z) := by
  subst p
  obtain ⟨u, hu, htu⟩ := ht.symm
  obtain ⟨d, hd, s, hl, hs, he⟩ := hu.exists_isLimitCone hc
  refine ⟨d, hd, s (joinApex K), hl, hs.isIso _, fun z => ?_⟩
  rw [hom_proj, hom_proj, eqToHom_refl, Category.comp_id]
  erw [Category.assoc (homMk ((joinLeg z).map d)), ← Category.assoc, ← hs.natural (joinLeg z)]
  erw [Category.assoc, ← Category.assoc (s _), ← he z, (htu z).2, Category.comp_id]

end Masullo.Complete.EInfinity.SectionLimit.Reindex
