module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Restrict
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_DegreeOne

/-!
# Killing a class of degree one and vanishing of its restriction

Paper: Complete Theorem I.3.5.3.2, p. 103. `KilledAt x z` says that `x` is the boundary of a section
of the quotient in a fixed injective embedding, and that this section lifts over the object `z`. It
is a statement about sections over `z`, not about a restriction of `x`. We compare it with two
restrictions of `x`.

* `killedAt_iff_restrictH`: let `G` be a functor of sites and `t` a terminal object of its source.
  Then `x` is killed at `G t` exactly if its restriction along `G` is zero.
* `killedAt_iff_forget`: the case of the slice over `z`. The class `x` is killed at `z` exactly if
  its restriction to the slice over `z` is zero.
* `killedAt_iff_restrictOver`: the case of a morphism `f : U ⟶ V` and a class `x` on the slice over
  `V`. The class is killed at the object `f` of the slice exactly if `restrictOver f x` is zero.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Functor
variable {C E : Type 1} [Category.{0} C] [Category.{0} E] (J : GrothendieckTopology C)
  (L : GrothendieckTopology E) (G : C ⥤ E) [G.IsContinuous J L] [G.IsCocontinuous J L] {A : Ab₁}

/-- The restriction of a boundary vanishes exactly if the section of the quotient lifts over the
image of the terminal object. -/
private theorem restrict_boundary_eq_zero {t : C} (ht : IsTerminal t) {P Q : Sheaf L Ab₁}
    {f : (constantSheaf L Ab₁).obj A ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (q : (constantSheaf L Ab₁).obj ℤ₁ ⟶ Q) :
    restrictH.{2} J L G 1 A (boundary hS q) = 0 ↔
      ∃ s : P.obj.obj (op (G.obj t)), g.hom.app (op (G.obj t)) s = valueAt q (G.obj t) := by
  obtain ⟨w', hT⟩ := restricted_exact (J := J) (i := G) (A := A) hS
  have h₀ := restrictH_boundary J L G hS hT (𝟙 _) (𝟙 _)
    (by rw [Iso.inv_hom_id_app_assoc, Category.comp_id])
    ((Category.comp_id _).trans (Category.id_comp _).symm) q
  rw [Category.comp_id] at h₀
  have hv := valueAt_restrict J L G q t
  rw [h₀, boundary_eq_zero hT ht]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.trans hv⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.trans hv.symm⟩⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Let `t` be a terminal object of the source of a
functor `G` of sites. A class of degree one is killed at `G t` exactly if its restriction along `G`
vanishes. -/
theorem killedAt_iff_restrictH {t : C} (ht : IsTerminal t)
    (x : Sheaf.H.{2} ((constantSheaf L Ab₁).obj A) 1) :
    KilledAt x (G.obj t) ↔ restrictH.{2} J L G 1 A x = 0 := by
  constructor
  · intro h
    obtain ⟨q, rfl, hs⟩ := (killedAt_def _ _).mp h
    exact (restrict_boundary_eq_zero J L G ht (embedding_exact _) q).mpr hs
  · intro h
    obtain ⟨q, rfl⟩ := boundary_surjective (embedding_exact _) (embedding_injective _) x
    exact (killedAt_def _ _).mpr
      ⟨q, rfl, (restrict_boundary_eq_zero J L G ht (embedding_exact _) q).mp h⟩

end Functor

section Slices
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {A : Ab₁}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A class of degree one is killed at an object `z`
exactly if its restriction to the slice over `z` vanishes. -/
theorem killedAt_iff_forget {z : C} (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) 1) :
    KilledAt x z ↔ restrictH.{2} (J.over z) J (Over.forget z) 1 A x = 0 :=
  killedAt_iff_restrictH (J.over z) J (Over.forget z) Over.mkIdTerminal x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Let `f : U ⟶ V` be a morphism of a site and `x` a
class of degree one on the slice over `V`. It is killed at the object `f` of this slice exactly if
its restriction along `f` to the slice over `U` vanishes. -/
theorem killedAt_iff_restrictOver {U V : C} (f : U ⟶ V)
    (x : Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj A) 1) :
    KilledAt x (Over.mk f) ↔ restrictOver.{2} J f 1 A x = 0 := by
  refine Iff.trans ?_ (killedAt_iff_restrictH (J.over U) (J.over V) (Over.map f)
    (Over.mkIdTerminal (X := U)) x)
  let e : (Over.map f).obj (Over.mk (𝟙 U)) ≅ Over.mk f :=
    Over.isoMk (Iso.refl U) ((Category.id_comp f).trans (Category.id_comp f).symm)
  exact ⟨fun h ↦ h.map e.hom, fun h ↦ h.map e.inv⟩

end Slices
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticImage
