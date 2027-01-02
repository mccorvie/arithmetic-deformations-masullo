module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_Sides
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion

/-!
# Ordinary base change of the integral Laurent test

Paper: Complete I.3.5.3.1, pp. 102–103. The restriction may be a chosen
pullback in the ordinary site. No chart is required for its source.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open PreAdicSpace (IsOpenImmersion)

variable {A B : TateChart.{0}} {p : ℕ} {E : Type} [CommRing E]
  {X Y Z W : AdicSpace.{0}}
local notation "O" X:max => adicPlus.obj (op X)
local notation "pull" i:max => CommRingCat.Hom.hom (adicPlus.map (Quiver.Hom.op i))

/-- An open immersion with the indicated underlying open image. -/
@[expose] def Presents (r : Y ⟶ X) (D : Set X.obj) : Prop :=
  IsOpenImmersion r.hom ∧ Set.range r.hom.base = D

namespace Presents

variable {r : Y ⟶ X} {s : Z ⟶ X} {D H : Set X.obj}

theorem baseChange (h : Presents r D) {u : W ⟶ Y} {v : W ⟶ Z}
    (sq : IsPullback u v r s) : Presents v (s.hom.base ⁻¹' D) := by
  obtain ⟨hr, rfl⟩ := h
  refine ⟨isOpenImmersion_snd_of_isPullback sq, ?_⟩
  rw [← range_pullback_snd_of_isOpenImmersion_left, ← sq.isoPullback_hom_snd]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨sq.isoPullback.hom.hom.base y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨sq.isoPullback.inv.hom.base y, ?_⟩
    rw [← comp_hom_base_apply, Iso.inv_hom_id_assoc]

theorem inter (h : Presents r D) (g : Presents s H) {u : W ⟶ Y} {v : W ⟶ Z}
    (sq : IsPullback u v r s) : Presents (u ≫ r) (D ∩ H) := by
  obtain ⟨hu, he⟩ := g.baseChange sq.flip
  obtain ⟨hr, rfl⟩ := h
  refine ⟨by infer_instance, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨u.hom.base z, rfl⟩, show u.hom.base z ∈ r.hom.base ⁻¹' H by
      rw [← he]; exact ⟨z, rfl⟩⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨z, rfl⟩ := show y ∈ Set.range u.hom.base by rw [he]; exact hy
    exact ⟨z, rfl⟩

private theorem chart (h : Presents r D) (e : X ≅ Z) :
    Presents (r ≫ e.hom) (e.inv.hom.base ⁻¹' D) := by
  obtain ⟨hr, rfl⟩ := h
  have : IsIso e.hom.hom := (ObjectProperty.ι PreAdicSpace.isAdic).map_isIso e.hom
  refine ⟨by infer_instance, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_preimage, ← comp_hom_base_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [comp_hom_base_apply, hy, ← comp_hom_base_apply, Iso.inv_hom_id]
    rfl

/-- After any ordinary base change to a strongly noetherian affinoid,
the test is still evaluated on the original coordinate, via the original
integral functions. -/
theorem universal [IsStronglyNoetherian B.R] [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p : E)}) E] [IsIntegrallyClosedIn E (GenericRing p E)]
    (hp : IsPseudoUniformizer (p : A.R)) (hr : (p : E) ∈ E⁰)
    (k : Side) (h : A.R) (b : X ⟶ A.space) (e : X ≅ B.space)
    (d : Presents r (b.hom.base ⁻¹' k.domain A h)) :
    Universal (pull r) (fun f : O X →+* E =>
      k.Test p E ((extend hp (f.comp (pull b))).toRingHom h)) := by
  let i : B.space ⟶ A.space := e.inv ≫ b
  obtain ⟨ho, he⟩ := d.chart e
  have hi : Set.range (r ≫ e.hom).hom.base = k.domain B (ringMap i h) :=
    he.trans (k.preimage h i)
  have hu := k.universal (pseudoMap hp i) hr _ _ hi
  have eq (f : O X →+* E) :
      (extend (pseudoMap hp i) (f.comp (pull e.hom))).toRingHom (ringMap i h) =
        (extend hp (f.comp (pull b))).toRingHom h := by
    rw [← RingHom.comp_apply, extend_comp, RingHom.comp_assoc, pull_comp]
    dsimp only [i]
    rw [Iso.hom_inv_id_assoc]
  constructor
  · intro g
    rw [← eq, RingHom.comp_assoc, pull_comp]
    exact hu.valid g
  · intro f hf
    rw [← eq] at hf
    obtain ⟨g, hg, hguniq⟩ := hu.lift _ hf
    refine ⟨g, ?_, fun l hl => hguniq l ?_⟩
    · have hh := congrArg (fun t : O B.space →+* E => t.comp (pull e.inv)) hg
      rw [RingHom.comp_assoc, RingHom.comp_assoc, pull_comp, pull_comp, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, op_id, CategoryTheory.Functor.map_id] at hh
      exact hh
    · change l.comp (pull (r ≫ e.hom)) = f.comp (pull e.hom)
      rw [← pull_comp, ← RingHom.comp_assoc, hl]

end Presents

/-- Compatibility of the unique lifts for an ordinary commutative square.
This also compares each restriction to the intersection. -/
theorem Universal.compatible {i : Y ⟶ X} {j : W ⟶ Z} {a : W ⟶ Y} {b : Z ⟶ X}
    (sq : a ≫ i = j ≫ b) {test : (O X →+* E) → Prop} (hu : Universal (pull i) test)
    (f : O Y →+* E) (g : O W →+* E)
    (he : f.comp (pull i) = (g.comp (pull j)).comp (pull b)) :
    g.comp (pull a) = f := by
  apply hu.ext
  rw [he, RingHom.comp_assoc, RingHom.comp_assoc, pull_comp, pull_comp, sq]

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
