module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_ReindexLift

/-!
# Change of the diagram indexing a coherent limit

Paper: Complete I.2.1.2.1, pp. 55–56. Lifting against a boundary is expressed as
extension of a map to a coslice. The two restrictions to coslices used
in the proof are left fibrations.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


variable {A B : SSet.{u}}

/-- Restriction of cocones in the diagram indexing the coslice. -/
@[expose] def restrict (i : A ⟶ B) (p : B ⟶ Y) : coslice p ⟶ coslice (i ≫ p) :=
  coslice.map i (𝟙 Y) (by simp)

theorem restrict_val (i : A ⟶ B) (p : B ⟶ Y) (a : K ⟶ coslice p) :
    (coslice.homEquiv (a ≫ restrict i p)).val = join.map i (𝟙 K) ≫ (coslice.homEquiv a).val := by
  rw [restrict, coslice.homEquiv_comp_map_coe, Category.comp_id]

theorem restrict_left [Quasicategory Y] (i : A ⟶ B) [Mono i] (p : B ⟶ Y) :
    LeftFibration (restrict i p) :=
  coslice.leftFibration_map p i

theorem fill_of_alike [Quasicategory Y] (i : A ⟶ B) [Mono i] {p : A ⟶ Y}
    {a b : K ⟶ coslice p} (h : Alike a b)
    (σ : join B K ⟶ Y) (hs : join.map i (𝟙 K) ≫ σ = (coslice.homEquiv a).val) :
    ∃ τ, join.map i (𝟙 K) ≫ τ = (coslice.homEquiv b).val := by
  have hp : p = i ≫ join.inl B K ≫ σ := by
    rw [← (coslice.homEquiv a).property, ← hs, join.inl_map_assoc]
  let q := join.inl B K ≫ σ
  have he : i ≫ q = p := hp.symm
  subst p
  let z : K ⟶ coslice q := coslice.homEquiv.symm ⟨σ, rfl⟩
  have hz : z ≫ restrict i q = a := by
    apply coslice.hom_ext
    rw [restrict_val, show (coslice.homEquiv z).val = σ from
      congrArg Subtype.val (Equiv.apply_symm_apply _ _), hs]
  have := restrict_left i q
  obtain ⟨v, -, hv⟩ := lift_alike (restrict i q) z (show Alike (z ≫ restrict i q) b by rw [hz]; exact h)
  exact ⟨_, (restrict_val i q v).symm.trans (congrArg (fun t => (coslice.homEquiv t).val) hv)⟩

theorem adjust [Quasicategory Y] (f : L ⟶ K) (g : K ⟶ L)
    (hf : Alike (f ≫ g) (𝟙 L)) (hg : Alike (g ≫ f) (𝟙 K))
    (i : A ⟶ B) [Mono i] {p : B ⟶ Y} (a : L ⟶ coslice p)
    (b : K ⟶ coslice (i ≫ p)) (hb : a ≫ restrict i p = f ≫ b) :
    ∃ d : K ⟶ coslice p, d ≫ restrict i p = b ∧ Alike (f ≫ d) a := by
  have := restrict_left i p
  have h : Alike ((g ≫ a) ≫ restrict i p) b := by
    rw [Category.assoc, hb, ← Category.assoc]
    exact (Category.id_comp b) ▸ (hg.post b)
  obtain ⟨d, ha, hd⟩ := lift_alike (restrict i p) (g ≫ a) h
  refine ⟨d, hd, (ha.symm.pre f).trans ?_⟩
  rw [← Category.assoc]
  simpa only [Category.id_comp] using hf.post a

end Masullo.Complete.EInfinity.SectionLimit.Reindex
