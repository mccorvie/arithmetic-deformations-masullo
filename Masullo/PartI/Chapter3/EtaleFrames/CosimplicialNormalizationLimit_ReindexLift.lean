module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Alike
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Lifting equivalences along left fibrations

Paper: Complete I.2.1.2.1, pp. 55–56. We use this for restrictions of coslices.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.SectionLimit.Reindex

open CategoryTheory SSet Simplicial MonoidalClosed Opposite
open scoped Simplicial

universe u
variable {K L X Y : SSet.{u}}


theorem lift_edge [Quasicategory X] (p : X ⟶ Y) [LeftFibration p]
    (x : X _⦋0⦌) {y : Y _⦋0⦌} (e : Edge (p.app _ x) y) (he : e.IsEquivalence) :
    ∃ z : X _⦋0⦌, (∃ d : Edge x z, d.IsEquivalence) ∧ p.app _ z = y := by
  let r := opFunctor.map p
  have := (rightFibration_iff_hasLiftingProperty r).1 inferInstance (1 : Fin 2) (by decide)
  obtain ⟨g, hg, h⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ r
    (X.opObjEquiv.symm x) (Edge.opEquiv e).edge (by rw [Edge.tgt_eq]; rfl)
  let d : Edge (X.op.δ 1 g) (X.opObjEquiv.symm x) := Edge.mk g rfl hg
  have h' : (d.map r).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq (e := d.map r) (e' := Edge.opEquiv e) (by simpa only [Edge.map_edge, d, Edge.mk_edge] using h)).mpr
      ((Edge.isEquivalence_opEquiv_iff _).mpr he)
  have hd := (Edge.isEquivalence_map_iff_of_rightFibration r d).mp h'
  obtain ⟨z, hz⟩ := X.opObjEquiv.symm.surjective (X.op.δ 1 g)
  let t : Edge x z := Edge.opEquiv.symm (d.ofEq hz.symm rfl)
  refine ⟨z, ⟨t, (Edge.isEquivalence_opEquiv_iff _).mp ?_⟩, ?_⟩
  · rw [show Edge.opEquiv t = d.ofEq hz.symm rfl from Equiv.apply_symm_apply _ _]
    exact (Edge.isEquivalence_ofEq_iff _ _).mpr hd
  · have ht : (t.map p).edge = e.edge := by
      apply Y.opObjEquiv.symm.injective
      rw [← Edge.opEquiv_edge, Edge.opEquiv_map_edge, Edge.map_edge]
      have et : (Edge.opEquiv t).edge = g :=
        (congrArg Edge.edge (show Edge.opEquiv t = d.ofEq hz.symm rfl from
          Equiv.apply_symm_apply _ _)).trans ((Edge.ofEq_edge d hz.symm rfl).trans (by rfl))
      exact (congrArg (fun a => r.app (op ⦋1⦌) a) et).trans (h.trans (Edge.opEquiv_edge e))
    rw [← (t.map p).tgt_eq, ← e.tgt_eq, ht]

theorem lift_alike [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y) [LeftFibration p]
    (f : K ⟶ X) {g : K ⟶ Y} (h : Alike (f ≫ p) g) :
    ∃ b : K ⟶ X, Alike f b ∧ b ≫ p = g := by
  have hv (a : K ⟶ X) : ((ihom K).map p).app _ ((ihomObj₀Equiv _ _).symm a) =
      (ihomObj₀Equiv _ _).symm (a ≫ p) := (Equiv.eq_symm_apply _).2 (by simp)
  obtain ⟨e, he⟩ := alike_iff_exists.mp h
  obtain ⟨z, a, hz⟩ := lift_edge ((ihom K).map p) ((ihomObj₀Equiv _ _).symm f)
    (e.ofEq (hv f).symm rfl) ((Edge.isEquivalence_ofEq_iff _ _).mpr he)
  obtain ⟨b, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective z
  rw [hv] at hz
  exact ⟨b, alike_iff_exists.mpr a, (ihomObj₀Equiv _ _).symm.injective hz⟩

end Masullo.Complete.EInfinity.SectionLimit.Reindex
