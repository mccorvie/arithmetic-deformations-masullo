module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_Localization
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Restrict
import Masullo.PartI.Chapter3.EtaleFrames.OperatorBase_Pre

/-!
# Descending a specified edge over the category of operators

The map already prescribed over every resolution is recovered in the
homotopy category. Over an ordinary base, the descended edge lies above
an identity strictly.
-/

public section
noncomputable section

universe u
namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet HomotopyCategory MonoidalClosed
open scoped Simplicial

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

open Rigid

section Lift

variable {K L : SSet.{u}} [Quasicategory K] [Quasicategory L]

private theorem lift_arrow (p : K ⟶ L) (hf : (mapHomotopyCategory p).FullyFaithful)
    {x y : K _⦋0⦌} {a b : L _⦋0⦌} (hx : p.app _ x = a) (hy : p.app _ y = b)
    (e : Edge a b) :
    ∃ d : Edge x y, homMk ((d.map p).ofEq hx hy) = homMk e := by
  subst a b
  obtain ⟨d, hd⟩ := homMk_surjective (hf.preimage (X := .mk x) (Y := .mk y) (homMk e))
  refine ⟨d, ?_⟩
  change homMk (d.map p) = _
  rw [← mapHomotopyCategory_map_homMk, hd]
  exact hf.map_preimage (X := .mk x) (Y := .mk y) (homMk e)

end Lift

variable {X : SSet.{u}} [Quasicategory X] (G H : nerve D ⟶ X)

/-- Descend a transformation with given source and target, preserving
its specified homotopy class on the category of choices. -/
theorem lift_comparison (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    (e : Edge pt(nerveMap P ≫ G) pt(nerveMap P ≫ H)) :
    ∃ d : Edge pt(G) pt(H), homMk (restrictEdge P G d) = homMk e :=
  lift_arrow _ ((localization_of_contractions P hc).fullyFaithfulMapHomotopyCategoryPreApp X)
    (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) G)
    (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) H) e

variable {B : Type u} [SmallCategory B]

private theorem test_identity (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    {x y : ((ihom (nerve D)).obj (nerve B)) _⦋0⦌} (e : Edge x y)
    (h : ((pre (nerveMap P)).app (nerve B)).app _ e.edge =
      ((pre (nerveMap P)).app (nerve B)).app _ (Edge.id x).edge) :
    e.edge = (Edge.id x).edge := by
  symm
  apply eval_ext _ _ (Edge.isEquivalence_id x)
  intro v
  let t := sectionVertex P (hc 0).some v
  have ht : (nerveMap P).app _ t = v := project_sectionVertex P (hc 0).some v
  rw [← ht, Edge.map_edge, Edge.map_edge, ← pre_eval, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply, h]

/-- A coherent comparison above identity operators descends over those
same operators, without an invertibility hypothesis. -/
theorem lift_vertical (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    (q : X ⟶ nerve B) (e : Edge pt(nerveMap P ≫ G) pt(nerveMap P ≫ H))
    (he : ((ihom (nerve C)).map q).app _ e.edge =
      (Edge.id (((ihom (nerve C)).map q).app _ pt(nerveMap P ≫ G))).edge) :
    ∃ d : Edge pt(G) pt(H), homMk (restrictEdge P G d) = homMk e ∧
      ((ihom (nerve D)).map q).app _ d.edge =
        (Edge.id (((ihom (nerve D)).map q).app _ pt(G))).edge := by
  obtain ⟨d, hd⟩ := lift_comparison P G H hc e
  refine ⟨d, hd, test_identity P hc (d.map ((ihom (nerve D)).map q)) ?_⟩
  have hh := congrArg Edge.edge (homMk_injective
    (show homMk ((restrictEdge P G d).map ((ihom (nerve C)).map q)) =
      homMk (e.map ((ihom (nerve C)).map q)) by
      rw [← mapHomotopyCategory_map_homMk, hd, mapHomotopyCategory_map_homMk]))
  have hv : (restrictEdge P G d).edge =
      ((pre (nerveMap P)).app X).app _ d.edge :=
    Edge.ofEq_edge (d.map ((pre (nerveMap P)).app X))
      (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) G)
      (pre_app_app_ihomObj₀Equiv_symm (nerveMap P) H)
  rw [Edge.map_edge, Edge.map_edge, hv, he] at hh
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← pre_comm_ihom_map,
    NatTrans.comp_app_apply, hh]
  have hi := Edge.map_id pt(G) ((ihom (nerve D)).map q)
  rw [← hi, Edge.map_edge, ← NatTrans.comp_app_apply, ← pre_comm_ihom_map,
    NatTrans.comp_app_apply]
  have hj := congrArg Edge.edge (Edge.map_id pt(G) ((pre (nerveMap P)).app X))
  rw [Edge.map_edge, pre_app_app_ihomObj₀Equiv_symm] at hj
  rw [hj]
  exact (congrArg Edge.edge (Edge.map_id _ _)).symm

end Masullo.Complete.EInfinity.OperatorDescent.Strings
