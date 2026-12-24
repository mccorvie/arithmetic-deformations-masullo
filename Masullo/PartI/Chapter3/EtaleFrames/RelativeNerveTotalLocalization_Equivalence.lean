module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Equivalence_Imports

/-!
# A criterion for comparison with a nonfibrant simplicial set

Extend the map on rectangles to the grids in a fibrant replacement of
the source. Reading the diagonal gives the inverse. The choices are
equivalent because the fibres of restriction are Kan complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc.Intervals

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet MorphismProperty
open scoped Simplicial

universe u
variable {X Y Z T : SSet.{u}}

/-- Postcompose grid diagrams. -/
@[expose] def gridsMap (f : X ⟶ Y) : grids X ⟶ grids Y where
  app _ := ↾fun t ↦ t ≫ f
  naturality _ _ _ := rfl

/-- Postcompose rectangle diagrams. -/
@[expose] def rectsMap (f : X ⟶ Y) : rects X ⟶ rects Y where
  app _ := ↾fun t ↦ t ≫ f
  naturality _ _ _ := rfl

private theorem post_res (f : X ⟶ Y) : gridsMap f ≫ res Y = res X ≫ rectsMap f := rfl
private theorem post_diag (f : X ⟶ Y) : gridsMap f ≫ diag Y = diag X ≫ f := rfl
private theorem post_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    rectsMap f ≫ rectsMap g = rectsMap (f ≫ g) := rfl

section Related

private def Related (f g : X ⟶ Y) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

private theorem vert {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    {x y : X _⦋0⦌} (e : Edge x y) (t : Y _⦋0⦌) (h : p.app _ e.edge = Y.σ 0 t) :
    e.IsEquivalence := by
  have := (rlp_monomorphisms_iff.mp hp).1
  let a := e.toSubcomplex (fiber p t) (mem_fiber_of_app_eq_map p t _ (SimplexCategory.σ 0) h)
  exact (Edge.isEquivalence_iff_of_edge_eq (e' := a.map (fiber p t).ι) rfl).mpr
    ((Edge.isEquivalence_of_kanComplex a).map _)

-- Adapted from the relative prism comparison of DerivedCAlgEndpoint.
private theorem related [Quasicategory Z] (f g : X ⟶ grids Z)
    (h : f ≫ res Z = g ≫ res Z) : Related (f ≫ diag Z) (g ≫ diag Z) := by
  have hp := res_rlp Z
  obtain ⟨H,hH⟩ := exists_homotopy_of_rlp_monomorphisms hp f g h
  let K : SSet.Homotopy (f ≫ diag Z) (g ≫ diag Z) :=
    .mk' (H.h ≫ diag Z) (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])
  refine SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨(ihomEdgeEquiv _ _).symm K,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_⟩
  have hv : (((ihomEdgeEquiv _ _).symm H).map (evalAt x _)).IsEquivalence := by
    apply vert hp _ ((f ≫ res Z).app _ x)
    rw [ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp,
      Category.assoc, hH, lift_fst_assoc, const_comp,
      σ_zero_eq_yonedaEquiv_const]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (hv.map (diag Z))
  rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge,
    ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  rfl

private theorem categorical [Quasicategory X] [Quasicategory Y]
    (f : X ⟶ Y) (g : Y ⟶ X) (h : Related (f ≫ g) (𝟙 X)) (h' : Related (g ≫ f) (𝟙 Y)) :
    QCat.IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  let F : (⟨X, inferInstance⟩ : QCat) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk f
  let G : (⟨Y, inferInstance⟩ : QCat) ⟶ ⟨X, inferInstance⟩ := ObjectProperty.homMk g
  obtain ⟨a, ha⟩ := SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h
  obtain ⟨b, hb⟩ := SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h'
  have i := QCat.nonempty_iso_of_isEquivalence (f := F ≫ G) (g := 𝟙 _) (α := a) ha
  have j := QCat.nonempty_iso_of_isEquivalence (f := G ≫ F) (g := 𝟙 _) (α := b) hb
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit i.some.symm j.some, rfl⟩

end Related

/-- A comparison is a categorical equivalence if it has a reverse
construction on rectangles, with both composites extending to grids
whose diagonals are the identities. No monicity is needed. -/
theorem equivalence [Quasicategory Y] (f : X ⟶ Y) (a : Y ⟶ rects X)
    (s : X ⟶ grids X) (t : Y ⟶ grids Y)
    (hs : s ≫ res X = f ≫ a) (ht : t ≫ res Y = a ≫ rectsMap f)
    (ds : s ≫ diag X = 𝟙 _) (dt : t ≫ diag Y = 𝟙 _) :
    SSet.IsLocalization f ∅ := by
  obtain ⟨E,i,p,hE,_,hi,e⟩ := exists_isLocalization_innerFibration ∅ f (by simp)
  have := isSplitEpi_of_rlp_monomorphisms (res_rlp E)
  let b := a ≫ rectsMap i ≫ section_ (res E)
  have hb : b ≫ res E = a ≫ rectsMap i := by
    unfold b
    rw [Category.assoc, Category.assoc, IsSplitEpi.id, Category.comp_id]
  have h₁ := related (f ≫ b) (s ≫ gridsMap i) (by
    rw [Category.assoc, hb, Category.assoc, post_res, ← Category.assoc s, hs, Category.assoc])
  have h₂ := related (b ≫ gridsMap p) t (by
    rw [Category.assoc, post_res, ← Category.assoc b, hb, Category.assoc, post_comp,e,ht])
  rw [Category.assoc f b, Category.assoc s, post_diag, ← Category.assoc s, ds, Category.id_comp] at h₁
  rw [Category.assoc b (gridsMap p), post_diag, dt] at h₂
  have h₃ : Related (p ≫ b ≫ diag E) (𝟙 E) := by
    apply (hi.nonempty_iso_comp_iff _ _).mp
    rw [← Category.assoc i,e,Category.comp_id]
    exact h₁
  rw [← e]
  apply (SSet.IsLocalization.comp_iff (categorical p (b ≫ diag E) h₃ ?_)).mpr hi
  rw [Category.assoc]
  exact h₂

end Masullo.Complete.EInfinity.TotalLoc.Intervals
