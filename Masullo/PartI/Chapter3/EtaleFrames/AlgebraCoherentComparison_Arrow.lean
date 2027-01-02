module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraCoherentComparison_Vertices

/-!
# The class of the arrow between vertex limits

Paper: Complete I.3.5.5.1, pp. 107–108. Identify the operation by comparing the entire
transformation on the base of two parallel cones.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

theorem IsIdentity.equivalence [X.Quasicategory] {x y : X _⦋0⦌} {e : Edge x y} (h : IsIdentity e) :
    e.IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  obtain ⟨p, h⟩ := h
  rw [h]
  infer_instance

theorem components_identity {F G : X ⟶ Y} (e : Edge ((ihomObj₀Equiv X Y).symm F)
    ((ihomObj₀Equiv X Y).symm G)) (x : X _⦋0⦌)
    (h : IsIdentity (e.map (evalAt x Y))) :
    ∃ p, componentsOf (homMk e) x = eqToHom p := by
  obtain ⟨p,hp⟩ := h
  unfold componentsOf
  rw [mapHomotopyCategory_map_homMk, hp]
  erw [eqToHom_trans, eqToHom_trans]
  exact ⟨_, rfl⟩

theorem parallel_identity [Y.Quasicategory] {F G : X ⟶ Y}
    (e : Edge ((ihomObj₀Equiv X Y).symm F) ((ihomObj₀Equiv X Y).symm G))
    (h : ∀ x, IsIdentity (e.map (evalAt x Y)))
    {x y : X _⦋0⦌} (a : Edge x y) :
    Arrow.mk (homMk (a.map F)) = Arrow.mk (homMk (a.map G)) := by
  have hq := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt e).mpr
    (fun z => (h z).equivalence)
  have ht : Comparison F G (componentsOf (homMk e)) :=
    comparison_iff.mpr ⟨_, hq.isIso_homotopyCategoryHomMk, rfl⟩
  obtain ⟨p, hp⟩ := components_identity e x (h x)
  obtain ⟨q, hq⟩ := components_identity e y (h y)
  have he := ht.natural a
  rw [hp, hq] at he
  have := congrArg Arrow.mk he
  rwa [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp] at this

theorem arrow_of_edge {x y x' y' : X _⦋0⦌} (a : Edge x y) (b : Edge x' y')
    (h : a.edge = b.edge) : Arrow.mk (homMk a) = Arrow.mk (homMk b) := by
  have hs : x = x' := a.src_eq.symm.trans ((congrArg (X.δ 1) h).trans b.src_eq)
  have ht : y = y' := a.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans b.tgt_eq)
  subst x' y'
  exact congrArg (fun e => Arrow.mk (homMk e)) (Edge.ext h)

theorem identity_arrow [Y.Quasicategory] {v w : ((ihom Δ[1]).obj Y) _⦋0⦌}
    (e : Edge v w) (h : ∀ i : Fin 2, IsIdentity (e.map (evalAt (stdSimplex.obj₀Equiv.symm i) Y)))
    {x y : Y _⦋0⦌} (a b : Edge x y)
    (ha : SSet.yonedaEquiv (ihomObj₀Equiv _ _ v) = a.edge)
    (hb : SSet.yonedaEquiv (ihomObj₀Equiv _ _ w) = b.edge) :
    homMk a = homMk b := by
  obtain ⟨F,rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  obtain ⟨G,rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective w
  rw [Equiv.apply_symm_apply] at ha hb
  have he := parallel_identity e (fun x => by
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact h i) (Edge.mk' (SSet.yonedaEquiv (𝟙 Δ[1])))
  have hl : Arrow.mk (homMk a) = Arrow.mk (homMk ((Edge.mk' (SSet.yonedaEquiv (𝟙 Δ[1]))).map F)) := by
    apply arrow_of_edge
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.id_comp, ha]
  have hr : Arrow.mk (homMk b) = Arrow.mk (homMk ((Edge.mk' (SSet.yonedaEquiv (𝟙 Δ[1]))).map G)) := by
    apply arrow_of_edge
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.id_comp, hb]
  exact Arrow.mk_injective _ _ (hl.trans (he.trans hr.symm))

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
