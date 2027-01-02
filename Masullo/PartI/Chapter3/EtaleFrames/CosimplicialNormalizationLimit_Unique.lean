module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cone
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Transport

/-!
# Uniqueness of a limit cone, with its legs

Paper: Complete I.1.6.4.3, p. 46.
Two limit cones over the same diagram have equivalent cone points, compatibly with all legs.
-/

public section
noncomputable section

open CategoryTheory TauCeti SSet SSet.HomotopyCategory Opposite Simplicial MonoidalCategory

namespace Masullo.Complete.EInfinity.SectionLimit

open Holim.Splice

variable {K B : SSet.{1}}

/-- The triangle over a vertex of the base in a map from a cylinder of cones. -/
private def triangle (τ : join Δ[1] K ⟶ B) (κ : K _⦋0⦌) : B _⦋2⦌ :=
  SSet.yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
    join.map (𝟙 Δ[1]) (SSet.yonedaEquiv.symm κ) ≫ τ)

private theorem face_iso (i : Fin 3) (j : Fin 2) (h : star
    (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom
      (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom = (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom) :
    SSet.stdSimplex.δ i ≫ (join.stdSimplexIso.{1} 1 0).inv =
      (join.stdSimplexIso 0 0).inv ≫ join.map (SSet.stdSimplex.δ j) (𝟙 Δ[0]) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  have := map_stdSimplexIso (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌) (𝟙 ⦋0⦌)
  rw [h, CategoryTheory.Functor.map_id] at this
  exact this.symm

private theorem face_triangle (τ : join Δ[1] K ⟶ B) (κ : K _⦋0⦌) (i : Fin 3) (j : Fin 2)
    (h : star (SimplexCategory.δ j : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom
      (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom = (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom) :
    B.δ i (triangle τ κ) = ((joinLeg κ).map (join.map (SSet.stdSimplex.δ j) (𝟙 K) ≫ τ)).edge := by
  refine (SSet.yonedaEquiv_naturality _ _).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp ((join.stdSimplexIso 0 0).inv ≫
    join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm κ)) (join.map (SSet.stdSimplex.δ j) (𝟙 K) ≫ τ))
  refine congrArg SSet.yonedaEquiv ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (face_iso i j h)).trans ?_)
  simp only [Category.assoc, ← join.map_comp_assoc, Category.id_comp, Category.comp_id]

private theorem face_last (τ : join Δ[1] K ⟶ B) (κ : K _⦋0⦌) :
    B.δ 2 (triangle τ κ) = SSet.yonedaEquiv (join.inl Δ[1] K ≫ τ) := by
  refine (SSet.yonedaEquiv_naturality _ _).trans (congrArg SSet.yonedaEquiv ?_)
  have : SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ (join.stdSimplexIso.{1} 1 0).inv =
      join.inl Δ[1] Δ[0] := by
    rw [Iso.comp_inv_eq, inl_stdSimplexIso]
    refine congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    decide
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) this).trans ?_)
  rw [join.inl_map_assoc, Category.id_comp]

theorem cylinder_leg (τ : join Δ[1] K ⟶ B) {c d : join Δ[0] K ⟶ B}
    (h₁ : join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ = c)
    (h₀ : join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ = d)
    (h : join.inr _ _ ≫ c = join.inr _ _ ≫ d) :
    ∃ e : Edge (c.app (op ⦋0⦌) (joinApex K)) (d.app (op ⦋0⦌) (joinApex K)),
      e.edge = SSet.yonedaEquiv (join.inl Δ[1] K ≫ τ) ∧
        ∀ κ : K _⦋0⦌, homMk ((joinLeg κ).map c) = homMk e ≫ homMk ((joinLeg κ).map d) ≫ eqToHom (congrArg
          (fun g : K ⟶ B ↦ HomotopyCategory.mk (g.app (op ⦋0⦌) κ)) h.symm) := by
  subst h₀ h₁
  have key (j : Fin 2) : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ join.inl Δ[1] K ≫ τ) =
      (join.map (SSet.stdSimplex.δ j) (𝟙 K) ≫ τ).app (op ⦋0⦌) (joinApex K) := by
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [join.inl_map_assoc]
  let e : Edge ((join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ).app (op ⦋0⦌) (joinApex K))
      ((join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ).app (op ⦋0⦌) (joinApex K)) :=
    Edge.mk (SSet.yonedaEquiv (join.inl Δ[1] K ≫ τ))
      ((SSet.yonedaEquiv_naturality _ _).trans (key 1))
      ((SSet.yonedaEquiv_naturality _ _).trans (key 0))
  refine ⟨e, rfl, fun κ ↦ ?_⟩
  have hv : (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ).app (op ⦋0⦌)
      ((join.inr Δ[0] K).app (op ⦋0⦌) κ) = (join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ).app (op ⦋0⦌)
        ((join.inr Δ[0] K).app (op ⦋0⦌) κ) :=
    congrArg (fun g : K ⟶ B ↦ g.app (op ⦋0⦌) κ) h.symm
  have h₂ := homMk_cast rfl hv ((joinLeg κ).map (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ))
    (Edge.mk _ ((joinLeg κ).map (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ)).src_eq
      (((joinLeg κ).map (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ)).tgt_eq.trans hv)) rfl
  rw [eqToHom_refl, Category.id_comp] at h₂
  refine Eq.trans ?_ (congrArg (homMk e ≫ ·) h₂.symm)
  let g : Edge _ _ := Edge.mk _ ((joinLeg κ).map (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ)).src_eq
    (((joinLeg κ).map (join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ)).tgt_eq.trans hv)
  have hs : e.CompStruct g ((joinLeg κ).map (join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ)) :=
    Edge.CompStruct.mk (triangle τ κ) (face_last τ κ)
      (face_triangle τ κ 0 0 (OrderHom.ext _ _ (by decide)))
      (face_triangle τ κ 1 1 (OrderHom.ext _ _ (by decide)))
  exact (homMk_comp_homMk hs).symm

/-- **Uniqueness of limit cones.** Two limit cones over the same diagram have equivalent cone
points, and the equivalence is compatible with the legs. -/
theorem exists_leg_comparison [Quasicategory B] {c d : join Δ[0] K ⟶ B} (hc : IsLimitCone c)
    (hd : IsLimitCone d) (h : join.inr _ _ ≫ c = join.inr _ _ ≫ d) :
    ∃ φ : HomotopyCategory.mk (c.app (op ⦋0⦌) (joinApex K)) ⟶
        HomotopyCategory.mk (d.app (op ⦋0⦌) (joinApex K)), IsIso φ ∧
      ∀ κ : K _⦋0⦌, homMk ((joinLeg κ).map c) = φ ≫ homMk ((joinLeg κ).map d) ≫ eqToHom (congrArg
        (fun g : K ⟶ B ↦ HomotopyCategory.mk (g.app (op ⦋0⦌) κ)) h.symm) := by
  obtain ⟨x, hx, hx'⟩ := (isLimitCone_iff_exists rfl).1 hc
  obtain ⟨y, hy, hy'⟩ := (isLimitCone_iff_exists h.symm).1 hd
  obtain ⟨a⟩ := hy.nonempty_edge x
  have ha := hx.isEquivalence hy a
  let τ := (slice.objEquiv a.edge).val
  have h₁ : join.map (SSet.stdSimplex.δ 1) (𝟙 K) ≫ τ = c :=
    ((slice.objEquiv_map_coe _ _).symm.trans
      (congrArg (fun z ↦ (slice.objEquiv z).val) a.src_eq)).trans hx'
  have h₀ : join.map (SSet.stdSimplex.δ 0) (𝟙 K) ≫ τ = d :=
    ((slice.objEquiv_map_coe _ _).symm.trans
      (congrArg (fun z ↦ (slice.objEquiv z).val) a.tgt_eq)).trans hy'
  obtain ⟨e, he, hκ⟩ := cylinder_leg τ h₁ h₀ h
  exact ⟨homMk e, ((Edge.isEquivalence_iff_of_edge_eq
    (e' := a.map (slice.π _)) (he.trans (slice.π_app a.edge).symm)).2
        (ha.map (slice.π _))).isIso_homotopyCategoryHomMk, hκ⟩

end Masullo.Complete.EInfinity.SectionLimit
