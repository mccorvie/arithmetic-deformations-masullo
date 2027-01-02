module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Alike
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Comparisons of diagrams with their components

Paper: Complete I.1.6.4.3, p. 46.
A comparison of two maps to a quasicategory is a homotopy which traces out equivalences. We record
the classes of its edges in the homotopy category. A limit cone is transported along a comparison
of the diagrams, and the comparison of the cones extends the given one.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open SSet SSet.HomotopyCategory

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

variable {A B C K : SSet.{u}}

private theorem track_end (H : Δ[1] ⊗ A ⟶ B) (x : A _⦋0⦌) (i j : Fin 2)
    (h : (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm j) :
    B.δ i (track H x) = (atEnd j A ≫ H).app _ x := by
  have e : track H x = H.app _ ((lift (𝟙 Δ[1]) (SSet.const x)).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      := by
    rw [track, ← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [e]
  refine (NatTrans.naturality_apply H (SimplexCategory.δ i).op _).symm.trans
    (congrArg (H.app _) (Prod.ext h ?_))
  refine (NatTrans.naturality_apply (SSet.const x : Δ[1] ⟶ A) (SimplexCategory.δ i).op
    (SSet.yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_
  exact (congrArg (fun f ↦ A.map f x) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (A.map_id_apply _ x)

/-- The source of the edge traced out by a vertex. -/
theorem track_source (H : Δ[1] ⊗ A ⟶ B) (x : A _⦋0⦌) :
    B.δ 1 (track H x) = (atEnd 0 A ≫ H).app _ x :=
  track_end H x 1 0 (SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)

/-- The target of the edge traced out by a vertex. -/
theorem track_target (H : Δ[1] ⊗ A ⟶ B) (x : A _⦋0⦌) :
    B.δ 0 (track H x) = (atEnd 1 A ≫ H).app _ x :=
  track_end H x 0 1 (SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)

/-- The edge traced out by a vertex, between given ends. -/
@[expose] def trackEdge {u v : A ⟶ B} (H : Δ[1] ⊗ A ⟶ B) (h₀ : atEnd 0 A ≫ H = u)
    (h₁ : atEnd 1 A ≫ H = v) (x : A _⦋0⦌) : Edge (u.app _ x) (v.app _ x) :=
  Edge.mk (track H x) ((track_source H x).trans (by rw [h₀]))
    ((track_target H x).trans (by rw [h₁]))

/-- A family of morphisms of the homotopy category between the values of two maps. -/
abbrev Components (u v : A ⟶ B) : Type u :=
  ∀ x : A _⦋0⦌, (HomotopyCategory.mk (u.app _ x) ⟶ HomotopyCategory.mk (v.app _ x))

/-- A family of morphisms of the homotopy category is a comparison of two maps when it consists of
the classes of the edges of a homotopy which traces out equivalences. -/
@[expose] def Comparison (u v : A ⟶ B) (t : Components u v) : Prop :=
  ∃ (H : Δ[1] ⊗ A ⟶ B) (h₀ : atEnd 0 A ≫ H = u) (h₁ : atEnd 1 A ≫ H = v), Invertible H ∧
    ∀ x, t x = homMk (trackEdge H h₀ h₁ x)

theorem Comparison.isIso [Quasicategory B] {u v : A ⟶ B} {t : Components u v}
    (h : Comparison u v t) (x : A _⦋0⦌) : IsIso (t x) := by
  obtain ⟨H, h₀, h₁, hH, ht⟩ := h
  rw [ht]
  exact ((Edge.isEquivalence_iff_of_edge_eq (e := trackEdge H h₀ h₁ x)
    (e' := Edge.mk' (track H x)) rfl).2 (hH x)).isIso_homotopyCategoryHomMk

theorem Comparison.pre {u v : A ⟶ B} {t : Components u v} (h : Comparison u v t) (k : C ⟶ A) :
    Comparison (k ≫ u) (k ≫ v) fun x ↦ t (k.app _ x) := by
  obtain ⟨H, h₀, h₁, hH, ht⟩ := h
  refine ⟨Δ[1] ◁ k ≫ H, by rw [← Category.assoc, atEnd_natural, Category.assoc, h₀],
    by rw [← Category.assoc, atEnd_natural, Category.assoc, h₁], hH.whisker k, fun x ↦ ?_⟩
  exact (ht _).trans (congrArg homMk (Edge.ext (track_whisker k H x).symm))

theorem Comparison.post {u v : A ⟶ B} {t : Components u v} (h : Comparison u v t) (k : B ⟶ C) :
    Comparison (u ≫ k) (v ≫ k) fun x ↦ (mapHomotopyCategory k).map (t x) := by
  obtain ⟨H, h₀, h₁, hH, ht⟩ := h
  refine ⟨H ≫ k, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁], hH.comp k, fun x ↦ ?_⟩
  exact (congrArg _ (ht _)).trans (congrArg homMk (Edge.ext (track_comp H k x).symm))

/-- The components of a morphism in the homotopy category of maps. -/
@[expose] def componentsOf {u v : A ⟶ B}
    (φ : HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm u) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm v)) : Components u v := fun x ↦
  eqToHom (congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm x u).symm) ≫
    (mapHomotopyCategory (evalAt x B)).map φ ≫
      eqToHom (congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm x v))

/-- The class of an edge does not depend on the names of its ends. -/
theorem homMk_cast {x y x' y' : B _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hy) = homMk e' := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem cast_cast {E : Type*} [Category* E] {a a' a'' b b' b'' : E} (h₁ : a'' = a')
    (h₂ : a' = a) (h₃ : b = b') (h₄ : b' = b'') (f : a ⟶ b) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ f ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄
  simp

theorem componentsOf_homMk {u v : A ⟶ B}
    (e : Edge ((ihomObj₀Equiv A B).symm u) ((ihomObj₀Equiv A B).symm v)) (x : A _⦋0⦌)
    (e' : Edge (u.app _ x) (v.app _ x)) (h : (e.map (evalAt x B)).edge = e'.edge) :
    componentsOf (homMk e) x = homMk e' :=
  homMk_cast (evalAt_app_ihomObj₀Equiv_symm x u) (evalAt_app_ihomObj₀Equiv_symm x v)
    (e.map (evalAt x B)) e' h

private theorem atEnd_flip (j : Fin 2) : atEnd j A ≫ (β_ Δ[1] A).hom =
    lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
  ext : 1 <;> simp [atEnd]

private theorem evalAt_flip {u v : A ⟶ B} (H : SSet.Homotopy u v) (x : A _⦋0⦌) :
    (((ihomEdgeEquiv u v).symm H).map (evalAt x B)).edge = track ((β_ Δ[1] A).hom ≫ H.h) x := by
  rw [ihomEdgeEquiv_symm_map_evalAt_edge, track]
  congr 1

theorem comparison_iff [Quasicategory B] {u v : A ⟶ B} {t : Components u v} :
    Comparison u v t ↔ ∃ φ, IsIso φ ∧ t = componentsOf φ := by
  constructor
  · rintro ⟨H, h₀, h₁, hH, ht⟩
    let G : SSet.Homotopy u v := SSet.Homotopy.mk' ((β_ A Δ[1]).hom ≫ H)
      ((congrArg (· ≫ (β_ A Δ[1]).hom ≫ H) (atEnd_flip (A := A) 0)).symm.trans (by
        rw [Category.assoc, SymmetricCategory.symmetry_assoc, h₀]))
      ((congrArg (· ≫ (β_ A Δ[1]).hom ≫ H) (atEnd_flip (A := A) 1)).symm.trans (by
        rw [Category.assoc, SymmetricCategory.symmetry_assoc, h₁]))
    have hG : (β_ Δ[1] A).hom ≫ G.h = H := by
      change (β_ Δ[1] A).hom ≫ (β_ A Δ[1]).hom ≫ H = H
      rw [SymmetricCategory.symmetry_assoc]
    let e := (ihomEdgeEquiv u v).symm G
    have he : e.IsEquivalence := by
      refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
      exact (Edge.isEquivalence_iff_of_edge_eq ((evalAt_flip G x).trans (by rw [hG]; rfl))).2 (hH x)
    refine ⟨homMk e, he.isIso_homotopyCategoryHomMk, funext fun x ↦ (ht x).trans ?_⟩
    exact (componentsOf_homMk e x _ ((evalAt_flip G x).trans (by rw [hG]; rfl))).symm
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨e, rfl⟩ := homMk_surjective φ
    have he : e.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 hφ
    let G := ihomEdgeEquiv u v e
    have hG : (ihomEdgeEquiv u v).symm G = e := Equiv.symm_apply_apply _ _
    refine ⟨(β_ Δ[1] A).hom ≫ G.h, ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [← Category.assoc, atEnd_flip]
      exact G.h₀
    · rw [← Category.assoc, atEnd_flip]
      exact G.h₁
    · refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map (evalAt x B)) ?_).2
        ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 he x)
      exact (evalAt_flip G x).symm.trans (congrArg (fun e' ↦ (Edge.map e' (evalAt x B)).edge) hG)
    · exact componentsOf_homMk e x _ ((congrArg (fun e' ↦ (Edge.map e' (evalAt x B)).edge)
        hG).symm.trans (evalAt_flip G x))

private theorem comp_cast {E : Type*} [Category* E] {a a' b b' c c' : E} (ha : a' = a) (hb : b = b')
    (hc : c = c') (f : a ⟶ b) (g : b ⟶ c) : eqToHom ha ≫ (f ≫ g) ≫ eqToHom hc =
      (eqToHom ha ≫ f ≫ eqToHom hb) ≫ (eqToHom hb.symm ≫ g ≫ eqToHom hc) := by
  subst ha hb hc
  simp

theorem componentsOf_comp {u v w : A ⟶ B}
    (φ : HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm u) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm v))
    (ψ : HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm v) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm w)) (x : A _⦋0⦌) :
    componentsOf (φ ≫ ψ) x = componentsOf φ x ≫ componentsOf ψ x := by
  exact (congrArg (fun f ↦ _ ≫ f ≫ _) ((mapHomotopyCategory (evalAt x B)).map_comp φ ψ)).trans
    (comp_cast _ (congrArg HomotopyCategory.mk (evalAt_app_ihomObj₀Equiv_symm x v)) _ _ _)

theorem Comparison.trans [Quasicategory B] {u v w : A ⟶ B} {s : Components u v}
    {t : Components v w} (h : Comparison u v s) (h' : Comparison v w t) :
    Comparison u w fun x ↦ s x ≫ t x := by
  obtain ⟨φ, _, rfl⟩ := comparison_iff.1 h
  obtain ⟨ψ, _, rfl⟩ := comparison_iff.1 h'
  exact comparison_iff.2 ⟨φ ≫ ψ, inferInstance, funext fun x ↦ (componentsOf_comp φ ψ x).symm⟩

theorem Comparison.symm [Quasicategory B] {u v : A ⟶ B} {t : Components u v}
    (h : Comparison u v t) : ∃ s : Components v u, Comparison v u s ∧
      ∀ x, t x ≫ s x = 𝟙 _ ∧ s x ≫ t x = 𝟙 _ := by
  obtain ⟨φ, _, rfl⟩ := comparison_iff.1 h
  have hid (w : A ⟶ B) (x : A _⦋0⦌) : componentsOf (𝟙 (HomotopyCategory.mk
      ((ihomObj₀Equiv A B).symm w))) x = 𝟙 _ := by
    rw [componentsOf, CategoryTheory.Functor.map_id]
    exact (congrArg _ (Category.id_comp _)).trans (eqToHom_trans _ _)
  refine ⟨componentsOf (inv φ), comparison_iff.2 ⟨_, inferInstance, rfl⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← componentsOf_comp, IsIso.hom_inv_id, hid]
  · rw [← componentsOf_comp, IsIso.inv_hom_id, hid]

theorem Alike.exists_comparison [Quasicategory B]
    {u v : A ⟶ B} (h : Alike u v) : ∃ t, Comparison u v t :=
  ⟨_, comparison_iff.2 ⟨h.some.hom, inferInstance, rfl⟩⟩

private theorem ev_vertex (z : A _⦋0⦌) (u : A ⟶ B) :
    ((ihom.ev A).app B).app (op ⦋0⦌) (z, (ihomObj₀Equiv A B).symm u) = u.app _ z := by
  refine Eq.trans ?_ (evalAt_app_ihomObj₀Equiv_symm z u)
  rw [evalAt_eq]
  refine congrArg (fun w ↦ ((ihom.ev A).app B).app (op ⦋0⦌) (w, (ihomObj₀Equiv A B).symm u)) ?_
  exact ((congrArg (fun f ↦ A.map f z) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (A.map_id_apply _ z)).symm

/-- The components of a comparison are natural. -/
theorem Comparison.natural [Quasicategory B] {u v : A ⟶ B} {t : Components u v}
    (h : Comparison u v t) {x y : A _⦋0⦌} (a : Edge x y) :
    homMk (a.map u) ≫ t y = t x ≫ homMk (a.map v) := by
  obtain ⟨φ, _, rfl⟩ := comparison_iff.1 h
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  let N : mapHomotopyCategory u ⟶ mapHomotopyCategory v :=
    eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm u).symm ≫ (ihomHoFunctor A B).map (homMk e) ≫
      eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm v)
  have hN (z : A _⦋0⦌) : N.app (HomotopyCategory.mk z) = componentsOf (homMk e) z := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ihomHoFunctor_map_homMk_app, eqToHom_app, eqToHom_app,
      componentsOf_homMk e z (Edge.mk (e.map (evalAt z B)).edge
        ((e.map (evalAt z B)).src_eq.trans (evalAt_app_ihomObj₀Equiv_symm z u))
        ((e.map (evalAt z B)).tgt_eq.trans (evalAt_app_ihomObj₀Equiv_symm z v))) rfl]
    refine (cast_cast _ _ _ _ _).trans (homMk_cast ?_ ?_ _ _ ?_)
    · exact ev_vertex z u
    · exact ev_vertex z v
    · change _ = (evalAt z B).app _ e.edge
      rw [evalAt_eq]
      exact congrArg (fun w ↦ ((ihom.ev A).app B).app (op ⦋1⦌) (w, e.edge))
        (const_app_one z e.edge).symm
  have := N.naturality (homMk a)
  rw [hN, hN] at this
  exact this

/-- A natural transformation whose components become equivalences gives a comparison. -/
theorem comparison_of_transformation {E E' : Type u} [Category.{0} E] [Category.{0} E']
    {F G : E ⥤ E'} (τ : F ⟶ G) [Quasicategory B] (q : nerve E' ⟶ B)
    (h : ∀ c, (Edge.mk' (q.app _ (ComposableArrows.mk₁ (τ.app c)))).IsEquivalence)
    (t : Components (nerveMap F ≫ q) (nerveMap G ≫ q))
    (ht : ∀ c : ComposableArrows E 0, ∃ e : Edge ((nerveMap F ≫ q).app _ c)
      ((nerveMap G ≫ q).app _ c), t c = homMk e ∧
        e.edge = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (c.obj 0)))) :
    Comparison (nerveMap F ≫ q) (nerveMap G ≫ q) t := by
  have key (κ : ComposableArrows E 0) :
      track (slide τ ≫ q) κ = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (κ.obj 0))) :=
    (track_comp _ _ _).trans (congrArg _ (track_slide τ κ))
  refine ⟨slide τ ≫ q, by rw [← Category.assoc, atEnd_slide_zero],
    by rw [← Category.assoc, atEnd_slide_one], fun (κ : ComposableArrows E 0) ↦ ?_,
    fun (κ : ComposableArrows E 0) ↦ ?_⟩
  · rw [key κ]
    exact h _
  · obtain ⟨e, he, he'⟩ := ht κ
    exact he.trans (congrArg homMk (Edge.ext (he'.trans (key κ).symm)))

section Leg

/-- The cone point. -/
@[expose] def joinApex (K : SSet.{u}) : (join Δ[0] K) _⦋0⦌ := SSet.yonedaEquiv (join.inl Δ[0] K)

/-- The edge from the cone point to a vertex of the base. -/
@[expose] def joinLeg (κ : K _⦋0⦌) : Edge (joinApex K) ((join.inr Δ[0] K).app _ κ) :=
  Edge.mk (SSet.yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm κ)))
    (by
      refine (SSet.yonedaEquiv_naturality _ _).trans (congrArg SSet.yonedaEquiv ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) join.δ_one_comp_stdSimplexIso_inv).trans ?_)
      rw [join.inl_map, Category.id_comp])
    (by
      refine (SSet.yonedaEquiv_naturality _ _).trans ?_
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm κ))
          join.δ_zero_comp_stdSimplexIso_inv).trans (join.inr_map _ _)))).trans ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

end Leg

/-- **Transport of a limit cone** along a comparison of diagrams. The comparison of the cones
extends the given one. -/
theorem Comparison.exists_isLimitCone [Quasicategory B] {f : K ⟶ B} {c : join Δ[0] K ⟶ B}
    (hc : IsLimitCone c) {t : Components (join.inr _ _ ≫ c) f}
    (h : Comparison (join.inr _ _ ≫ c) f t) :
    ∃ (e : join Δ[0] K ⟶ B) (he : join.inr _ _ ≫ e = f) (s : Components c e),
      IsLimitCone e ∧ Comparison c e s ∧
        ∀ x, t x = s ((join.inr _ _).app _ x) ≫
          eqToHom (congrArg (fun g : K ⟶ B ↦ HomotopyCategory.mk (g.app _ x)) he) := by
  obtain ⟨a, h₀, h₁, ha, ht⟩ := h
  obtain ⟨H, hH, -, hc₀, hi⟩ := extends_of_isTerminal (toUnit B)
    CartesianMonoidalCategory.isTerminalTensorUnit (join.inr Δ[0] K) (toUnit _) c a
    (toUnit_unique _ _) (toUnit_unique _ _) h₀ ha fun v ↦
      ⟨(Edge.id (c.app _ v)).edge, (Edge.isEquivalence_mk'_edge_iff _).2 (Edge.isEquivalence_id _),
          rfl⟩
  have he : join.inr _ _ ≫ atEnd 1 _ ≫ H = f := by
    rw [← Category.assoc, ← atEnd_natural, Category.assoc, hH, h₁]
  refine ⟨_, he, _, ?_, ⟨H, hc₀, rfl, hi, fun x ↦ rfl⟩, fun x ↦ ?_⟩
  · have : Alike c (atEnd 1 _ ≫ H) := hc₀ ▸ hi.alike
    exact this.related.isLimitCone_iff.1 hc
  · subst he
    rw [ht, eqToHom_refl, Category.comp_id]
    refine congrArg homMk (Edge.ext ?_)
    exact (congrArg (track · x) hH.symm).trans (track_whisker _ H x)

end Masullo.Complete.EInfinity.SectionLimit
