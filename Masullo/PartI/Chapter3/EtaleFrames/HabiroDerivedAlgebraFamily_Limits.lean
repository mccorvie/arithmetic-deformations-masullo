module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import Mathlib.CategoryTheory.Category.ULift
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Limits in a quasicategory of functors

Paper: Complete I.1.6.4.3, p. 46. Limits of diagrams with parameters in an ordinary category exist
and are detected at each parameter, so limits at each parameter assemble to a functor with no further
coherence datum. Two limit cones over the same diagram have equivalent cone points, by an
equivalence compatible with every leg.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Pointwise

universe u

variable {K Y : SSet.{u}}

private theorem limitCone_iso_iff {P : SSet.{u}} (e : P ⟶ Y) [IsIso e]
    (c : join Δ[0] K ⟶ P) : IsLimitCone (c ≫ e) ↔ IsLimitCone c :=
  isLimitCone_comp_iff_of_rlp (fun _ _ _ _ ↦ inferInstance) c

/-- Restriction of parameters, followed by evaluation at a vertex. -/
theorem pre_eval {A B : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) :
    (MonoidalClosed.pre i).app Y ≫ evalAt x Y = evalAt (i.app _ x) Y := by
  rw [evalAt_eq, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp ((MonoidalClosed.pre i).app Y), ← lift_whiskerLeft_assoc,
    id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]

private theorem coCartesian_projection [Quasicategory Y] (B : SSet.{u}) :
    CoCartesianFibration (fst B Y) := by
  have hT := Limits.terminalIsTerminal (C := SSet.{u})
  have hi : InnerFibration (hT.from Y) := by
    rw [hT.hom_ext (hT.from Y) (Limits.terminal.from Y)]
    infer_instance
  have : CoCartesianFibration (hT.from Y) :=
    { hi with
      exists_isCoCartesian_lift := fun {x t} e ↦ by
        obtain rfl : (hT.from Y).app _ x = t :=
          SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
        exact ⟨x, .id x, (Edge.isEquivalence_iff_isCoCartesian _ _ hT).1 (Edge.isEquivalence_id x),
          SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩ }
  exact .of_isPullback (IsPullback.of_is_product' (tensorProductIsBinaryProduct B Y) hT).flip

section Base

variable {C : Type u} [Category.{u} C] (Y)

private noncomputable def fibreMap (s : (nerve C) _⦋0⦌) :
    (fiber (fst (nerve C) Y) s : SSet) ⟶ Y := (fiber _ s).ι ≫ snd _ _

private theorem isIso_fibreMap (s : (nerve C) _⦋0⦌) : IsIso (fibreMap Y s) := by
  let r' : Y ⟶ (fiber (fst (nerve C) Y) s : SSet) :=
    fiber.lift (lift (SSet.const s) (𝟙 Y)) _ s (lift_fst _ _)
  exact ⟨r', by
    rw [← cancel_mono (fiber _ s).ι, Category.assoc, fiber.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, comp_const]
      exact (fiber.ι_comp _ _).symm
    · rw [Category.assoc, lift_snd, Category.comp_id, fibreMap], by
    rw [fibreMap, fiber.lift_ι_assoc, lift_snd]⟩

private theorem eval_sections (s : (nerve C) _⦋0⦌) :
    (ihomOver.fstIso (𝟙 (nerve C)) Y).inv ≫ evalSection (fst (nerve C) Y) s ≫ fibreMap Y s =
      evalAt s Y := by
  have h₁ : lift (SSet.const s) (𝟙 _) ≫ (ihomOver.homEquiv
      (ihomOver.fstIso (𝟙 (nerve C)) Y).inv).val ≫ snd _ _ = evalAt s Y := by
    refine (congrArg (fun k ↦ lift (SSet.const s) (𝟙 _) ≫ k ≫ snd _ _)
      (ihomOver.homEquiv_fstIso_inv_coe (f := 𝟙 (nerve C)) Y)).trans ?_
    rw [lift_snd, evalAt_eq]
  rw [fibreMap, reassoc_of% (comp_evalSection_ι
    (p := fst (nerve C) Y) (ihomOver.fstIso (𝟙 (nerve C)) Y).inv s), h₁]

variable {Y}

private theorem limit_of_eval [Quasicategory Y]
    {c : join Δ[0] K ⟶ (ihom (nerve C)).obj Y} (h : ∀ s, IsLimitCone (c ≫ evalAt s Y)) :
    IsLimitCone c := by
  have := coCartesian_projection (Y := Y) (nerve C)
  rw [← limitCone_iso_iff (ihomOver.fstIso (𝟙 (nerve C)) Y).inv c]
  refine isLimit_of_pointwise (p := fst (nerve C) Y) _ fun s ↦ ?_
  have := isIso_fibreMap Y s
  have h' := h s
  rw [← eval_sections, ← Category.assoc, ← Category.assoc, limitCone_iso_iff,
    isLimitCone_iff_exists (q := (join.inr _ _ ≫ c ≫
    (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) ≫ evalSection _ s) (by simp only [Category.assoc])] at h'
  obtain ⟨d, hd, hd'⟩ := h'
  exact ⟨d, hd, by rw [hd', Equiv.apply_symm_apply]⟩

private theorem exists_limit_of_eval [Quasicategory Y] (q : K ⟶ (ihom (nerve C)).obj Y)
    (h : ∀ s, ∃ e : join Δ[0] K ⟶ Y, join.inr _ _ ≫ e = q ≫ evalAt s Y ∧ IsLimitCone e) :
    ∃ c, join.inr _ _ ≫ c = q ∧ ∀ s, IsLimitCone (c ≫ evalAt s Y) := by
  have := coCartesian_projection (Y := Y) (nerve C)
  let i := ihomOver.fstIso (𝟙 (nerve C)) Y
  have hp (s : (nerve C) _⦋0⦌) :
      ∃ e, slice.IsLimit ((q ≫ i.inv) ≫ evalSection (fst (nerve C) Y) s) e := by
    obtain ⟨e, he, he'⟩ := h s
    have := isIso_fibreMap Y s
    have hq : join.inr _ _ ≫ e ≫ inv (fibreMap Y s) =
        (q ≫ i.inv) ≫ evalSection (fst (nerve C) Y) s := by
      rw [← Category.assoc, he, IsIso.comp_inv_eq, ← eval_sections]
      simp only [Category.assoc, i]
    obtain ⟨d, hd, -⟩ := (isLimitCone_iff_exists hq).1 ((limitCone_iso_iff _ _).2 he')
    exact ⟨d, hd⟩
  obtain ⟨d, -, hd⟩ := exists_isLimit_of_pointwise (p := fst (nerve C) Y) (q ≫ i.inv) hp
  refine ⟨(slice.objEquiv d).val ≫ i.hom, ?_, fun s ↦ ?_⟩
  · rw [← Category.assoc, (slice.objEquiv d).property, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · obtain ⟨e, he, he'⟩ := hd s
    have := isIso_fibreMap Y s
    have h₁ : ((slice.objEquiv d).val ≫ i.hom) ≫ evalAt s Y =
        (slice.objEquiv e).val ≫ fibreMap Y s := by
      rw [he', ← eval_sections]
      simp only [Category.assoc, i, Iso.hom_inv_id_assoc]
    rw [h₁, limitCone_iso_iff, isLimitCone_objEquiv]
    exact he

end Base

end Pointwise

section Parameters

variable {K Y : SSet.{1}} {C : Type 1} [Category.{0} C]

-- The parameter category enters with small morphism sets. Raise their universe.
private def raise (C : Type 1) [Category.{0} C] : nerve C ⟶ nerve (ULiftHom.{1} C) where
  app _ := ↾fun x ↦ x ⋙ ULiftHom.up
  naturality _ _ _ := rfl

private def lower (C : Type 1) [Category.{0} C] : nerve (ULiftHom.{1} C) ⟶ nerve C where
  app _ := ↾fun x ↦ x ⋙ ULiftHom.down
  naturality _ _ _ := rfl

private theorem raise_lower : raise C ≫ lower C = 𝟙 _ := rfl

private theorem lower_raise : lower C ≫ raise C = 𝟙 _ := rfl

private theorem isIso_pre_lower : IsIso ((MonoidalClosed.pre (lower C)).app Y) :=
  ⟨(MonoidalClosed.pre (raise C)).app Y, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, raise_lower, MonoidalClosed.pre_id]
    rfl, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, lower_raise, MonoidalClosed.pre_id]
    rfl⟩

private theorem lower_vertex (s : (nerve (ULiftHom.{1} C)) _⦋0⦌) :
    ∃ c : C, (lower C).app _ s = nerveEquiv.symm c :=
  ⟨nerveEquiv ((lower C).app _ s), (Equiv.symm_apply_apply _ _).symm⟩

/-- Paper: Complete I.1.6.4.3, p. 46. A cone of families of objects is a limit cone when it is one
at every parameter. -/
theorem isLimitCone_of_evalAt [Quasicategory Y] {c : join Δ[0] K ⟶ (ihom (nerve C)).obj Y}
    (h : ∀ s : C, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y)) : IsLimitCone c := by
  have := isIso_pre_lower (C := C) (Y := Y)
  rw [← limitCone_iso_iff ((MonoidalClosed.pre (lower C)).app Y) c]
  refine limit_of_eval fun s ↦ ?_
  obtain ⟨t, ht⟩ := lower_vertex s
  rw [Category.assoc, pre_eval, ht]
  exact h t

/-- Paper: Complete I.1.6.4.3, p. 46. **Limits with parameters.** If a diagram of families has a
limit at every object of the parameter category, these limits assemble to one limit cone of families.
No compatibility between the chosen limits is needed. -/
theorem exists_isLimitCone_of_evalAt [Quasicategory Y] (q : K ⟶ (ihom (nerve C)).obj Y)
    (h : ∀ s : C, ∃ e : join Δ[0] K ⟶ Y,
      join.inr _ _ ≫ e = q ≫ evalAt (nerveEquiv.symm s) Y ∧ IsLimitCone e) :
    ∃ c, join.inr _ _ ≫ c = q ∧ IsLimitCone c ∧
      ∀ s : C, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y) := by
  have := isIso_pre_lower (C := C) (Y := Y)
  let i := (MonoidalClosed.pre (lower C)).app Y
  obtain ⟨c, hc, hl⟩ := exists_limit_of_eval (q ≫ i) fun s ↦ by
    obtain ⟨t, ht⟩ := lower_vertex s
    obtain ⟨e, he, he'⟩ := h t
    exact ⟨e, by rw [he, Category.assoc, pre_eval, ht], he'⟩
  have hs (s : C) : IsLimitCone ((c ≫ inv i) ≫ evalAt (nerveEquiv.symm s) Y) := by
    have e : (c ≫ inv i) ≫ evalAt (nerveEquiv.symm s) Y =
        c ≫ evalAt ((raise C).app _ (nerveEquiv.symm s)) Y := by
      have h : i ≫ evalAt ((raise C).app _ (nerveEquiv.symm s)) Y = evalAt (nerveEquiv.symm s) Y :=
        pre_eval (lower C) _
      rw [Category.assoc, ← h, IsIso.inv_hom_id_assoc]
    rw [e]
    exact hl _
  exact ⟨c ≫ inv i, by rw [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id], isLimitCone_of_evalAt hs, hs⟩

end Parameters

section Legs

universe u

variable {K Y Y' : SSet.{u}}

/-- The cone point of a coherent cone. -/
@[expose] noncomputable def apex (c : join Δ[0] K ⟶ Y) : Y _⦋0⦌ := SSet.yonedaEquiv (join.inl _ _ ≫ c)

theorem apex_comp (c : join Δ[0] K ⟶ Y) (f : Y ⟶ Y') : apex (c ≫ f) = f.app _ (apex c) := by
  rw [apex, ← Category.assoc, SSet.yonedaEquiv_comp, apex]

/-- The leg of a coherent cone at a vertex of the diagram. -/
noncomputable def leg (c : join Δ[0] K ⟶ Y) (k : K _⦋0⦌) :
    Edge (apex c) ((join.inr _ _ ≫ c).app _ k) :=
  join.coneEdgeEquiv _ _ ⟨join.map (𝟙 _) (SSet.yonedaEquiv.symm k) ≫ c, by
    rw [join.inl_map_assoc, Category.id_comp, apex, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply], by
    rw [join.inr_map_assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]⟩

theorem leg_edge (c : join Δ[0] K ⟶ Y) (k : K _⦋0⦌) :
    (leg c k).edge = SSet.yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫
      join.map (𝟙 _) (SSet.yonedaEquiv.symm k) ≫ c) :=
  join.coneEdgeEquiv_apply_edge _ _ _

theorem leg_comp (c : join Δ[0] K ⟶ Y) (f : Y ⟶ Y') (k : K _⦋0⦌) :
    (leg (c ≫ f) k).edge = ((leg c k).map f).edge := by
  rw [Edge.map_edge, leg_edge, leg_edge, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

/-- The leg of a cone over a specified diagram `q`. -/
noncomputable def legOver {q : K ⟶ Y} (c : join Δ[0] K ⟶ Y) (hc : join.inr _ _ ≫ c = q) (k : K _⦋0⦌) :
    Edge (apex c) (q.app _ k) :=
  (leg c k).ofEq rfl (congrArg (fun f : K ⟶ Y ↦ f.app _ k) hc)

theorem legOver_edge {q : K ⟶ Y} (c : join Δ[0] K ⟶ Y) (hc : join.inr _ _ ≫ c = q) (k : K _⦋0⦌) :
    (legOver c hc k).edge = (leg c k).edge := by rfl

theorem legOver_map {q : K ⟶ Y} (c : join Δ[0] K ⟶ Y) (hc : join.inr _ _ ≫ c = q) (f : Y ⟶ Y')
    (hf : join.inr _ _ ≫ c ≫ f = q ≫ f) (k : K _⦋0⦌) :
    (legOver (c ≫ f) hf k).edge = ((legOver c hc k).map f).edge := by
  rw [legOver_edge, leg_comp, Edge.map_edge, Edge.map_edge, legOver_edge]

section Comparison

variable {q : K ⟶ Y}

-- An edge of the slice is a family of triangles, one for each vertex of the diagram.
private theorem triangle_faces (σ : join Δ[1] K ⟶ Y) (k : K _⦋0⦌) :
    ∃ t : Y _⦋2⦌, Y.δ 2 t = SSet.yonedaEquiv (join.inl _ _ ≫ σ) ∧
      (∀ i : Fin 2, Y.δ i.castSucc t =
        (leg (join.map (stdSimplex.δ i) (𝟙 K) ≫ σ : join Δ[0] K ⟶ Y) k).edge) := by
  let u : (Δ[2] : SSet.{u}) ⟶ Y := (join.joinVertexIso ⦋1⦌).inv ≫
    join.map (𝟙 _) (SSet.yonedaEquiv.symm k) ≫ σ
  refine ⟨SSet.yonedaEquiv u, ?_, fun i ↦ ?_⟩
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    have h := join.joinVertexInl_comp_joinVertexIso_inv_assoc.{u} ⦋1⦌
      (join.map (𝟙 _) (SSet.yonedaEquiv.symm k) ≫ σ)
    rw [SimplexCategory.joinVertexInl_mk] at h
    refine h.trans ?_
    rw [join.inl_map_assoc]
    exact Category.id_comp _
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [leg_edge]
    refine congrArg SSet.yonedaEquiv ?_
    have h := join.joinVertex_map_comp_joinVertexIso_inv_assoc.{u} (SimplexCategory.δ i)
      (join.map (𝟙 _) (SSet.yonedaEquiv.symm k) ≫ σ)
    rw [SimplexCategory.joinVertex_map_δ] at h
    refine h.trans ?_
    have h₀ : (join.joinVertexIso.{u} ⦋0⦌).inv = (join.stdSimplexIso 0 0).inv :=
      congrArg Iso.inv (join.joinVertexIso_zero.trans join.coneIso_zero)
    refine (congrArg (· ≫ _) h₀).trans (congrArg ((join.stdSimplexIso 0 0).inv ≫ ·) ?_)
    rw [← Category.assoc, ← Category.assoc, ← join.map_comp, ← join.map_comp]
    erw [Category.comp_id, Category.id_comp]

/-- Paper: Complete I.1.6.4.3, p. 46. Every cone maps to a limit cone over the same diagram, by an
arrow of cone points compatible with every leg. The arrow is an equivalence when the source is a
limit cone too. -/
theorem exists_apex_comparison [Quasicategory Y] {c c' : join Δ[0] K ⟶ Y}
    (hc : join.inr _ _ ≫ c = q) (hc' : join.inr _ _ ≫ c' = q) (h' : IsLimitCone c') :
    ∃ E : Edge (apex c) (apex c'), (IsLimitCone c → E.IsEquivalence) ∧
      ∀ k, Nonempty (E.CompStruct (legOver c' hc' k) (legOver c hc k)) := by
  obtain ⟨d, hd⟩ : ∃ d : (slice q) _⦋0⦌, (slice.objEquiv d).val = c :=
    ⟨slice.objEquiv.symm ⟨c, hc⟩, congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
  obtain ⟨d', hd'⟩ : ∃ d : (slice q) _⦋0⦌, (slice.objEquiv d).val = c' :=
    ⟨slice.objEquiv.symm ⟨c', hc'⟩, congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
  have hl' : slice.IsLimit q d' := (isLimitCone_objEquiv d').1 (hd'.symm ▸ h')
  obtain ⟨e⟩ := hl'.nonempty_edge d
  have h₀ : (slice.π q).app _ d = apex c := by rw [slice.π_app, hd, apex]
  have h₁ : (slice.π q).app _ d' = apex c' := by rw [slice.π_app, hd', apex]
  let σ := (slice.objEquiv e.edge).val
  have s₀ : join.map (stdSimplex.δ 0) (𝟙 K) ≫ σ = c' :=
    (slice.objEquiv_map_coe (SimplexCategory.δ 0).op e.edge).symm.trans
      ((congrArg (fun x ↦ (slice.objEquiv x).val) e.tgt_eq).trans hd')
  have s₁ : join.map (stdSimplex.δ 1) (𝟙 K) ≫ σ = c :=
    (slice.objEquiv_map_coe (SimplexCategory.δ 1).op e.edge).symm.trans
      ((congrArg (fun x ↦ (slice.objEquiv x).val) e.src_eq).trans hd)
  refine ⟨(e.map (slice.π q)).ofEq h₀ h₁, fun h ↦ ?_, fun k ↦ ?_⟩
  · rw [Edge.isEquivalence_ofEq_iff]
    exact (slice.IsLimit.isEquivalence ((isLimitCone_objEquiv d).1 (hd.symm ▸ h)) hl' e).map _
  · obtain ⟨t, ht, hi⟩ := triangle_faces σ k
    refine ⟨Edge.CompStruct.mk t (ht.trans ?_) ((hi 0).trans ?_) ((hi 1).trans ?_)⟩
    · exact (slice.π_app _).symm
    · rw [s₀, legOver_edge]
    · rw [s₁, legOver_edge]

end Comparison

end Legs

end Masullo.Complete.EInfinity.SectionLimit
