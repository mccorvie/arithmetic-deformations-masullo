module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Transformations between limit cones

A natural transformation between two limit cones is an equivalence at the cone point as soon as it
is an equivalence on the diagram.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Pointwise

variable {K Y : SSet.{u}}

private theorem isLimitCone_comp_iff_of_isIso {P : SSet.{u}} (e : P ⟶ Y) [IsIso e]
    (c : join Δ[0] K ⟶ P) : IsLimitCone (c ≫ e) ↔ IsLimitCone c :=
  isLimitCone_comp_iff_of_rlp (fun _ _ _ _ ↦ inferInstance) c

private theorem pre_evalAt {A B : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) :
    (MonoidalClosed.pre i).app Y ≫ evalAt x Y = evalAt (i.app _ x) Y := by
  rw [evalAt_eq, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp ((MonoidalClosed.pre i).app Y), ← lift_whiskerLeft_assoc,
    id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]

private theorem coCartesian_fst [Quasicategory Y] (B : SSet.{u}) :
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

/-- A cone of functors on a nerve is a limit cone when its values are. -/
private theorem isLimitCone_of_evalAt_nerve [Quasicategory Y] {C : Type u} [Category.{u} C]
    {c : join Δ[0] K ⟶ (ihom (nerve C)).obj Y} (h : ∀ s, IsLimitCone (c ≫ evalAt s Y)) :
    IsLimitCone c := by
  have := coCartesian_fst (Y := Y) (nerve C)
  rw [← isLimitCone_comp_iff_of_isIso (ihomOver.fstIso (𝟙 (nerve C)) Y).inv c]
  refine isLimit_of_pointwise (p := fst (nerve C) Y) _ fun s ↦ ?_
  let r : (fiber (fst (nerve C) Y) s : SSet) ⟶ Y := (fiber _ s).ι ≫ snd _ _
  let r' : Y ⟶ (fiber (fst (nerve C) Y) s : SSet) :=
    fiber.lift (lift (SSet.const s) (𝟙 Y)) _ s (lift_fst _ _)
  have hr : IsIso r := ⟨r', by
    rw [← cancel_mono (fiber _ s).ι, Category.assoc, fiber.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, comp_const]
      exact (fiber.ι_comp _ _).symm
    · rw [Category.assoc, lift_snd, Category.comp_id], by
    rw [fiber.lift_ι_assoc, lift_snd]⟩
  have e : ((c ≫ (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) ≫ evalSection _ s) ≫ r =
      c ≫ evalAt s Y := by
    have h₁ : lift (SSet.const s) (𝟙 _) ≫ (ihomOver.homEquiv
        (ihomOver.fstIso (𝟙 (nerve C)) Y).inv).val ≫ snd _ _ = evalAt s Y := by
      refine (congrArg (fun k ↦ lift (SSet.const s) (𝟙 _) ≫ k ≫ snd _ _)
        (ihomOver.homEquiv_fstIso_inv_coe (f := 𝟙 (nerve C)) Y)).trans ?_
      rw [lift_snd, evalAt_eq]
    rw [Category.assoc, Category.assoc, reassoc_of% (comp_evalSection_ι
      (p := fst (nerve C) Y) (ihomOver.fstIso (𝟙 (nerve C)) Y).inv s), h₁]
  have h' := h s
  rw [← e, isLimitCone_comp_iff_of_isIso, isLimitCone_iff_exists (q := (join.inr _ _ ≫ c ≫
    (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) ≫ evalSection _ s) (by simp only [Category.assoc])] at h'
  obtain ⟨d, hd, hd'⟩ := h'
  exact ⟨d, hd, by rw [hd', Equiv.apply_symm_apply]⟩

/-- A cone of arrows is a limit cone when its source and target are. -/
theorem isLimitCone_of_ends [Quasicategory Y] {c : join Δ[0] K ⟶ (ihom Δ[1]).obj Y}
    (h : ∀ i : Fin 2, IsLimitCone (c ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y)) :
    IsLimitCone c := by
  let e := stdSimplex.isoNerve.{u} 1
  have : IsIso ((MonoidalClosed.pre e.inv).app Y) := ⟨(MonoidalClosed.pre e.hom).app Y, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id]
    rfl, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
    rfl⟩
  rw [← isLimitCone_comp_iff_of_isIso ((MonoidalClosed.pre e.inv).app Y) c]
  refine isLimitCone_of_evalAt_nerve fun s ↦ ?_
  obtain ⟨i, hi⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective (e.inv.app _ s)
  refine (congrArg IsLimitCone ?_).mp (h i)
  rw [Category.assoc, hi, pre_evalAt]

end Pointwise

section Transformation

variable {K Y : SSet.{u}} [Quasicategory Y]

/-- An arrow joined by a natural equivalence to an equivalence is an equivalence. -/
private theorem isEquivalence_of_related {f g : Δ[1] ⟶ Y} (h : Related f g)
    (hg : (Edge.mk' (yonedaEquiv g)).IsEquivalence) :
    (Edge.mk' (yonedaEquiv f)).IsEquivalence := by
  obtain ⟨H, rfl, rfl⟩ := h
  let e : Edge _ _ := Edge.mk' (yonedaEquiv H)
  have h₁ := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨isom Y, inferInstance⟩)
    (Y := ⟨Y, inferInstance⟩)
    (p := ObjectProperty.homMk ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y))
    (isom.rlp_evalAt 1)
  have he : e.IsEquivalence := (h₁.isEquivalence_map_iff e).1
    ((Edge.isEquivalence_iff_of_edge_eq (by simp [e, SSet.yonedaEquiv_comp])).1 hg)
  exact (Edge.isEquivalence_iff_of_edge_eq (by simp [e, SSet.yonedaEquiv_comp])).1
    (he.map ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y))

/-- The arrow classified by a vertex of the space of arrows of `Y`. -/
private theorem mem_isom_iff (v : ((ihom Δ[1]).obj Y) _⦋0⦌) :
    v ∈ (isom Y).obj _ ↔
      (Edge.mk' (yonedaEquiv (ihomObj₀Equiv Δ[1] Y v))).IsEquivalence := by
  have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    ext i
    fin_cases i <;> rfl
  rw [mem_isom_obj_zero_iff]
  refine Edge.isEquivalence_iff_of_edge_eq ?_
  rw [Edge.mk'_edge, Edge.mk'_edge, h, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The space of equivalences is closed under equivalence in the space of arrows. -/
private theorem mem_isom_of_edge {v w : ((ihom Δ[1]).obj Y) _⦋0⦌} (e : Edge v w)
    (he : e.IsEquivalence) (hw : w ∈ (isom Y).obj _) : v ∈ (isom Y).obj _ := by
  rw [mem_isom_iff] at hw ⊢
  exact isEquivalence_of_related (related_of_edge
    (e.ofEq (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)) hw

/-- **Transformations of limit cones.** A family of arrows between two limit cones is an
equivalence at the cone point as soon as it consists of equivalences on the diagram. -/
theorem apex_mem_isom_of_isLimitCone {c : join Δ[0] K ⟶ (ihom Δ[1]).obj Y}
    (h : ∀ i : Fin 2, IsLimitCone (c ≫ evalAt (stdSimplex.obj₀Equiv.symm i) Y))
    (hK : Subcomplex.range (join.inr _ _ ≫ c) ≤ isom Y) :
    yonedaEquiv (join.inl _ _ ≫ c) ∈ (isom Y).obj _ := by
  -- Extend the equivalences on the diagram to equivalences into the second cone.
  have : Mono (join.inr Δ[0] K) := inferInstance
  have hlift := isom.rlp_evalAt (C := Y) 1 _
    (MorphismProperty.monomorphisms.infer_property (join.inr Δ[0] K))
  have sq : CommSq (Subcomplex.lift _ hK) (join.inr Δ[0] K)
      ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y)
      (c ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y) :=
    ⟨by rw [Subcomplex.lift_ι_assoc, Category.assoc]⟩
  let c' := sq.lift
  have hc'₁ : join.inr _ _ ≫ c' ≫ (isom Y).ι = join.inr _ _ ≫ c := by
    rw [← Category.assoc, sq.fac_left, Subcomplex.lift_ι]
  have h₁ : IsLimitCone ((c' ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y) := by
    rw [Category.assoc, sq.fac_right]
    exact h 1
  have hrel : Related ((c' ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y)
      ((c' ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y) :=
    ⟨c', by simp, by simp⟩
  have hl' : IsLimitCone (c' ≫ (isom Y).ι) := isLimitCone_of_ends fun i ↦ by
    fin_cases i
    · exact hrel.isLimitCone_iff.2 h₁
    · exact h₁
  have hl : IsLimitCone c := isLimitCone_of_ends h
  rw [isLimitCone_iff_exists rfl] at hl
  rw [isLimitCone_iff_exists hc'₁] at hl'
  obtain ⟨d, hd, hd₁⟩ := hl
  obtain ⟨d', hd', hd'₁⟩ := hl'
  obtain ⟨e⟩ := hd'.nonempty_edge d
  have he := (hd.isEquivalence hd' e).map (slice.π _)
  have h₂ := mem_isom_of_edge _ he (by
    rw [slice.π_app, hd'₁, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact (yonedaEquiv (join.inl _ _ ≫ c')).property)
  rw [slice.π_app, hd₁] at h₂
  exact h₂

private theorem curry_mem_isom_iff {Z : SSet.{u}} (A : Δ[1] ⊗ Z ⟶ Y) (z : Z _⦋0⦌) :
    (curry A).app _ z ∈ (isom Y).obj _ ↔ (Edge.mk' (track A z)).IsEquivalence := by
  rw [mem_isom_iff, ihomObj₀Equiv_app, uncurry_curry]
  rfl

private theorem range_curry_le {Z : SSet.{u}} (A : Δ[1] ⊗ Z ⟶ Y)
    (h : ∀ z, (Edge.mk' (track A z)).IsEquivalence) : Subcomplex.range (curry A) ≤ isom Y := by
  rw [isom_def]
  refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun z ↦ ?_
  have := (curry_mem_isom_iff A z).2 (h z)
  rw [isom_def] at this
  exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 this

/-- The two ends of a family of equivalences are naturally equivalent. -/
theorem related_of_family {Z : SSet.{u}} (A : Δ[1] ⊗ Z ⟶ Y)
    (h : ∀ z, (Edge.mk' (track A z)).IsEquivalence) :
    Related (atEnd 0 _ ≫ A) (atEnd 1 _ ≫ A) :=
  ⟨Subcomplex.lift _ (range_curry_le A h), by rw [Subcomplex.lift_ι_assoc, curry_evalAt]; rfl,
    by rw [Subcomplex.lift_ι_assoc, curry_evalAt]; rfl⟩

/-- A transformation between two limit cones is an equivalence at the cone point when it is one on
the diagram. -/
theorem isEquivalence_apex {A : Δ[1] ⊗ join Δ[0] K ⟶ Y} (h₀ : IsLimitCone (atEnd 0 _ ≫ A))
    (h₁ : IsLimitCone (atEnd 1 _ ≫ A))
    (hK : ∀ k, (Edge.mk' (track A ((join.inr _ _).app _ k))).IsEquivalence) :
    (Edge.mk' (track A (yonedaEquiv (join.inl _ _)))).IsEquivalence := by
  rw [← curry_mem_isom_iff]
  have h := apex_mem_isom_of_isLimitCone (c := curry A) (fun i ↦ by
    rw [curry_evalAt]
    fin_cases i
    · exact h₀
    · exact h₁) (by
    rw [← curry_natural_left]
    exact range_curry_le _ fun k ↦ by
      rw [track_whisker]
      exact hK k)
  rwa [SSet.yonedaEquiv_comp] at h

end Transformation

end Masullo.Complete.EInfinity.SectionLimit
