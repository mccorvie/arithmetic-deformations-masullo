module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Inert
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Families
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Transformation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Limits of commutative algebras are created on underlying objects

Let `p` be a symmetric monoidal quasicategory and let `G` be a diagram of commutative algebras in
`p`. If the underlying diagram in the fibre over the singleton has a limit, then `G` has a limit,
and the underlying cone of that limit is a limit cone. The tensor product is not assumed to preserve
any limit. At each arity the limit is a tuple of limits. An active operation of the limit algebra is
given by the universal property of its target, and the inert operations are checked to be
coCartesian by comparing two limit cones.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet TauCeti CAlgEndpoint

section Families

variable {X S Z : SSet.{1}} {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t}

private theorem exists_transport_family (T : CoCartesianTransport p e) (c : Z ⟶ fiber p s) :
    ∃ P : Δ[1] ⊗ Z ⟶ X, P ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge ∧
      atEnd 0 _ ≫ P = c ≫ (fiber p s).ι ∧ atEnd 1 _ ≫ P = (c ≫ T.functor) ≫ (fiber p t).ι ∧
      ∀ z, (Edge.mk' (track P z)).IsCoCartesian p := by
  have h (i : Fin 2) : atEnd i Z ≫ (β_ _ _).hom ≫ c ▷ Δ[1] =
      c ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    ext : 1 <;> simp [atEnd]
  refine ⟨(β_ _ _).hom ≫ c ▷ Δ[1] ≫ T.homotopy, ?_, ?_, ?_, fun z ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, T.homotopy_comp]
    simp
  · rw [reassoc_of% h 0]
    exact congrArg (c ≫ ·) T.ι₀_homotopy
  · rw [reassoc_of% h 1, Category.assoc]
    exact congrArg (c ≫ ·) T.ι₁_homotopy
  · refine (T.isCoCartesian (c.app _ z)).of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, track]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext : 1 <;> simp

/-- Two coCartesian families over an edge with the same source have equivalent targets. -/
private theorem related_targets [Quasicategory S] [InnerFibration p] {P P' : Δ[1] ⊗ Z ⟶ X}
    (hP : P ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hP' : P' ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge) (h : atEnd 0 _ ≫ P = atEnd 0 _ ≫ P')
    (hc : ∀ z, (Edge.mk' (track P z)).IsCoCartesian p)
    (hc' : ∀ z, (Edge.mk' (track P' z)).IsCoCartesian p) {c c' : Z ⟶ fiber p t}
    (h₁ : atEnd 1 _ ≫ P = c ≫ (fiber p t).ι) (h₁' : atEnd 1 _ ≫ P' = c' ≫ (fiber p t).ι) :
    Related c c' := by
  have : Quasicategory (fiber p t : SSet) := inferInstance
  obtain ⟨A, hA₀, hA₁, hA⟩ := exists_comparison e P P' hP hP' h hc
  have := related_of_family A fun z ↦ (hA z).2 (hc' z)
  rwa [show atEnd 0 _ ≫ A = c by rw [← cancel_mono (fiber p t).ι, Category.assoc, hA₀, h₁],
    show atEnd 1 _ ≫ A = c' by rw [← cancel_mono (fiber p t).ι, Category.assoc, hA₁, h₁']] at this

end Families

section Vertices

/-- A vertex of a cone is the cone point or a vertex of the diagram. -/
private theorem vertex_cone {K : SSet.{1}} (v : (join Δ[0] K) _⦋0⦌) :
    v = SSet.yonedaEquiv (join.inl _ _) ∨ ∃ k, (join.inr _ _).app _ k = v := by
  by_cases h : v ∈ (Subcomplex.range (join.inr Δ[0] K)).obj _
  · exact Or.inr h
  · left
    rw [join.range_inr, ← notMem_joinFiber_zero_iff_mem_one, not_not, ← join.range_inl] at h
    obtain ⟨w, rfl⟩ := h
    have hw : w = SSet.yonedaEquiv (𝟙 _) :=
      SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hw, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- An inert map to the singleton is one of the projections. -/
private theorem exists_eq_projection {n : FinPointed.{1}} (v : n ⟶ FinPointed.mk 1)
    (hv : FinPointed.inert v) : ∃ i, v = FinPointed.ρ i := by
  obtain ⟨i, hi, hi'⟩ := ((FinPointed.inert_iff v).1 hv).existsUnique (j := 1) (by simp)
  have h₀ : i ≠ 0 := by
    rintro rfl
    simp at hi
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h₀
  refine ⟨k, FinPointed.hom_ext fun j ↦ ?_⟩
  rw [FinPointed.ρ_toFun]
  split_ifs with h
  · rw [h, hi]
  · by_contra h'
    exact h (hi' j (Fin.eq_one_of_ne_zero _ h'))

end Vertices

section Arities

variable {X K : SSet.{1}} {p : X ⟶ nerve FinPointed.{1}} [SSet.SymmetricMonoidal p]

/-- A cone at an arity is a limit cone exactly when its components are. -/
private theorem isLimitCone_arity_iff {n : FinPointed.{1}}
    (T : ∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i)))
    (c : join Δ[0] K ⟶ fiber p n.vertex) :
    IsLimitCone c ↔ ∀ i, IsLimitCone (c ≫ (T i).functor) := by
  have hT := (SSet.SymmetricMonoidal.isSegal (p := p)).isCategoricalEquivalence_piFunctor T
  have h (i) : (c ≫ CoCartesianTransport.piFunctor T) ≫ Limits.Pi.π _ i = c ≫ (T i).functor := by
    rw [Category.assoc]
    exact congrArg (c ≫ ·) (CoCartesianTransport.piFunctor_π T i)
  rw [← isLimitCone_comp_iff_of_isCategoricalEquivalence hT]
  exact ⟨fun hc i ↦ (congrArg IsLimitCone (h i)).mp (isLimitCone_pi hc i),
    fun hc ↦ isLimitCone_of_pi fun i ↦ (congrArg IsLimitCone (h i)).mpr (hc i)⟩

private theorem exists_transports (n : FinPointed.{1}) :
    Nonempty (∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i))) := by
  obtain ⟨T, -⟩ := (isSegal_iff p).mp (SSet.SymmetricMonoidal.isSegal (p := p)) n
  exact ⟨T⟩

/-- The limit at each arity is the tuple of the limits of the underlying objects. -/
private theorem exists_limit_arity (G : K ⟶ inertSections p) {c : join Δ[0] K ⟶ fiber p _}
    (hc : IsLimitCone c) (hG : join.inr _ _ ≫ c = G ≫ atArity p (FinPointed.mk 1))
    (n : FinPointed.{1}) :
    ∃ d, join.inr _ _ ≫ d = G ≫ atArity p n ∧ IsLimitCone d := by
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨T⟩ := exists_transports (p := p) n
  have hT := (SSet.SymmetricMonoidal.isSegal (p := p)).isCategoricalEquivalence_piFunctor T
  have h (i : Fin n.len) := ((related_projection i (T i)).pre G).exists_isLimitCone hc hG
  choose d hd hd' using h
  refine exists_isLimitCone_of_isCategoricalEquivalence hT (G ≫ atArity p n)
    (c := Limits.Pi.lift d) (isLimitCone_of_pi fun i ↦ ?_) (Limits.Pi.hom_ext _ _ fun i ↦ ?_)
  · exact (congrArg IsLimitCone (Limits.limit.lift_π (Limits.Fan.mk _ d) ⟨i⟩)).mpr (hd' i)
  · have h₁ : Limits.Pi.lift d ≫ Limits.Pi.π _ i = d i :=
      Limits.limit.lift_π (Limits.Fan.mk _ d) ⟨i⟩
    rw [Category.assoc, h₁, hd]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [Category.assoc]
    exact congrArg (fun g ↦ G ≫ atArity p n ≫ g) (CoCartesianTransport.piFunctor_π T i).symm

/-- The end of an inert coCartesian family starting at a limit cone is a limit cone. -/
private theorem isLimitCone_push {m n : FinPointed.{1}} (u : m ⟶ n) (hu : FinPointed.inert u)
    {c : join Δ[0] K ⟶ fiber p m.vertex} {c' : join Δ[0] K ⟶ fiber p n.vertex}
    (hc : IsLimitCone c) (P : Δ[1] ⊗ join Δ[0] K ⟶ X)
    (hP : P ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge)
    (h₀ : atEnd 0 _ ≫ P = c ≫ (fiber p _).ι) (h₁ : atEnd 1 _ ≫ P = c' ≫ (fiber p _).ι)
    (hcP : ∀ z, (Edge.mk' (track P z)).IsCoCartesian p) : IsLimitCone c' := by
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet) := inferInstance
  obtain ⟨T⟩ := exists_transports (p := p) n
  obtain ⟨T'⟩ := exists_transports (p := p) m
  rw [isLimitCone_arity_iff T]
  intro j
  obtain ⟨i, hi⟩ := exists_eq_projection (u ≫ FinPointed.ρ j)
    (MorphismProperty.comp_mem _ _ _ hu ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ j)))
  obtain ⟨Q, hQ, hQ₀, hQ₁, hcQ⟩ := exists_transport_family (T j) c'
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff u (FinPointed.ρ j) _).2 rfl
  obtain ⟨R, hR, hR₀, hR₁, hcR⟩ := exists_comp_family (p := p) t P Q hP hQ (h₁.trans hQ₀.symm) hcP hcQ
  obtain ⟨Q', hQ', hQ'₀, hQ'₁, hcQ'⟩ := exists_transport_family (T' i) c
  rw [hi] at hR
  exact (related_targets hR hQ' (hR₀.trans (h₀.trans hQ'₀.symm)) hcR hcQ' (hR₁.trans hQ₁)
    hQ'₁).isLimitCone_iff.2 ((isLimitCone_arity_iff T' c).1 hc i)

end Arities

section Creation

variable {X K : SSet.{1}} {p : X ⟶ nerve FinPointed.{1}}

private theorem exists_arrow {x y : (nerve FinPointed.{1}) _⦋0⦌} (e : Edge x y)
    (he : FinPointed.inert e.edge.hom) :
    ∃ (m n : FinPointed.{1}) (u : m ⟶ n), FinPointed.inert u ∧ x = m.vertex ∧ y = n.vertex ∧
      e.edge = (nerve.edgeMk u).edge := by
  have h : e.edge = (nerve.edgeMk e.edge.hom).edge :=
    ComposableArrows.ext₁ rfl rfl (by simp [ComposableArrows.hom])
  refine ⟨_, _, e.edge.hom, he, ?_, ?_, h⟩
  · exact e.src_eq.symm.trans ((congrArg _ h).trans (nerve.edgeMk e.edge.hom).src_eq)
  · exact e.tgt_eq.symm.trans ((congrArg _ h).trans (nerve.edgeMk e.edge.hom).tgt_eq)

private theorem atEnd_source {Z B : SSet.{1}} (F : B ⊗ Z ⟶ X) {x y : B _⦋0⦌} (e : Edge x y) :
    atEnd 0 _ ≫ SSet.yonedaEquiv.symm e.edge ▷ Z ≫ F = lift (SSet.const x) (𝟙 _) ≫ F := by
  have h : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, Edge.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  rw [atEnd, lift_whiskerRight_assoc, const_comp, h]

private theorem atEnd_target {Z B : SSet.{1}} (F : B ⊗ Z ⟶ X) {x y : B _⦋0⦌} (e : Edge x y) :
    atEnd 1 _ ≫ SSet.yonedaEquiv.symm e.edge ▷ Z ≫ F = lift (SSet.const y) (𝟙 _) ≫ F := by
  have h : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, Edge.δ_zero_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  rw [atEnd, lift_whiskerRight_assoc, const_comp, h]

private theorem map_edge_eq_track {Z B : SSet.{1}} (F : B ⊗ Z ⟶ X) {x y : B _⦋0⦌} (e : Edge x y)
    (z : Z _⦋0⦌) : (e.map (lift (𝟙 _) (SSet.const z) ≫ F)).edge =
      track (SSet.yonedaEquiv.symm e.edge ▷ Z ≫ F) z := by
  rw [track, lift_whiskerRight_assoc, Category.id_comp, Edge.map_edge,
    ← Category.comp_id (SSet.yonedaEquiv.symm e.edge), ← comp_const (SSet.yonedaEquiv.symm e.edge) z,
    ← comp_lift, Category.assoc, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

/-- **Limits of commutative algebras are created on underlying objects.** Let `p` be a symmetric
monoidal quasicategory and `G` a diagram of commutative algebras in `p`. If the underlying diagram
in the fibre over the singleton has a limit cone, then `G` has a limit cone, and its value at every
arity is a limit cone. The tensor product need not preserve limits. -/
theorem exists_isLimitCone_of_singleton [SSet.SymmetricMonoidal p] (G : K ⟶ inertSections p)
    {c : join Δ[0] K ⟶ fiber p (FinPointed.mk 1).vertex} (hc : IsLimitCone c)
    (hG : join.inr _ _ ≫ c = G ≫ atArity p (FinPointed.mk 1)) :
    ∃ d : join Δ[0] K ⟶ inertSections p, join.inr _ _ ≫ d = G ∧ IsLimitCone d ∧
      ∀ n, IsLimitCone (d ≫ atArity p n) := by
  have hpt (s : (nerve FinPointed.{1}) _⦋0⦌) :
      ∃ e, slice.IsLimit ((G ≫ (inertSections p).ι) ≫ evalSection p s) e := by
    obtain ⟨n, rfl⟩ : ∃ n : FinPointed.{1}, n.vertex = s := nerveEquiv.symm.surjective s
    obtain ⟨d, hd, hd'⟩ := exists_limit_arity G hc hG n
    rw [isLimitCone_iff_exists (q := (G ≫ (inertSections p).ι) ≫ evalSection p n.vertex)
      (by rw [hd, atArity_eq_evalSection, Category.assoc])] at hd'
    obtain ⟨e, he, -⟩ := hd'
    exact ⟨e, he⟩
  obtain ⟨d, hd, hd'⟩ := exists_isLimit_of_pointwise _ hpt
  let C := (slice.objEquiv d).val
  have hC : join.inr _ _ ≫ C = G ≫ (inertSections p).ι := (slice.objEquiv d).property
  have hlim (n : FinPointed.{1}) : IsLimitCone (C ≫ evalSection p n.vertex) := by
    obtain ⟨e, he, he'⟩ := hd' n.vertex
    rw [← he', isLimitCone_objEquiv]
    exact he
  let F := (ihomOver.homEquiv C).val
  have hF : F ≫ p = fst _ _ := (ihomOver.homEquiv C).property.trans (Category.comp_id _)
  -- The family of arrows over an inert map, at a vertex of the cone.
  have key {m n : FinPointed.{1}} (u : m ⟶ n) (hu : FinPointed.inert u) (v : (join Δ[0] K) _⦋0⦌) :
      (Edge.mk' (track (SSet.yonedaEquiv.symm (nerve.edgeMk u).edge ▷ _ ≫ F) v)).IsCoCartesian p := by
    let R := SSet.yonedaEquiv.symm (nerve.edgeMk u).edge ▷ join Δ[0] K ≫ F
    have hR : R ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge := by
      rw [Category.assoc, hF, whiskerRight_fst]
    have hK (k : K _⦋0⦌) : (Edge.mk' (track R ((join.inr _ _).app _ k))).IsCoCartesian p := by
      have h := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (G.app _ k).property
        (nerve.edgeMk u) hu
      refine h.of_edge_eq ?_
      have h₁ : (G.app _ k).val = C.app _ ((join.inr _ _).app _ k) := by
        rw [← NatTrans.comp_app_apply, hC]
        rfl
      rw [h₁, ihomOver.obj₀Equiv_app_coe]
      exact map_edge_eq_track F _ _
    have h₀ : atEnd 0 _ ≫ R = (C ≫ evalSection p m.vertex) ≫ (fiber p _).ι := by
      rw [Category.assoc, comp_evalSection_ι]
      exact atEnd_source F (nerve.edgeMk u)
    have h₁ : atEnd 1 _ ≫ R = (C ≫ evalSection p n.vertex) ≫ (fiber p _).ι := by
      rw [Category.assoc, comp_evalSection_ι]
      exact atEnd_target F (nerve.edgeMk u)
    obtain rfl | ⟨k, rfl⟩ := vertex_cone v
    swap
    · exact hK k
    obtain ⟨P, hP₁, hP, hP₀, hcP⟩ := exists_push_mono p (join.inr Δ[0] K)
      (fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge) (atEnd 0 _ ≫ R)
      (by rw [Category.assoc, hR]) (Δ[1] ◁ join.inr _ _ ≫ R) (by rw [Category.assoc, hR])
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) (atEnd_natural 0 _)).trans
        (Category.assoc _ _ _))) (fun k ↦ by
        rw [track_whisker]
        exact hK k)
    have : Quasicategory (fiber p n.vertex : SSet) := inferInstance
    obtain ⟨A, hA₀, hA₁, hA⟩ := exists_comparison (nerve.edgeMk u) P R hP hR hP₀ hcP
    refine (hA _).1 (isEquivalence_apex ?_ ?_ fun k ↦ (hA _).2 (hK k))
    · exact isLimitCone_push u hu (hlim m) P hP (hP₀.trans h₀) (hA₀.symm.trans
        (Category.assoc _ _ _).symm) hcP
    · refine (congrArg IsLimitCone ?_).mpr (hlim n)
      rw [← cancel_mono (fiber p n.vertex).ι, Category.assoc, hA₁, h₁]
  have hrange : Subcomplex.range C ≤ inertSections p := by
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun v x y e he ↦ ?_
    obtain ⟨m, n, u, hu, rfl, rfl, hu'⟩ := exists_arrow e he
    refine (key u hu v).of_edge_eq ?_
    rw [ihomOver.obj₀Equiv_app_coe]
    refine Eq.symm ((map_edge_eq_track F e v).trans ?_)
    rw [hu']
    rfl
  have hl : Subcomplex.lift C hrange ≫ (inertSections p).ι = C := Subcomplex.lift_ι _ _
  have hlim' (n : FinPointed.{1}) : IsLimitCone (Subcomplex.lift C hrange ≫ atArity p n) := by
    rw [atArity_eq_evalSection, ← Category.assoc, hl]
    exact hlim n
  exact ⟨Subcomplex.lift C hrange, by
    rw [← cancel_mono (inertSections p).ι, Category.assoc, hl, hC], isLimitCone_of_atArity hlim',
    hlim'⟩

end Creation

end Masullo.Complete.EInfinity.SectionLimit
