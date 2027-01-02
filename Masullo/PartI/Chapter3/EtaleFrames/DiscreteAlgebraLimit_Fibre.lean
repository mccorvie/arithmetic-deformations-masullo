module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Prism
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# A limit in a fibre is a limit relative to the base

Let `p : X ⟶ S` be a coCartesian fibration. A limit cone in a fibre of `p` is terminal among all
cones in `X` over that fibre diagram, relative to `S`: pushing along coCartesian edges reduces the
filling problem to the fibre. No limit has to be preserved by the transport functors of `p`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Fibre

variable {K X S : SSet.{u}}

private theorem exists_collapse (n : ℕ) (K : SSet.{u}) :
    ∃ c : join Δ[n] K ⟶ Δ[n], join.inl _ _ ≫ c = 𝟙 _ ∧
      join.inr _ _ ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  let x : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last n)
  have h := (isTerminalVertex_iff_rlp_monomorphisms_π x).1 (stdSimplex.isTerminalVertex_last n)
  have := isSplitEpi_of_rlp_monomorphisms h
  let s := section_ (slice.π (yonedaEquiv.symm x))
  have hs : s ≫ slice.π _ = 𝟙 _ := IsSplitEpi.id _
  refine ⟨join.map (𝟙 _) (stdSimplex.isTerminalObj₀.from K) ≫ (slice.homEquiv s).val, ?_, ?_⟩
  · rw [join.inl_map_assoc, Category.id_comp, ← slice.comp_π, hs]
  · rw [join.inr_map_assoc, (slice.homEquiv s).property, yonedaEquiv_symm_zero, comp_const]

/-- The retraction of `Δ[n] ⋆ K` onto `Δ[n]` which sends `K` to the last vertex. -/
noncomputable def collapse (n : ℕ) (K : SSet.{u}) : join Δ[n] K ⟶ Δ[n] :=
  (exists_collapse n K).choose

@[reassoc (attr := simp)]
theorem inl_collapse (n : ℕ) : join.inl _ _ ≫ collapse n K = 𝟙 _ :=
  (exists_collapse n K).choose_spec.1

@[reassoc (attr := simp)]
theorem inr_collapse (n : ℕ) : join.inr _ _ ≫ collapse n K =
    SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
  (exists_collapse n K).choose_spec.2

/-- The homotopy from the identity of `Δ[n]` to the constant map at the last vertex. -/
private def shrink (n : ℕ) : Δ[1] ⊗ Δ[n] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun j := if (stdSimplex.objEquiv z.1).toOrderHom j = 0 then
        (stdSimplex.objEquiv z.2).toOrderHom j else Fin.last n
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact h₂
        · exact Fin.le_last _
        · rw [hj] at h₁
          exact (hi (le_antisymm h₁ (Fin.zero_le _))).elim
        · exact le_rfl })
  naturality m m' f := by
    ext z
    rfl

private theorem shrink_apply (n : ℕ) {m : ℕ} (z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋m⦌)
    (j : Fin (m + 1)) : (shrink n).app _ z j = if z.1 j = 0 then z.2 j else Fin.last n := rfl

private theorem atEnd_zero_shrink (n : ℕ) : atEnd 0 _ ≫ shrink n = 𝟙 (Δ[n] : SSet.{u}) := by
  refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun j ↦ ?_
  rw [NatTrans.comp_app_apply]
  change (if (0 : Fin 2) = 0 then y j else Fin.last n) = y j
  rw [ite_eq_left rfl]

private theorem atEnd_one_shrink (n : ℕ) : atEnd 1 _ ≫ shrink n =
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[n] ⟶ (Δ[n] : SSet.{u})) := by
  refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun j ↦ ?_
  rw [NatTrans.comp_app_apply]
  change (if (1 : Fin 2) = 0 then y j else Fin.last n) = Fin.last n
  rw [ite_eq_right (by decide)]

private theorem const_shrink (n : ℕ) {Z : SSet.{u}} :
    Δ[1] ◁ (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Z ⟶ Δ[n]) ≫ shrink n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun j ↦ ?_
  rw [NatTrans.comp_app_apply]
  exact (shrink_apply n _ j).trans ((ite_eq_right_iff.2 fun _ ↦ rfl).trans rfl)

/-- The last vertex of the boundary of a simplex of positive dimension. -/
@[expose] def lastVertex (k : ℕ) : Δ[0] ⟶ (∂Δ[k + 1] : SSet.{u}) :=
  SSet.const ⟨stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)), by
    rw [boundary_obj_eq_univ 0 (k + 1)]; trivial⟩

@[reassoc]
theorem lastVertex_ι (k : ℕ) : lastVertex.{u} k ≫ ∂Δ[k + 1].ι =
    SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) := by
  rw [lastVertex, const_comp]
  rfl

theorem map_last_face (k : ℕ) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)) ≫ boundary.ι 0 =
      lastVertex.{u} k := by
  rw [← cancel_mono ∂Δ[k + 1].ι, lastVertex_ι, Category.assoc, boundary.ι_ι]
  refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun j ↦ ?_
  rfl

private theorem lastVertex_collapse (k : ℕ) :
    join.map (lastVertex k) (𝟙 K) ≫ join.map ∂Δ[k + 1].ι (𝟙 K) ≫ collapse (k + 1) K =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) := by
  apply join.hom_ext_stdSimplex
  · simp [join.inl_map_assoc, lastVertex_ι, comp_const]
  · simp [join.inr_map_assoc, comp_const]

private theorem mono_lastVertex (k : ℕ) : Mono (lastVertex.{u} k) :=
  stdSimplex.isTerminalObj₀.mono_from _

/-- A vertex of `Δ[k + 1] ⋆ K` which is the last vertex of `Δ[k + 1]` or a vertex of `K`. -/
private def late (k : ℕ) (K : SSet.{u}) : (join Δ[k + 1] K : SSet.{u}).Subcomplex :=
  Subcomplex.range (join.map (lastVertex k ≫ ∂Δ[k + 1].ι) (𝟙 K))

private theorem last_mem_late (k : ℕ) {n : ℕ} (c : Δ[n] ⟶ join Δ[k + 1] K)
    (hc : yonedaEquiv c ∉ (Subcomplex.range (join.map ∂Δ[k + 1].ι (𝟙 K))).obj _) :
    c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) ∈ (late k K).obj _ := by
  by_cases h : c ≫ join.π _ _ = SSet.const (stdSimplex.const 1 0 _)
  · obtain ⟨a, rfl⟩ := join.exists_comp_inl_eq_iff.2 h
    have ha : yonedaEquiv a ∉ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj _ := by
      intro ha
      refine hc ⟨(join.inl _ _).app _ ⟨_, ha⟩, ?_⟩
      rw [← NatTrans.comp_app_apply, join.inl_map, yonedaEquiv_comp]
      rfl
    have hlast : a.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) =
        stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) := by
      rw [mem_boundary_iff_notMem_range] at ha
      push Not at ha
      obtain ⟨i, hi⟩ := ha (Fin.last (k + 1))
      refine stdSimplex.ext _ _ fun j ↦ ?_
      rw [stdSimplex.hom_app_apply]
      refine le_antisymm (Fin.le_last _) ?_
      change Fin.last (k + 1) ≤ yonedaEquiv a (Fin.last n)
      rw [← hi]
      exact stdSimplex.monotone_apply _ (Fin.le_last i)
    refine ⟨(join.inl _ _).app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    rw [← NatTrans.comp_app_apply, join.inl_map, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact congrArg ((join.inl Δ[k + 1] K).app _) hlast.symm
  · have hw : c.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)) ∈
        (Subcomplex.range (join.inr Δ[k + 1] K)).obj _ := by
      rw [join.range_inr, ← notMem_joinFiber_zero_iff_mem_one, mem_joinFiber_iff]
      intro h₀
      apply h
      refine stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun i ↦ ?_
      have h₁ := h₀ 0
      rw [← NatTrans.comp_app_apply, stdSimplex.hom_app_apply] at h₁
      refine le_antisymm ?_ (Fin.zero_le _)
      exact (stdSimplex.monotone_apply _ (Fin.le_last i)).trans h₁.le
    obtain ⟨w, hw⟩ := hw
    refine ⟨(join.inr _ _).app _ w, ?_⟩
    rw [← hw, ← NatTrans.comp_app_apply, join.inr_map, Category.id_comp]

/-- Every vertex of `Δ[k + 1] ⋆ K` lies in `∂Δ[k + 1] ⋆ K`. -/
theorem vertex_mem (k : ℕ) (v : (join Δ[k + 1] K : SSet.{u}) _⦋0⦌) :
    v ∈ (Subcomplex.range (join.map ∂Δ[k + 1].ι (𝟙 K))).obj _ := by
  by_contra h
  have h' := last_mem_late k (yonedaEquiv.symm v) (by rwa [Equiv.apply_symm_apply])
  apply h
  have hv : (yonedaEquiv.symm v).app _ (stdSimplex.obj₀Equiv.symm (Fin.last 0)) = v := by
    have h₀ : stdSimplex.obj₀Equiv.symm (Fin.last 0) = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
    rw [h₀, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [hv] at h'
  obtain ⟨z, hz⟩ := h'
  refine ⟨(join.map (lastVertex k) (𝟙 K)).app _ z, ?_⟩
  rw [← NatTrans.comp_app_apply, ← join.map_comp, Category.id_comp]
  exact hz

/-- The cone classified by a map from a standard simplex to a slice. -/
theorem objEquiv_yonedaEquiv {C : SSet.{u}} {F : K ⟶ C} {n : ℕ} (g : Δ[n] ⟶ slice F) :
    (slice.objEquiv (yonedaEquiv g)).val = (slice.homEquiv g).val := by
  have h := slice.objEquiv_app_coe g (yonedaEquiv (𝟙 Δ[n]))
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.symm_apply_apply, join.map_id,
    Category.id_comp] at h
  exact h

/-- The total space of an inner fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_total [Quasicategory S] (p : X ⟶ S) [InnerFibration p] :
    Quasicategory X :=
  quasicategory_of_innerFibration p

/-- **A limit in a fibre is a limit relative to the base.** Let `β` be a simplex of the base with
last vertex `v`, let `F` be a diagram in the fibre over `v`, and let `c` be a limit cone over `F`
there. A family of cones over `F` in `X`, parametrized by the boundary of the simplex, lying over
`β`, and equal to `c` at the last vertex, extends to the simplex. -/
theorem exists_relative_fill [Quasicategory S] (p : X ⟶ S) [CoCartesianFibration p]
    {k : ℕ} (β : Δ[k + 1] ⟶ S) {v : S _⦋0⦌}
    (hv : β.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = v)
    (F : K ⟶ fiber p v) {c : (slice F) _⦋0⦌} (hc : slice.IsLimit F c)
    (t : join (∂Δ[k + 1] : SSet) K ⟶ X)
    (ht : t ≫ p = join.map ∂Δ[k + 1].ι (𝟙 K) ≫ collapse (k + 1) K ≫ β)
    (htc : join.map (lastVertex k) (𝟙 K) ≫ t = (slice.objEquiv c).val ≫ (fiber p v).ι) :
    ∃ s : join Δ[k + 1] K ⟶ X, join.map ∂Δ[k + 1].ι (𝟙 K) ≫ s = t ∧
      s ≫ p = collapse (k + 1) K ≫ β := by
  have := quasicategory_total p
  have := mono_lastVertex.{u} k
  let b₀ : Δ[1] ⊗ join Δ[k + 1] K ⟶ S := Δ[1] ◁ collapse (k + 1) K ≫ shrink (k + 1) ≫ β
  have hb₀ : atEnd 0 _ ≫ b₀ = collapse (k + 1) K ≫ β := by
    rw [← Category.assoc, atEnd_natural, Category.assoc, reassoc_of% atEnd_zero_shrink (k + 1)]
  have hb₁ : atEnd 1 _ ≫ b₀ = SSet.const v := by
    rw [← Category.assoc, atEnd_natural, Category.assoc, reassoc_of% atEnd_one_shrink (k + 1),
      const_comp, comp_const, hv]
  let i := join.map (lastVertex k) (𝟙 K)
  let j := join.map ∂Δ[k + 1].ι (𝟙 K)
  have hij : Δ[1] ◁ i ≫ Δ[1] ◁ j ≫ b₀ = SSet.const v := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, lastVertex_collapse, reassoc_of% const_shrink (k + 1), const_comp, hv]
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄⟩ := exists_push_mono p i (Δ[1] ◁ j ≫ b₀) t
    (by rw [ht, ← Category.assoc (atEnd 0 _), atEnd_natural, Category.assoc, hb₀])
    (snd _ _ ≫ i ≫ t)
    (by rw [hij, Category.assoc, htc, Category.assoc, fiber.ι_comp, comp_const, comp_const])
    (by rw [atEnd_snd_assoc]) (fun v ↦ track_snd_isCoCartesian p _ v)
  have hend : (atEnd 1 _ ≫ H) ≫ p = SSet.const v := by
    rw [Category.assoc, hH₂, ← Category.assoc, atEnd_natural, Category.assoc, hb₁, comp_const]
  let T := fiber.lift (atEnd 1 _ ≫ H) p v hend
  have hT : T ≫ (fiber p v).ι = atEnd 1 _ ≫ H := fiber.lift_ι _ _ _ _
  have hiT : i ≫ T = (slice.objEquiv c).val := by
    rw [← cancel_mono (fiber p v).ι, Category.assoc, hT, ← Category.assoc, ← atEnd_natural,
      Category.assoc, hH₁, atEnd_snd_assoc, htc]
  have hinr : join.inr (∂Δ[k + 1] : SSet) K ≫ T = F := by
    have h : join.inr (∂Δ[k + 1] : SSet) K = join.inr _ _ ≫ i := by
      rw [join.inr_map, Category.id_comp]
    rw [h, Category.assoc, hiT, (slice.objEquiv c).property]
  obtain ⟨g, hg⟩ := (isTerminalVertex_iff _).1 ((slice.isLimit_iff c).1 hc)
    (slice.homEquiv.symm ⟨T, hinr⟩) (by
      rw [yonedaEquiv_naturality, ← Category.assoc, map_last_face]
      apply slice.objEquiv.injective
      apply Subtype.ext
      rw [objEquiv_yonedaEquiv, slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← hiT])
  have hg' : j ≫ (slice.homEquiv g).val = T := by
    rw [← slice.homEquiv_comp_coe, ← hg, Equiv.apply_symm_apply]
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := exists_pull_mono p j b₀ ((slice.homEquiv g).val ≫ (fiber p v).ι)
    (by rw [hb₁, Category.assoc, fiber.ι_comp, comp_const]) H hH₂
    (by rw [← hT, ← hg', Category.assoc]) (vertex_mem k)
    (fun w ↦ w ∈ (late k K).obj _) (fun w hw ↦ by
      obtain ⟨z, hz⟩ := hw
      have hz' : i.app _ z = w := by
        apply (mono_iff_injective _).1 (inferInstance : Mono (j.app _))
        rw [← hz, ← NatTrans.comp_app_apply, ← join.map_comp, Category.id_comp]
      rw [← hz', ← track_whisker, hH₁]
      exact track_snd_isEquivalence _ _) (fun n c hc ↦ last_mem_late k c hc)
  refine ⟨atEnd 0 _ ≫ L, ?_, by rw [Category.assoc, hL₂, hb₀]⟩
  rw [← Category.assoc, ← atEnd_natural, Category.assoc, hL₁, hH₃]

end Fibre

end Masullo.Complete.EInfinity.SectionLimit
