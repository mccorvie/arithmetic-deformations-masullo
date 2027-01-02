module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Glue
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Initial
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Filling a cell in the relative slice

Let `p : X ⟶ nerve C` be a coCartesian fibration and let `F : nerve C ⊗ K ⟶ X` be a family of
diagrams in the fibres. A family of cones over `F` parametrized by the boundary of a simplex, which
is a limit cone in the fibre over the last vertex, extends to the simplex.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section FibreDiagram

variable {K S X Z Z' : SSet.{u}} {p : X ⟶ S} {F : S ⊗ K ⟶ X}

/-- The diagram in the fibre over `s` given by a family of diagrams. -/
noncomputable def fibreDiagram (hF : F ≫ p = fst _ _) (s : S _⦋0⦌) : K ⟶ fiber p s :=
  fiber.lift (lift (SSet.const s) (𝟙 K) ≫ F) p s (by rw [Category.assoc, hF, lift_fst])

@[reassoc (attr := simp)]
theorem fibreDiagram_ι (hF : F ≫ p = fst _ _) (s : S _⦋0⦌) :
    fibreDiagram hF s ≫ (fiber p s).ι = lift (SSet.const s) (𝟙 K) ≫ F :=
  fiber.lift_ι _ _ _ _

private theorem fits_ray (z : Z ⟶ S) (v : Z _⦋0⦌) {s : S _⦋0⦌} (hs : z.app _ v = s) :
    Fits z (SSet.const s) (join.map (SSet.const v : Δ[0] ⟶ Z) (𝟙 K)) := fun T a n hn ↦ by
  obtain ⟨m, -, rfl⟩ := exists_vertex_part (SSet.const v) a n hn
  rw [Category.assoc, const_comp, comp_const, comp_const, hs]

/-- The map to the relative join given by the cone point `v` and the diagram in the fibre
over `s`. -/
noncomputable def ray (z : Z ⟶ S) (v : Z _⦋0⦌) {s : S _⦋0⦌} (hs : z.app _ v = s) :
    join Δ[0] K ⟶ relJoin K z :=
  pair (SSet.const s) (join.map (SSet.const v) (𝟙 K)) (fits_ray z v hs)

@[reassoc]
theorem ray_base (z : Z ⟶ S) (v : Z _⦋0⦌) {s : S _⦋0⦌} (hs : z.app _ v = s) :
    ray (K := K) z v hs ≫ relJoin.base z = SSet.const s := pair_base _ _ _

@[reassoc]
theorem ray_toJoin (z : Z ⟶ S) (v : Z _⦋0⦌) {s : S _⦋0⦌} (hs : z.app _ v = s) :
    ray (K := K) z v hs ≫ relJoin.toJoin z = join.map (SSet.const v) (𝟙 K) := pair_toJoin _ _ _

/-- The cone at the vertex `v` of a family of cones is a limit cone in the fibre. -/
@[expose] def Cones.LimitAt (hF : F ≫ p = fst _ _) {z : Z ⟶ S} (c : Cones p F z) (v : Z _⦋0⦌) :
    Prop :=
  ∃ (s : S _⦋0⦌) (hs : z.app _ v = s) (d : (slice (fibreDiagram hF s)) _⦋0⦌),
    slice.IsLimit _ d ∧ (slice.objEquiv d).val ≫ (fiber p s).ι = ray z v hs ≫ c.val

theorem Cones.limitAt_pull (hF : F ≫ p = fst _ _) {z : Z ⟶ S} {z' : Z' ⟶ S} (c : Cones p F z')
    (g : Z ⟶ Z') (hg : g ≫ z' = z) (v : Z _⦋0⦌) :
    (c.pull g hg).LimitAt hF v ↔ c.LimitAt hF (g.app _ v) := by
  have hv : z.app _ v = z'.app _ (g.app _ v) := by rw [← hg, NatTrans.comp_app_apply]
  have h {s : S _⦋0⦌} (hs : z.app _ v = s) (hs' : z'.app _ (g.app _ v) = s) :
      ray (K := K) z v hs ≫ relJoin.map g hg = ray z' (g.app _ v) hs' := by
    refine (pair_map g hg _ _ _).trans (pair_congr rfl ?_ _)
    rw [← join.map_comp, const_comp, Category.id_comp]
  constructor
  · rintro ⟨s, hs, d, hd, h₁⟩
    refine ⟨s, hv.symm.trans hs, d, hd, ?_⟩
    rw [h₁, Cones.pull_val, ← Category.assoc, h hs (hv.symm.trans hs)]
  · rintro ⟨s, hs, d, hd, h₁⟩
    refine ⟨s, hv.trans hs, d, hd, ?_⟩
    rw [h₁, Cones.pull_val, ← Category.assoc, h (hv.trans hs) hs]

/-- A vertex of the relative slice is a limit cone in its fibre. -/
@[expose] def IsLimitVertex (hF : F ≫ p = fst _ _) (x : (relSlice p F) _⦋0⦌) : Prop :=
  (realize hF (yonedaEquiv.symm x) rfl).LimitAt hF (yonedaEquiv (𝟙 Δ[0]))

theorem isLimitVertex_app_iff (hF : F ≫ p = fst _ _) (φ : Z ⟶ relSlice p F) {z : Z ⟶ S}
    (hz : φ ≫ relSlice.π p F = z) (v : Z _⦋0⦌) :
    IsLimitVertex hF (φ.app _ v) ↔ (realize hF φ hz).LimitAt hF v := by
  have h (ψ : Δ[0] ⟶ relSlice p F) (hψ : ψ = yonedaEquiv.symm v ≫ φ) {z' : Δ[0] ⟶ S}
      (hz' : ψ ≫ relSlice.π p F = z') :
      (realize hF ψ hz').LimitAt hF (yonedaEquiv (𝟙 Δ[0])) ↔ (realize hF φ hz).LimitAt hF v := by
    subst hψ
    have hg : yonedaEquiv.symm v ≫ z = z' := by rw [← hz', Category.assoc, hz]
    rw [← realize_pull hF φ hz (yonedaEquiv.symm v) hg, Cones.limitAt_pull,
      ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact h _ (yonedaEquiv_symm_comp _ _).symm rfl

end FibreDiagram

section JoinFill

variable {A B K L S X : SSet.{u}}

/-- Extending a cone along a left anodyne map of diagrams, relative to a monomorphism of
parameter spaces and an inner fibration. -/
private theorem exists_join_fill (p : X ⟶ S) [InnerFibration p] (j : A ⟶ B) [Mono j]
    (i : L ⟶ K) (hi : leftAnodyneExtensions i) (a : join A K ⟶ X) (b : join B L ⟶ X)
    (e : join B K ⟶ S) (hab : join.map j (𝟙 L) ≫ b = join.map (𝟙 A) i ≫ a)
    (ha : a ≫ p = join.map j (𝟙 K) ≫ e) (hb : b ≫ p = join.map (𝟙 B) i ≫ e) :
    ∃ g : join B K ⟶ X, join.map j (𝟙 K) ≫ g = a ∧ join.map (𝟙 B) i ≫ g = b ∧ g ≫ p = e := by
  let σ : K ⟶ X := join.inr A K ≫ a
  have hβ : join.inr B L ≫ b = i ≫ σ :=
    calc join.inr B L ≫ b = join.inr A L ≫ join.map j (𝟙 L) ≫ b := by
          rw [join.inr_map_assoc, Category.id_comp]
      _ = i ≫ σ := by rw [hab, join.inr_map_assoc]
  have hγ : join.inr B K ≫ e = σ ≫ p := by
    rw [Category.assoc, ha, join.inr_map_assoc, Category.id_comp]
  have sq : CommSq (slice.homEquiv.symm ⟨a, rfl⟩) j (slice.restrictionMap i p σ)
      (Limits.pullback.lift (slice.homEquiv.symm ⟨b, hβ⟩) (slice.homEquiv.symm ⟨e, hγ⟩)
        (slice.hom_ext (by simp [hb]))) :=
    ⟨Limits.pullback.hom_ext (slice.hom_ext (by simp [hab])) (slice.hom_ext (by simp [ha]))⟩
  have := slice.rlp_restrictionMap i hi p σ j (MorphismProperty.monomorphisms.infer_property j)
  have hl₁ := congrArg (fun F ↦ (slice.homEquiv F).val) sq.fac_left
  have hl₂ := congrArg (fun F ↦ (slice.homEquiv F).val) (sq.fac_right =≫ Limits.pullback.fst _ _)
  have hl₃ := congrArg (fun F ↦ (slice.homEquiv F).val) (sq.fac_right =≫ Limits.pullback.snd _ _)
  simp only [Category.assoc, slice.homEquiv_comp_restrictionMap_fst_coe,
    slice.homEquiv_comp_restrictionMap_snd_coe, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
    Equiv.apply_symm_apply] at hl₂ hl₃
  simp only [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at hl₁
  exact ⟨(slice.homEquiv sq.lift).val, hl₁, hl₂, hl₃⟩

end JoinFill

section Cell

variable {K K' S X : SSet.{u}} {k : ℕ}

private theorem map_collapse (n : ℕ) (g : K ⟶ K') :
    join.map (𝟙 _) g ≫ collapse n K' = collapse n K := by
  apply join.hom_ext_stdSimplex
  · rw [join.inl_map_assoc, Category.id_comp, inl_collapse, inl_collapse]
  · rw [join.inr_map_assoc, inr_collapse, inr_collapse, comp_const]

private theorem fits_collapse (β : Δ[k] ⟶ S) :
    Fits β (collapse k K ≫ β) (𝟙 (join Δ[k] K)) := fun T a n hn ↦ by
  rw [Category.comp_id] at hn
  rw [hn, Category.assoc, inl_collapse_assoc]

private theorem fits_collapse_boundary (β : Δ[k] ⟶ S) : Fits (∂Δ[k].ι ≫ β)
    (join.map ∂Δ[k].ι (𝟙 K) ≫ collapse k K ≫ β) (𝟙 (join (∂Δ[k] : SSet) K)) :=
  Fits.of_map ∂Δ[k].ι rfl (by
    rw [Category.id_comp]
    simpa only [Category.comp_id] using (fits_collapse β).comp (join.map ∂Δ[k].ι (𝟙 K)))

variable (K) in
/-- The inclusion of the diagram at the canonical vertex of the coslice. -/
private noncomputable def atRepeat (β : Δ[k] ⟶ S) : K ⟶ K ⊗ coslice β :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫ repeatLast β)

private theorem leftAnodyne_atRepeat {C : Type u} [Category.{u} C] (β : Δ[k] ⟶ nerve C) :
    leftAnodyneExtensions (atRepeat K β) := by
  let e : K ≅ K ⊗ Δ[0] :=
    { hom := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have h : atRepeat K β = e.hom ≫ K ◁ repeatLast β :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [atRepeat, e]) (by simp [atRepeat, e])
  have : IsIso e.hom := e.isIso_hom
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso leftAnodyneExtensions e.hom _).2
    ((leftAnodyne_repeatLast β).whiskerLeft K)

private theorem map_atRepeat_extend (β : Δ[k] ⟶ S) :
    join.map (𝟙 _) (atRepeat K β) ≫ join.map (𝟙 _) (snd _ _) ≫ extend β = collapse k K ≫ β := by
  rw [← join.map_comp_assoc, Category.id_comp, atRepeat, lift_snd, ← Category.id_comp (𝟙 Δ[k]),
    join.map_comp_assoc, map_extend, homEquiv_repeatLast, ← Category.assoc, map_collapse]

private theorem map_atRepeat_cellMap (β : Δ[k] ⟶ S) :
    join.map (𝟙 _) (atRepeat K β) ≫ cellMap K β = pair _ _ (fits_collapse β) := by
  refine relJoin_ext ?_ ?_
  · rw [Category.assoc, cellMap_base, map_atRepeat_extend, pair_base]
  · rw [Category.assoc, cellMap_toJoin, pair_toJoin, ← join.map_comp, atRepeat, lift_fst,
      Category.comp_id, join.map_id]

variable {C : Type u} [Category.{u} C] {p : X ⟶ nerve C} {F : nerve C ⊗ K ⟶ X}

/-- The cone along the constant extension of `β`, which starts the filling of the cell. -/
private theorem exists_start [CoCartesianFibration p] (hF : F ≫ p = fst _ _)
    (β : Δ[k] ⟶ nerve C) (c : Cones p F (∂Δ[k].ι ≫ β))
    (h₀ : k = 0 → ∃ d, slice.IsLimit (fibreDiagram hF
      (β.app _ (stdSimplex.obj₀Equiv.symm (Fin.last k)))) d)
    (hlast : ∀ v : (∂Δ[k] : SSet) _⦋0⦌, v.val = stdSimplex.obj₀Equiv.symm (Fin.last k) →
      c.LimitAt hF v) :
    ∃ b : join Δ[k] K ⟶ X, b ≫ p = collapse k K ≫ β ∧
      join.map ∂Δ[k].ι (𝟙 K) ≫ b = pair _ _ (fits_collapse_boundary β) ≫ c.val ∧
      (k = 0 → ∃ (s : nerve C _⦋0⦌) (d : (slice (fibreDiagram hF s)) _⦋0⦌),
        s = β.app _ (stdSimplex.obj₀Equiv.symm (Fin.last k)) ∧ slice.IsLimit _ d ∧
        (slice.objEquiv d).val ≫ (fiber p s).ι =
          join.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last k))) (𝟙 K) ≫ b) := by
  let last : (Δ[k] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last k)
  let a := pair _ _ (fits_collapse_boundary (K := K) β) ≫ c.val
  have ha : a ≫ p = join.map ∂Δ[k].ι (𝟙 K) ≫ collapse k K ≫ β := by
    rw [Category.assoc, c.property.1, pair_base]
  cases k with
  | zero =>
    obtain ⟨d, hd⟩ := h₀ rfl
    have hid : (𝟙 _ : Δ[0] ⟶ (Δ[0] : SSet.{u})) = SSet.const last :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hempty : ¬ (∂Δ[0] : SSet.{u}).Nonempty := by
      rintro ⟨z⟩
      exact ((le_of_eq boundary_zero) _ z.property).elim
    refine ⟨(slice.objEquiv d).val ≫ (fiber p _).ι, ?_, ?_, fun _ ↦ ⟨_, d, rfl, hd, ?_⟩⟩
    · rw [Category.assoc, fiber.ι_comp, comp_const, ← const_comp]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · have := join.isIso_inr (L := K) hempty
      rw [← cancel_epi (join.inr (∂Δ[0] : SSet) K), join.inr_map_assoc, Category.id_comp,
        ← Category.assoc, (slice.objEquiv d).property, fibreDiagram_ι]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      have h : join.inr (∂Δ[0] : SSet) K ≫ pair _ _ (fits_collapse_boundary β) =
          lift (SSet.const (β.app _ last)) (𝟙 K) ≫ relJoin.side _ := by
        refine relJoin_ext ?_ ?_
        · rw [Category.assoc, pair_base, Category.assoc, relJoin.side_base, lift_fst,
            join.inr_map_assoc, inr_collapse_assoc, Category.id_comp, const_comp]
        · rw [Category.assoc, pair_toJoin, Category.assoc, relJoin.side_toJoin, lift_snd_assoc,
            Category.comp_id, Category.id_comp]
      rw [h, Category.assoc, c.property.2]
    · rw [← hid, join.map_id, Category.id_comp]
  | succ k =>
    obtain ⟨s, hs, d, hd, h⟩ := hlast ((lastVertex k).app _ (yonedaEquiv (𝟙 _))) rfl
    obtain ⟨b, hb₁, hb₂⟩ := exists_relative_fill p β (v := s) hs (fibreDiagram hF s) hd a ha (by
      rw [h, ← Category.assoc]
      congr 1
      refine relJoin_ext ?_ ?_
      · rw [Category.assoc, pair_base, ray, pair_base]
        have h₂ : join.map (lastVertex k) (𝟙 K) ≫ join.map ∂Δ[k + 1].ι (𝟙 K) ≫
            collapse (k + 1) K = SSet.const last := by
          rw [← join.map_comp_assoc, lastVertex_ι]
          apply join.hom_ext_stdSimplex
          · rw [join.inl_map_assoc, inl_collapse, Category.comp_id, comp_const]
          · rw [join.inr_map_assoc, inr_collapse, comp_const, comp_const]
        rw [reassoc_of% h₂, const_comp]
        exact congrArg _ hs
      · rw [Category.assoc, pair_toJoin, ray, pair_toJoin, Category.comp_id]
        rfl)
    exact ⟨b, hb₂, hb₁, fun hk ↦ absurd hk (Nat.succ_ne_zero k)⟩

/-- **Filling a cell in the relative slice.** A family of cones over the boundary of a simplex `β`
of the base, whose value at the last vertex is a limit cone in the fibre, extends to `β`. If `β` is
a vertex, the extension can be chosen to be a limit cone, provided there is one. -/
theorem exists_cell_fill [CoCartesianFibration p] (hF : F ≫ p = fst _ _)
    (β : Δ[k] ⟶ nerve C) (c : Cones p F (∂Δ[k].ι ≫ β))
    (h₀ : k = 0 → ∃ d, slice.IsLimit (fibreDiagram hF
      (β.app _ (stdSimplex.obj₀Equiv.symm (Fin.last k)))) d)
    (hlast : ∀ v : (∂Δ[k] : SSet) _⦋0⦌, v.val = stdSimplex.obj₀Equiv.symm (Fin.last k) →
      c.LimitAt hF v) :
    ∃ c' : Cones p F β, c'.pull ∂Δ[k].ι rfl = c ∧ (k = 0 → ∀ v, c'.LimitAt hF v) := by
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := exists_start hF β c h₀ hlast
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_join_fill p ∂Δ[k].ι (atRepeat K β) (leftAnodyne_atRepeat β)
    (cellBoundary K β ≫ c.val) b (join.map (𝟙 _) (snd _ _) ≫ extend β) (by
      rw [hb₂]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      congr 1
      refine relJoin_ext ?_ ?_
      · rw [pair_base, Category.assoc, cellBoundary_base, ← map_atRepeat_extend,
          ← join.map_comp_assoc, ← join.map_comp_assoc, ← join.map_comp_assoc]
        simp
      · rw [pair_toJoin, Category.assoc, cellBoundary_toJoin, ← join.map_comp, atRepeat, lift_fst,
          Category.comp_id, join.map_id])
    (by rw [Category.assoc, c.property.1, cellBoundary_base, ← join.map_comp_assoc]; simp)
    (by rw [hb₁, map_atRepeat_extend])
  have hpo := isPushout_cell (K := K) β
  let c' := hpo.desc c.val g hg₁.symm
  have hc₁ : relJoin.map ∂Δ[k].ι rfl ≫ c' = c.val := hpo.inl_desc _ _ _
  have hc₂ : cellMap K β ≫ c' = g := hpo.inr_desc _ _ _
  refine ⟨⟨c', hpo.hom_ext ?_ ?_, ?_⟩, Subtype.ext hc₁, fun hk v ↦ ?_⟩
  · rw [reassoc_of% hc₁, c.property.1, relJoin.map_base]
  · rw [reassoc_of% hc₂, hg₃, cellMap_base]
  · rw [← relJoin.side_map (z' := β) ∂Δ[k].ι rfl, Category.assoc, hc₁, c.property.2]
  · obtain ⟨s, d, hs, hd, h⟩ := hb₃ hk
    have hv : v = stdSimplex.obj₀Equiv.symm (Fin.last k) := by
      subst hk
      exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    refine ⟨s, by rw [hv, hs], d, hd, ?_⟩
    have hb : pair _ _ (fits_collapse β) ≫ c' = b := by
      rw [← map_atRepeat_cellMap, Category.assoc, hc₂, hg₂]
    rw [h, ← hb]
    refine (Category.assoc _ _ _).symm.trans ?_
    congr 1
    rw [comp_pair]
    refine pair_congr ?_ ?_ _
    · have h₂ : join.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last k)) : Δ[0] ⟶ Δ[k])
          (𝟙 K) ≫ collapse k K = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last k)) := by
        apply join.hom_ext_stdSimplex
        · rw [join.inl_map_assoc, inl_collapse, Category.comp_id, comp_const]
        · rw [join.inr_map_assoc, inr_collapse, comp_const, comp_const]
      rw [reassoc_of% h₂, const_comp, hs]
    · rw [Category.comp_id, hv]

end Cell

end Masullo.Complete.EInfinity.SectionLimit
