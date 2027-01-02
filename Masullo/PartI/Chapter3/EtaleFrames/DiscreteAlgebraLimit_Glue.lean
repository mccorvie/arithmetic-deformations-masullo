module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_RelativeSlice
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Split
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching a cell to the relative join

Over a strict Segal set, the relative join of a simplex `β` with `K` is obtained from the relative
join of its boundary by gluing the ordinary join of the simplex with `K` times the coslice of `β`.
A cone over a family of diagrams parametrized by a simplex can therefore be built from a cone
parametrized by the boundary and an ordinary cone over a larger diagram.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Glue

variable {K L S Y Z : SSet.{u}} {k : ℕ}

theorem Fits.mapRight {z : Z ⟶ S} {y : Y ⟶ S} {w : Y ⟶ join Z L} (h : Fits z y w) (g : L ⟶ K) :
    Fits z y (w ≫ join.map (𝟙 Z) g) := fun T a n hn ↦ by
  have hπ : (a ≫ w) ≫ join.π Z L = SSet.const (stdSimplex.const 1 0 _) := by
    rw [← join.map_π (𝟙 Z) g, ← Category.assoc, Category.assoc a, hn, Category.assoc, join.inl_π,
      comp_const]
  obtain ⟨m, hm⟩ := join.exists_comp_inl_eq_iff.2 hπ
  refine h a n ?_
  rw [← Category.assoc, ← hm, Category.assoc, join.inl_map, Category.id_comp, cancel_mono] at hn
  rw [← hm, hn]

/-- The tautological extension of `β` to the join with the simplices extending `β`. -/
noncomputable def extend (β : Δ[k] ⟶ S) : join Δ[k] (coslice β) ⟶ S :=
  (coslice.homEquiv (𝟙 (coslice β))).val

@[reassoc (attr := simp)]
theorem inl_extend (β : Δ[k] ⟶ S) : join.inl _ _ ≫ extend β = β :=
  (coslice.homEquiv (𝟙 (coslice β))).property

@[reassoc]
theorem map_extend (β : Δ[k] ⟶ S) (c : L ⟶ coslice β) :
    join.map (𝟙 _) c ≫ extend β = (coslice.homEquiv c).val := by
  rw [extend, ← coslice.homEquiv_comp_coe, Category.comp_id]

theorem inr_extend (β : Δ[k] ⟶ S) : join.inr _ _ ≫ extend β = coslice.π β := by
  rw [extend, ← coslice.comp_π, Category.id_comp]

private theorem fits_extend (β : Δ[k] ⟶ S) (g : L ⟶ coslice β) :
    Fits β (join.map (𝟙 _) g ≫ extend β) (𝟙 (join Δ[k] L)) := fun T a n hn ↦ by
  rw [Category.comp_id] at hn
  rw [hn, Category.assoc, join.inl_map_assoc, inl_extend, Category.id_comp]

variable (K) in
/-- The characteristic map of the cell attached to the relative join of the boundary. -/
noncomputable def cellMap (β : Δ[k] ⟶ S) : join Δ[k] (K ⊗ coslice β) ⟶ relJoin K β :=
  pair (join.map (𝟙 _) (snd _ _) ≫ extend β) (join.map (𝟙 _) (fst _ _)) (by
    have h := (fits_extend β (snd K (coslice β))).mapRight (fst K (coslice β))
    rwa [Category.id_comp] at h)

variable (K) in
/-- The attaching map of the cell. -/
noncomputable def cellBoundary (β : Δ[k] ⟶ S) :
    join (∂Δ[k] : SSet) (K ⊗ coslice β) ⟶ relJoin K (∂Δ[k].ι ≫ β) :=
  pair (join.map ∂Δ[k].ι (snd _ _) ≫ extend β) (join.map (𝟙 _) (fst _ _)) (by
    apply Fits.of_map ∂Δ[k].ι rfl
    have h := ((fits_extend β (snd K (coslice β))).mapRight (fst K (coslice β))).comp
      (join.map ∂Δ[k].ι (𝟙 _))
    simpa only [Category.id_comp, ← join.map_comp, ← join.map_comp_assoc, Category.comp_id]
      using h)

@[reassoc (attr := simp)]
theorem cellMap_base (β : Δ[k] ⟶ S) :
    cellMap K β ≫ relJoin.base β = join.map (𝟙 _) (snd _ _) ≫ extend β := pair_base _ _ _

@[reassoc (attr := simp)]
theorem cellMap_toJoin (β : Δ[k] ⟶ S) :
    cellMap K β ≫ relJoin.toJoin β = join.map (𝟙 _) (fst _ _) := pair_toJoin _ _ _

@[reassoc (attr := simp)]
theorem cellBoundary_base (β : Δ[k] ⟶ S) : cellBoundary K β ≫ relJoin.base _ =
    join.map ∂Δ[k].ι (snd _ _) ≫ extend β := pair_base _ _ _

@[reassoc (attr := simp)]
theorem cellBoundary_toJoin (β : Δ[k] ⟶ S) :
    cellBoundary K β ≫ relJoin.toJoin _ = join.map (𝟙 _) (fst _ _) := pair_toJoin _ _ _

theorem cellBoundary_map (β : Δ[k] ⟶ S) :
    cellBoundary K β ≫ relJoin.map ∂Δ[k].ι rfl = join.map ∂Δ[k].ι (𝟙 _) ≫ cellMap K β :=
  relJoin_ext (by simp [← join.map_comp_assoc]) (by simp [← join.map_comp])

private theorem mono_relJoinMap {z : Z ⟶ S} {z' : Y ⟶ S} (g : Z ⟶ Y) [Mono g] (hg : g ≫ z' = z) :
    Mono (relJoin.map (K := K) g hg) := ⟨fun a b h ↦ by
  refine relJoin_ext ?_ ?_
  · rw [← relJoin.map_base g hg, reassoc_of% h]
  · rw [← cancel_mono (join.map g (𝟙 K)), Category.assoc, Category.assoc,
      ← relJoin.map_toJoin g hg, reassoc_of% h]⟩

private theorem exists_factor {Λ : Z.Subcomplex} {q : Y ⟶ Δ[1]} {l : (joinFiber q 0 : SSet) ⟶ Z}
    {r : (joinFiber q 1 : SSet) ⟶ L} (h : Subcomplex.range l ≤ Λ) :
    ∃ w, join.homEquiv.symm ⟨q, l, r⟩ = w ≫ join.map Λ.ι (𝟙 L) := by
  refine ⟨join.homEquiv.symm ⟨q, Subcomplex.lift l h, r⟩, ?_⟩
  apply join.homEquiv.injective
  rw [join.homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, JoinData.postcomp_mk, Subcomplex.lift_ι, Category.comp_id]

private theorem isPullback_cell (β : Δ[k] ⟶ S) :
    IsPullback (cellBoundary K β) (join.map ∂Δ[k].ι (𝟙 _)) (relJoin.map ∂Δ[k].ι rfl)
      (cellMap K β) := by
  have hp : IsPullback (join.map (𝟙 (∂Δ[k] : SSet)) (fst K (coslice β)))
      (join.map ∂Δ[k].ι (𝟙 _)) (join.map ∂Δ[k].ι (𝟙 _)) (join.map (𝟙 _) (fst K (coslice β))) :=
    join.isPullback_map (IsPullback.of_horiz_isIso ⟨by simp⟩) (IsPullback.of_vert_isIso ⟨by simp⟩)
  have := mono_relJoinMap (K := K) (z' := β) ∂Δ[k].ι rfl
  refine ⟨⟨cellBoundary_map β⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ hp.lift (s.fst ≫ relJoin.toJoin _) s.snd (by
      rw [Category.assoc, ← relJoin.map_toJoin (z' := β) ∂Δ[k].ι rfl, reassoc_of% s.condition, cellMap_toJoin])) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← cancel_mono (relJoin.map (K := K) (z' := β) ∂Δ[k].ι rfl), Category.assoc,
      cellBoundary_map, hp.lift_snd_assoc, s.condition]
  · intro s
    exact hp.lift_snd _ _ _
  · intro s m h₁ h₂
    rw [← cancel_mono (join.map ∂Δ[k].ι (𝟙 _)), h₂, hp.lift_snd]

private theorem exists_cell [S.IsStrictSegal] (β : Δ[k] ⟶ S) {m : ℕ} (x : Δ[m] ⟶ relJoin K β) :
    (∃ x', x' ≫ relJoin.map ∂Δ[k].ι rfl = x) ∨ ∃ u, u ≫ cellMap K β = x := by
  obtain ⟨⟨q, l, r⟩, hw⟩ := join.homEquiv.symm.surjective (x ≫ relJoin.toJoin β)
  by_cases h : Subcomplex.range l ≤ ∂Δ[k]
  · left
    obtain ⟨w, hw'⟩ := exists_factor (r := r) h
    refine ⟨pair (x ≫ relJoin.base β) w (Fits.of_map _ rfl ?_), ?_⟩
    · rw [← hw', hw]
      exact relJoin_fits x
    · rw [pair_map]
      exact relJoin_ext (by simp) (by rw [pair_toJoin, ← hw', hw])
  · right
    obtain ⟨s, hs₁, ⟨s₀, hs₂, hs₃⟩, hs₄⟩ := exists_splitting l h
    have hy : (joinFiber q 0).ι ≫ x ≫ relJoin.base β = l ≫ β :=
      (relJoin_fits x _ _ (by rw [← hw]; exact join.joinFiber_zero_ι_comp_homEquiv_symm ⟨q, l, r⟩)).symm
    let c : (joinFiber q 1 : SSet) ⟶ coslice β := coslice.homEquiv.symm
      ⟨s ≫ x ≫ relJoin.base β, by rw [reassoc_of% hs₃, hy, reassoc_of% hs₂]⟩
    refine ⟨join.homEquiv.symm ⟨q, l, lift r c⟩, relJoin_ext ?_ ?_⟩
    · have h₁ : join.homEquiv.symm ⟨q, l, lift r c⟩ ≫ join.map (𝟙 _) (snd _ _) =
          separate q l ≫ join.map (𝟙 _) c := by
        apply join.homEquiv.injective
        rw [separate, join.homEquiv_comp_map, join.homEquiv_comp_map, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, JoinData.postcomp_mk, JoinData.postcomp_mk, lift_snd,
          Category.id_comp]
      rw [Category.assoc, cellMap_base, reassoc_of% h₁, map_extend, Equiv.apply_symm_apply]
      exact hs₄ S _ β hy
    · rw [Category.assoc, cellMap_toJoin, ← hw]
      apply join.homEquiv.injective
      rw [join.homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        JoinData.postcomp_mk, lift_fst, Category.comp_id]

private theorem cell_unique (β : Δ[k] ⟶ S) {m : ℕ}
    (u u' : Δ[m] ⟶ join Δ[k] (K ⊗ coslice β)) (hu : ¬ ∃ v, u = v ≫ join.map ∂Δ[k].ι (𝟙 _))
    (h : u ≫ cellMap K β = u' ≫ cellMap K β) : u = u' := by
  obtain ⟨⟨q, l, r⟩, rfl⟩ := join.homEquiv.symm.surjective u
  obtain ⟨⟨q', l', r'⟩, rfl⟩ := join.homEquiv.symm.surjective u'
  have h₁ := congrArg (fun a ↦ join.homEquiv (a ≫ relJoin.toJoin β)) h
  simp only [Category.assoc, cellMap_toJoin] at h₁
  rw [join.homEquiv_comp_map, join.homEquiv_comp_map, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, JoinData.postcomp_mk, JoinData.postcomp_mk, Category.comp_id,
    Category.comp_id] at h₁
  injection h₁ with h₂ h₃ h₄
  subst h₂
  obtain rfl := eq_of_heq h₃
  have h₄ := eq_of_heq h₄
  have hl : ¬ Subcomplex.range l ≤ ∂Δ[k] := fun hl ↦ hu (exists_factor hl)
  obtain ⟨s, hs₁, -, -⟩ := exists_splitting l hl
  have h₅ (r : (joinFiber q 1 : SSet) ⟶ K ⊗ coslice β) :
      s ≫ join.homEquiv.symm ⟨q, l, r⟩ ≫ cellMap K β ≫ relJoin.base β =
        (coslice.homEquiv (r ≫ snd _ _)).val := by
    have h₆ : join.homEquiv.symm ⟨q, l, r⟩ = separate q l ≫ join.map (𝟙 _) r := by
      apply join.homEquiv.injective
      rw [separate, join.homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        JoinData.postcomp_mk, Category.comp_id, Category.id_comp]
    rw [h₆, cellMap_base, Category.assoc, reassoc_of% hs₁, ← join.map_comp_assoc, Category.id_comp,
      map_extend]
  have h₇ : r ≫ snd _ _ = r' ≫ snd _ _ := by
    apply coslice.hom_ext
    rw [← h₅, ← h₅, reassoc_of% h]
  rw [CartesianMonoidalCategory.hom_ext _ _ h₄ h₇]

/-- **The relative join of a simplex is obtained by attaching a cell.** -/
theorem isPushout_cell [S.IsStrictSegal] (β : Δ[k] ⟶ S) :
    IsPushout (cellBoundary K β) (join.map ∂Δ[k].ι (𝟙 _)) (relJoin.map ∂Δ[k].ι rfl)
      (cellMap K β) := by
  have hp := isPullback_cell (K := K) β
  have := mono_relJoinMap (K := K) (z' := β) ∂Δ[k].ι rfl
  refine IsPushout.of_forall_isPushout_app fun ⟨n⟩ ↦ ?_
  induction n using SimplexCategory.rec with | _ n
  refine Limits.Types.isPushout_of_isPullback_of_mono' (hp.app _) ?_ fun a b ha hb hab ↦ ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    rcases exists_cell β (yonedaEquiv.symm x) with ⟨x', hx⟩ | ⟨u, hu⟩
    · refine Or.inl ⟨yonedaEquiv x', ?_⟩
      exact (SSet.yonedaEquiv_comp _ _).symm.trans ((Equiv.symm_apply_eq _).1 hx.symm).symm
    · refine Or.inr ⟨yonedaEquiv u, ?_⟩
      exact (SSet.yonedaEquiv_comp _ _).symm.trans ((Equiv.symm_apply_eq _).1 hu.symm).symm
  · apply yonedaEquiv.symm.injective
    refine cell_unique β _ _ ?_ ?_
    · rintro ⟨v, hv⟩
      exact ha ⟨yonedaEquiv v, (SSet.yonedaEquiv_comp _ _).symm.trans
        ((Equiv.symm_apply_eq _).1 hv).symm⟩
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      exact congrArg _ hab

end Glue

end Masullo.Complete.EInfinity.SectionLimit
