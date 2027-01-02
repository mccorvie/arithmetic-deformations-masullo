module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Product
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Limits of sections are created pointwise

Let `p : X ⟶ nerve C` be a coCartesian fibration and let `G : K ⟶ Γ(p)` be a diagram of sections.
A cone over `G` whose value at every object of `C` is a limit cone in the fibre is a limit cone.
If the pointwise limits exist, then `G` has a limit, which is computed pointwise. The transport
functors of `p` are not assumed to preserve any limit.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Sections

variable {X S K N Z : SSet.{u}} (p : X ⟶ S)

/-- Evaluation of a section at a vertex of the base. -/
noncomputable def evalSection (s : S _⦋0⦌) : (coherentSections p : SSet) ⟶ fiber p s :=
  fiber.lift (lift (SSet.const s) (𝟙 _) ≫ (ihomOver.homEquiv (𝟙 (coherentSections p : SSet))).val)
    p s (by rw [Category.assoc, (ihomOver.homEquiv _).property, Category.comp_id, lift_fst])

variable {p}

theorem comp_evalSection_ι (f : Z ⟶ coherentSections p) (s : S _⦋0⦌) :
    f ≫ evalSection p s ≫ (fiber p s).ι =
      lift (SSet.const s) (𝟙 Z) ≫ (ihomOver.homEquiv f).val := by
  have h : (ihomOver.homEquiv f).val =
      S ◁ f ≫ (ihomOver.homEquiv (𝟙 (coherentSections p : SSet))).val :=
    (congrArg (fun g ↦ (ihomOver.homEquiv g).val) (Category.comp_id f)).symm.trans
      (ihomOver.homEquiv_comp_coe f _)
  rw [evalSection, fiber.lift_ι, h, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The family of diagrams in the fibres underlying a diagram of sections. -/
noncomputable def family (G : K ⟶ coherentSections p) : S ⊗ K ⟶ X := (ihomOver.homEquiv G).val

theorem family_over (G : K ⟶ coherentSections p) : family G ≫ p = fst _ _ :=
  (ihomOver.homEquiv G).property.trans (Category.comp_id _)

theorem fibreDiagram_family (G : K ⟶ coherentSections p) (s : S _⦋0⦌) :
    fibreDiagram (family_over G) s = G ≫ evalSection p s := by
  rw [← cancel_mono (fiber p s).ι, fibreDiagram_ι, Category.assoc, comp_evalSection_ι, family]

/-- A cone in the sections as a family of cones in the fibres. -/
noncomputable def toCones {G : K ⟶ coherentSections p} (c : join N K ⟶ coherentSections p)
    (hc : join.inr N K ≫ c = G) : Cones p (family G) (fst S N) :=
  ⟨toProd K S N ≫ (ihomOver.homEquiv c).val, by
    rw [Category.assoc, (ihomOver.homEquiv c).property, Category.comp_id, toProd_fst], by
    rw [side_toProd_assoc, ← ihomOver.homEquiv_comp_coe, hc, family]⟩

theorem toCones_val {G : K ⟶ coherentSections p} (c : join N K ⟶ coherentSections p)
    (hc : join.inr N K ≫ c = G) :
    (toCones c hc).val = toProd K S N ≫ (ihomOver.homEquiv c).val := (rfl)

theorem toCones_surjective {G : K ⟶ coherentSections p} (c' : Cones p (family G) (fst S N)) :
    ∃ (c : join N K ⟶ coherentSections p) (hc : join.inr N K ≫ c = G), toCones c hc = c' := by
  let c : join N K ⟶ coherentSections p := ihomOver.homEquiv.symm ⟨inv (toProd K S N) ≫ c'.val, by
    rw [Category.assoc, c'.property.1, Category.comp_id, IsIso.inv_comp_eq, toProd_fst]⟩
  refine ⟨c, ?_, Subtype.ext ?_⟩
  · apply ihomOver.homEquiv.injective
    apply Subtype.ext
    rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply]
    dsimp only
    rw [← side_toProd, Category.assoc, IsIso.hom_inv_id_assoc, c'.property.2, family]
  · rw [toCones_val, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]

/-- The cone in the fibre at `s` given by the vertex `n` of a family of cones of sections. -/
theorem toCones_limitAt_iff {G : K ⟶ coherentSections p} (c : join N K ⟶ coherentSections p)
    (hc : join.inr N K ≫ c = G) (s : S _⦋0⦌) (n : N _⦋0⦌) :
    (toCones c hc).LimitAt (family_over G) (s, n) ↔
      ∃ d : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ d ∧
        (slice.objEquiv d).val = join.map (SSet.const n) (𝟙 K) ≫ c ≫ evalSection p s := by
  have h₁ : ray (K := K) (fst S N) (s, n) rfl ≫ (toCones c hc).val =
      (join.map (SSet.const n : Δ[0] ⟶ N) (𝟙 K) ≫ c ≫ evalSection p s) ≫ (fiber p s).ι := by
    have h₂ := comp_evalSection_ι (join.map (SSet.const n : Δ[0] ⟶ N) (𝟙 K) ≫ c) s
    rw [Category.assoc] at h₂
    rw [Category.assoc, Category.assoc, h₂, toCones_val, ← Category.assoc, ray_toProd,
      ihomOver.homEquiv_comp_coe, ← Category.assoc]
    congr 1
  have h₃ (H : K ⟶ fiber p s) (hH : H = G ≫ evalSection p s) :
      (∃ d : (slice H) _⦋0⦌, slice.IsLimit _ d ∧ (slice.objEquiv d).val ≫ (fiber p s).ι =
        (join.map (SSet.const n) (𝟙 K) ≫ c ≫ evalSection p s) ≫ (fiber p s).ι) ↔
      ∃ d : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ d ∧
        (slice.objEquiv d).val = join.map (SSet.const n) (𝟙 K) ≫ c ≫ evalSection p s := by
    subst hH
    exact exists_congr fun d ↦ and_congr_right fun _ ↦ cancel_mono _
  rw [← h₃ _ (fibreDiagram_family G s)]
  constructor
  · rintro ⟨s', hs', d, hd, h⟩
    obtain rfl : s = s' := hs'
    exact ⟨d, hd, h.trans h₁⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨s, rfl, d, hd, h.trans h₁.symm⟩

end Sections

section Main

variable {X K : SSet.{u}} {C : Type u} [Category.{u} C] {p : X ⟶ nerve C}

/-- Families of cones of sections extend from the boundary of a simplex as soon as the cone at the
last vertex is a limit at every object of the base. -/
private theorem exists_section_extension [CoCartesianFibration p] {G : K ⟶ coherentSections p}
    {n : ℕ} (c : join (∂Δ[n] : SSet) K ⟶ coherentSections p) (hc : join.inr _ K ≫ c = G)
    (hlast : ∀ (s : (nerve C) _⦋0⦌) (v : (∂Δ[n] : SSet) _⦋0⦌),
      v.val = stdSimplex.obj₀Equiv.symm (Fin.last n) →
        ∃ d : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ d ∧
          (slice.objEquiv d).val = join.map (SSet.const v) (𝟙 K) ≫ c ≫ evalSection p s)
    (h₀ : n = 0 → ∀ s, ∃ d, slice.IsLimit (G ≫ evalSection p s) d) :
    ∃ c' : join Δ[n] K ⟶ coherentSections p, join.inr _ K ≫ c' = G ∧
      join.map ∂Δ[n].ι (𝟙 K) ≫ c' = c ∧
      ∀ s, ∃ d : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ d ∧
        (slice.objEquiv d).val =
          join.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K) ≫ c' ≫
            evalSection p s := by
  let j : nerve C ⊗ (∂Δ[n] : SSet) ⟶ nerve C ⊗ Δ[n] := nerve C ◁ ∂Δ[n].ι
  have hj : j ≫ fst _ _ = fst _ _ := whiskerLeft_fst _ _
  have : Mono j := ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa [j] using congrArg (· ≫ fst _ _) h)
    (by rw [← cancel_mono ∂Δ[n].ι]; simpa [j] using congrArg (· ≫ snd _ _) h)⟩
  have hmem (s : (nerve C) _⦋0⦌) (v : (Δ[n] : SSet.{u}) _⦋0⦌) (hv : v ∈ (∂Δ[n]).obj _) :
      (s, v) ∈ (Subcomplex.range j).obj _ := ⟨(s, ⟨v, hv⟩), rfl⟩
  obtain ⟨c', hc'₁, hc'₂⟩ := exists_cone_extension (family_over G) j (fst _ _)
    ((toCones c hc).pull (𝟙 _) (by rw [Category.id_comp, hj]))
    (fun v ↦ v.2 = stdSimplex.obj₀Equiv.symm (Fin.last n))
    (fun a ha ↦ by
      rw [Cones.limitAt_pull]
      exact (toCones_limitAt_iff c hc a.1 a.2).2 (hlast a.1 a.2 ha))
    (fun m x hx ↦ by
      have h₁ : yonedaEquiv (x ≫ snd _ _) ∉ (∂Δ[n]).obj _ := fun h ↦
        hx ⟨((yonedaEquiv x).1, ⟨_, h⟩), rfl⟩
      rw [mem_boundary_iff_notMem_range] at h₁
      push Not at h₁
      obtain ⟨i, hi⟩ := h₁ (Fin.last n)
      change (x ≫ snd _ _).app _ _ = _
      refine stdSimplex.ext _ _ fun t ↦ ?_
      rw [stdSimplex.hom_app_apply]
      refine le_antisymm (Fin.le_last _) ?_
      change Fin.last n ≤ yonedaEquiv (x ≫ snd _ _) (Fin.last m)
      rw [← hi]
      exact stdSimplex.monotone_apply _ (Fin.le_last i))
    (fun v hv ↦ by
      have hn : n = 0 := by
        by_contra hn
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        refine hv (hmem v.1 v.2 ?_)
        rw [boundary_obj_eq_univ 0 (n + 1)]
        trivial
      have h := h₀ hn v.1
      rw [← fibreDiagram_family] at h
      exact h)
  obtain ⟨c'', hc'', rfl⟩ := toCones_surjective c'
  refine ⟨c'', hc'', ?_, fun s ↦ ?_⟩
  · apply ihomOver.homEquiv.injective
    apply Subtype.ext
    rw [← cancel_epi (toProd K (nerve C) (∂Δ[n] : SSet)), ihomOver.homEquiv_comp_coe,
      ← map_toProd_assoc]
    have h := congrArg Subtype.val hc'₁
    rw [Cones.pull_val, Cones.pull_val, toCones_val, toCones_val] at h
    have h₁ : 𝟙 _ ≫ j ≫ fst (nerve C) (Δ[n] : SSet.{u}) = fst _ _ := by
      rw [Category.id_comp, hj]
    have h₂ := congrArg (relJoin.map (K := K) (𝟙 _) h₁ ≫ ·) h
    rw [relJoin.map_map_assoc, relJoin.map_map_assoc] at h₂
    have h₃ : relJoin.map (K := K) (𝟙 _ ≫ j) (by rw [Category.assoc, h₁]) =
        relJoin.map (z := fst (nerve C) (∂Δ[n] : SSet)) (z' := fst (nerve C) Δ[n]) j hj :=
      relJoin_ext (by simp) (by simp)
    have h₄ : relJoin.map (K := K) (z := fst (nerve C) (∂Δ[n] : SSet)) (z' := fst _ _)
        (𝟙 _ ≫ 𝟙 _) (by simp) = 𝟙 _ := relJoin_ext (by simp) (by simp)
    rw [h₃, h₄, Category.id_comp] at h₂
    exact h₂
  · exact (toCones_limitAt_iff c'' hc'' s _).1 (hc'₂ (s, _) rfl)

/-- **A pointwise limit of sections is a limit.** Let `d` be a cone over a diagram of sections of
a coCartesian fibration over a nerve. If the value of `d` at every object of the base is a limit
cone in the fibre, then `d` is a limit cone. -/
theorem isLimit_of_pointwise [CoCartesianFibration p] {G : K ⟶ coherentSections p}
    (d : (slice G) _⦋0⦌)
    (h : ∀ s, ∃ e : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ e ∧
      (slice.objEquiv e).val = (slice.objEquiv d).val ≫ evalSection p s) :
    slice.IsLimit G d := by
  rw [slice.isLimit_iff, isTerminalVertex_iff]
  intro n σ hσ
  have hv (v : (∂Δ[n + 1] : SSet) _⦋0⦌) (hv : v.val = stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) :
      join.map (SSet.const v) (𝟙 K) ≫ (slice.homEquiv σ).val = (slice.objEquiv d).val := by
    have hc : (SSet.const v : Δ[0] ⟶ (∂Δ[n + 1] : SSet)) = lastVertex n :=
      congrArg (fun a ↦ SSet.const a) (Subtype.ext hv)
    rw [← slice.homEquiv_comp_coe, ← objEquiv_yonedaEquiv, hc, ← map_last_face, Category.assoc,
      ← SSet.yonedaEquiv_naturality, ← hσ]
  obtain ⟨c, hc₁, hc₂, -⟩ := exists_section_extension (G := G) (slice.homEquiv σ).val
    (slice.homEquiv σ).property (fun s v hv' ↦ by
      obtain ⟨e, he, he'⟩ := h s
      exact ⟨e, he, by rw [he', ← hv v hv', Category.assoc]⟩)
    (fun hn ↦ absurd hn (Nat.succ_ne_zero n))
  refine ⟨slice.homEquiv.symm ⟨c, hc₁⟩, slice.hom_ext ?_⟩
  rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hc₂]

/-- **Limits of sections exist pointwise.** If a diagram of sections of a coCartesian fibration
over a nerve has a limit in the fibre at every object of the base, then it has a limit, whose value
at every object is a limit cone in the fibre. The transport functors need not preserve limits. -/
theorem exists_isLimit_of_pointwise [CoCartesianFibration p] (G : K ⟶ coherentSections p)
    (h : ∀ s, ∃ e, slice.IsLimit (G ≫ evalSection p s) e) :
    ∃ d : (slice G) _⦋0⦌, slice.IsLimit G d ∧
      ∀ s, ∃ e : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ e ∧
        (slice.objEquiv e).val = (slice.objEquiv d).val ≫ evalSection p s := by
  have hempty : ¬ (∂Δ[0] : SSet.{u}).Nonempty := by
    rintro ⟨z⟩
    exact ((le_of_eq boundary_zero) _ z.property).elim
  have := join.isIso_inr (L := K) hempty
  obtain ⟨c, hc₁, -, hc₂⟩ := exists_section_extension (G := G) (inv (join.inr _ K) ≫ G)
    (IsIso.hom_inv_id_assoc _ _) (fun s v ↦ (hempty ⟨v⟩).elim) (fun _ ↦ h)
  have hid : (𝟙 _ : Δ[0] ⟶ (Δ[0] : SSet.{u})) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hd : ∀ s, ∃ e : (slice (G ≫ evalSection p s)) _⦋0⦌, slice.IsLimit _ e ∧
      (slice.objEquiv e).val =
        (slice.objEquiv (slice.objEquiv.symm ⟨c, hc₁⟩ : (slice G) _⦋0⦌)).val ≫
          evalSection p s := fun s ↦ by
    obtain ⟨e, he, he'⟩ := hc₂ s
    rw [← hid, join.map_id, Category.id_comp] at he'
    exact ⟨e, he, by rw [he', Equiv.apply_symm_apply]⟩
  exact ⟨_, isLimit_of_pointwise _ hd, hd⟩

end Main

end Masullo.Complete.EInfinity.SectionLimit
