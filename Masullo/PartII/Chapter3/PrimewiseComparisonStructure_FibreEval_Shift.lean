module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Local
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Acyclic

/-!
# Dimension shifting for restriction of string cochains

A class of diagrams in which every member embeds in an injective, locally contracting diagram
with quotient again in the class. Restriction along the given functor is a quasi-isomorphism on
the string cochains of every member of the class.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory Limits Masullo.Roos

universe u

variable {B : Type u} [CommRing B] {T L : Type u} [Category.{u} T] [Category.{u} L]
  (F : L ⥤ T)

section Shift

/-- A pointwise short exact sequence of diagrams. -/
structure PointwiseExact {D I E : T ⥤ ModuleCat.{u} B} (i : D ⟶ I) (q : I ⟶ E) : Prop where
  injective (t : T) : Function.Injective (i.app t).hom
  surjective (t : T) : Function.Surjective (q.app t).hom
  exact (t : T) : Function.Exact (i.app t).hom (q.app t).hom

namespace PointwiseExact
variable {J : Type u} [Category.{u} J] (v : J ⥤ T)
  {D I E : T ⥤ ModuleCat.{u} B} {i : D ⟶ I} {q : I ⟶ E} {n : ℕ}

private theorem inj (h : PointwiseExact i q) {x y : Cochains (v ⋙ D) n}
    (e : natₗ (Functor.whiskerLeft v i) n x = natₗ (Functor.whiskerLeft v i) n y) : x = y :=
  funext fun σ => h.injective _ (congrFun e σ)

private theorem lift_right (h : PointwiseExact i q) (z : Cochains (v ⋙ E) n) :
    ∃ x : Cochains (v ⋙ I) n, natₗ (Functor.whiskerLeft v q) n x = z :=
  ⟨fun σ => (h.surjective _ (z σ)).choose, funext fun σ => (h.surjective _ (z σ)).choose_spec⟩

private theorem lift_left (h : PointwiseExact i q) (x : Cochains (v ⋙ I) n)
    (hx : natₗ (Functor.whiskerLeft v q) n x = 0) :
    ∃ y : Cochains (v ⋙ D) n, natₗ (Functor.whiskerLeft v i) n y = x :=
  ⟨fun σ => ((h.exact _ (x σ)).mp (congrFun hx σ)).choose,
    funext fun σ => ((h.exact _ (x σ)).mp (congrFun hx σ)).choose_spec⟩

private theorem comp_zero (h : PointwiseExact i q) (y : Cochains (v ⋙ D) n) :
    natₗ (Functor.whiskerLeft v q) n (natₗ (Functor.whiskerLeft v i) n y) = 0 :=
  funext fun σ => (h.exact _ _).mpr ⟨y σ, rfl⟩

end PointwiseExact

private def Zero (D : T ⥤ ModuleCat.{u} B) : Prop :=
  (∀ x : Cochains D 0, dₗ D 0 x = 0 → pull F (𝟙 (F ⋙ D)) 0 x = 0 → x = 0) ∧
  ∀ y : Cochains (F ⋙ D) 0, dₗ (F ⋙ D) 0 y = 0 →
    ∃ x : Cochains D 0, dₗ D 0 x = 0 ∧ pull F (𝟙 (F ⋙ D)) 0 x = y

private def Succ (n : ℕ) (D : T ⥤ ModuleCat.{u} B) : Prop :=
  (∀ x : Cochains D (n+1), dₗ D (n+1) x = 0 → ∀ y : Cochains (F ⋙ D) n,
    dₗ (F ⋙ D) n y = pull F (𝟙 (F ⋙ D)) (n+1) x → ∃ z : Cochains D n, dₗ D n z = x) ∧
  ∀ y : Cochains (F ⋙ D) (n+1), dₗ (F ⋙ D) (n+1) y = 0 →
    ∃ (x : Cochains D (n+1)) (z : Cochains (F ⋙ D) n), dₗ D (n+1) x = 0 ∧
      pull F (𝟙 (F ⋙ D)) (n+1) x + dₗ (F ⋙ D) n z = y

variable {F}

private theorem pull_natural {D E : T ⥤ ModuleCat.{u} B} (g : D ⟶ E) {n : ℕ} (x : Cochains D n) :
    pull F (𝟙 (F ⋙ E)) n (natₗ g n x) =
      natₗ (Functor.whiskerLeft F g) n (pull F (𝟙 (F ⋙ D)) n x) :=
  pull_nat F _ _ g (Functor.whiskerLeft F g) rfl n x

variable {D I E : T ⥤ ModuleCat.{u} B} {i : D ⟶ I} {q : I ⟶ E}
  [Injective I]

private theorem zero_inj (h : PointwiseExact i q)
    (hI : LocallyContracts F I) (x : Cochains D 0) (hx : dₗ D 0 x = 0)
    (h0 : pull F (𝟙 (F ⋙ D)) 0 x = 0) : x = 0 := by
  refine h.inj (𝟭 T) ((hI.zero_ext (natₗ i 0 x) ?_ ?_).trans (map_zero _).symm)
  · rw [d_natₗ, hx, map_zero]
  · rw [pull_natural, h0, map_zero]

private theorem zero_step (h : PointwiseExact i q)
    (hI : LocallyContracts F I) (hE : ∀ x : Cochains E 0, dₗ E 0 x = 0 →
    pull F (𝟙 (F ⋙ E)) 0 x = 0 → x = 0) : Zero F D := by
  refine ⟨zero_inj h hI, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hI.extend_zero (natₗ (Functor.whiskerLeft F i) 0 y) (by
    rw [d_natₗ, hy, map_zero])
  have hq : natₗ q 0 x = 0 := hE _ (by rw [d_natₗ, hx, map_zero]) (by
    rw [pull_natural, hxy, h.comp_zero F])
  obtain ⟨z, hz⟩ := h.lift_left (𝟭 T) x hq
  have hz' : natₗ i 0 z = x := hz
  refine ⟨z, h.inj (𝟭 T) ?_, h.inj F ?_⟩
  · refine Eq.trans ?_ (map_zero _).symm
    change natₗ i 1 (dₗ D 0 z) = 0
    rw [← d_natₗ, hz', hx]
  · rw [← pull_natural, hz', hxy]

private theorem one_step (h : PointwiseExact i q)
    (hI : LocallyContracts F I) (hE : Zero F E) : Succ F 0 D := by
  refine ⟨fun x hx y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu⟩ := roAcyclic_of_injective I 0 (natₗ i 1 x) (by rw [d_natₗ, hx, map_zero])
    obtain ⟨w, hw, hw'⟩ := hI.extend_zero
      (pull F (𝟙 (F ⋙ I)) 0 u - natₗ (Functor.whiskerLeft F i) 0 y) (by
        rw [map_sub, d_pull, hu, pull_natural, d_natₗ, hy, sub_self])
    have hq : natₗ q 0 (u - w) = 0 := hE.1 _ (by
        rw [d_natₗ, map_sub, hu, hw, sub_zero]
        exact h.comp_zero (𝟭 T) x) (by
        rw [pull_natural, map_sub, hw', sub_sub_cancel, h.comp_zero F])
    obtain ⟨z, hz⟩ := h.lift_left (𝟭 T) (u - w) hq
    have hz' : natₗ i 0 z = u - w := hz
    refine ⟨z, h.inj (𝟭 T) ?_⟩
    change natₗ i 1 (dₗ D 0 z) = natₗ i 1 x
    rw [← d_natₗ, hz', map_sub, hu, hw, sub_zero]
  · obtain ⟨c, hc⟩ := hI.roAcyclic 0 (natₗ (Functor.whiskerLeft F i) 1 y) (by
      rw [d_natₗ, hy, map_zero])
    obtain ⟨x', hx', hxc⟩ := hE.2 (natₗ (Functor.whiskerLeft F q) 0 c) (by
      rw [d_natₗ, hc, h.comp_zero F])
    obtain ⟨u, hu⟩ := h.lift_right (𝟭 T) x'
    have hu' : natₗ q 0 u = x' := hu
    obtain ⟨v, hv⟩ := h.lift_left (𝟭 T) (dₗ I 0 u) (by
      change natₗ q 1 (dₗ I 0 u) = 0
      rw [← d_natₗ, hu', hx'])
    have hv' : natₗ i 1 v = dₗ I 0 u := hv
    obtain ⟨w, hw⟩ := h.lift_left F (c - pull F (𝟙 (F ⋙ I)) 0 u) (by
      rw [map_sub, ← pull_natural, hu', hxc, sub_self])
    refine ⟨v, w, h.inj (𝟭 T) ?_, h.inj F ?_⟩
    · refine Eq.trans ?_ (map_zero _).symm
      change natₗ i 2 (dₗ D 1 v) = 0
      rw [← d_natₗ, hv', d_d_apply]
    · rw [map_add, ← pull_natural, hv', ← d_natₗ, hw, map_sub, d_pull, add_sub_cancel, hc]

private theorem succ_step {n : ℕ} (h : PointwiseExact i q)
    (hI : LocallyContracts F I) (hE : Succ F n E) : Succ F (n+1) D := by
  refine ⟨fun x hx y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu⟩ := roAcyclic_of_injective I (n+1) (natₗ i (n+2) x) (by
      rw [d_natₗ, hx, map_zero])
    obtain ⟨c, hc⟩ := hI.roAcyclic n
      (pull F (𝟙 (F ⋙ I)) (n+1) u - natₗ (Functor.whiskerLeft F i) (n+1) y) (by
        rw [map_sub, d_pull, hu, pull_natural, d_natₗ, hy, sub_self])
    obtain ⟨e, he⟩ := hE.1 (natₗ q (n+1) u) (by
        rw [d_natₗ, hu]
        exact h.comp_zero (𝟭 T) x) (natₗ (Functor.whiskerLeft F q) n c) (by
        rw [d_natₗ, hc, pull_natural, map_sub, h.comp_zero F, sub_zero])
    obtain ⟨e', he'⟩ := h.lift_right (𝟭 T) e
    have he'' : natₗ q n e' = e := he'
    obtain ⟨z, hz⟩ := h.lift_left (𝟭 T) (u - dₗ I n e') (by
      change natₗ q (n+1) (u - dₗ I n e') = 0
      rw [map_sub, ← d_natₗ, he'', he, sub_self])
    have hz' : natₗ i (n+1) z = u - dₗ I n e' := hz
    refine ⟨z, h.inj (𝟭 T) ?_⟩
    change natₗ i (n+2) (dₗ D (n+1) z) = natₗ i (n+2) x
    rw [← d_natₗ, hz', map_sub, hu, d_d_apply, sub_zero]
  · obtain ⟨c, hc⟩ := hI.roAcyclic (n+1) (natₗ (Functor.whiskerLeft F i) (n+2) y) (by
      rw [d_natₗ, hy, map_zero])
    obtain ⟨x', e, hx', hxc⟩ := hE.2 (natₗ (Functor.whiskerLeft F q) (n+1) c) (by
      rw [d_natₗ, hc, h.comp_zero F])
    obtain ⟨u, hu⟩ := h.lift_right (𝟭 T) x'
    have hu' : natₗ q (n+1) u = x' := hu
    obtain ⟨e', he'⟩ := h.lift_right F e
    obtain ⟨v, hv⟩ := h.lift_left (𝟭 T) (dₗ I (n+1) u) (by
      change natₗ q (n+2) (dₗ I (n+1) u) = 0
      rw [← d_natₗ, hu', hx'])
    have hv' : natₗ i (n+2) v = dₗ I (n+1) u := hv
    obtain ⟨w, hw⟩ := h.lift_left F (c - pull F (𝟙 (F ⋙ I)) (n+1) u - dₗ (F ⋙ I) n e') (by
      rw [map_sub, map_sub, ← pull_natural, hu', ← d_natₗ, he', ← hxc, add_sub_cancel_left,
        sub_self])
    refine ⟨v, w, h.inj (𝟭 T) ?_, h.inj F ?_⟩
    · refine Eq.trans ?_ (map_zero _).symm
      change natₗ i (n+3) (dₗ D (n+2) v) = 0
      rw [← d_natₗ, hv', d_d_apply]
    · rw [map_add, ← pull_natural, hv', ← d_natₗ, hw, map_sub, map_sub, d_pull, d_d_apply,
        sub_zero, add_sub_cancel, hc]

end Shift

section Quasi

private theorem short_quasiIso {S S' : ShortComplex (ModuleCat.{u} B)} (φ : S ⟶ S')
    (hi : ∀ x : S.X₂, S.g.hom x = 0 → ∀ y : S'.X₁, S'.f.hom y = φ.τ₂.hom x →
      ∃ z : S.X₁, S.f.hom z = x)
    (hs : ∀ y : S'.X₂, S'.g.hom y = 0 → ∃ (x : S.X₂) (z : S'.X₁), S.g.hom x = 0 ∧
      φ.τ₂.hom x + S'.f.hom z = y) : ShortComplex.QuasiIso φ := by
  let γ : ShortComplex.LeftHomologyMapData φ S.moduleCatLeftHomologyData
    S'.moduleCatLeftHomologyData := default
  let κ : LinearMap.ker S.g.hom →ₗ[B] LinearMap.ker S'.g.hom := γ.φK.hom
  have hk (x : LinearMap.ker S.g.hom) : (κ x).val = φ.τ₂.hom x.val :=
    ConcreteCategory.congr_hom γ.commi (show S.moduleCatLeftHomologyData.K from x)
  have hp (x : LinearMap.ker S.g.hom) : γ.φH.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (κ x) := ConcreteCategory.congr_hom γ.commπ (show S.moduleCatLeftHomologyData.K from x)
  refine γ.quasiIso_iff.mpr ((ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_zero γ.φH.hom).mpr fun c hc => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hp] at hc
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    obtain ⟨z, hz⟩ := hi x.val x.property y ((congrArg Subtype.val hy).trans (hk x))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Subtype.ext hz⟩
  · intro c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, z, hx, hxz⟩ := hs y.val y.property
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, (hp ⟨x, hx⟩).trans ?_⟩
    refine (Submodule.Quotient.eq _).mpr ⟨-z, Subtype.ext ?_⟩
    change S'.f.hom (-z) = (κ ⟨x, hx⟩).val - y.val
    rw [hk, ← hxz, map_neg]
    abel

/-- Criterion for a map of nonnegative complexes of modules to be a quasi-isomorphism. -/
theorem quasiIso_of_elements {K K' : CochainComplex (ModuleCat.{u} B) ℕ} (f : K ⟶ K')
    (i0 : ∀ x : K.X 0, (K.d 0 1).hom x = 0 → (f.f 0).hom x = 0 → x = 0)
    (s0 : ∀ y : K'.X 0, (K'.d 0 1).hom y = 0 → ∃ x : K.X 0, (K.d 0 1).hom x = 0 ∧
      (f.f 0).hom x = y)
    (i : ∀ (n : ℕ) (x : K.X (n+1)), (K.d (n+1) (n+2)).hom x = 0 → ∀ y : K'.X n,
      (K'.d n (n+1)).hom y = (f.f (n+1)).hom x → ∃ z : K.X n, (K.d n (n+1)).hom z = x)
    (s : ∀ (n : ℕ) (y : K'.X (n+1)), (K'.d (n+1) (n+2)).hom y = 0 → ∃ (x : K.X (n+1))
      (z : K'.X n), (K.d (n+1) (n+2)).hom x = 0 ∧
        (f.f (n+1)).hom x + (K'.d n (n+1)).hom z = y) : QuasiIso f := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [quasiIsoAt_iff' f 0 0 1 (by simp) (by simp)]
    have h0 : K.d 0 0 = 0 := K.shape _ _ (by simp)
    have h0' : K'.d 0 0 = 0 := K'.shape _ _ (by simp)
    refine short_quasiIso _ (fun x hx y hy => ⟨0, ?_⟩) fun y hy => ?_
    · change (K'.d 0 0).hom y = (f.f 0).hom x at hy
      rw [h0'] at hy
      exact (map_zero _).trans (i0 x hx hy.symm).symm
    · obtain ⟨x, hx, hxy⟩ := s0 y hy
      exact ⟨x, 0, hx, (congrArg ((f.f 0).hom x + ·) (map_zero _)).trans
        ((add_zero _).trans hxy)⟩
  | succ n =>
    rw [quasiIsoAt_iff' f n (n+1) (n+2) (by simp) (by simp)]
    exact short_quasiIso _ (i n) (s n)

/-- Restriction along `F` is a quasi-isomorphism on string cochains for every diagram in a class
which admits dimension shifting by injective locally contracting diagrams. -/
theorem pull_quasiIso_of_class (𝒜 : (T ⥤ ModuleCat.{u} B) → Prop)
    (h𝒜 : ∀ D, 𝒜 D → ∃ (I E : T ⥤ ModuleCat.{u} B) (i : D ⟶ I) (q : I ⟶ E),
      Injective I ∧ LocallyContracts F I ∧ PointwiseExact i q ∧ 𝒜 E)
    (D : T ⥤ ModuleCat.{u} B) (hD : 𝒜 D) : QuasiIso (pullComplex F (𝟙 (F ⋙ D))) := by
  have h1 : ∀ D, 𝒜 D → Zero F D := by
    intro D hD
    obtain ⟨I, E, i, q, hI, hL, h, hE⟩ := h𝒜 D hD
    obtain ⟨I', E', i', q', hI', hL', h', -⟩ := h𝒜 E hE
    exact zero_step h hL (zero_inj h' hL')
  have h2 : ∀ n D, 𝒜 D → Succ F n D := by
    intro n
    induction n with
    | zero =>
      intro D hD
      obtain ⟨I, E, i, q, hI, hL, h, hE⟩ := h𝒜 D hD
      exact one_step h hL (h1 E hE)
    | succ n ih =>
      intro D hD
      obtain ⟨I, E, i, q, hI, hL, h, hE⟩ := h𝒜 D hD
      exact succ_step h hL (ih E hE)
  exact quasiIso_of_elements _ (h1 D hD).1 (h1 D hD).2 (fun n => (h2 n D hD).1)
    (fun n => (h2 n D hD).2)

end Quasi

end Masullo.ADIV.FibreEval
