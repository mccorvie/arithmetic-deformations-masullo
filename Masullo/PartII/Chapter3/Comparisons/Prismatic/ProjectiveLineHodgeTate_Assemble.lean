module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_MayerVietoris
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Split

/-!
# Cohomology of a sheaf with a split difference sequence

Let two charts cover an object `W`, and let `F` be a sheaf of modules. If the difference of
restrictions to the overlap is split surjective with kernel `K`, then `F(W) = K` and every class of
the overlap in `H¹(W, F)` vanishes. If it is split injective with cokernel `K`, then `F(W) = 0`,
and if moreover `F` is acyclic on the charts, then `H¹(W, F) = K`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : D}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}
  (F : Sheaf J (ModuleCat.{u + 1} S)) {K : Type v} [AddCommGroup K] [Module S K]

private theorem TwoCharts.restrict_comm (h : TwoCharts J f₀ f₁ a b) (w : F.obj.obj (op W)) :
    F.obj.map a.op (F.obj.map f₀.op w) = F.obj.map b.op (F.obj.map f₁.op w) :=
  (ConcreteCategory.congr_hom (F.obj.map_comp f₀.op a.op) w).symm.trans
    ((congrArg (fun q : V₀₁ ⟶ W => F.obj.map q.op w) h.square.w).trans
      (ConcreteCategory.congr_hom (F.obj.map_comp f₁.op b.op) w))

section Kernel

variable {i₀ : K →ₗ[S] F.obj.obj (op V₀)} {i₁ : K →ₗ[S] F.obj.obj (op V₁)}

/-- The sections over `W` are the kernel of the difference of restrictions. -/
theorem TwoCharts.exists_sections (h : TwoCharts J f₀ f₁ a b)
    (s : SplitKernel (F.obj.map a.op).hom (F.obj.map b.op).hom i₀ i₁) :
    ∃ e : K ≃ₗ[S] F.obj.obj (op W), ∀ x,
      F.obj.map f₀.op (e x) = i₀ x ∧ F.obj.map f₁.op (e x) = i₁ x := by
  have hg (x : K) := h.glue F (i₀ x) (i₁ x) (LinearMap.congr_fun s.comm x)
  choose g hg hu using hg
  have hr := h.restrict_comm F
  have sep (w w' : F.obj.obj (op W)) (h₀ : F.obj.map f₀.op w = F.obj.map f₀.op w')
      (h₁ : F.obj.map f₁.op w = F.obj.map f₁.op w') : w = w' :=
    (h.glue F _ _ (hr w')).unique ⟨h₀, h₁⟩ ⟨rfl, rfl⟩
  let l : K →ₗ[S] F.obj.obj (op W) :=
    { toFun := g
      map_add' := fun x y => sep _ _ (by rw [map_add, (hg _).1, (hg _).1, (hg _).1, map_add])
        (by rw [map_add, (hg _).2, (hg _).2, (hg _).2, map_add])
      map_smul' := fun c x => sep _ _
        (by rw [map_smul, (hg _).1, (hg _).1, map_smul, RingHom.id_apply])
        (by rw [map_smul, (hg _).2, (hg _).2, map_smul, RingHom.id_apply]) }
  refine ⟨LinearEquiv.ofBijective l ⟨fun x y hxy => ?_, fun w => ?_⟩, hg⟩
  · have e : i₀ x = i₀ y := (hg x).1.symm.trans ((congrArg (F.obj.map f₀.op) hxy).trans (hg y).1)
    exact (LinearMap.congr_fun s.value_incl x).symm.trans
      ((congrArg s.value e).trans (LinearMap.congr_fun s.value_incl y))
  · let x₀ := F.obj.map f₀.op w
    let x₁ := F.obj.map f₁.op w
    have e : (F.obj.map a.op).hom x₀ = (F.obj.map b.op).hom x₁ := hr w
    have e₀ : i₀ (s.value x₀) = x₀ := by
      have h1 := LinearMap.congr_fun s.left_zero x₀
      have h2 : s.left ((F.obj.map a.op).hom x₀) = 0 :=
        (congrArg s.left e).trans (LinearMap.congr_fun s.left_one x₁)
      exact ((sub_zero _).symm.trans (congrArg (i₀ (s.value x₀) - ·) h2.symm)).trans h1
    have e₁ : i₁ (s.value x₀) = x₁ :=
      (LinearMap.congr_fun s.right_zero x₀).symm.trans
        ((congrArg s.right e).trans (LinearMap.congr_fun s.right_one x₁))
    exact ⟨s.value x₀, sep _ _ ((hg _).1.trans e₀) ((hg _).2.trans e₁)⟩

/-- The first cohomology vanishes if the difference of restrictions is surjective. -/
theorem TwoCharts.first_zero (h : TwoCharts J f₀ f₁ a b)
    (s : SplitKernel (F.obj.map a.op).hom (F.obj.map b.op).hom i₀ i₁)
    (h₀ : IsZero (cohomologyAt V₀ F 1)) (h₁ : IsZero (cohomologyAt V₁ F 1)) :
    IsZero (cohomologyAt W F 1) := by
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨?_⟩
  have key (c : cohomologyAt W F 1) : c = 0 := by
    obtain ⟨x, rfl⟩ := twoChartClass_surjective F h h₀ h₁ c
    exact (twoChartClass_eq_zero F h x).mpr
      ⟨s.left x, s.right x, (LinearMap.congr_fun s.difference x).symm⟩
  exact fun c c' => (key c).trans (key c').symm

end Kernel

section Cokernel

variable {g : K →ₗ[S] F.obj.obj (op V₀₁)}

/-- There are no sections over `W` if the difference of restrictions is injective. -/
theorem TwoCharts.sections_zero (h : TwoCharts J f₀ f₁ a b)
    (s : SplitCokernel (F.obj.map a.op).hom (F.obj.map b.op).hom g) :
    IsZero (F.obj.obj (op W)) := by
  have hr := h.restrict_comm F
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨?_⟩
  have key (w : F.obj.obj (op W)) : w = 0 := by
    have e₀ : F.obj.map f₀.op w = 0 :=
      (LinearMap.congr_fun s.left_zero (F.obj.map f₀.op w)).symm.trans
        ((congrArg s.left (hr w)).trans (LinearMap.congr_fun s.left_one (F.obj.map f₁.op w)))
    have e₁ : F.obj.map f₁.op w = 0 :=
      (LinearMap.congr_fun s.right_one (F.obj.map f₁.op w)).symm.trans
        ((congrArg s.right (hr w).symm).trans
          (LinearMap.congr_fun s.right_zero (F.obj.map f₀.op w)))
    exact (h.glue F 0 0 (by rw [map_zero, map_zero])).unique ⟨e₀, e₁⟩
      ⟨map_zero _, map_zero _⟩
  exact fun w w' => (key w).trans (key w').symm

/-- The first cohomology is the cokernel of the difference of restrictions. -/
theorem TwoCharts.class_bijective (h : TwoCharts J f₀ f₁ a b)
    (s : SplitCokernel (F.obj.map a.op).hom (F.obj.map b.op).hom g)
    (h₀ : IsZero (cohomologyAt V₀ F 1)) (h₁ : IsZero (cohomologyAt V₁ F 1)) :
    Function.Bijective (twoChartClass F h ∘ₗ g) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨x₀, x₁, e⟩ := (twoChartClass_eq_zero F h (g z)).mp hz
    refine (LinearMap.congr_fun s.residue_gen z).symm.trans ((congrArg s.residue e).trans ?_)
    rw [map_sub]
    exact (congrArg₂ (· - ·) (LinearMap.congr_fun s.residue_one x₁)
      (LinearMap.congr_fun s.residue_zero x₀)).trans (sub_zero _)
  · intro c
    obtain ⟨x, rfl⟩ := twoChartClass_surjective F h h₀ h₁ c
    refine ⟨s.residue x, ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    refine (twoChartClass_eq_zero F h _).mpr ⟨s.left x, -s.right x, ?_⟩
    have e : F.obj.map a.op (s.left x) + F.obj.map b.op (s.right x) + g (s.residue x) = x :=
      LinearMap.congr_fun s.decompose x
    rw [map_neg, eq_sub_of_add_eq' e]
    abel

end Cokernel

end Masullo.ADIV.PrimeComparison.LineCohomology
