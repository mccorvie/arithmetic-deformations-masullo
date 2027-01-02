module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_TwoOpens

/-!
# The Mayer–Vietoris computation on two charts

Let `f₀ : V₀ → W` and `f₁ : V₁ → W` be monomorphisms which cover `W`, with fibre product `V₀₁`, and
let `F` be a sheaf of modules without higher cohomology on `V₀`, `V₁` and `V₀₁`. The map
`twoChartClass : F(V₀₁) → H¹(W, F)` is surjective, its kernel consists of the sections
`x₁ - x₀` with `xᵢ ∈ F(Vᵢ)`, and the higher cohomology of `F` on `W` vanishes.

The sign is that of the Čech cochain `c₀₁ = x₁ - x₀`: for a short exact sequence `0 → F → G → Q → 0`
and a section `q` of `Q` over `W` with lifts `gᵢ` over `Vᵢ`, the class of the section `g₁ - g₀` of
`F` is the connecting image of `q` (`twoChartClass_eq`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {D : Type (u + 1)} [SmallCategory D] (J : GrothendieckTopology D)
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : D}

/-- Two monomorphisms which cover an object, with their fibre product. -/
structure TwoCharts (f₀ : V₀ ⟶ W) (f₁ : V₁ ⟶ W) (a : V₀₁ ⟶ V₀) (b : V₀₁ ⟶ V₁) : Prop where
  mono₀ : Mono f₀
  mono₁ : Mono f₁
  square : IsPullback a b f₀ f₁
  cover : ∀ R : Sieve W, R f₀ → R f₁ → R ∈ J W

variable {J} {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}
  (F : Sheaf J (ModuleCat.{u + 1} S))

section Glue

private def pairObj (V₀ V₁ : D) (i : Bool) : D := Bool.rec V₀ V₁ i

private def pairHom (f₀ : V₀ ⟶ W) (f₁ : V₁ ⟶ W) (i : Bool) : pairObj V₀ V₁ i ⟶ W :=
  match i with
  | false => f₀
  | true => f₁

/-- Sections over the two charts with equal restrictions to the overlap glue uniquely. -/
theorem TwoCharts.glue (h : TwoCharts J f₀ f₁ a b) (x₀ : F.obj.obj (op V₀))
    (x₁ : F.obj.obj (op V₁)) (e : F.obj.map a.op x₀ = F.obj.map b.op x₁) :
    ∃! x : F.obj.obj (op W), F.obj.map f₀.op x = x₀ ∧ F.obj.map f₁.op x = x₁ := by
  let P := F.obj ⋙ forget (ModuleCat.{u + 1} S)
  have hP : Presieve.IsSheaf J P := (isSheaf_iff_isSheaf_of_type J P).mp
    ((sheafCompose J (forget (ModuleCat.{u + 1} S))).obj F).property
  have hs : Presieve.IsSheafFor P (Presieve.ofArrows _ (pairHom f₀ f₁)) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hP _ (h.cover _
      (Sieve.ofArrows_mk _ (pairHom f₀ f₁) false) (Sieve.ofArrows_mk _ (pairHom f₀ f₁) true)))
  have := h.mono₀
  have := h.mono₁
  let x : ∀ i, P.obj (op (pairObj V₀ V₁ i)) := fun i => match i with
    | false => x₀
    | true => x₁
  have hc {Z : D} (g : Z ⟶ V₀) (g' : Z ⟶ V₁) (w : g ≫ f₀ = g' ≫ f₁) :
      F.obj.map g.op x₀ = F.obj.map g'.op x₁ := by
    have h₁ : h.square.lift g g' w ≫ a = g := h.square.lift_fst _ _ _
    have h₂ : h.square.lift g g' w ≫ b = g' := h.square.lift_snd _ _ _
    have e₁ := ConcreteCategory.congr_hom (F.obj.map_comp a.op (h.square.lift g g' w).op) x₀
    have e₂ := ConcreteCategory.congr_hom (F.obj.map_comp b.op (h.square.lift g g' w).op) x₁
    rw [← op_comp, h₁] at e₁
    rw [← op_comp, h₂] at e₂
    exact e₁.trans ((congrArg (F.obj.map (h.square.lift g g' w).op) e).trans e₂.symm)
  have hx : Presieve.Arrows.Compatible P (pairHom f₀ f₁) x := by
    intro i j Z gi gj w
    cases i <;> cases j
    · exact congrArg (fun g : Z ⟶ V₀ => F.obj.map g.op x₀) ((cancel_mono f₀).mp w)
    · exact hc gi gj w
    · exact (hc gj gi w.symm).symm
    · exact congrArg (fun g : Z ⟶ V₁ => F.obj.map g.op x₁) ((cancel_mono f₁).mp w)
  obtain ⟨t, ht, hu⟩ := (Presieve.isSheafFor_arrows_iff P (pairHom f₀ f₁)).mp hs x hx
  exact ⟨t, ⟨ht false, ht true⟩, fun t' ht' => hu t' fun i => by
    cases i
    · exact ht'.1
    · exact ht'.2⟩

end Glue

section Class

variable {T : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))}

/-- The section `s` of the first term over the overlap is the difference `g₁ - g₀` of lifts of the
global section `q` of the last term. -/
@[expose] def Represents (f₀ : V₀ ⟶ W) (f₁ : V₁ ⟶ W) (a : V₀₁ ⟶ V₀) (b : V₀₁ ⟶ V₁)
    (T : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))) (s : T.X₁.obj.obj (op V₀₁))
    (q : T.X₃.obj.obj (op W)) : Prop :=
  ∃ (g₀ : T.X₂.obj.obj (op V₀)) (g₁ : T.X₂.obj.obj (op V₁)),
    T.g.hom.app (op V₀) g₀ = T.X₃.obj.map f₀.op q ∧
    T.g.hom.app (op V₁) g₁ = T.X₃.obj.map f₁.op q ∧
    T.f.hom.app (op V₀₁) s = T.X₂.obj.map b.op g₁ - T.X₂.obj.map a.op g₀

private theorem app_map {G G' : Sheaf J (ModuleCat.{u + 1} S)} (φ : G ⟶ G') {V V' : D} (v : V ⟶ V')
    (x : G.obj.obj (op V')) :
    φ.hom.app (op V) (G.obj.map v.op x) = G'.obj.map v.op (φ.hom.app (op V') x) :=
  ConcreteCategory.congr_hom (φ.hom.naturality v.op) x

private theorem Represents.add {s s' : T.X₁.obj.obj (op V₀₁)} {q q' : T.X₃.obj.obj (op W)}
    (h : Represents f₀ f₁ a b T s q) (h' : Represents f₀ f₁ a b T s' q') :
    Represents f₀ f₁ a b T (s + s') (q + q') := by
  obtain ⟨g₀, g₁, h₀, h₁, e⟩ := h
  obtain ⟨g₀', g₁', h₀', h₁', e'⟩ := h'
  refine ⟨g₀ + g₀', g₁ + g₁', ?_, ?_, ?_⟩
  · rw [map_add, map_add, h₀, h₀']
  · rw [map_add, map_add, h₁, h₁']
  · rw [map_add, map_add, map_add, e, e']
    abel

private theorem Represents.smul {s : T.X₁.obj.obj (op V₀₁)} {q : T.X₃.obj.obj (op W)} (c : S)
    (h : Represents f₀ f₁ a b T s q) : Represents f₀ f₁ a b T (c • s) (c • q) := by
  obtain ⟨g₀, g₁, h₀, h₁, e⟩ := h
  refine ⟨c • g₀, c • g₁, ?_, ?_, ?_⟩
  · rw [map_smul, map_smul, h₀]
  · rw [map_smul, map_smul, h₁]
  · rw [map_smul, map_smul, map_smul, e, smul_sub]

private theorem Represents.map {T' : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))} (φ : T ⟶ T')
    {s : T.X₁.obj.obj (op V₀₁)} {q : T.X₃.obj.obj (op W)} (h : Represents f₀ f₁ a b T s q) :
    Represents f₀ f₁ a b T' (φ.τ₁.hom.app (op V₀₁) s) (φ.τ₃.hom.app (op W) q) := by
  obtain ⟨g₀, g₁, h₀, h₁, e⟩ := h
  have hg (V : D) (x : T.X₂.obj.obj (op V)) : T'.g.hom.app (op V) (φ.τ₂.hom.app (op V) x) =
      φ.τ₃.hom.app (op V) (T.g.hom.app (op V) x) :=
    congrArg (fun m : T.X₂ ⟶ T'.X₃ => m.hom.app (op V) x) φ.comm₂₃
  have hf (V : D) (x : T.X₁.obj.obj (op V)) : T'.f.hom.app (op V) (φ.τ₁.hom.app (op V) x) =
      φ.τ₂.hom.app (op V) (T.f.hom.app (op V) x) :=
    congrArg (fun m : T.X₁ ⟶ T'.X₂ => m.hom.app (op V) x) φ.comm₁₂
  refine ⟨φ.τ₂.hom.app _ g₀, φ.τ₂.hom.app _ g₁, ?_, ?_, ?_⟩
  · rw [hg, h₀, app_map]
  · rw [hg, h₁, app_map]
  · rw [hf, e, map_sub, app_map, app_map]

private theorem connecting_zero (h : TwoCharts J f₀ f₁ a b) (hT : T.ShortExact)
    {q : T.X₃.obj.obj (op W)} (hq : Represents f₀ f₁ a b T 0 q) :
    connecting W hT q = 0 := by
  obtain ⟨g₀, g₁, h₀, h₁, e⟩ := hq
  rw [map_zero] at e
  obtain ⟨g, ⟨e₀, e₁⟩, _⟩ := h.glue T.X₂ g₀ g₁ (sub_eq_zero.mp e.symm).symm
  refine (connecting_eq_zero W hT q).mpr ⟨g, ?_⟩
  refine (h.glue T.X₃ (T.X₃.obj.map f₀.op q) (T.X₃.obj.map f₁.op q) ?_).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
  · rw [← h₀, ← h₁, ← app_map, ← app_map, sub_eq_zero.mp e.symm]
  · rw [← app_map, e₀, h₀]
  · rw [← app_map, e₁, h₁]

private theorem exact_sections (hT : T.ShortExact) (V : D) (x : T.X₂.obj.obj (op V))
    (hx : T.g.hom.app (op V) x = 0) :
    ∃ y : T.X₁.obj.obj (op V), T.f.hom.app (op V) y = x := by
  have := hT.mono_f
  have := (hT.exact.map_of_mono_of_preservesKernel (sectionsAt J S V) inferInstance inferInstance)
  exact (ShortComplex.moduleCat_exact_iff _).mp this x hx

private theorem mono_sections (hT : T.ShortExact) (V : D) :
    Function.Injective (T.f.hom.app (op V)) := by
  have := hT.mono_f
  exact (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((sectionsAt J S V).map T.f)))

/-- If sections of the middle term extend from the overlap to the second chart, every section of the
first term over the overlap is a difference of lifts. -/
private theorem represents_exists (h : TwoCharts J f₀ f₁ a b)
    (hb : Function.Surjective (T.X₂.obj.map b.op)) (s : T.X₁.obj.obj (op V₀₁)) :
    ∃ q, Represents f₀ f₁ a b T s q := by
  obtain ⟨g₁, hg⟩ := hb (T.f.hom.app (op V₀₁) s)
  have hz : T.g.hom.app (op V₀₁) (T.f.hom.app (op V₀₁) s) = 0 :=
    congrArg (fun m : T.X₁ ⟶ T.X₃ => m.hom.app (op V₀₁) s) T.zero
  obtain ⟨q, ⟨h₀, h₁⟩, _⟩ := h.glue T.X₃ 0 (T.g.hom.app (op V₁) g₁) (by
    rw [map_zero, ← app_map, hg, hz])
  exact ⟨q, 0, g₁, by rw [map_zero, h₀], h₁.symm, by rw [hg, map_zero, sub_zero]⟩

end Class

section Cohomology

/-- The embedding of a sheaf in an injective sheaf, with its cokernel. -/
private def resolution : ShortComplex (Sheaf J (ModuleCat.{u + 1} S)) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

private theorem resolution_exact : (resolution F).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono (Injective.ι F))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι F)))

private theorem resolution_injective : Injective (resolution F).X₂ :=
  inferInstanceAs (Injective (Injective.under F))

private theorem restrict_surjective₁ (h : TwoCharts J f₀ f₁ a b)
    (I : Sheaf J (ModuleCat.{u + 1} S)) [Injective I] : Function.Surjective (I.obj.map b.op) := by
  have := h.mono₀
  have : Mono b := ⟨fun g g' w => h.square.hom_ext ((cancel_mono f₀).mp (by
    rw [Category.assoc, Category.assoc, h.square.w, ← Category.assoc, w, Category.assoc])) w⟩
  exact injective_restrict_surjective b I

private theorem class_exists (h : TwoCharts J f₀ f₁ a b) (s : F.obj.obj (op V₀₁)) :
    ∃ q, Represents f₀ f₁ a b (resolution F) s q :=
  represents_exists (T := resolution F) h (restrict_surjective₁ h (Injective.under F)) s

/-- The connecting image depends only on the section over the overlap. -/
private theorem class_unique (h : TwoCharts J f₀ f₁ a b)
    {T : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))} (hT : T.ShortExact)
    {s : T.X₁.obj.obj (op V₀₁)} {q q' : T.X₃.obj.obj (op W)} (hq : Represents f₀ f₁ a b T s q)
    (hq' : Represents f₀ f₁ a b T s q') : connecting W hT q = connecting W hT q' := by
  have e := hq.add (hq'.smul (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel] at e
  have := connecting_zero h hT e
  rwa [map_add, map_neg, add_neg_eq_zero] at this

/-- The first cohomology class over `W` of a section over the overlap of two charts, with the sign
of the Čech cochain `c₀₁ = x₁ - x₀`. -/
def twoChartClass (h : TwoCharts J f₀ f₁ a b) :
    F.obj.obj (op V₀₁) →ₗ[S] cohomologyAt W F 1 where
  toFun s := connecting W (resolution_exact F) (class_exists F h s).choose
  map_add' s s' := by
    refine (class_unique h (resolution_exact F) (class_exists F h (s + s')).choose_spec
      ((class_exists F h s).choose_spec.add (class_exists F h s').choose_spec)).trans ?_
    exact map_add _ _ _
  map_smul' c s := by
    refine (class_unique h (resolution_exact F) (class_exists F h (c • s)).choose_spec
      ((class_exists F h s).choose_spec.smul c)).trans ?_
    exact map_smul _ _ _

/-- The class of a section over the overlap is computed in every short exact sequence: it is the
connecting image of a section `q` whose lifts `g₀`, `g₁` to the charts satisfy `s = g₁ - g₀`. -/
theorem twoChartClass_eq (h : TwoCharts J f₀ f₁ a b)
    {T : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))} (hT : T.ShortExact)
    {s : T.X₁.obj.obj (op V₀₁)} {q : T.X₃.obj.obj (op W)} (hq : Represents f₀ f₁ a b T s q) :
    twoChartClass T.X₁ h s = connecting W hT q := by
  have := hT.mono_f
  have := hT.epi_g
  let R := resolution T.X₁
  have : Injective R.X₂ := resolution_injective T.X₁
  let i : T.X₁ ⟶ R.X₂ := R.f
  have hi : i ≫ R.g = 0 := R.zero
  let v : T.X₂ ⟶ R.X₂ := Injective.factorThru i T.f
  have hv : T.f ≫ v = i := Injective.comp_factorThru i T.f
  let w : T.X₃ ⟶ R.X₃ := hT.exact.desc (v ≫ R.g) (by rw [← Category.assoc, hv, hi])
  have hw : T.g ≫ w = v ≫ R.g := hT.exact.g_desc _ _
  let φ : T ⟶ R := { τ₁ := 𝟙 _, τ₂ := v, τ₃ := w, comm₁₂ := (Category.id_comp _).trans hv.symm,
                     comm₂₃ := hw.symm }
  have e := class_unique h (resolution_exact T.X₁) (class_exists T.X₁ h s).choose_spec
    (hq.map φ)
  refine e.trans ((connecting_natural W hT (resolution_exact T.X₁) φ q).trans ?_)
  exact ConcreteCategory.congr_hom (((sectionsAt J S W).rightDerived 1).map_id T.X₁) _

/-- The class vanishes exactly on the differences of sections over the charts. -/
theorem twoChartClass_eq_zero (h : TwoCharts J f₀ f₁ a b) (s : F.obj.obj (op V₀₁)) :
    twoChartClass F h s = 0 ↔ ∃ (x₀ : F.obj.obj (op V₀)) (x₁ : F.obj.obj (op V₁)),
      s = F.obj.map b.op x₁ - F.obj.map a.op x₀ := by
  let R := resolution F
  have hR : R.ShortExact := resolution_exact F
  have hz (V : D) (x : F.obj.obj (op V)) : R.g.hom.app (op V) (R.f.hom.app (op V) x) = 0 :=
    congrArg (fun m : R.X₁ ⟶ R.X₃ => m.hom.app (op V) x) R.zero
  constructor
  · intro hs
    obtain ⟨g₀, g₁, h₀, h₁, e⟩ := (class_exists F h s).choose_spec
    obtain ⟨g, hg⟩ := (connecting_eq_zero W hR _).mp hs
    obtain ⟨x₀, hx₀⟩ := exact_sections hR V₀ (g₀ - R.X₂.obj.map f₀.op g) (by
      rw [map_sub, h₀, app_map, hg, sub_self])
    obtain ⟨x₁, hx₁⟩ := exact_sections hR V₁ (g₁ - R.X₂.obj.map f₁.op g) (by
      rw [map_sub, h₁, app_map, hg, sub_self])
    refine ⟨x₀, x₁, mono_sections hR V₀₁ (e.trans ?_)⟩
    have hc : R.X₂.obj.map a.op (R.X₂.obj.map f₀.op g) =
        R.X₂.obj.map b.op (R.X₂.obj.map f₁.op g) := by
      have e₁ := ConcreteCategory.congr_hom (R.X₂.obj.map_comp f₀.op a.op) g
      have e₂ := ConcreteCategory.congr_hom (R.X₂.obj.map_comp f₁.op b.op) g
      rw [← op_comp, h.square.w, op_comp] at e₁
      exact e₁.symm.trans e₂
    refine Eq.trans ?_ (map_sub (R.f.hom.app (op V₀₁)).hom _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· - ·) (app_map R.f b x₁) (app_map R.f a x₀)).symm
    rw [hx₀, hx₁, map_sub, map_sub, hc]
    abel
  · rintro ⟨x₀, x₁, rfl⟩
    refine (twoChartClass_eq h hR (q := 0)
      ⟨R.f.hom.app _ x₀, R.f.hom.app _ x₁, ?_, ?_, ?_⟩).trans (map_zero _)
    · rw [hz, map_zero]
    · rw [hz, map_zero]
    · exact (map_sub (R.f.hom.app (op V₀₁)).hom _ _).trans
        (congrArg₂ (· - ·) (app_map R.f b x₁) (app_map R.f a x₀))

/-- Every class over `W` comes from the overlap if there is no first cohomology on the charts. -/
theorem twoChartClass_surjective (h : TwoCharts J f₀ f₁ a b) (h₀ : IsZero (cohomologyAt V₀ F 1))
    (h₁ : IsZero (cohomologyAt V₁ F 1)) : Function.Surjective (twoChartClass F h) := by
  let R := resolution F
  have hR : R.ShortExact := resolution_exact F
  intro c
  have : Injective R.X₂ := resolution_injective F
  obtain ⟨q, rfl⟩ := connecting_surjective W hR (cohomologyAt_injective W R.X₂ 0) c
  have lift {V : D} (hV : IsZero (cohomologyAt V F 1)) (x : R.X₃.obj.obj (op V)) :
      ∃ g, R.g.hom.app (op V) g = x := by
    have := ModuleCat.isZero_iff_subsingleton.mp hV
    exact (connecting_eq_zero V hR x).mp (this.elim (α := cohomologyAt V F 1) _ _)
  obtain ⟨g₀, e₀⟩ := lift h₀ (R.X₃.obj.map f₀.op q)
  obtain ⟨g₁, e₁⟩ := lift h₁ (R.X₃.obj.map f₁.op q)
  obtain ⟨s, hs⟩ := exact_sections hR V₀₁ (R.X₂.obj.map b.op g₁ - R.X₂.obj.map a.op g₀) (by
    have e₁' := ConcreteCategory.congr_hom (R.X₃.obj.map_comp f₀.op a.op) q
    have e₂' := ConcreteCategory.congr_hom (R.X₃.obj.map_comp f₁.op b.op) q
    rw [← op_comp, h.square.w, op_comp] at e₁'
    rw [map_sub, app_map, app_map, e₀, e₁, sub_eq_zero]
    exact e₂'.symm.trans e₁')
  exact ⟨s, twoChartClass_eq h hR ⟨g₀, g₁, e₀, e₁, hs⟩⟩

private theorem higher_zero (h : TwoCharts J f₀ f₁ a b) (n : ℕ) :
    ∀ F : Sheaf J (ModuleCat.{u + 1} S), (∀ m, IsZero (cohomologyAt V₀ F (m + 1))) →
      (∀ m, IsZero (cohomologyAt V₁ F (m + 1))) → (∀ m, IsZero (cohomologyAt V₀₁ F (m + 1))) →
        IsZero (cohomologyAt W F (n + 2)) := by
  have shift {V : D} (F : Sheaf J (ModuleCat.{u + 1} S)) (m : ℕ) :
      Nonempty (cohomologyAt V (resolution F).X₃ (m + 1) ≅ cohomologyAt V F (m + 2)) :=
    have := resolution_injective F
    cohomologyAt_shift V (resolution_exact F) m (cohomologyAt_injective V (resolution F).X₂ m)
      (cohomologyAt_injective V (resolution F).X₂ (m + 1))
  induction n with
  | zero =>
    intro F h₀ h₁ h₂
    refine IsZero.of_iso ?_ (shift F 0).some.symm
    have hs := twoChartClass_surjective (resolution F).X₃ h ((h₀ 1).of_iso (shift F 0).some)
      ((h₁ 1).of_iso (shift F 0).some)
    refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun c c' => ?_⟩
    have hz (c : cohomologyAt W (resolution F).X₃ 1) : c = 0 := by
      obtain ⟨s, rfl⟩ := hs c
      obtain ⟨g, rfl⟩ := (connecting_eq_zero V₀₁ (resolution_exact F) s).mp
        ((ModuleCat.isZero_iff_subsingleton.mp (h₂ 0)).elim (α := cohomologyAt V₀₁ F 1) _ _)
      have := resolution_injective F
      obtain ⟨g₁, rfl⟩ := restrict_surjective₁ h (resolution F).X₂ g
      refine (twoChartClass_eq_zero _ h _).mpr ⟨0, (resolution F).g.hom.app _ g₁, ?_⟩
      rw [app_map, map_zero, sub_zero]
    exact (hz c).trans (hz c').symm
  | succ n ih =>
    intro F h₀ h₁ h₂
    exact (ih (resolution F).X₃ (fun m => (h₀ (m + 1)).of_iso (shift F m).some)
      (fun m => (h₁ (m + 1)).of_iso (shift F m).some)
      (fun m => (h₂ (m + 1)).of_iso (shift F m).some)).of_iso (shift F (n + 1)).some.symm

/-- A sheaf which is acyclic on two covering charts and on their overlap has no cohomology in
degrees at least two. -/
theorem twoChart_higher_zero (h : TwoCharts J f₀ f₁ a b)
    (h₀ : ∀ m, IsZero (cohomologyAt V₀ F (m + 1))) (h₁ : ∀ m, IsZero (cohomologyAt V₁ F (m + 1)))
    (h₂ : ∀ m, IsZero (cohomologyAt V₀₁ F (m + 1))) (n : ℕ) :
    IsZero (cohomologyAt W F (n + 2)) :=
  higher_zero h n F h₀ h₁ h₂

end Cohomology

end Masullo.ADIV.PrimeComparison.LineCohomology
