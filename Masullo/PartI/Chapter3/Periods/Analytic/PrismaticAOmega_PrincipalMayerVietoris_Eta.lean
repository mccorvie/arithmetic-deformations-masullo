module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris_Cone
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Reduction

/-!
# Décalage of a short exact sequence

Paper: BMS Proposition 6.12 and BhattBMS Lemma 5.14, p. 25. For a short exact sequence
`N ⟶ Y ⟶ Z` of complexes the sequence `ηN ⟶ ηY ⟶ ηZ` is left exact. The cokernel of its
second arrow is the kernel of `H(N/f) ⟶ H(Y/f)` with the Bockstein differential, shifted by
one. So décalage preserves exactness precisely when this kernel is an acyclic complex.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits CochainComplex Masullo.ADI.Scholze

universe u

variable {A : Type u} [CommRing A] (f : A)

section Bockstein

variable (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ)

theorem reductionClass_diff_ker : LinearMap.ker (reductionClass f K i) ≤
    LinearMap.ker ((reductionClass f K (i + 1)).comp (etaDiff f K i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
  intro z hz
  obtain ⟨a, b, _, hb⟩ := (reductionClass_zero f K n z).mp hz
  apply (reductionClass_zero f K (n + 1) _).mpr
  exact ⟨-b, 0, by rw [map_neg, smul_zero, sub_zero]; exact hb,
    by rw [map_zero, neg_zero]; rfl⟩

/-- Paper: BhattBMS Construction 5.6, p. 23. The Bockstein on the cohomology of the Koszul
reduction. It sends the class of `(x, y)` to the class of `(y, 0)`. -/
def bocksteinHom : (koszulModObj f K).homology i ⟶ (koszulModObj f K).homology (i + 1) :=
  ModuleCat.ofHom (LinearMap.liftOfSurjective (reductionClass_surj f K i)
    ⟨_, reductionClass_diff_ker f K i⟩)

theorem bocksteinHom_class (z : etaTerm f K i) :
    bocksteinHom f K i (reductionClass f K i z) =
      reductionClass f K (i + 1) (etaDiff f K i z) :=
  LinearMap.equivOfSurjective_apply (reductionClass_surj f K i) (reductionClass_diff_ker f K i)

theorem bocksteinHom_natural {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L) (i : ℤ) :
    bocksteinHom f K i ≫ HomologicalComplex.homologyMap ((koszulModComplex f).map g) (i + 1) =
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) i ≫ bocksteinHom f L i := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨z, rfl⟩ := reductionClass_surj f K i x
  change HomologicalComplex.homologyMap ((koszulModComplex f).map g) (i + 1)
      (bocksteinHom f K i (reductionClass f K i z)) =
    bocksteinHom f L i (HomologicalComplex.homologyMap ((koszulModComplex f).map g) i
      (reductionClass f K i z))
  rw [bocksteinHom_class, reductionClass_map, reductionClass_map, bocksteinHom_class]
  exact congrArg _ (Subtype.ext (Prod.ext rfl (map_zero (g.f (i + 1 + 1)).hom)))

end Bockstein

/-- The classes in the cohomology of `K/f` killed by a map form an acyclic complex under the
Bockstein. -/
@[expose] def BocksteinExact {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L) : Prop :=
  ∀ (i : ℤ) (x : (koszulModObj f K).homology (i + 1)),
    HomologicalComplex.homologyMap ((koszulModComplex f).map g) (i + 1) x = 0 →
    bocksteinHom f K (i + 1) x = 0 →
    ∃ y : (koszulModObj f K).homology i,
      HomologicalComplex.homologyMap ((koszulModComplex f).map g) i y = 0 ∧
        bocksteinHom f K i y = x

section Sequence

variable (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ))

/-- Décalage of a sequence of complexes. -/
@[expose] def etaSequence : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
  ShortComplex.mk ((etaComplex f).map S.f) ((etaComplex f).map S.g) (by
    rw [← Functor.map_comp, S.zero]
    ext i x
    rfl)

variable {S}

private theorem inj (h : S.ShortExact) (i : ℤ) : Function.Injective (S.f.f i) :=
  (ModuleCat.mono_iff_injective _).mp
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h i).mono_f

private theorem surj (h : S.ShortExact) (i : ℤ) : Function.Surjective (S.g.f i) :=
  (ModuleCat.epi_iff_surjective _).mp
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h i).epi_g

private theorem lift (h : S.ShortExact) (i : ℤ) (x : S.X₂.X i) (hx : S.g.f i x = 0) :
    ∃ a, S.f.f i a = x :=
  (ShortComplex.moduleCat_exact_iff _).mp
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h i).exact x hx

private theorem comp_zero_apply (i : ℤ) (x : S.X₁.X i) : S.g.f i (S.f.f i x) = 0 :=
  ConcreteCategory.congr_hom ((HomologicalComplex.comp_f _ _ i).symm.trans
    (congrArg (fun q => HomologicalComplex.Hom.f q i) S.zero)) x

private theorem comm_apply {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L) (i j : ℤ)
    (x : K.X i) : g.f j (K.d i j x) = L.d i j (g.f i x) :=
  (ConcreteCategory.congr_hom (g.comm i j) x).symm

private theorem dd {K : CochainComplex (ModuleCat.{u} A) ℤ} (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := K.d_comp_d_apply i j k x

/-- Décalage is left exact. -/
theorem etaSequence_left (h : S.ShortExact) :
    (etaSequence f S).Exact ∧ Mono (etaSequence f S).f := by
  constructor
  · apply HomologicalComplex.exact_of_degreewise_exact
    intro i
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    change ∀ x, etaMap f S.g i x = 0 → ∃ a, etaMap f S.f i a = x
    intro x hx
    obtain ⟨a, ha⟩ := lift h i x.val.1 (congrArg (fun z => z.val.1) hx)
    obtain ⟨b, hb⟩ := lift h (i + 1) x.val.2 (congrArg (fun z => z.val.2) hx)
    refine ⟨⟨(a, b), ?_, ?_⟩, Subtype.ext (Prod.ext ha hb)⟩
    · apply inj h (i + 1)
      change S.f.f (i + 1) (S.X₁.d i (i + 1) a) = S.f.f (i + 1) (f • b)
      rw [comm_apply, ha, map_smul, hb]
      exact x.property.1
    · apply inj h (i + 1 + 1)
      change S.f.f (i + 1 + 1) (S.X₁.d (i + 1) (i + 1 + 1) b) = S.f.f (i + 1 + 1) 0
      rw [comm_apply, hb, map_zero]
      exact x.property.2
  · apply HomologicalComplex.mono_of_mono_f
    intro i
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y e
    exact Subtype.ext (Prod.ext (inj h _ (congrArg (fun z => z.val.1) e))
      (inj h _ (congrArg (fun z => z.val.2) e)))

/-- The pair `n` is the boundary of a lift of the pair `z`. -/
private def Rel (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)) (i : ℤ)
    (z : etaTerm f S.X₃ i) (n : etaTerm f S.X₁ (i + 1)) : Prop :=
  ∃ (a : S.X₂.X i) (b : S.X₂.X (i + 1)), S.g.f i a = z.val.1 ∧ S.g.f (i + 1) b = z.val.2 ∧
    S.f.f (i + 1) n.val.1 = S.X₂.d i (i + 1) a - f • b ∧
    S.f.f (i + 1 + 1) n.val.2 = -S.X₂.d (i + 1) (i + 1 + 1) b

private theorem rel_exists (h : S.ShortExact) (i : ℤ) (z : etaTerm f S.X₃ i) :
    ∃ n, Rel f S i z n := by
  obtain ⟨a, ha⟩ := surj h i z.val.1
  obtain ⟨b, hb⟩ := surj h (i + 1) z.val.2
  obtain ⟨n₁, h₁⟩ := lift h (i + 1) (S.X₂.d i (i + 1) a - f • b) (by
    rw [map_sub, map_smul, comm_apply, ha, hb]
    exact sub_eq_zero.mpr z.property.1)
  obtain ⟨n₂, h₂⟩ := lift h (i + 1 + 1) (-S.X₂.d (i + 1) (i + 1 + 1) b) (by
    rw [map_neg, comm_apply, hb]
    exact neg_eq_zero.mpr z.property.2)
  refine ⟨⟨(n₁, n₂), ?_, ?_⟩, a, b, ha, hb, h₁, h₂⟩
  · apply inj h
    change S.f.f _ (S.X₁.d _ _ n₁) = S.f.f _ (f • n₂)
    rw [comm_apply, h₁, map_smul, h₂, map_sub, map_smul, dd, zero_sub, smul_neg]
  · apply inj h
    change S.f.f _ (S.X₁.d _ _ n₂) = S.f.f _ 0
    rw [comm_apply, h₂, map_neg, dd, neg_zero, map_zero]

private theorem rel_class {i : ℤ} {z : etaTerm f S.X₃ i} {n : etaTerm f S.X₁ (i + 1)}
    (h : Rel f S i z n) :
    HomologicalComplex.homologyMap ((koszulModComplex f).map S.f) (i + 1)
      (reductionClass f S.X₁ (i + 1) n) = 0 := by
  obtain ⟨a, b, _, _, h₁, h₂⟩ := h
  exact (reductionClass_map f _ _ S.f n).trans
    ((reductionClass_zero f S.X₂ i (etaMap f S.f (i + 1) n)).mpr ⟨a, b, h₁.symm, h₂.symm⟩)

private theorem rel_of_class {i : ℤ} (n : etaTerm f S.X₁ (i + 1))
    (h : HomologicalComplex.homologyMap ((koszulModComplex f).map S.f) (i + 1)
      (reductionClass f S.X₁ (i + 1) n) = 0) : ∃ z, Rel f S i z n := by
  obtain ⟨a, b, h₁, h₂⟩ := (reductionClass_zero f S.X₂ i (etaMap f S.f (i + 1) n)).mp
    ((reductionClass_map f _ _ S.f n).symm.trans h)
  have h₁' : S.X₂.d i (i + 1) a - f • b = S.f.f (i + 1) n.val.1 := h₁
  have h₂' : -S.X₂.d (i + 1) (i + 1 + 1) b = S.f.f (i + 1 + 1) n.val.2 := h₂
  refine ⟨⟨(S.g.f i a, S.g.f (i + 1) b), ?_, ?_⟩, a, b, rfl, rfl, h₁'.symm, h₂'.symm⟩
  · change S.X₃.d i (i + 1) (S.g.f i a) = f • S.g.f (i + 1) b
    rw [← comm_apply, ← map_smul, ← sub_eq_zero, ← map_sub, h₁', comp_zero_apply]
  · change S.X₃.d (i + 1) (i + 1 + 1) (S.g.f (i + 1) b) = 0
    rw [← comm_apply, ← neg_eq_zero, ← map_neg, h₂', comp_zero_apply]

private theorem rel_image (h : S.ShortExact) {i : ℤ} {z : etaTerm f S.X₃ i}
    {n : etaTerm f S.X₁ (i + 1)} (hr : Rel f S i z n) :
    reductionClass f S.X₁ (i + 1) n = 0 ↔ ∃ y, etaMap f S.g i y = z := by
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := hr
  rw [reductionClass_zero]
  constructor
  · rintro ⟨u, v, hu, hv⟩
    have e₁ : S.X₂.d i (i + 1) a - f • b =
        S.X₂.d i (i + 1) (S.f.f i u) - f • S.f.f (i + 1) v := by
      rw [← h₁, ← hu, map_sub, map_smul, comm_apply]
    have e₂ : S.X₂.d (i + 1) (i + 1 + 1) b = S.X₂.d (i + 1) (i + 1 + 1) (S.f.f (i + 1) v) := by
      apply neg_injective
      rw [← h₂, ← hv, map_neg, comm_apply]
    refine ⟨⟨(a - S.f.f i u, b - S.f.f (i + 1) v), ?_, ?_⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change S.X₂.d i (i + 1) (a - S.f.f i u) = f • (b - S.f.f (i + 1) v)
      rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
      exact e₁
    · change S.X₂.d (i + 1) (i + 1 + 1) (b - S.f.f (i + 1) v) = 0
      rw [map_sub, e₂, sub_self]
    · change S.g.f i (a - S.f.f i u) = _
      rw [map_sub, comp_zero_apply, sub_zero, ha]
    · change S.g.f (i + 1) (b - S.f.f (i + 1) v) = _
      rw [map_sub, comp_zero_apply, sub_zero, hb]
  · rintro ⟨y, rfl⟩
    obtain ⟨u, hu⟩ := lift h i (a - y.val.1) (by rw [map_sub, ha]; exact sub_self _)
    obtain ⟨v, hv⟩ := lift h (i + 1) (b - y.val.2) (by rw [map_sub, hb]; exact sub_self _)
    refine ⟨u, v, inj h _ ?_, inj h _ ?_⟩
    · rw [map_sub, map_smul, comm_apply, hu, hv, h₁, map_sub, smul_sub,
        show S.X₂.d i (i + 1) y.val.1 = f • y.val.2 from y.property.1, sub_sub_sub_cancel_right]
    · rw [map_neg, comm_apply, hv, h₂, map_sub,
        show S.X₂.d (i + 1) (i + 1 + 1) y.val.2 = 0 from y.property.2, sub_zero]

private theorem rel_add {i : ℤ} {z z' : etaTerm f S.X₃ i} {n n' : etaTerm f S.X₁ (i + 1)}
    (h : Rel f S i z n) (h' : Rel f S i z' n') : Rel f S i (z + z') (n + n') := by
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := h
  obtain ⟨a', b', ha', hb', h₁', h₂'⟩ := h'
  refine ⟨a + a', b + b', ?_, ?_, ?_, ?_⟩
  · rw [map_add, ha, ha']; rfl
  · rw [map_add, hb, hb']; rfl
  · refine (map_add _ _ _).trans ?_
    rw [h₁, h₁', map_add, smul_add, add_sub_add_comm]
  · refine (map_add _ _ _).trans ?_
    rw [h₂, h₂', map_add, neg_add]

private theorem rel_diff {i : ℤ} {z : etaTerm f S.X₃ i} {n : etaTerm f S.X₁ (i + 1)}
    (h : Rel f S i z n) : Rel f S (i + 1) (etaDiff f S.X₃ i z) (-etaDiff f S.X₁ (i + 1) n) := by
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := h
  refine ⟨b, 0, hb, map_zero _, ?_, ?_⟩
  · refine (map_neg _ _).trans ?_
    rw [smul_zero, sub_zero]
    exact neg_eq_iff_eq_neg.mpr h₂
  · refine (map_neg _ _).trans ?_
    rw [map_zero]
    exact congrArg _ (map_zero _)

/-- The elementwise form of exactness of the décalage on the right. -/
@[expose] def EtaLifts (S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)) : Prop :=
  ∀ (i : ℤ) (z : etaTerm f S.X₃ (i + 1)),
    (∃ y, etaMap f S.g (i + 1 + 1) y = etaDiff f S.X₃ (i + 1) z) →
    ∃ (w : etaTerm f S.X₃ i) (y : etaTerm f S.X₂ (i + 1)),
      etaDiff f S.X₃ i w + etaMap f S.g (i + 1) y = z

theorem etaLifts_iff (h : S.ShortExact) : EtaLifts f S ↔ BocksteinExact f S.f := by
  constructor
  · intro hl i x hx hb
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
    obtain ⟨n, rfl⟩ := reductionClass_surj f S.X₁ _ x
    obtain ⟨z, hz⟩ := rel_of_class f n hx
    rw [bocksteinHom_class] at hb
    obtain ⟨w, y, e⟩ := hl k z ((rel_image f h (rel_diff f hz)).mp (by
      rw [map_neg, hb, neg_zero]))
    obtain ⟨m, hm⟩ := rel_exists f h k w
    refine ⟨reductionClass f S.X₁ (k + 1) (-m), ?_, ?_⟩
    · rw [map_neg]
      exact (map_neg _ _).trans (neg_eq_zero.mpr (rel_class f hm))
    · rw [bocksteinHom_class, map_neg, map_neg]
      have h₀ : ∃ y, etaMap f S.g (k + 1) y = z + -etaDiff f S.X₃ k w :=
        ⟨y, by rw [← e]; abel⟩
      have hr : Rel f S (k + 1) (-etaDiff f S.X₃ k w) (etaDiff f S.X₁ (k + 1) m) := by
        obtain ⟨a, b, ha, hb, h₁, h₂⟩ := rel_diff f hm
        refine ⟨-a, -b, ?_, ?_, ?_, ?_⟩
        · rw [map_neg, ha]; rfl
        · rw [map_neg, hb]; rfl
        · rw [map_neg, smul_neg, ← neg_sub', ← h₁, ← map_neg]
          exact congrArg _ (neg_neg _).symm
        · rw [map_neg, ← h₂, ← map_neg]
          exact congrArg _ (neg_neg _).symm
      have h₁ := (rel_image f h (rel_add f hz hr)).mpr h₀
      rw [map_add] at h₁
      exact (eq_neg_of_add_eq_zero_left h₁).symm
  · intro hb k z hz
    obtain ⟨n, hn⟩ := rel_exists f h (k + 1) z
    have h₀ := (rel_image f h (rel_diff f hn)).mpr hz
    rw [map_neg, neg_eq_zero, ← bocksteinHom_class] at h₀
    obtain ⟨y, hy, e⟩ := hb (k + 1) _ (rel_class f hn) h₀
    obtain ⟨m, rfl⟩ := reductionClass_surj f S.X₁ _ y
    obtain ⟨w, hw⟩ := rel_of_class f m hy
    obtain ⟨v, hv⟩ := (rel_image f h (rel_add f hn (rel_diff f hw))).mp (by
      rw [map_add, map_neg, ← bocksteinHom_class, e, add_neg_cancel])
    exact ⟨-w, v, by rw [hv, map_neg]; abel⟩

/-- A termwise injective map is a quasi-isomorphism exactly when its cokernel is acyclic.
The cokernel is expressed through a termwise surjective map onto the source. -/
theorem quasiIso_iff_cokernel {K M L : CochainComplex (ModuleCat.{u} A) ℤ} (e : K ⟶ M)
    (j : M ⟶ L) (he : ∀ i, Function.Surjective (e.f i)) (hj : Mono j) :
    QuasiIso j ↔ ∀ (i : ℤ) (z : L.X (i + 1)),
      (∃ y, (e ≫ j).f (i + 1 + 1) y = L.d (i + 1) (i + 1 + 1) z) →
      ∃ (w : L.X i) (y : K.X (i + 1)), L.d i (i + 1) w + (e ≫ j).f (i + 1) y = z := by
  let T : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
    ShortComplex.mk _ _ (cokernel.condition j)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel j }
  have hz (i) (m : M.X i) : T.g.f i (j.f i m) = 0 := comp_zero_apply (S := T) i m
  have hc (i) (y : K.X i) : (e ≫ j).f i y = j.f i (e.f i y) := by
    rw [HomologicalComplex.comp_f]
    rfl
  refine (quasiIso_f_iff hT).trans ((acyclic_iff_elements _).trans ⟨fun h i z hy => ?_,
    fun h i q hq => ?_⟩)
  · obtain ⟨y, hy⟩ := hy
    obtain ⟨t, ht⟩ := h i (T.g.f (i + 1) z) (by
      rw [← comm_apply, ← show _ = L.d _ _ z from hy, hc]
      exact hz _ _)
    obtain ⟨w, rfl⟩ := surj hT i t
    obtain ⟨m, hm⟩ := lift hT (i + 1) (z - L.d i (i + 1) w) (by
      rw [map_sub, sub_eq_zero, ← ht]
      exact (comm_apply T.g i (i + 1) w).symm)
    obtain ⟨y', rfl⟩ := he _ m
    refine ⟨w, y', ?_⟩
    rw [hc, show j.f (i + 1) (e.f (i + 1) y') = z - L.d i (i + 1) w from hm, add_sub_cancel]
  · obtain ⟨z, rfl⟩ := surj hT (i + 1) q
    obtain ⟨m, hm⟩ := lift hT (i + 1 + 1) (L.d (i + 1) (i + 1 + 1) z) (by
      rw [show T.g.f _ (L.d _ _ z) = _ from comm_apply T.g _ _ z]
      exact hq)
    obtain ⟨y, rfl⟩ := he _ m
    obtain ⟨w, y', e'⟩ := h i z ⟨y, (hc _ _).trans hm⟩
    refine ⟨T.g.f i w, ?_⟩
    rw [← comm_apply, ← e', map_add, hc, hz, add_zero]

/-- Paper: BhattBMS Lemma 5.14, p. 25. Décalage preserves a short exact sequence, up to
quasi-isomorphism, exactly when the classes in `H(N/f)` which vanish in `H(Y/f)` form an
acyclic complex under the Bockstein. -/
theorem eta_coneExact_iff (h : S.ShortExact) :
    ConeExact (etaSequence f S) ↔ BocksteinExact f S.f := by
  obtain ⟨he, hm⟩ := etaSequence_left f h
  let g := (etaSequence f S).g
  let T : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ) :=
    ShortComplex.mk (etaSequence f S).f (Abelian.factorThruImage g) (by
      rw [← cancel_mono (Abelian.image.ι g), Category.assoc, Abelian.image.fac, zero_comp]
      exact (etaSequence f S).zero)
  have hT : T.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
        (S₁ := T) (S₂ := etaSequence f S)
        { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι g,
          comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm,
          comm₂₃ := (Category.id_comp _).trans (Abelian.image.fac g).symm }).mpr he
      mono_f := hm }
  have hs (i) : Function.Surjective ((Abelian.factorThruImage g).f i) := surj hT i
  rw [coneExact_iff_right (S := etaSequence f S) (T := T) hT (𝟙 _) (𝟙 _)
      (Abelian.image.ι g) inferInstance
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Abelian.image.fac g)) inferInstance,
    quasiIso_iff_cokernel (Abelian.factorThruImage g) (Abelian.image.ι g) hs inferInstance,
    ← etaLifts_iff f h, Abelian.image.fac]
  have hd (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) (z : etaTerm f K i) :
      (etaObj f K).d i (i + 1) z = etaDiff f K i z :=
    ConcreteCategory.congr_hom (etaObj_d f K i) z
  constructor
  · intro H i z ⟨y, hy⟩
    obtain ⟨w, y', e⟩ := H i z ⟨y, hy.trans (hd _ _ z).symm⟩
    exact ⟨w, y', (congrArg (fun q : etaTerm f S.X₃ (i + 1) =>
      q + etaMap f S.g (i + 1) y') (hd _ _ w)).symm.trans e⟩
  · intro H i z ⟨y, hy⟩
    obtain ⟨w, y', e⟩ := H i z ⟨y, hy.trans (hd _ _ z)⟩
    exact ⟨w, y', (congrArg (fun q : etaTerm f S.X₃ (i + 1) =>
      q + etaMap f S.g (i + 1) y') (hd _ _ w)).trans e⟩

end Sequence

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
