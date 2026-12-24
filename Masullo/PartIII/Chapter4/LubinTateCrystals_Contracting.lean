module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Cover
public import StacksFrontier.Homology.CompositeCollapse
import Masullo.PartIII.Chapter4.LubinTateCrystals_Contracting_Imports

/-! Complete, Theorem III.4.3.5.1, p. 335. Higher limits on the diagram of lifts.

We dimension shift on projective presentations of constant diagrams. Over the category
of lifts to a fixed object the presentations are still projective. On a contracting
category the kernel inclusions stay monic on taking colimits, by comparing lifts of
the contraction one kernel at a time. Thus their left Kan extensions are locally
injective. After sheafification this gives the extension property needed for the shift. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points
open CategoryTheory Limits Opposite

section Contraction

variable {C A : Type*} [Category* C] [Category* A] [Abelian A]

-- A morphism factoring through a projective lifts through every epimorphism.
private def Liftable {X Y : A} (f : X ⟶ Y) : Prop :=
  ∀ {Z : A} (p : Z ⟶ Y), Epi p → ∃ l : X ⟶ Z, l ≫ p = f

-- The functoriality of the constant diagram under endofunctors persists on
-- successive syzygies modulo maps factoring through a projective.
private def Stable (D : C ⥤ A) : Prop :=
  ∃ l : ∀ G : C ⥤ C, D ⟶ G ⋙ D,
    Liftable ((show D ⟶ D from l (𝟭 C)) - 𝟙 D) ∧
    ∀ ⦃G H : C ⥤ C⦄ (a : G ⟶ H), Liftable (l G ≫ Functor.whiskerRight a D - l H)

private theorem stable_const (X : A) : Stable ((Functor.const C).obj X) := by
  refine ⟨fun _ ↦ 𝟙 _, ?_, ?_⟩
  · intro Z p _
    exact ⟨0, zero_comp.trans (sub_self _).symm⟩
  · intro G H a Z p _
    refine ⟨0, ?_⟩
    rw [zero_comp, Category.id_comp]
    exact (sub_self _).symm

variable {S : ShortComplex (C ⥤ A)}

private theorem whisker_exact (h : S.ShortExact) {D : Type*} [Category* D] (G : D ⥤ C) :
    (S.map ((Functor.whiskeringLeft _ _ A).obj G)).ShortExact :=
  h.map_of_exact _

-- Lift a comparison to the middle terms and then restrict it to kernels.
private theorem lift_comparison (h : S.ShortExact) [Projective S.X₂]
    (G : C ⥤ C) (l : S.X₃ ⟶ G ⋙ S.X₃) :
    ∃ (a : S.X₁ ⟶ G ⋙ S.X₁) (b : S.X₂ ⟶ G ⋙ S.X₂),
      a ≫ Functor.whiskerLeft G S.f = S.f ≫ b ∧ b ≫ Functor.whiskerLeft G S.g = S.g ≫ l := by
  have he := whisker_exact h G
  have : Epi (Functor.whiskerLeft G S.g) := he.epi_g
  have : Mono (S.map ((Functor.whiskeringLeft _ _ A).obj G)).f := he.mono_f
  obtain ⟨b, hb⟩ := Projective.factors (S.g ≫ l) (Functor.whiskerLeft G S.g)
  have w : (S.f ≫ b) ≫ Functor.whiskerLeft G S.g = 0 := by
    rw [Category.assoc, hb, S.zero_assoc, zero_comp]
  obtain ⟨a, ha⟩ := he.exact.lift' (S.f ≫ b) w
  exact ⟨a, b, ha, hb⟩

-- If the difference of two comparisons lifts, the difference on the
-- kernels extends across the first inclusion. This is the homotopy step.
private theorem compare_kernel {D : Type*} [Category* D] [Abelian D] {U V : ShortComplex D}
    (h : V.ShortExact) (a : U.X₁ ⟶ V.X₁) (b : U.X₂ ⟶ V.X₂) (l : U.X₃ ⟶ V.X₃)
    (ha : a ≫ V.f = U.f ≫ b) (hb : b ≫ V.g = U.g ≫ l) (hl : Liftable l) :
    ∃ k : U.X₂ ⟶ V.X₁, U.f ≫ k = a := by
  have := h.mono_f
  obtain ⟨r, hr⟩ := hl _ h.epi_g
  obtain ⟨k, hk⟩ := h.exact.lift' (b - U.g ≫ r) (by
    rw [Preadditive.sub_comp, hb, Category.assoc, hr, sub_self])
  refine ⟨k, (cancel_mono V.f).mp ?_⟩
  rw [Category.assoc, hk, Preadditive.comp_sub, U.zero_assoc, zero_comp, sub_zero, ha]

private theorem comparisons (h : S.ShortExact) [Projective S.X₂] (hs : Stable S.X₃) :
    ∃ (a : ∀ G : C ⥤ C, S.X₁ ⟶ G ⋙ S.X₁),
      (∀ G, ∃ b : S.X₂ ⟶ G ⋙ S.X₂, a G ≫ Functor.whiskerLeft G S.f = S.f ≫ b) ∧
      (∃ k, S.f ≫ k = (show S.X₁ ⟶ S.X₁ from a (𝟭 C)) - 𝟙 S.X₁) ∧
      ∀ ⦃G H : C ⥤ C⦄ (t : G ⟶ H), ∃ k, S.f ≫ k = a G ≫ Functor.whiskerRight t S.X₁ - a H := by
  obtain ⟨l, li, ln⟩ := hs
  choose a b ha hb using fun G ↦ lift_comparison h G (l G)
  refine ⟨a, fun G ↦ ⟨b G, ha G⟩, ?_, ?_⟩
  · refine compare_kernel (U := S) h _ ((show S.X₂ ⟶ S.X₂ from b (𝟭 C)) - 𝟙 _) _ ?_ ?_ li
    · rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.comp_id, Category.id_comp]
      exact congrArg (· - S.f) (ha (𝟭 C))
    · rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.comp_id, Category.id_comp]
      exact congrArg (· - S.g) (hb (𝟭 C))
  · intro G H t
    refine compare_kernel (U := S) (whisker_exact h H) _
      (b G ≫ Functor.whiskerRight t S.X₂ - b H) _ ?_ ?_ (ln t)
    · change _ ≫ Functor.whiskerLeft H S.f = _
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
        ← Functor.whiskerLeft_comp_whiskerRight, ← Category.assoc, ha, ha, Category.assoc]
    · change _ ≫ Functor.whiskerLeft H S.g = _
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
        ← Functor.whiskerLeft_comp_whiskerRight, ← Category.assoc, hb, hb, Category.assoc]

private theorem stable_kernel (h : S.ShortExact) [Projective S.X₂] (hs : Stable S.X₃) :
    Stable S.X₁ := by
  obtain ⟨a, _, hi, hn⟩ := comparisons h hs
  have aux {Y : C ⥤ A} {f : S.X₁ ⟶ Y} (e : ∃ k, S.f ≫ k = f) : Liftable f := by
    obtain ⟨k, rfl⟩ := e
    intro Z p hp
    exact ⟨S.f ≫ Projective.factorThru k p, by rw [Category.assoc, Projective.factorThru_comp]⟩
  exact ⟨a, aux hi, fun _ _ t ↦ aux (hn t)⟩

variable [HasColimitsOfShape C A]

private theorem colim_const_zero {P Q : C ⥤ A} (f : P ⟶ Q) [Mono f]
    (i : C) {X : A} (x : X ⟶ colimit P) (hx : x ≫ colim.map f = 0)
    (a : P ⟶ (Functor.const C).obj i ⋙ P)
    (b : Q ⟶ (Functor.const C).obj i ⋙ Q)
    (hab : a ≫ Functor.whiskerLeft ((Functor.const C).obj i) f = f ≫ b) :
    x ≫ colim.map a ≫ colimit.pre P ((Functor.const C).obj i) = 0 := by
  let ca : Cocone P := ⟨P.obj i, a ≫ (Functor.constComp C i P).hom⟩
  let cb : Cocone Q := ⟨Q.obj i, b ≫ (Functor.constComp C i Q).hom⟩
  have h : colimit.desc P ca ≫ f.app i = colim.map f ≫ colimit.desc Q cb := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, colimit.ι_map_assoc, colimit.ι_desc]
    simp only [ca, cb, NatTrans.comp_app, Functor.constComp_hom_app, Category.comp_id]
    exact congr_app hab j
  have := (NatTrans.mono_iff_mono_app f).mp ‹Mono f› i
  have z : x ≫ colimit.desc P ca = 0 := by
    rw [← cancel_mono (f.app i), Category.assoc, h, ← Category.assoc, hx, zero_comp, zero_comp]
  have e : colim.map a ≫ colimit.pre P ((Functor.const C).obj i) =
      colimit.desc P ca ≫ colimit.ι P i := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_map_assoc, colimit.ι_pre, colimit.ι_desc_assoc]
    simp only [ca, NatTrans.comp_app, Functor.constComp_hom_app, Category.comp_id]; rfl
  rw [e, ← Category.assoc, z, zero_comp]

private theorem colim_mono (h : S.ShortExact) [Projective S.X₂] (hs : Stable S.X₃)
    (hc : Contracts C) : Mono (colim.map S.f) := by
  obtain ⟨a, b, ⟨k, hi⟩, hn⟩ := comparisons h hs
  have : (Functor.const C : A ⥤ C ⥤ A).Additive := ⟨by intros; rfl⟩
  have : (colim : (C ⥤ A) ⥤ A).Additive :=
    colimConstAdj.left_adjoint_additive
  apply Preadditive.mono_of_cancel_zero
  intro X x hx
  let v (G : C ⥤ C) := x ≫ colim.map (a G) ≫ colimit.pre S.X₁ G
  have kill {D : C ⥤ A} {p q : S.X₁ ⟶ D} (k : S.X₂ ⟶ D) (hk : S.f ≫ k = p - q) :
      x ≫ colim.map p = x ≫ colim.map q := by
    apply sub_eq_zero.mp
    rw [← Preadditive.comp_sub, ← Functor.map_sub, ← hk, Functor.map_comp, ← Category.assoc,
      hx, zero_comp]
  have same {G H : C ⥤ C} (t : G ⟶ H) : v G = v H := by
    obtain ⟨r, hr⟩ := hn t
    dsimp only [v]
    rw [colimit.pre_map' S.X₁ t, ← Category.assoc (colim.map _), ← Functor.map_comp,
      ← Category.assoc, kill r hr, Category.assoc]
  obtain ⟨i, hi'⟩ := hc
  have e {G H : C ⥤ C} (r : Relation.EqvGen (fun F L : C ⥤ C ↦ Nonempty (F ⟶ L)) G H) :
      v G = v H := by
    induction r with
    | rel _ _ t => exact same t.some
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  have := h.mono_f
  obtain ⟨d, hd⟩ := b ((Functor.const C).obj i)
  have one : v (𝟭 C) = x := by
    have he : colimit.pre S.X₁ (𝟭 C) = 𝟙 (colimit S.X₁) := by
      rw [colimit.pre_id]
      exact colim.map_id S.X₁
    exact (congrArg (x ≫ colim.map (a (𝟭 C)) ≫ ·) he).trans (by
      change x ≫ colim.map (show S.X₁ ⟶ S.X₁ from a (𝟭 C)) ≫ 𝟙 _ = x
      rw [Category.comp_id]
      exact (kill k hi).trans (by rw [colim.map_id, Category.comp_id]))
  exact one.symm.trans ((e hi').trans (colim_const_zero S.f i x hx _ d hd))

end Contraction

section Projectives

variable {I C : Type 1} [Category.{0} I] [Category.{0} C] {A : Type*} [Category.{1} A] [Abelian A]
    [HasCoproducts.{0} A] [HasCoproducts.{1} A]

-- On the comma category a generator indexed by i splits into generators
-- indexed by the maps K(i) → T. Lift on each summand separately.
private theorem comma_projective (K : I ⥤ C) (T : C) (i : I) (P : A) [Projective P] :
    Projective (CostructuredArrow.proj K T ⋙ (evaluationLeftAdjoint A i).obj P) := by
  constructor
  intro E Y f e he
  let inc (j : I) (a : i ⟶ j) := Sigma.ι (fun _ : i ⟶ j ↦ P) a
  let point (p : K.obj i ⟶ T) : CostructuredArrow K T := CostructuredArrow.mk p
  have gen (p : K.obj i ⟶ T) : ∃ l : P ⟶ E.obj (point p),
      l ≫ e.app (point p) = inc i (𝟙 i) ≫ f.app (point p) := by
    have := (NatTrans.epi_iff_epi_app _).mp he (point p)
    exact Projective.factors _ _
  choose l hl using gen
  let leg (x : CostructuredArrow K T) (a : i ⟶ x.left) :
      point (K.map a ≫ x.hom) ⟶ x := CostructuredArrow.homMk a rfl
  let L (x : CostructuredArrow K T) := Sigma.desc fun a : i ⟶ x.left ↦
    l (K.map a ≫ x.hom) ≫ E.map (leg x a)
  have fac' (x : CostructuredArrow K T) (p : K.obj i ⟶ T) (a : i ⟶ x.left)
      (g : point p ⟶ x) (hg : g.left = a) :
      inc x.left a ≫ L x = l p ≫ E.map g := by
    have h : K.map a ≫ x.hom = p := by rw [← hg]; exact CostructuredArrow.w g
    subst p
    have : leg x a = g := CostructuredArrow.hom_ext _ _ hg.symm
    unfold L inc
    rw [Sigma.ι_comp_desc, this]
  have fac (x : CostructuredArrow K T) (p : K.obj i ⟶ T) (g : point p ⟶ x) :=
    fac' x p _ g rfl
  have inc_map {j k : I} (a : i ⟶ j) (b : j ⟶ k) :
      inc j a ≫ ((evaluationLeftAdjoint A i).obj P).map b = inc k (a ≫ b) := by
    exact Sigma.ι_comp_desc (fun c : i ⟶ j ↦ inc k (c ≫ b)) a
  have nat {x y : CostructuredArrow K T} (g : x ⟶ y) :
      ((evaluationLeftAdjoint A i).obj P).map g.left ≫ L y = L x ≫ E.map g := by
    apply Sigma.hom_ext
    intro a
    change inc x.left a ≫ _ = inc x.left a ≫ _
    erw [← Category.assoc, inc_map, ← Category.assoc]
    exact (fac y _ (leg x a ≫ g)).trans (by
      rw [E.map_comp, ← Category.assoc]
      exact congrArg (· ≫ E.map g) (fac x _ (leg x a)).symm)
  refine ⟨⟨L, fun _ _ g ↦ nat g⟩, ?_⟩
  apply NatTrans.ext
  funext x
  change L x ≫ e.app x = f.app x
  apply Sigma.hom_ext
  intro a
  let g := leg x a
  rw [← Category.assoc]
  refine (congrArg (· ≫ e.app x) (fac x _ g)).trans ?_
  erw [Category.assoc, e.naturality, ← Category.assoc, hl, Category.assoc, ← f.naturality]
  change inc i (𝟙 i) ≫ ((evaluationLeftAdjoint A i).obj P).map a ≫ f.app x = _
  erw [← Category.assoc, inc_map, Category.id_comp]
  rfl

-- Simultaneously projective over I and over every comma category.
private theorem presentation [EnoughProjectives A] (K : I ⥤ C) (D : I ⥤ A) :
    ∃ (Q : I ⥤ A) (p : Q ⟶ D), Epi p ∧ Projective Q ∧
      ∀ T, Projective (CostructuredArrow.proj K T ⋙ Q) := by
  let P (i : I) := (evaluationLeftAdjoint A i).obj (Projective.over (D.obj i))
  let π (i : I) : P i ⟶ D :=
    ((evaluationAdjunctionRight A i).homEquiv _ _).symm (Projective.π (D.obj i))
  let e : (∐ P) ⟶ D := Sigma.desc π
  refine ⟨_, e, ?_, ?_, ?_⟩
  · apply (NatTrans.epi_iff_epi_app _).mpr
    intro i
    let j := Sigma.ι (fun _ : i ⟶ i ↦ Projective.over (D.obj i)) (𝟙 i) ≫ (Sigma.ι P i).app i
    have h : j ≫ e.app i = Projective.π (D.obj i) := by
      unfold j e
      erw [Category.assoc, ← NatTrans.comp_app, Sigma.ι_comp_desc]
      have he := ((evaluationAdjunctionRight A i).homEquiv (Projective.over (D.obj i)) D).apply_symm_apply
        (Projective.π (D.obj i))
      rw [Adjunction.homEquiv_unit, evaluationAdjunctionRight_unit_app] at he
      exact he
    have : Epi (j ≫ e.app i) := by rw [h]; infer_instance
    exact epi_of_epi j _
  · have (i : I) : Projective (P i) := by
      have := Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
        (evaluationAdjunctionRight A i)
      dsimp only [P]
      infer_instance
    infer_instance
  · intro T
    let F := (Functor.whiskeringLeft _ _ A).obj (CostructuredArrow.proj K T)
    have (i : I) : Projective (F.obj (P i)) := comma_projective K T i _
    exact Projective.of_iso (asIso (sigmaComparison F P)) inferInstance

end Projectives

section Shift

variable {A : Type*} [Category* A] [Abelian A] {Z : A}

-- Lift a cycle from a projective presentation, then correct its restriction
-- to the kernel by a boundary. The correction in degree zero uses Z itself.
private theorem shift_step (J : InjectiveResolution Z) {D Q : A} (p : Q ⟶ D)
    [Epi p] [Projective Q] (n : ℕ)
    (corr : ∀ y : kernel p ⟶ J.cocomplex.X n, y ≫ J.cocomplex.d n (n+1) = 0 →
      ∃ c : Q ⟶ J.cocomplex.X n, c ≫ J.cocomplex.d n (n+1) = 0 ∧ kernel.ι p ≫ c = y)
    (x : D ⟶ J.cocomplex.X (n+1)) (hx : x ≫ J.cocomplex.d (n+1) (n+2) = 0) :
    ∃ y : D ⟶ J.cocomplex.X n, y ≫ J.cocomplex.d n (n+1) = x := by
  have w : (p ≫ x) ≫ J.cocomplex.d (n+1) (n+2) = 0 := by
    rw [Category.assoc, hx, comp_zero]
  let b := (J.exact_succ n).liftFromProjective (p ≫ x) w
  have hb : b ≫ J.cocomplex.d n (n+1) = p ≫ x :=
    (J.exact_succ n).liftFromProjective_comp _ _
  obtain ⟨c, hc, h⟩ := corr (kernel.ι p ≫ b) (by
    rw [Category.assoc, hb, kernel.condition_assoc, zero_comp])
  obtain ⟨y, hy⟩ := (ShortComplex.exact_kernel p).desc' (b - c) (by
    change kernel.ι p ≫ (b - c) = 0
    rw [Preadditive.comp_sub, h, sub_self])
  change p ≫ y = b - c at hy
  exact ⟨y, (cancel_epi p).mp (by
    rw [← Category.assoc, hy, Preadditive.sub_comp, hb, hc, sub_zero])⟩

-- Extension on the syzygies of D suffices for Hom(D, -) to be exact in
-- positive degrees on the injective resolution of Z.
private theorem dimension_shift (J : InjectiveResolution Z) (good : A → Prop)
    (step : ∀ D, good D → ∃ (Q : A) (p : Q ⟶ D), Epi p ∧ Projective Q ∧ good (kernel p) ∧
      ∀ g : kernel p ⟶ Z, ∃ a, kernel.ι p ≫ a = g)
    (n : ℕ) (D : A) (hD : good D) (x : D ⟶ J.cocomplex.X (n+1))
    (hx : x ≫ J.cocomplex.d (n+1) (n+2) = 0) :
    ∃ y : D ⟶ J.cocomplex.X n, y ≫ J.cocomplex.d n (n+1) = x := by
  induction n generalizing D with
  | zero =>
    obtain ⟨Q, p, hp, hQ, _, ext⟩ := step D hD
    refine shift_step J p 0 ?_ x hx
    intro y hy
    obtain ⟨g, hg⟩ := J.exact₀.lift' y hy
    obtain ⟨a, ha⟩ := ext g
    exact ⟨a ≫ J.ι.f 0, by rw [Category.assoc, J.ι_f_zero_comp_complex_d, comp_zero],
      by rw [← Category.assoc, ha]; exact hg⟩
  | succ n ih =>
    obtain ⟨Q, p, hp, hQ, hk, _⟩ := step D hD
    refine shift_step J p (n+1) ?_ x hx
    intro y hy
    obtain ⟨g, hg⟩ := ih _ hk y hy
    exact ⟨Injective.factorThru g (kernel.ι p) ≫ J.cocomplex.d n (n+1),
      by rw [Category.assoc, J.complex_d_comp, comp_zero],
      by rw [← Category.assoc, Injective.comp_factorThru, hg]⟩

end Shift

section Local
variable {I C : Type 1} [Category.{0} I] [Category.{0} C] {R : Type 1} [CommRing R]
  {K : I ⥤ Cᵒᵖ} {J : GrothendieckTopology C}

private def Admissible (K : I ⥤ Cᵒᵖ) (D : I ⥤ ModuleCat.{1} R) : Prop :=
  ∀ T : Cᵒᵖ, Stable (CostructuredArrow.proj K T ⋙ D)

private theorem lan_kernel {D Q : I ⥤ ModuleCat.{1} R} (hd : Admissible K D) (p : Q ⟶ D) [Epi p]
    (hp : ∀ T, Projective (CostructuredArrow.proj K T ⋙ Q)) (T : Cᵒᵖ) :
    Stable (CostructuredArrow.proj K T ⋙ kernel p) ∧
    (Contracts (CostructuredArrow K T) → Mono ((K.lan.map (kernel.ι p)).app T)) := by
  let F := (Functor.whiskeringLeft _ _ (ModuleCat.{1} R)).obj (CostructuredArrow.proj K T)
  let S := (ShortComplex.kernelSequence p).map F
  have h : S.ShortExact :=
    whisker_exact (ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      inferInstance (inferInstanceAs (Epi p))) _
  have : Projective S.X₂ := hp T
  refine ⟨stable_kernel h (hd T), fun hc ↦ ?_⟩
  let e := Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (E := (ModuleCat.{1} R)) K T
  have : Mono ((F ⋙ colim).map (kernel.ι p)) := colim_mono h (hd T) hc
  have : Mono ((K.lan.map (kernel.ι p)).app T ≫ (e.app Q).hom) := by
    rw [show (K.lan.map (kernel.ι p)).app T ≫ (e.app Q).hom =
      (e.app _).hom ≫ (F ⋙ colim).map (kernel.ι p) from e.hom.naturality _]
    infer_instance
  exact mono_of_mono _ (e.app Q).hom

private theorem adj_extend {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {G : B ⥤ A} (adj : L ⊣ G) (P : B) [Injective P]
    {X Y : A} (f : X ⟶ Y) [Mono (L.map f)] (g : X ⟶ G.obj P) :
    ∃ a, f ≫ a = g := by
  obtain ⟨b, hb⟩ := Injective.factors ((adj.homEquiv X P).symm g) (L.map f)
  exact ⟨adj.homEquiv Y P b, by rw [← adj.homEquiv_naturality_left, hb, Equiv.apply_symm_apply]⟩

variable [HasSheafify J (ModuleCat.{1} R)]
private theorem local_step (K : I ⥤ Cᵒᵖ)
    (h : ∀ T : C, ∀ s : Sieve T,
      (∀ ⦃U : C⦄ (f : U ⟶ T), Contracts (CostructuredArrow K (op U)) → s f) → s ∈ J T)
    (P : Sheaf J (ModuleCat.{1} R)) [Injective P] (D : I ⥤ ModuleCat.{1} R) (hd : Admissible K D) :
    ∃ (Q : I ⥤ ModuleCat.{1} R) (p : Q ⟶ D), Epi p ∧ Projective Q ∧ Admissible K (kernel p) ∧
      ∀ g : kernel p ⟶ K ⋙ P.obj, ∃ a, kernel.ι p ≫ a = g := by
  have : HasCoproducts.{0} (ModuleCat.{1} R) := hasCoproducts_shrink.{0, 1}
  obtain ⟨Q, p, he, hQ, hp⟩ := presentation K D
  refine ⟨Q, p, he, hQ, fun T ↦ (lan_kernel hd p hp T).1, ?_⟩
  let m := K.lan.map (kernel.ι p)
  have : Sheaf.IsLocallyInjective ((presheafToSheaf J (ModuleCat.{1} R)).map m) := by
    apply (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J m).mpr
    constructor
    intro T x y hxy
    refine h _ _ fun U f hu ↦ ?_
    have hf := (ModuleCat.mono_iff_injective (m.app (op U))).mp ((lan_kernel hd p hp _).2 hu)
    apply hf
    exact (ConcreteCategory.congr_hom (m.naturality f.op) x).trans
      ((congrArg ((K.lan.obj Q).map f.op) hxy).trans (ConcreteCategory.congr_hom (m.naturality f.op) y).symm)
  have : Mono ((K.lan ⋙ presheafToSheaf J (ModuleCat.{1} R)).map (kernel.ι p)) :=
    Sheaf.mono_of_isLocallyInjective ((presheafToSheaf J (ModuleCat.{1} R)).map m)
  exact adj_extend ((K.lanAdjunction (ModuleCat.{1} R)).comp
    (sheafificationAdjunction J (ModuleCat.{1} R))) P (kernel.ι p)

/-- Paper: Complete III.4.3.5.1, p. 335. For a locally contracting diagram,
the restriction of an injective module sheaf has vanishing higher limits.
The lifting test is applied to all constant diagrams. -/
theorem acyclic_of_contracts [EnoughInjectives (I ⥤ ModuleCat.{1} R)]
    [HasLimitsOfShape I (ModuleCat.{1} R)]
    [(lim : (I ⥤ ModuleCat.{1} R) ⥤ ModuleCat.{1} R).Additive] (K : I ⥤ Cᵒᵖ)
    (h : ∀ T : C, ∀ s : Sieve T,
      (∀ ⦃U : C⦄ (f : U ⟶ T), Contracts (CostructuredArrow K (op U)) → s f) → s ∈ J T)
    (P : Sheaf J (ModuleCat.{1} R)) [Injective P] :
    Stacks.RightDerivedComp.acyclic lim (K ⋙ P.obj) := by
  let L : (I ⥤ ModuleCat.{1} R) ⥤ ModuleCat.{1} R := lim
  let adj : Functor.const I ⊣ L := constLimAdj
  have : (Functor.const I : ModuleCat.{1} R ⥤ I ⥤ ModuleCat.{1} R).Additive := ⟨by intros; rfl⟩
  let V := injectiveResolution (K ⋙ P.obj)
  rintro (_ | n) hn
  · exact (lt_irrefl _ hn).elim
  apply IsZero.of_iso _ (V.isoRightDerivedObj L (n+1))
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
  intro A x hx
  change x ≫ L.map (V.cocomplex.d (n+1) (n+2)) = 0 at hx
  let u := (adj.homEquiv A (V.cocomplex.X (n+1))).symm x
  have hu : u ≫ V.cocomplex.d (n+1) (n+2) = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homAddEquiv_zero]
    exact (congrArg (· ≫ L.map (V.cocomplex.d (n+1) (n+2)))
      ((adj.homEquiv _ _).apply_symm_apply x)).trans hx
  obtain ⟨y, hy⟩ := dimension_shift V _ (local_step K h P) n ((Functor.const I).obj A)
    (fun T ↦ stable_const (C := CostructuredArrow K T) A) u hu
  refine ⟨A, 𝟙 _, inferInstance, adj.homEquiv _ _ y, ?_⟩
  change 𝟙 A ≫ x = adj.homEquiv _ _ y ≫ L.map (V.cocomplex.d n (n+1))
  rw [Category.id_comp, ← adj.homEquiv_naturality_right, hy]
  exact ((adj.homEquiv _ _).apply_symm_apply x).symm

end Local
end Masullo.ADIII.LTCrystals.Points
