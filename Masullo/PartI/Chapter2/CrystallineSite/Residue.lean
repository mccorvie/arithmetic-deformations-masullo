module

public import Masullo.PartI.Chapter2.CrystallineSite.Scalars
public import Masullo.PartI.Chapter3.QDeRham.LabelledThickenings
import Masullo.PartI.Chapter2.CrystallineSite.Residue_Imports

/-!
# The augmentation `B^a_{U,V,r} → A_U` at `q = 1`

Complete §I.2.1.1, p. 54: "The augmentation at `q = 1` gives a closed immersion
`U ↪ T^a_{U,V,r}`." It sends `q` to `1` and every variable `X_{b,v}` to `v`, and is compatible with
the substitutions of Definition I.2.1.1.1.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab
  Masullo.ADII.ToricPresentation

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The map `P_V(a) → B^a_V` from the polynomial
algebra on the variables `X_{b,v}`. -/
@[expose] def Index.coeff (X : Index R) :
    MvPolynomial (Fin ((X.a.len + 1) * X.chart.label.generators.val.card)) S →+*
      X.presentation.toAmbient.Bf X.presentation.J := algebraMap _ _

section Stage

/-! Private facts on the augmentation of the finite stages of §I.3.2.1. -/

open Site

private theorem qsite_localB_rho_coeff {P : Type} [CommRing P] [Algebra S P] {A : Type}
    [CommRing A] [Algebra S A] (U : Presentation P A)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (x : P) :
    (OrderRing.localB U poly).rho (algebraMap P (U.toAmbient.Bf U.J) x) = algebraMap P U.C x := by
  obtain ⟨e, he⟩ := U.localRho_factors poly
  change U.localRho poly (toCompletion _ (algebraMap P _ x)) = _
  rw [(toCompletion _).commutes, he]
  exact e.commutes x

private def qsite_stageCoeff (t : Stage) : MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S →+*
    t.presentation.toAmbient.Bf t.presentation.J := algebraMap _ _

private def qsite_stageAug (t : Stage) :
    t.presentation.toAmbient.Bf t.presentation.J →+* t.A.obj :=
  t.augmentation.comp (Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m, t.n)))

private theorem qsite_stageAug_zero (t : Stage) {b : t.presentation.toAmbient.Bf t.presentation.J}
    (hb : b ∈ t.orderRing.mixedIdeal (t.m, t.n)) : qsite_stageAug t b = 0 :=
  (congrArg t.augmentation (Ideal.Quotient.eq_zero_iff_mem.mpr hb)).trans (map_zero _)

private theorem qsite_stageAug_coeff (t : Stage)
    (x : MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) S) :
    qsite_stageAug t (qsite_stageCoeff t x) =
      fiberEquiv t.A (Ideal.Quotient.mk _ (t.presentation.ε x)) := by
  refine (t.augmentation_mk _).trans ?_
  have h1 : t.orderRing.rho (qsite_stageCoeff t x) =
      algebraMap _ t.presentation.C x := qsite_localB_rho_coeff t.presentation.toPresentation _ x
  have h2 : t.presentation.specialAug (algebraMap _ t.presentation.C x) =
      Ideal.Quotient.mk _ (t.presentation.ε x) :=
    RingHom.congr_fun t.presentation.specialAug_spec.1 x
  rw [h1, h2, Ideal.Quotient.factor_mk]

private theorem qsite_fiberEquiv_scalar (A : smoothRings.FullSubcategory) (s : S) :
    fiberEquiv A (Ideal.Quotient.mk _ (algebraMap S (TensorProduct ℤ S A.obj) s)) =
      ((Polynomial.eval 1 s : ℤ) : A.obj) := by
  have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap S (TensorProduct ℤ S A.obj) h})
      (algebraMap S _ s) = Ideal.Quotient.mk _ (algebraMap S _ (Polynomial.C (Polynomial.eval 1 s))) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    obtain ⟨c, hc⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap S _ c, ?_⟩
    rw [hc, map_mul, h, Polynomial.C_1]
  rw [hmk, eq_intCast Polynomial.C, map_intCast, map_intCast, map_intCast]

private theorem qsite_stageAug_C (t : Stage) (s : S) :
    qsite_stageAug t (qsite_stageCoeff t
      (MvPolynomial.C s)) = ((Polynomial.eval 1 s : ℤ) : t.A.obj) := by
  have hε : t.presentation.ε (MvPolynomial.C s) = algebraMap S _ s := t.presentation.ε.commutes s
  rw [qsite_stageAug_coeff, hε, qsite_fiberEquiv_scalar]

private theorem qsite_stageAug_X (t : Stage) (k : Fin ((t.a.len + 1) * t.V.val.card)) :
    qsite_stageAug t (qsite_stageCoeff t
      (MvPolynomial.X k)) = (t.V.val.equivFin.symm (finProdFinEquiv.symm k).2).val := by
  have he : t.presentation.ε (MvPolynomial.X k) =
      (stage t.A t.V).ε (MvPolynomial.X (finProdFinEquiv.symm k).2) := by
    rw [Stage.presentation, ToricPresentation.blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X]
  rw [qsite_stageAug_coeff, he, stage_label]

/-- Modulo the kernel of the augmentation every element of `B` is a polynomial in the variables. -/
private theorem qsite_stageAug_lift (t : Stage)
    (b : t.presentation.toAmbient.Bf t.presentation.J) :
    ∃ p, qsite_stageAug t (qsite_stageCoeff t p) =
      qsite_stageAug t b := by
  obtain ⟨y, hy⟩ := (fiberEquiv t.A).surjective (qsite_stageAug t b)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := t.presentation.onto r
  exact ⟨p, (qsite_stageAug_coeff t p).trans hy⟩

private theorem qsite_stageAug_pow (t : Stage) {b : t.presentation.toAmbient.Bf t.presentation.J}
    (hb : qsite_stageAug t b = 0) :
    b ^ (t.n.val * t.m.val) ∈ t.orderRing.mixedIdeal (t.m, t.n) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
  exact t.ker_pow _ hb

end Stage

/-- The finite stage of §I.3.2.1 with the presentation of `B^a_{U,V,r}`, reduced modulo `h`. -/
@[reducible] private def qsite_stage (X : Index R) : Site.Stage :=
  ⟨R.obj X.chart.label.chart, X.chart.label.generators, X.a, 1, X.chart.r⟩

/-- The augmentation on `B^a_V`, before reduction modulo `G_r`. -/
private def qsite_aug (X : Index R) : X.presentation.toAmbient.Bf X.presentation.J →+*
    (R.obj X.chart.label.chart).obj :=
  qsite_stageAug (qsite_stage X)

private theorem qsite_aug_zero_H (X : Index R) {b : X.presentation.toAmbient.Bf X.presentation.J}
    (hb : b ∈ X.presentation.fractional.H X.chart.r.val) : qsite_aug X b = 0 :=
  qsite_stageAug_zero (qsite_stage X) (Ideal.mem_sup_right hb)

private theorem qsite_aug_C (X : Index R) (s : S) :
    qsite_aug X (X.coeff (MvPolynomial.C s)) =
      ((Polynomial.eval 1 s : ℤ) : (R.obj X.chart.label.chart).obj) :=
  qsite_stageAug_C (qsite_stage X) s

private theorem qsite_aug_X (X : Index R)
    (k : Fin ((X.a.len + 1) * X.chart.label.generators.val.card)) :
    qsite_aug X (X.coeff (MvPolynomial.X k)) =
      (X.chart.label.generators.val.equivFin.symm (finProdFinEquiv.symm k).2).val :=
  qsite_stageAug_X (qsite_stage X) k

private theorem qsite_aug_lift (X : Index R) (b : X.presentation.toAmbient.Bf X.presentation.J) :
    ∃ p, qsite_aug X (X.coeff p) = qsite_aug X b :=
  qsite_stageAug_lift (qsite_stage X) b

/-- A power of an element of the kernel of the augmentation is `h c + d` with `d ∈ H_r`. -/
private theorem qsite_aug_pow (X : Index R) {b : X.presentation.toAmbient.Bf X.presentation.J}
    (hb : qsite_aug X b = 0) : ∃ n : ℕ, ∃ c d : X.presentation.toAmbient.Bf X.presentation.J,
      d ∈ X.presentation.fractional.H X.chart.r.val ∧
      b ^ n = X.coeff (MvPolynomial.C h) * c + d := by
  have h1 := qsite_stageAug_pow (qsite_stage X) hb
  obtain ⟨u, hu, d, hd, he⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.pow_le_self one_ne_zero hu)
  exact ⟨_, c, d, hd, he.symm⟩

variable (X : Index R)

/-- Paper: Complete §I.2.1.1, p. 54. "The augmentation at `q = 1`": the ring map
`B^a_{U,V,r} → A_U` with `q ↦ 1` (`augmentation_scalarS`) and `X_{b,v} ↦ v`
(`augmentation_variable`). -/
def Index.augmentation : X.ring →+* (R.obj X.chart.label.chart).obj :=
  Ideal.Quotient.lift _ (qsite_aug X) (fun _ hb =>
    qsite_aug_zero_H X (X.presentation.fractional.G_le_H X.chart.r.val hb))

private theorem qsite_augmentation_res (b : X.presentation.toAmbient.Bf X.presentation.J) :
    X.augmentation (X.res b) = qsite_aug X b := rfl

/-- Paper: Complete §I.2.1.1, p. 54. The augmentation on an arbitrary representative `b` of a class of
`B^a_{U,V,r}`: it is the augmentation of the finite stage `t = (A_U, V, a, 1, r)` of §I.3.2.1 applied
to the class of `b` in the mixed quotient, `t.augmentation (Ideal.Quotient.mk (t.orderRing.mixedIdeal
(t.m, t.n)) b)`. -/
theorem Index.augmentation_res (b : X.presentation.toAmbient.Bf X.presentation.J) :
    let t : Site.Stage := ⟨R.obj X.chart.label.chart, X.chart.label.generators, X.a, 1, X.chart.r⟩
    X.augmentation (X.res b) =
      t.augmentation (Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m, t.n)) b) := by rfl

/-- Paper: Complete §I.2.1.1, p. 54. The augmentation is evaluation at `q = 1` on the scalars of
`S = ℤ[q]`. -/
theorem Index.augmentation_scalarS (s : S) :
    X.augmentation (X.scalarS s) =
      ((Polynomial.eval 1 s : ℤ) : (R.obj X.chart.label.chart).obj) :=
  qsite_aug_C X s

/-- Paper: Complete §I.2.1.1, p. 54. The augmentation sends the variable `X_{b,v}`, with
`0 ≤ b ≤ a` and `v ∈ V`, to `v`. -/
theorem Index.augmentation_variable (b : Fin (X.a.len + 1)) (v : X.chart.label.generators.val) :
    X.augmentation (X.res (X.coeff (MvPolynomial.X
      (finProdFinEquiv (b, X.chart.label.generators.val.equivFin v))))) = v.val := by
  refine (qsite_aug_X X _).trans ?_
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Paper: Complete §I.2.1.1, p. 54. The augmentation `B^a_{U,V,r} → A_U` is surjective ("gives a closed
immersion"). -/
theorem Index.augmentation_surjective : Function.Surjective X.augmentation := by
  intro y
  obtain ⟨x, hx⟩ := (qsite_stage X).augmentation_surjective y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨X.res b, hx⟩

section Naturality

variable {X} {Y : Index R}

private theorem qsite_aug_fractionalMap (f : X ⟶ Y)
    (g : PresentationMap Y.presentation.toAmbient Y.presentation.J
      X.presentation.toAmbient X.presentation.J)
    (hg : g.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom)
    (b : Y.presentation.toAmbient.Bf Y.presentation.J) :
    qsite_aug X (fractionalMap g b) = (R.map f.chart.arrow.base).hom.hom (qsite_aug Y b) := by
  let A := R.obj X.chart.label.chart
  have : Algebra.Smooth ℤ A.obj := A.property
  have : IsReduced A.obj := Masullo.isReduced_of_smooth_of_isNoetherianRing ℤ A.obj
  let Φ₁ := (qsite_aug X).comp (fractionalMap g)
  let Φ₂ := (R.map f.chart.arrow.base).hom.hom.comp (qsite_aug Y)
  change Φ₁ b = Φ₂ b
  have hc (p) : Φ₁ (Y.coeff p) = qsite_aug X (X.coeff (MvPolynomial.rename (Index.Hom.labels f) p)) :=
    congrArg (qsite_aug X) ((fractionalMap_coeff g p).trans
      (congrArg X.coeff (RingHom.congr_fun hg p)))
  have hψ : Φ₁.comp Y.coeff = Φ₂.comp Y.coeff := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun k => ?_)
    · refine (hc _).trans ?_
      rw [MvPolynomial.rename_C, qsite_aug_C]
      exact ((congrArg (R.map f.chart.arrow.base).hom.hom (qsite_aug_C Y s)).trans
        (map_intCast _ _)).symm
    · refine (hc _).trans ?_
      rw [MvPolynomial.rename_X, qsite_aug_X]
      refine Eq.trans ?_ (congrArg (R.map f.chart.arrow.base).hom.hom (qsite_aug_X Y k)).symm
      have h1 : (finProdFinEquiv.symm (Index.Hom.labels f k)).2 =
          labelMap (R.map f.chart.arrow.base) Y.chart.label.generators X.chart.label.generators
            f.chart.arrow.labels (finProdFinEquiv.symm k).2 :=
        congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
      rw [h1]
      exact congrArg Subtype.val (X.chart.label.generators.val.equivFin.symm_apply_apply _)
  obtain ⟨p, hp⟩ := qsite_aug_lift Y b
  have hk : qsite_aug Y (b - Y.coeff p) = 0 := by rw [map_sub, hp, sub_self]
  obtain ⟨n, c, d, hd, he⟩ := qsite_aug_pow Y hk
  have hh : Φ₁ (Y.coeff (MvPolynomial.C h)) = 0 := by
    rw [hc, MvPolynomial.rename_C, qsite_aug_C, show Polynomial.eval 1 h = 0 from by simp [h],
      Int.cast_zero]
  have hd0 : Φ₁ d = 0 := qsite_aug_zero_H X (X.presentation.fractional.H_antitone
    (show X.chart.r.val ≤ Y.chart.r.val from f.chart.precision) (fractionalMap_H g _ hd))
  have h1 : Φ₁ (b - Y.coeff p) = 0 := IsNilpotent.eq_zero ⟨n, by
    rw [← map_pow, he, map_add, map_mul, hh, hd0, zero_mul, add_zero]⟩
  have h2 : Φ₂ (b - Y.coeff p) = 0 :=
    (congrArg (R.map f.chart.arrow.base).hom.hom hk).trans (map_zero _)
  rw [map_sub, sub_eq_zero] at h1 h2
  exact h1.trans ((RingHom.congr_fun hψ p).trans h2.symm)

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The augmentations commute with the
substitutions: the closed immersions `U ↪ T_i` are compatible with the maps `T_j → T_i` and
`U' → U`. -/
theorem Index.augmentation_ringMap (f : X ⟶ Y) (y : Y.ring) :
    X.augmentation ((Index.ringMap f).hom y) =
      (R.map f.chart.arrow.base).hom.hom (Y.augmentation y) := by
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  obtain ⟨b, rfl⟩ := Index.res_surjective Y y
  rw [h]
  exact qsite_aug_fractionalMap f g hg b

end Naturality

end Masullo.Complete.Crystals
