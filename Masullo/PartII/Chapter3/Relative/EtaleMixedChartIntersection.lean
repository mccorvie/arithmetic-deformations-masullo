module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Scheme

/-!
# Intersecting labelled étale charts with affine opens

Complete, Part II, Theorem II.3.5.2.2, pp. 188–190.

Chart arrows point in the direction of ring maps. Thus the projections from the
scheme fibre product give `p : 𝟭 _ ⟶ L V` and `q : (Functor.const _).obj V ⟶ L V`.
The construction works for two affine étale charts. Openness of the fixed chart
gives `p_eq_q` and identifies the pullback with an open in the variable chart.

For a section at a finite order, `map_local` identifies the ambient algebra maps
with the restrictions used in `intersection_isPullback`. The lemma
`exists_ambient_open` supplies a labelled chart even when the open is specified
on the smooth lift. The final section treats changes of compatible sections.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartIntersection

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2

universe u

section Affine

private theorem generate_quotient {R B D T : CommRingCat.{u}} (b : R ⟶ B) (d : R ⟶ D)
    (k : pushout b d ⟶ T) (hk : Function.Surjective k) (S : Subring T)
    (hb : ∀ x, (pushout.inl b d ≫ k) x ∈ S) (hd : ∀ x, (pushout.inr b d ≫ k) x ∈ S)
    (x : T) : x ∈ S := by
  let i : B ⟶ CommRingCat.of S := CommRingCat.ofHom ((pushout.inl b d ≫ k).hom.codRestrict S hb)
  let j : D ⟶ CommRingCat.of S := CommRingCat.ofHom ((pushout.inr b d ≫ k).hom.codRestrict S hd)
  have w : b ≫ i = d ≫ j := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun y => Subtype.ext ?_
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (pushout.condition_assoc (f := b) (g := d) k)) y
  have e : pushout.desc i j w ≫ CommRingCat.ofHom S.subtype = k := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc]
      rfl
    · rw [pushout.inr_desc_assoc]
      rfl
  obtain ⟨y, rfl⟩ := hk x
  rw [← e]
  exact (pushout.desc i j w y).property

private theorem affine_square {R B D : CommRingCat.{u}} {Z : Scheme.{u}}
    (z : Z ⟶ Spec R) [IsSeparated z] (w : Spec B ⟶ Z) (v : Spec D ⟶ Z) :
    ∃ (T : CommRingCat.{u}) (i : B ⟶ T) (j : D ⟶ T),
      IsPullback (Spec.map i) (Spec.map j) w v ∧
      ∀ S : Subring T, (∀ x, i x ∈ S) → (∀ x, j x ∈ S) → ∀ x, x ∈ S := by
  let b := Spec.preimage (w ≫ z)
  let d := Spec.preimage (v ≫ z)
  have h : IsPullback (Spec.map (pushout.inl b d)) (Spec.map (pushout.inr b d))
      (w ≫ z) (v ≫ z) := by
    simpa only [b, d, Spec.map_preimage] using isPullback_SpecMap_pushout b d
  have closed : IsClosedImmersion (pullback.mapDesc w v z ≫ h.isoPullback.inv) :=
    inferInstance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp closed
  let k : pushout b d ⟶ CommRingCat.of (↑(pushout b d) ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  refine ⟨_, pushout.inl b d ≫ k, pushout.inr b d ≫ k, ?_,
    generate_quotient b d k Ideal.Quotient.mk_surjective⟩
  refine (IsPullback.of_hasPullback w v).of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_
    (by simp) (by simp)
  · rw [Spec.map_comp, ← Category.assoc, ← show _ = e.hom ≫ Spec.map k from he,
      Category.assoc, h.isoPullback_inv_fst]
    simp only [pullback.mapDesc, pullback.map, pullback.lift_fst, Iso.refl_hom]
  · rw [Spec.map_comp, ← Category.assoc, ← show _ = e.hom ≫ Spec.map k from he,
      Category.assoc, h.isoPullback_inv_snd]
    simp only [pullback.mapDesc, pullback.map, pullback.lift_snd, Iso.refl_hom]

end Affine

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}

section Labels

variable {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

private theorem image_mem (W : Chart z) {U : Z.AffineEtale} (p : U ⟶ W.U)
    (Q : Finset U.left.unop) (hp : ∀ x ∈ W.V, p.left.unop x ∈ Q) (x : W.U.left.unop) :
    p.left.unop x ∈ (MvPolynomial.eval₂Hom (chartScalars z U)
      (Subtype.val : Q → U.left.unop)).range := by
  let j : W.V → Q := fun v => ⟨_, hp v v.property⟩
  obtain ⟨y, rfl⟩ := W.generates x
  refine ⟨MvPolynomial.rename j y, ?_⟩
  induction y using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
      ← chartScalars_comp z p]
    rfl
  | add y t hy ht => rw [map_add, map_add, map_add, map_add, hy, ht]
  | mul_X y v hy =>
    rw [map_mul, map_mul, map_mul, map_mul, hy, MvPolynomial.rename_X,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

end Labels

section Construction

variable {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

private theorem labelled_square [IsSeparated z] (W V : Chart z) :
    ∃ (P : Chart z) (i : W ⟶ P) (j : V ⟶ P),
      IsPullback (Spec.map i.base.left.unop) (Spec.map j.base.left.unop) W.U.hom V.U.hom ∧
      ∀ x ∈ P.V, (∃ y ∈ W.V, i.base.left.unop y = x) ∨ (∃ y ∈ V.V, j.base.left.unop y = x) := by
  classical
  obtain ⟨T, l, r, h, gen⟩ := affine_square z W.U.hom V.U.hom
  have : Etale (Spec.map l) := MorphismProperty.of_isPullback (P := @Etale) h.flip V.U.prop
  have : Etale W.U.hom := W.U.prop
  let U := Scheme.AffineEtale.mk (R := T) (Spec.map l ≫ W.U.hom)
  let i : U ⟶ W.U := MorphismProperty.CostructuredArrow.homMk l.op trivial rfl
  let j : U ⟶ V.U := MorphismProperty.CostructuredArrow.homMk r.op trivial h.w.symm
  let Q : Finset T := W.V.image l ∪ V.V.image r
  have hi : ∀ x ∈ W.V, i.left.unop x ∈ Q :=
    fun _ hx => Finset.mem_union_left _ (Finset.mem_image_of_mem l hx)
  have hj : ∀ x ∈ V.V, j.left.unop x ∈ Q :=
    fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem r hx)
  have hQ : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars z U)
      (Subtype.val : Q → U.left.unop)) :=
    gen _ (image_mem W i Q hi) (image_mem V j Q hj)
  refine ⟨⟨U, Q, hQ⟩, ⟨i, hi⟩, ⟨j, hj⟩, h, fun x hx => ?_⟩
  exact (Finset.mem_union.mp hx).imp Finset.mem_image.mp Finset.mem_image.mp

variable {W V P D : Chart z}

private theorem arrow_ext {i j : W ⟶ P}
    (h : i.base.left.unop = j.base.left.unop) : i = j :=
  Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj h))

private theorem square_lift (i : W ⟶ P) (j : V ⟶ P)
    (h : IsPullback (Spec.map i.base.left.unop) (Spec.map j.base.left.unop) W.U.hom V.U.hom)
    (hl : ∀ x ∈ P.V, (∃ y ∈ W.V, i.base.left.unop y = x) ∨ (∃ y ∈ V.V, j.base.left.unop y = x))
    (a : W ⟶ D) (b : V ⟶ D) : ∃! k : P ⟶ D, i ≫ k = a ∧ j ≫ k = b := by
  have w := (base_w a).trans (base_w b).symm
  let k := Spec.preimage (h.lift _ _ w)
  have l : i.base.left.unop ≫ k = a.base.left.unop := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map k = _ from Spec.map_preimage _, h.lift_fst]
  have r : j.base.left.unop ≫ k = b.base.left.unop := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map k = _ from Spec.map_preimage _, h.lift_snd]
  have wk : Spec.map k ≫ P.U.hom = D.U.hom := by
    rw [← base_w i, ← Category.assoc, ← Spec.map_comp, l, base_w]
  let t : P ⟶ D :=
    { base := MorphismProperty.CostructuredArrow.homMk k.op trivial wk
      labels := by
        intro x hx
        rcases hl x hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · change (i.base.left.unop ≫ k) y ∈ D.V
          rw [l]
          exact a.labels _ hy
        · change (j.base.left.unop ≫ k) y ∈ D.V
          rw [r]
          exact b.labels _ hy }
  refine ⟨t, ⟨arrow_ext l, arrow_ext r⟩, fun m hm => arrow_ext (Spec.map_injective ?_)⟩
  apply h.hom_ext
  · rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map ((congrArg (fun e : W ⟶ D => e.base.left.unop) hm.1).trans l.symm)
  · rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map ((congrArg (fun e : V ⟶ D => e.base.left.unop) hm.2).trans r.symm)

end Construction

/-- The projection to the affine base chart is separated by properness. The base chart
itself is affine over the affine ground scheme. -/
theorem separated (f : X ⟶ Y) [IsProper f] (C : Chart g) :
    IsSeparated (fibreStructure f C) := by
  rw [fibreStructure_eq_snd]
  have : IsSeparated (C.U.hom ≫ g) := IsSeparated.of_isAffineHom _
  infer_instance

section Functor

variable [IsProper f] (V : Chart (fibreStructure f C))

/-- Paper: Complete II.3.5.2.2, pp. 188–189. Intersect all affine étale charts with a
fixed chart. The two lists together generate because the fibre over the separated
scheme is closed in the fibre over the affine ground scheme. -/
theorem exists_intersection :
    ∃ (F : Chart (fibreStructure f C) ⥤ Chart (fibreStructure f C))
      (i : 𝟭 _ ⟶ F) (j : (Functor.const _).obj V ⟶ F),
      ∀ W, IsPullback (Spec.map (i.app W).base.left.unop) (Spec.map (j.app W).base.left.unop)
        W.U.hom V.U.hom ∧
      ∀ x ∈ (F.obj W).V, (∃ y ∈ W.V, (i.app W).base.left.unop y = x) ∨
        (∃ y ∈ V.V, (j.app W).base.left.unop y = x) := by
  have := separated f C
  choose P i j H using fun W => labelled_square W V
  have lift (W D : Chart (fibreStructure f C)) (a : W ⟶ D) :=
    square_lift (i W) (j W) (H W).1 (H W).2 (a ≫ i D) (j D)
  let m {W D : Chart (fibreStructure f C)} (a : W ⟶ D) := (lift W D a).exists.choose
  have hm {W D : Chart (fibreStructure f C)} (a : W ⟶ D) :
      i W ≫ m a = a ≫ i D ∧ j W ≫ m a = j D := (lift W D a).exists.choose_spec
  let F : Chart (fibreStructure f C) ⥤ Chart (fibreStructure f C) :=
    { obj := P
      map := m
      map_id := fun W => (lift W W (𝟙 W)).unique (hm _) ⟨by simp, by simp⟩
      map_comp := fun {W D E} a b => by
        refine (lift W E (a ≫ b)).unique (hm _) ⟨?_, ?_⟩
        · rw [← Category.assoc, (hm a).1, Category.assoc, (hm b).1, Category.assoc]
        · rw [← Category.assoc, (hm a).2, (hm b).2] }
  exact ⟨F, ⟨i, fun _ _ a => (hm a).1.symm⟩,
    ⟨j, fun _ _ a => (Category.id_comp _).trans (hm a).2.symm⟩, H⟩

/-- Intersection with the fixed labelled affine chart `V`. -/
@[expose] def L : Chart (fibreStructure f C) ⥤ Chart (fibreStructure f C) :=
  (exists_intersection V).choose

/-- Restriction along the projection to the variable chart. -/
@[expose] def p : 𝟭 _ ⟶ L V := (exists_intersection V).choose_spec.choose

/-- Restriction along the projection to the fixed chart. -/
@[expose] def q : (Functor.const _).obj V ⟶ L V :=
  (exists_intersection V).choose_spec.choose_spec.choose

/-- The two projections exhibit the scheme fibre product over `X_U`. -/
theorem isPullback (W : Chart (fibreStructure f C)) :
    IsPullback (Spec.map ((p V).app W).base.left.unop)
      (Spec.map ((q V).app W).base.left.unop) W.U.hom V.U.hom :=
  ((exists_intersection V).choose_spec.choose_spec.choose_spec W).1

/-- The list on the intersection is exactly the union of the two images. -/
theorem mem_labels (W : Chart (fibreStructure f C)) (x : ((L V).obj W).U.left.unop) :
    x ∈ ((L V).obj W).V ↔ (∃ y ∈ W.V, ((p V).app W).base.left.unop y = x) ∨
      (∃ y ∈ V.V, ((q V).app W).base.left.unop y = x) := by
  refine ⟨((exists_intersection V).choose_spec.choose_spec.choose_spec W).2 x, ?_⟩
  rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ((p V).app W).labels y hy
  · exact ((q V).app W).labels y hy

/-- For an affine open, the two restrictions on its self-intersection coincide. -/
theorem p_eq_q [IsOpenImmersion V.U.hom] : (p V).app V = (q V).app V :=
  arrow_ext (Spec.map_injective ((cancel_mono V.U.hom).mp (isPullback V V).w))

end Functor

section Opens

variable [Smooth g] [Smooth f]

/-- Every affine open immersion given on a spectrum admits a finite labelling over `A₀`. -/
theorem exists_labels (C : Chart g) {B : CommRingCat.{u}} (v : Spec B ⟶ pullback f C.U.hom)
    [IsOpenImmersion v] :
    ∃ V : Chart (fibreStructure f C), V.U = Scheme.AffineEtale.mk v := by
  have := fibreStructure_smooth f C
  exact exists_chart _

/-- A labelled chart for any affine open subset, with the specified embedding into `X_U`. -/
theorem exists_open (C : Chart g) (U : (pullback f C.U.hom).Opens) (hU : IsAffineOpen U) :
    ∃ V : Chart (fibreStructure f C), IsOpenImmersion V.U.hom ∧
      ∃ e : Spec V.U.left.unop ≅ U.toScheme, e.hom ≫ U.ι = V.U.hom := by
  obtain ⟨V, hV⟩ := exists_labels C (hU.isoSpec.inv ≫ U.ι)
  refine ⟨V, ?_⟩
  rw [hV]
  exact ⟨inferInstanceAs (IsOpenImmersion (hU.isoSpec.inv ≫ U.ι)), hU.isoSpec.symm, rfl⟩

end Opens

open SpecialDiagonal SmoothLift

section Restriction

variable [Smooth g] [Smooth f] {n : ℕ+}
  {W D V : Chart (fibreStructure f C)}

/-- The compatibility square for a fixed section. -/
theorem fixed_section (a : SimplexCategory) (s : ChartSection C a.len n) :
    s.hom.comp (baseChartMap (𝟙 C)).toRingHom =
      (baseTruncationMap (𝟙 C) (𝟙 a) (le_refl n)).toRingHom.comp s.hom := by
  rw [baseTruncationMap_id]
  rfl

/-- The mixed chart map over an identity on the base agrees with the local base change. -/
theorem map_local (a : SimplexCategory) (s : ChartSection C a.len n) (t : W ⟶ D) :
    (chartAmbientMap ((fibreInclusion f C).map t) (𝟙 a) (le_refl n) s s
      (fixed_section a s)).toRingHom = (chartAmbientLocal C a.len n s t).toRingHom := by
  let e := (fibreInclusion f C).map t
  refine ambient_hom_ext ?_ ?_
  · exact (chartAmbientMap_structure e (𝟙 a) (le_refl n) s s (fixed_section a s)).trans
      ((congrArg (fun u => (chartAmbientStructure ⟨C, D⟩ a.len n s).toRingHom.comp u.toRingHom)
        (baseTruncationMap_id (C := C) (a := a) (n := n))).trans
          (ambientLocal_base s.hom (fibrePull C t) (fibrePull_functions C t)).symm)
  · exact (chartAmbientMap_fibre e (𝟙 a) (le_refl n) s s (fixed_section a s)).trans
      (ambientLocal_fibre s.hom (fibrePull C t) (fibrePull_functions C t)).symm

variable {b : ℕ} (s : ChartSection C b n)

/-- The morphism between the affine lifts induced by restriction of the chart. -/
@[expose] def restriction (t : W ⟶ D) :
    Spec (CommRingCat.of (chartAmbient ⟨C, D⟩ b n s)) ⟶
      Spec (CommRingCat.of (chartAmbient ⟨C, W⟩ b n s)) :=
  Spec.map (CommRingCat.ofHom (chartAmbientLocal C b n s t).toRingHom)

/-- Restriction of the lifted charts is cartesian over the original chart map. -/
theorem restriction_isPullback (t : W ⟶ D) :
    IsPullback (restriction s t) (ambientChartFibre ⟨C, D⟩ s)
      (ambientChartFibre ⟨C, W⟩ s) (Spec.map t.base.left.unop) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (chartAmbientLocal_isPushout C b n s t)

/-- The ambient charts commute with restriction over `Z_n`. -/
theorem restriction_chart (t : W ⟶ D) :
    restriction s t ≫ ambientChart ⟨C, W⟩ s = ambientChart ⟨C, D⟩ s := by
  apply (ambientScheme_isPullback f s).hom_ext
  · rw [Category.assoc, ambientChart_source, ambientChart_source, ← Category.assoc,
      (restriction_isPullback s t).w, Category.assoc]
    exact congrArg (_ ≫ ·) (base_w t)
  · rw [Category.assoc, ambientChart_base, ambientChart_base]
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext
      (ambientLocal_base s.hom (fibrePull C t) (fibrePull_functions C t))))

/-- Paper: Complete II.3.5.2.2, p. 189. A pullback of affine étale charts over `X_U`
remains a pullback over the smooth lift `Z_n` after base change by the section. -/
theorem ambient_isPullback (i : W ⟶ D) (j : V ⟶ D)
    (h : IsPullback (Spec.map i.base.left.unop) (Spec.map j.base.left.unop) W.U.hom V.U.hom) :
    IsPullback (restriction s i) (restriction s j)
      (ambientChart ⟨C, W⟩ s) (ambientChart ⟨C, V⟩ s) := by
  refine IsPullback.of_bot ?_ ((restriction_chart s i).trans (restriction_chart s j).symm)
    (ambientChart_isPullback ⟨C, V⟩ s)
  rw [(restriction_isPullback s j).w, ambientChart_source]
  exact (restriction_isPullback s i).paste_vert h

/-- The lift of `L V W` is the intersection with the lift of `V` in the ambient scheme.
The variable chart `W` may be any affine étale chart. -/
theorem intersection_isPullback [IsProper f] (V W : Chart (fibreStructure f C)) :
    IsPullback (restriction s ((p V).app W)) (restriction s ((q V).app W))
      (ambientChart ⟨C, W⟩ s) (ambientChart ⟨C, V⟩ s) :=
  ambient_isPullback s _ _ (isPullback V W)

/-- The affine open embedding stays open in the ambient scheme. -/
theorem ambient_open (V : Chart (fibreStructure f C)) [IsOpenImmersion V.U.hom] :
    IsOpenImmersion (ambientChart ⟨C, V⟩ s) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (ambientChart_isPullback ⟨C, V⟩ s).flip
    (inferInstanceAs (IsOpenImmersion V.U.hom))

/-- An identification of the fixed lift with an open `U` identifies every
intersection with the inverse image of that open in the variable chart. -/
theorem intersection_over_open [IsProper f] (V W : Chart (fibreStructure f C))
    (U : (ambientScheme f s).Opens)
    (e : Spec (CommRingCat.of (chartAmbient ⟨C, V⟩ b n s)) ≅ U.toScheme)
    (he : e.hom ≫ U.ι = ambientChart ⟨C, V⟩ s) :
    IsPullback (restriction s ((p V).app W)) (restriction s ((q V).app W) ≫ e.hom)
      (ambientChart ⟨C, W⟩ s) U.ι := by
  refine (intersection_isPullback s V W).of_iso (.refl _) (.refl _) e (.refl _)
    (by simp) (by simp) (by simp) ?_
  exact (Category.comp_id _).trans he.symm

end Restriction

section AmbientOpens

variable [Smooth g] {b : ℕ} {n : ℕ+} (s : ChartSection C b n)

/-- The closed fibre covers all points since the reduction has nil kernel. -/
theorem closed_surjective (f : X ⟶ Y) : Surjective (ambientClosed f s) := by
  have hr : Surjective (reductionSpec C b n) := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    exact (range_comap_of_surjective _ (truncReduction C b n)
      (chartReduction_surjective C b n)).trans
        ((PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr (ker_chartReduction_le C b n))
  exact MorphismProperty.of_isPullback (P := @Surjective) (ambientClosed_isPullback f s).flip hr

variable [Smooth f]

/-- The open lifted from a chart is the preimage of its image in `X_U`. -/
theorem ambient_range (V : Chart (fibreStructure f C)) :
    Set.range (ambientChart ⟨C, V⟩ s) = ambientToSource f s ⁻¹' Set.range V.U.hom := by
  have h := ambientChart_isPullback (⟨C, V⟩ : MixedChart g f) s
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ, Scheme.Pullback.range_fst]

/-- Every affine open of `Z_n` is the lift of a labelled affine open of `X_U`.
Pull the open back along the closed immersion, then use surjectivity on points. -/
theorem exists_ambient_open (U : (ambientScheme f s).Opens) (hU : IsAffineOpen U) :
    ∃ V : Chart (fibreStructure f C), IsOpenImmersion V.U.hom ∧
      ∃ e : Spec (CommRingCat.of (chartAmbient ⟨C, V⟩ b n s)) ≅ U.toScheme,
        e.hom ≫ U.ι = ambientChart ⟨C, V⟩ s := by
  have := ambientClosed_closed f s
  obtain ⟨V, hv, i, hi⟩ := exists_open C _ (hU.preimage (ambientClosed f s))
  have := ambient_open s V
  have h : Set.range (ambientChart ⟨C, V⟩ s) = Set.range U.ι := by
    rw [ambient_range, ← hi, ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    ext x
    obtain ⟨y, rfl⟩ := (closed_surjective s f).surj x
    change ambientClosed f s (ambientToSource f s (ambientClosed f s y)) ∈ U ↔ _
    rw [← Scheme.Hom.comp_apply (ambientClosed f s) (ambientToSource f s), ambientClosed_source]
    rfl
  exact ⟨V, hv, IsOpenImmersion.isoOfRangeEq _ _ h, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h⟩

end AmbientOpens

section Change

variable [Smooth g] {C₁ : Chart g} {a a₁ : SimplexCategory} {n n₁ : ℕ+}

/-- Paper: Complete II.3.5.2.2, pp. 189–190. The change on smooth lifts determined
by compatible sections and a map of base charts, allowing a decrease of order. -/
@[expose] def schemeChange (f : X ⟶ Y) (t : C ⟶ C₁) (θ : a ⟶ a₁) (hn : n₁ ≤ n)
    (s : ChartSection C a.len n) (s₁ : ChartSection C₁ a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap t).toRingHom =
      (baseTruncationMap t θ hn).toRingHom.comp s.hom) :
    ambientScheme f s₁ ⟶ ambientScheme f s :=
  (ambientScheme_isPullback f s).lift (ambientToSource f s₁ ≫ fibreSourceMap f t)
    (ambientToBase f s₁ ≫ Spec.map (CommRingCat.ofHom (baseTruncationMap t θ hn).toRingHom))
    (by
      have w : sectionSpec s₁ ≫ Spec.map t.base.left.unop =
          Spec.map (CommRingCat.ofHom (baseTruncationMap t θ hn).toRingHom) ≫ sectionSpec s :=
        (Spec.map_comp _ _).symm.trans
          ((congrArg Spec.map (CommRingCat.hom_ext h)).trans (Spec.map_comp _ _))
      rw [Category.assoc, fibreSourceMap_snd, ← Category.assoc, (ambientScheme_isPullback f s₁).w,
        Category.assoc, w, Category.assoc])

variable [Smooth f] {M M₁ : MixedChart g f} (e : M ⟶ M₁) (θ : a ⟶ a₁)

/-- On the original affine charts, the map of the lifts induces the specified ring map. -/
theorem map_fibre (hn : n₁ ≤ n) (s : ChartSection M.base a.len n)
    (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    Spec.map (CommRingCat.ofHom (chartAmbientMap e θ hn s s₁ h).toRingHom) ≫
      ambientChartFibre M s = ambientChartFibre M₁ s₁ ≫ Spec.map e.pull :=
  (Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map (CommRingCat.hom_ext (chartAmbientMap_fibre e θ hn s s₁ h))).trans
      (Spec.map_comp _ _))

/-- The spectrum of the map of mixed ambient algebras lies over the prescribed
change of smooth lifts. -/
theorem map_chart (hn : n₁ ≤ n) (s : ChartSection M.base a.len n)
    (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom) :
    Spec.map (CommRingCat.ofHom (chartAmbientMap e θ hn s s₁ h).toRingHom) ≫ ambientChart M s =
      ambientChart M₁ s₁ ≫ schemeChange f e.base θ hn s s₁ h := by
  apply (ambientScheme_isPullback f s).hom_ext
  · rw [Category.assoc, ambientChart_source, ← Category.assoc, map_fibre e θ hn s s₁ h,
      Category.assoc, e.w, Category.assoc, schemeChange, IsPullback.lift_fst,
      ← Category.assoc (ambientChart M₁ s₁), ambientChart_source, Category.assoc]
  · rw [Category.assoc, ambientChart_base, Category.assoc, schemeChange, IsPullback.lift_snd,
      ← Category.assoc, ambientChart_base]
    exact (Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext (chartAmbientMap_structure e θ hn s s₁ h))).trans
        (Spec.map_comp _ _))

/-- If the chart upstairs is the pullback of the chart downstairs, the same holds
for the actual maps of ambient algebras over the change of smooth lifts. -/
theorem map_isPullback (hn : n₁ ≤ n) (s : ChartSection M.base a.len n)
    (s₁ : ChartSection M₁.base a₁.len n₁)
    (h : s₁.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (he : IsPullback (Spec.map e.pull) M₁.fibre.U.hom M.fibre.U.hom (fibreSourceMap f e.base)) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartAmbientMap e θ hn s s₁ h).toRingHom))
      (ambientChart M₁ s₁) (ambientChart M s) (schemeChange f e.base θ hn s s₁ h) := by
  refine IsPullback.of_right ?_ (map_chart e θ hn s s₁ h) (ambientChart_isPullback M s).flip
  rw [map_fibre e θ hn s s₁ h, schemeChange, IsPullback.lift_fst]
  exact (ambientChart_isPullback M₁ s₁).flip.paste_horiz he

end Change

end Masullo.PartII.Chapter3.EtaleMixed.ChartIntersection
