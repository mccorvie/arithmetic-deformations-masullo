module

public import Masullo.PartI.Chapter2.LabelledSite.ChartLabels
public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import Masullo.PartI.Chapter2.Crystals.Charts_Imports

/-! The charts `B^a_{U,V,r} = B^a_V / G_r B^a_V` of the `q`-crystalline site
(Complete §I.2.1, equation (I.2.1.1.1)) and their index category in the direction of
schemes, as needed for crystals in §I.2.2.

The category of affine étale charts is an arbitrary small category `C` with a functor
`R` to smooth rings, as in `ChartLabels`. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels

open scoped Simplicial

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. A chart `c = (U, V, r)`: an affine étale
open with a finite generating set of its ring of functions, and a precision `r ≥ 1`. -/
structure Chart where
  label : Label R
  r : ℕ+

variable {R}

/-- Paper: Complete Definition I.2.1.1.1, p. 54. An arrow of charts, in the direction of
schemes: `c ⟶ c'` consists of a ring map `B_{c'} → B_c` given by a map of affine opens,
generators of `c'` carried to generators of `c`, and a reduction of precision
`c.r ≤ c'.r`. -/
@[ext] structure Chart.Hom (c c' : Chart R) where
  arrow : Arrow R c'.label c.label
  precision : c.r ≤ c'.r

/-- The arrow of labels of a chart arrow, as a morphism of the category of labels. -/
@[expose] def Chart.Hom.hom {c c' : Chart R} (f : Chart.Hom c c') : c'.label ⟶ c.label := f.arrow

/-- Identity arrow of a chart. -/
@[expose] def Chart.Hom.id' (c : Chart R) : Chart.Hom c c := ⟨(𝟙 c.label : c.label ⟶ c.label), le_rfl⟩

/-- Composite of arrows of charts. -/
@[expose] def Chart.Hom.comp' {c c' c'' : Chart R} (f : Chart.Hom c c') (g : Chart.Hom c' c'') :
    Chart.Hom c c'' := ⟨(g.hom ≫ f.hom : c''.label ⟶ c.label), f.precision.trans g.precision⟩

instance instCategoryChartCrystals : Category (Chart R) where
  Hom := Chart.Hom
  id := Chart.Hom.id'
  comp := Chart.Hom.comp'
  id_comp f := Chart.Hom.ext (Category.comp_id f.hom)
  comp_id f := Chart.Hom.ext (Category.id_comp f.hom)
  assoc f g h := Chart.Hom.ext (Category.assoc h.hom g.hom f.hom).symm

variable (R) in
/-- Paper: Complete Definition I.2.1.1.1, p. 54. An index `i = (U, V, a, r)` of the
`q`-crystalline site: a chart together with a simplicial degree. -/
structure Index where
  chart : Chart R
  a : SimplexCategory

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.3). A morphism of indices
in the direction of schemes, `T_X → T_Y`, consists of the arrow of charts of
`chart_X ⟶ chart_Y` and `θ : [a_Y] → [a_X]` in `Δ`; on rings it sends the variable
`X_{b,v}` to `X_{θ(b), u^*v}` and reduces modulo `G_{r_X}`. -/
@[ext] structure Index.Hom (X Y : Index R) where
  chart : X.chart ⟶ Y.chart
  θ : Y.a ⟶ X.a

/-- Identity morphism of indices. -/
@[expose] def Index.Hom.id' (X : Index R) : Index.Hom X X := ⟨𝟙 _, 𝟙 _⟩

/-- Composition of morphisms of indices; the simplicial parts compose in ring order. -/
@[expose] def Index.Hom.comp' {X Y Z : Index R} (f : Index.Hom X Y) (g : Index.Hom Y Z) :
    Index.Hom X Z := ⟨f.chart ≫ g.chart, g.θ ≫ f.θ⟩

instance instCategoryIndexCrystals : Category (Index R) where
  Hom := Index.Hom
  id := Index.Hom.id'
  comp := Index.Hom.comp'
  id_comp f := Index.Hom.ext (Category.id_comp f.chart) (Category.comp_id f.θ)
  comp_id f := Index.Hom.ext (Category.comp_id f.chart) (Category.id_comp f.θ)
  assoc f g h := Index.Hom.ext (Category.assoc f.chart g.chart h.chart)
    (Category.assoc h.θ g.θ f.θ).symm

variable (X : Index R)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The polynomial presentation of `a + 1`
copies of `P_V = S[X_v : v ∈ V]` evaluating each copy at the same generators. -/
@[expose] def Index.presentation :=
  (stage (R.obj X.chart.label.chart) X.chart.label.generators).blocks X.a.len

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.1). The ring
`B^a_{U,V,r} = B^a_V / G_r B^a_V`, where `B^a_V` is the tensor product of the
primewise algebras of fractions (before completion) and `G_r` is the `h`-factorial
ideal of Definition I.1.3.3.1. -/
@[expose] def Index.ring : CommRingCat.{0} :=
  CommRingCat.of (X.presentation.toAmbient.Bf X.presentation.J ⧸
    X.presentation.fractional.G X.chart.r.val)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The residue in `B^a_{U,V,r}` of an element
of `B^a_V`. -/
@[expose] def Index.res (x : X.presentation.toAmbient.Bf X.presentation.J) : X.ring :=
  Ideal.Quotient.mk (X.presentation.fractional.G X.chart.r.val) x

/-- Paper: Complete Definition I.2.1.1.1, p. 54. Characterizing lemma: `res` is the quotient
map by `G_r`. -/
theorem Index.res_def (x : X.presentation.toAmbient.Bf X.presentation.J) :
    X.res x = Ideal.Quotient.mk (X.presentation.fractional.G X.chart.r.val) x := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 54. Every element of `B^a_{U,V,r}` is the
residue of an element of `B^a_V`. -/
theorem Index.res_surjective : Function.Surjective X.res := Ideal.Quotient.mk_surjective

variable {X} {Y : Index R}

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.3). The substitution
`X_{b,v} ↦ X_{θ(b), u^*v}` on the polynomial variables of the `(a_Y + 1)` blocks, as a map
of variable labels into the `(a_X + 1)` blocks. -/
@[expose] def Index.Hom.labels (f : X ⟶ Y) :
    Fin ((Y.a.len + 1) * Y.chart.label.generators.val.card) →
      Fin ((X.a.len + 1) * X.chart.label.generators.val.card) :=
  fun t => finProdFinEquiv (f.θ.toOrderHom (finProdFinEquiv.symm t).1,
    labelMap (R.map f.chart.arrow.base) Y.chart.label.generators X.chart.label.generators
      f.chart.arrow.labels (finProdFinEquiv.symm t).2)

section P1chLabels

private theorem p1ch_labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

private theorem p1ch_labels_id (X : Index R) : Index.Hom.labels (𝟙 X) = id := by
  funext t
  have ht : ((finProdFinEquiv.symm t).1, labelMap (R.map (𝟙 X.chart.label.chart))
      X.chart.label.generators X.chart.label.generators (𝟙 X : X ⟶ X).chart.arrow.labels
      (finProdFinEquiv.symm t).2) = finProdFinEquiv.symm t :=
    Prod.ext rfl (p1ch_labelMap_id X.chart.label.chart X.chart.label.generators
      (𝟙 X : X ⟶ X).chart.arrow.labels _)
  exact (congrArg finProdFinEquiv ht).trans (finProdFinEquiv.apply_symm_apply t)

private theorem p1ch_labelMap_comp {c c' c'' : C} (b : c ⟶ c') (b' : c' ⟶ c'')
    (V : generatingSets (R.obj c).obj) (V' : generatingSets (R.obj c').obj)
    (V'' : generatingSets (R.obj c'').obj)
    (h : ∀ x ∈ V.val, (R.map b).hom.hom x ∈ V'.val)
    (h' : ∀ x ∈ V'.val, (R.map b').hom.hom x ∈ V''.val)
    (h'' : ∀ x ∈ V.val, (R.map (b ≫ b')).hom.hom x ∈ V''.val) (i : Fin V.val.card) :
    labelMap (R.map (b ≫ b')) V V'' h'' i =
      labelMap (R.map b') V' V'' h' (labelMap (R.map b) V V' h i) := by
  have hx : (⟨(R.map (b ≫ b')).hom.hom (V.val.equivFin.symm i).val,
      h'' _ (V.val.equivFin.symm i).2⟩ : V''.val) =
      ⟨(R.map b').hom.hom (V'.val.equivFin.symm (labelMap (R.map b) V V' h i)).val,
        h' _ (V'.val.equivFin.symm _).2⟩ := by
    refine Subtype.ext ?_
    change (R.map (b ≫ b')).hom.hom (V.val.equivFin.symm i).val =
      (R.map b').hom.hom (V'.val.equivFin.symm (V'.val.equivFin ⟨(R.map b).hom.hom
        (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩)).val
    rw [Equiv.symm_apply_apply, R.map_comp]
    rfl
  exact congrArg V''.val.equivFin hx

private theorem p1ch_labels_comp {X Y Z : Index R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Index.Hom.labels (f ≫ g) = Index.Hom.labels f ∘ Index.Hom.labels g := by
  funext t
  simp only [Index.Hom.labels, Function.comp_apply, Equiv.symm_apply_apply]
  refine congrArg finProdFinEquiv (Prod.ext rfl ?_)
  exact p1ch_labelMap_comp g.chart.arrow.base f.chart.arrow.base Z.chart.label.generators
    Y.chart.label.generators X.chart.label.generators g.chart.arrow.labels f.chart.arrow.labels
    (f ≫ g).chart.arrow.labels _

end P1chLabels

section P1chHelpers

open ToricPresentation

private theorem p1ch_presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem p1ch_comp_apply {n m l : ℕ} {T T' T'' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {F : ToricPresentation l T''}
    (g : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g' : PresentationMap E.toAmbient E.J F.toAmbient F.J) (x : MvPolynomial (Fin n) S) :
    (g'.comp g).toRingHom x = g'.toRingHom (g.toRingHom x) := by
  change (g'.toPreLambdaHom.comp g.toPreLambdaHom).toRingHom x = _
  simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]

/-- The `H_{3r}`-residues agree, hence the `G_r`-residues agree. -/
private theorem p1ch_mk_eq {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (a b : U.toAmbient.Bf U.J)
    (h : U.toHabiroEnvelope a = U.toHabiroEnvelope b) (r : ℕ) :
    Ideal.Quotient.mk (U.fractional.G r) a = Ideal.Quotient.mk (U.fractional.G r) b := by
  have h3 : Ideal.Quotient.mk (U.fractional.H (3 * r)) a =
      Ideal.Quotient.mk (U.fractional.H (3 * r)) b :=
    congrArg (fun t : U.fractional.HSystem.limit => t.val (3 * r)) h
  exact Ideal.Quotient.eq.mpr (U.fractional.H_three_le_G r (Ideal.Quotient.eq.mp h3))

private theorem p1ch_res_id {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (g : PresentationMap U.toAmbient U.J U.toAmbient U.J)
    (hg : g.toRingHom = RingHom.id _) (x : U.toAmbient.Bf U.J) (r : ℕ) :
    Ideal.Quotient.mk (U.fractional.G r) (fractionalMap g x) = Ideal.Quotient.mk _ x := by
  have he : g = PresentationMap.id U.toAmbient U.J :=
    p1ch_presentationMap_ext (hg.trans (by
      apply RingHom.ext
      intro y
      change y = (TauCeti.PreLambdaHom.id U.toAmbient.lambda).toRingHom y
      simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.coe_id, id_eq]))
  subst he
  refine p1ch_mk_eq U _ _ ?_ r
  have h := habiroEnvelopeMap_apply (PresentationMap.id U.toAmbient U.J) x
  rw [habiroEnvelopeMap_id] at h
  exact h.symm

private theorem p1ch_res_comp {e k l : ℕ} {A A' A'' : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] [CommRing A''] [Algebra S A'']
    {U : ToricPresentation e A} {V : ToricPresentation k A'} {W : ToricPresentation l A''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : U.toAmbient.Bf U.J) (r : ℕ) :
    Ideal.Quotient.mk (W.fractional.G r) (fractionalMap (g.comp f) x) =
      Ideal.Quotient.mk _ (fractionalMap g (fractionalMap f x)) := by
  refine p1ch_mk_eq W _ _ ?_ r
  have h1 := habiroEnvelopeMap_apply (g.comp f) x
  rw [habiroEnvelopeMap_comp] at h1
  have h2 := habiroEnvelopeMap_apply f x
  have h3 := habiroEnvelopeMap_apply g (fractionalMap f x)
  refine h1.symm.trans ?_
  change habiroEnvelopeMap g (habiroEnvelopeMap f (U.toHabiroEnvelope x)) = _
  rw [h2, h3]

private theorem p1ch_exists_presentationMap (f : X ⟶ Y) :
    ∃ g : PresentationMap Y.presentation.toAmbient Y.presentation.J
        X.presentation.toAmbient X.presentation.J,
      g.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom := by
  unfold Index.presentation
  have h1 := substitution_spec (stage (R.obj Y.chart.label.chart) Y.chart.label.generators)
    (stage (R.obj X.chart.label.chart) X.chart.label.generators) _
    (labelMap (R.map f.chart.arrow.base) Y.chart.label.generators X.chart.label.generators
      f.chart.arrow.labels)
    (labelMap_eval (R.map f.chart.arrow.base) Y.chart.label.generators
      X.chart.label.generators f.chart.arrow.labels) Y.a
  obtain ⟨g1, hg1, -⟩ := h1
  obtain ⟨g2, hg2⟩ := ((stage (R.obj X.chart.label.chart) X.chart.label.generators).blocks
    Y.a.len).exists_rename ((stage (R.obj X.chart.label.chart) X.chart.label.generators).blocks
    X.a.len) (blockIndex f.θ.toOrderHom)
    ((stage (R.obj X.chart.label.chart) X.chart.label.generators).blockIndex_eval f.θ.toOrderHom)
  refine ⟨g2.comp g1, RingHom.ext fun x => ?_⟩
  rw [p1ch_comp_apply, RingHom.congr_fun hg1 x, RingHom.congr_fun hg2]
  change MvPolynomial.rename _ (MvPolynomial.rename _ x) = MvPolynomial.rename _ x
  rw [MvPolynomial.rename_rename]
  refine congrArg (fun l => MvPolynomial.rename l x) (funext fun t => ?_)
  simp only [Function.comp_apply, blockIndex, Index.Hom.labels, Equiv.symm_apply_apply]

end P1chHelpers

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.3). A morphism of indices
induces a unique ring map `B^{a_Y}_{Y} → B^{a_X}_{X}`: the substitution on the polynomial
variables extends to a map of presentations (it commutes with `φ_p` and `δ_p` and carries
`J_{V}(a)` into `J_{V'}(a')`), hence by Proposition I.1.2.4.3 to the algebras of fractions, and
the order of vanishing along the diagonals is preserved, so `G_{r_Y}` goes into `G_{r_Y}`
which lies in `G_{r_X}` as `r_X ≤ r_Y`. -/
theorem Index.exists_ringMap (f : X ⟶ Y) :
    ∃! φ : Y.ring →+* X.ring, ∃ g : PresentationMap Y.presentation.toAmbient Y.presentation.J
        X.presentation.toAmbient X.presentation.J,
      g.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom ∧
      ∀ x, φ (Y.res x) = X.res (ToricPresentation.fractionalMap g x) := by
  obtain ⟨g, hg⟩ := p1ch_exists_presentationMap f
  have hr : X.chart.r.val ≤ Y.chart.r.val := PNat.coe_le_coe _ _ |>.mpr f.chart.precision
  obtain ⟨hb, -, -⟩ := Masullo.Complete.Globalisation.change_quotients g hr
  refine ⟨Ideal.quotientMap (X.presentation.fractional.G X.chart.r.val)
    (ToricPresentation.fractionalMap g) hb, ⟨g, hg, fun x => rfl⟩, ?_⟩
  rintro φ' ⟨g', hg', h'⟩
  have he : g' = g := p1ch_presentationMap_ext (hg'.trans hg.symm)
  subst he
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective Y z
  exact (h' x).trans rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The ring map `B^{a_Y}_Y → B^{a_X}_X` attached to
a morphism of indices `X ⟶ Y`. -/
@[expose] def Index.ringMap (f : X ⟶ Y) : Y.ring ⟶ X.ring :=
  CommRingCat.ofHom (Index.exists_ringMap f).exists.choose

/-- Paper: Complete Definition I.2.1.1.1, p. 54. Characterizing lemma for `ringMap`: it is the
map on residues induced by the induced map of the algebras of fractions. -/
theorem Index.ringMap_spec (f : X ⟶ Y) :
    ∃ g : PresentationMap Y.presentation.toAmbient Y.presentation.J
        X.presentation.toAmbient X.presentation.J,
      g.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom ∧
      ∀ x, (Index.ringMap f).hom (Y.res x) = X.res (ToricPresentation.fractionalMap g x) :=
  (Index.exists_ringMap f).exists.choose_spec

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The identity of an index induces the identity. -/
theorem Index.ringMap_id (X : Index R) : Index.ringMap (𝟙 X) = 𝟙 X.ring := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective X z
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec (𝟙 X)
  rw [h x]
  have hg' : g.toRingHom = RingHom.id _ := by
    rw [hg, p1ch_labels_id, MvPolynomial.rename_id]
    rfl
  exact p1ch_res_id X.presentation g hg' x X.chart.r.val

/-- Paper: Complete Definition I.2.1.1.1, p. 54. Two successive substitutions act on every
factor by their composite, hence also on the tensor product and on the quotients. -/
theorem Index.ringMap_comp {X Y Z : Index R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Index.ringMap (f ≫ g) = Index.ringMap g ≫ Index.ringMap f := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Index.res_surjective Z z
  obtain ⟨h, hh, hx⟩ := Index.ringMap_spec (f ≫ g)
  obtain ⟨g₁, hg₁, hx₁⟩ := Index.ringMap_spec g
  obtain ⟨f₁, hf₁, hx₂⟩ := Index.ringMap_spec f
  change (Index.ringMap (f ≫ g)).hom (Z.res x) =
    (Index.ringMap f).hom ((Index.ringMap g).hom (Z.res x))
  rw [hx x, hx₁ x, hx₂]
  have he : h = f₁.comp g₁ := by
    refine p1ch_presentationMap_ext (hh.trans (RingHom.ext fun y => ?_))
    rw [p1ch_comp_apply, RingHom.congr_fun hg₁ y, RingHom.congr_fun hf₁]
    change _ = MvPolynomial.rename _ (MvPolynomial.rename _ y)
    rw [MvPolynomial.rename_rename, p1ch_labels_comp]
    rfl
  subst he
  exact p1ch_res_comp g₁ f₁ x X.chart.r.val

variable (R) in
/-- Paper: Complete Definition I.2.1.1.1, p. 54. The diagram of rings `B^a_{U,V,r}` over the
index category of the `q`-crystalline site. -/
@[expose] def chartRings : (Index R)ᵒᵖ ⥤ CommRingCat.{0} where
  obj X := X.unop.ring
  map f := Index.ringMap f.unop
  map_id X := Index.ringMap_id X.unop
  map_comp f g := Index.ringMap_comp g.unop f.unop

variable (R) in
/-- The charts in degree zero, as indices. -/
@[expose] def chartIncl : Chart R ⥤ Index R where
  obj c := ⟨c, ⦋0⦌⟩
  map f := ⟨f, 𝟙 _⟩
  map_id c := rfl
  map_comp f g := Index.Hom.ext rfl (Category.id_comp _).symm

variable (R) in
/-- Paper: Complete Definition I.2.2.3.1, p. 60. The rings `B^0_{U,V,r}` in degree zero, over the
category of charts. -/
@[expose] def chartRings0 : (Chart R)ᵒᵖ ⥤ CommRingCat.{0} := (chartIncl R).op ⋙ chartRings R

section Cosimplicial

variable (R)

/-- The morphism of indices over a fixed chart induced by a simplicial operator. -/
@[expose] def Index.degMap (c : Chart R) {a a' : SimplexCategory} (θ : a ⟶ a') :
    (⟨c, a'⟩ : Index R) ⟶ ⟨c, a⟩ := ⟨𝟙 c, θ⟩

/-- The morphism of indices in a fixed degree induced by a morphism of charts. -/
@[expose] def Index.chartMap {c c' : Chart R} (f : c ⟶ c') (a : SimplexCategory) :
    (⟨c, a⟩ : Index R) ⟶ ⟨c', a⟩ := ⟨f, 𝟙 a⟩

theorem Index.degMap_comp (c : Chart R) {a a' a'' : SimplexCategory} (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    Index.degMap R c θ' ≫ Index.degMap R c θ = Index.degMap R c (θ ≫ θ') :=
  Index.Hom.ext (Category.id_comp _) rfl

theorem Index.chartMap_degMap {c c' : Chart R} (f : c ⟶ c') {a a' : SimplexCategory} (θ : a ⟶ a') :
    Index.chartMap R f a' ≫ Index.degMap R c' θ = Index.degMap R c θ ≫ Index.chartMap R f a :=
  Index.Hom.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. For a fixed chart `c = (U, V, r)`, the
cosimplicial ring `a ↦ B^a_{U,V,r}`. -/
@[expose] def cosimp (c : Chart R) : SimplexCategory ⥤ CommRingCat.{0} where
  obj a := (⟨c, a⟩ : Index R).ring
  map {a a'} θ := Index.ringMap (Index.degMap R c θ)
  map_id a := Index.ringMap_id (⟨c, a⟩ : Index R)
  map_comp {a a' a''} θ θ' := by
    have h := Index.ringMap_comp (Index.degMap R c θ') (Index.degMap R c θ)
    rw [Index.degMap_comp] at h
    exact h

/-- Paper: Complete Definition I.2.1.1.1, p. 54. A morphism of charts `c ⟶ c'` induces
a map of cosimplicial rings `B_{c'} → B_c`. -/
@[expose] def cosimpMap {c c' : Chart R} (f : c ⟶ c') : cosimp R c' ⟶ cosimp R c where
  app a := Index.ringMap (Index.chartMap R f a)
  naturality {a a'} θ := by
    have h₁ := Index.ringMap_comp (Index.chartMap R f a') (Index.degMap R c' θ)
    have h₂ := Index.ringMap_comp (Index.degMap R c θ) (Index.chartMap R f a)
    rw [Index.chartMap_degMap] at h₁
    exact h₁.symm.trans h₂

end Cosimplicial

end Masullo.Complete.Crystals
