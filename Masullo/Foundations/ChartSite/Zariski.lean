module

public import Masullo.Foundations.ChartSite.RingSheaf

/-!
# The Zariski version of the site of étale charts

The topology is changed only on the schemes `T_i`; the index category and all its arrows are
retained. Generic form of the site in Complete, Part II, Proposition II.2.1.2.2, p. 159.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

/-! ### The Zariski version -/

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The objects `(i, W)` with `W → T_i` an open
immersion. -/
@[expose] def openCharts : ObjectProperty (EtaleChart D) := fun Y => IsOpenImmersion Y.W.hom

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The site obtained by replacing the étale
topology on the `T_i` by their Zariski topology. All the indices `i` and all maps between
them are retained; only `W` is now restricted to the affine opens of
`T_i`. -/
@[expose] def ZariskiChart : Type (max v (u + 1)) := (openCharts D).FullSubcategory

/-- The category underlying the Zariski version of the site. -/
instance instCategoryZariskiChart : Category.{u} (ZariskiChart D) :=
  inferInstanceAs (Category (openCharts D).FullSubcategory)

namespace ZariskiChart

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The inclusion of the Zariski version in
the étale site. -/
@[expose] def toEtale : ZariskiChart D ⥤ EtaleChart D := (openCharts D).ι

/-- The inclusion of the Zariski version is full. -/
instance instFullToEtale : (toEtale D).Full := inferInstanceAs (openCharts D).ι.Full
/-- The inclusion of the Zariski version is faithful. -/
instance instFaithfulToEtale : (toEtale D).Faithful :=
  inferInstanceAs (openCharts D).ι.Faithful

/-- The Zariski version of the site is essentially small. -/
instance instEssentiallySmallZariskiChart [EssentiallySmall.{u} I] :
    EssentiallySmall.{u} (ZariskiChart D) :=
  essentiallySmall_of_fully_faithful (toEtale D)

variable {D}

/-- The structure map of an object of the Zariski version is an open immersion. -/
theorem open_hom (Y : ZariskiChart D) : IsOpenImmersion Y.obj.W.hom := Y.property

/-- An inclusion of affine opens of `T_i` as a map with fixed index. -/
@[expose] def openSubchart (Y : ZariskiChart D) {W : (chartScheme D Y.obj.index).AffineEtale}
    (hW : IsOpenImmersion W.hom) (v : W ⟶ Y.obj.W) :
    (⟨⟨Y.obj.index, W⟩, hW⟩ : ZariskiChart D) ⟶ Y :=
  ObjectProperty.homMk (Y.obj.vertical v)

/-- Paper: Complete Proposition II.2.1.2.2, p. 159. A sieve on `(i, W)` is covering if its affine
opens with fixed index `i` cover `W`. -/
@[expose] def Covers (Y : ZariskiChart D) (S : Sieve Y) : Prop :=
  ∀ x : Spec Y.obj.W.left.unop, ∃ (W : (chartScheme D Y.obj.index).AffineEtale)
    (hW : IsOpenImmersion W.hom) (v : W ⟶ Y.obj.W),
    S (Y.openSubchart hW v) ∧ x ∈ Set.range (Spec.map v.left.unop)

end ZariskiChart

namespace EtaleChart

variable {D}

/-- Affine opens of the `T_i` are stable under base change. -/
theorem open_of_isPullback {Y' Y : EtaleChart D} {g : Y' ⟶ Y}
    {W : (chartScheme D Y.index).AffineEtale} {v : W ⟶ Y.W}
    {W' : (chartScheme D Y'.index).AffineEtale} {v' : W' ⟶ Y'.W}
    {g' : (⟨Y'.index, W'⟩ : EtaleChart D) ⟶ ⟨Y.index, W⟩}
    (h : IsPullback (points g') (Spec.map v'.left.unop) (Spec.map v.left.unop) (points g))
    (hW : IsOpenImmersion W.hom) (hY : IsOpenImmersion Y.W.hom) (hY' : IsOpenImmersion Y'.W.hom) :
    IsOpenImmersion W'.hom := by
  have h1 : IsOpenImmersion (Spec.map v.left.unop ≫ Y.W.hom) := by rwa [affineEtale_w]
  have h2 : IsOpenImmersion (Spec.map v.left.unop) := IsOpenImmersion.of_comp _ Y.W.hom
  have h3 : IsOpenImmersion (Spec.map v'.left.unop) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h h2
  have h4 : IsOpenImmersion (Spec.map v'.left.unop ≫ Y'.W.hom) := inferInstance
  rwa [affineEtale_w] at h4

/-- A map into an affine open of `T_i` is determined by its map of indices. -/
theorem hom_ext_of_open {Y' Y : EtaleChart D} (hY : IsOpenImmersion Y.W.hom) {g g' : Y' ⟶ Y}
    (h : g.indices = g'.indices) : g = g' := by
  refine Hom.ext h (Spec.map_injective ((cancel_mono Y.W.hom).1 ?_))
  exact g.w.trans ((congrArg (fun t => Y'.W.hom ≫ chartSchemeMap D t) h).trans g'.w.symm)

/-- The structure map `W → T_i` over `T_i`. -/
@[expose] def toWholeHom (Y : EtaleChart D) : Y.W ⟶ (whole D Y.index).W :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage Y.W.hom).op trivial
    ((Category.comp_id _).trans (Spec.map_preimage _))

/-- The structure map `W → T_i` as a map of the site. -/
@[expose] def toWhole (Y : EtaleChart D) : Y ⟶ whole D Y.index :=
  (whole D Y.index).vertical Y.toWholeHom

end EtaleChart

namespace ZariskiChart

variable {D}

/-- Zariski coverings with fixed index pull back to coverings. -/
theorem Covers.pullback {Y' Y : ZariskiChart D} {S : Sieve Y} (hS : Covers Y S) (g : Y' ⟶ Y) :
    Covers Y' (S.pullback g) := by
  intro x
  obtain ⟨W, hW, v, hv, y, hy⟩ := hS (EtaleChart.points g.hom x)
  obtain ⟨W', v', g', hp, hq⟩ := EtaleChart.exists_isPullback g.hom v
  obtain ⟨z, -, hz⟩ : ∃ z, EtaleChart.points g' z = y ∧ Spec.map v'.left.unop z = x := by
    obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨hq.isoPullback.inv z, ?_, ?_⟩
    · rw [← h1, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_fst]
    · rw [← h2, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_snd]
  have hW' := EtaleChart.open_of_isPullback hq hW Y.property Y'.property
  refine ⟨W', hW', v', ?_, z, hz⟩
  have h := S.downward_closed hv (ObjectProperty.homMk g' :
    (⟨⟨Y'.obj.index, W'⟩, hW'⟩ : ZariskiChart D) ⟶ ⟨⟨Y.obj.index, W⟩, hW⟩)
  have he : (ObjectProperty.homMk g' : (⟨⟨Y'.obj.index, W'⟩, hW'⟩ : ZariskiChart D) ⟶
      ⟨⟨Y.obj.index, W⟩, hW⟩) ≫ Y.openSubchart hW v = Y'.openSubchart hW' v' ≫ g :=
    ObjectProperty.hom_ext _ hp.w
  exact (congrArg (fun t => S.arrows t) he).mp h

variable (D) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. The Zariski topology on the
charts: coverings are the families of opens of `W` with fixed `i` which cover `W`. -/
@[expose] def topology : GrothendieckTopology (ZariskiChart D) where
  sieves Y := {S | Covers Y S}
  top_mem' Y x := ⟨Y.obj.W, Y.property, 𝟙 _, trivial, x,
    congrArg (fun t => t.base x) (Spec.map_id _)⟩
  pullback_stable' _ _ _ g hS := hS.pullback g
  transitive' Y S hS R hR x := by
    obtain ⟨W, hW, v, hv, y, rfl⟩ := hS x
    obtain ⟨W', hW', v', hv', z, rfl⟩ := hR hv y
    refine ⟨W', hW', v' ≫ v, ?_, z, ?_⟩
    · have he : openSubchart ⟨⟨Y.obj.index, W⟩, hW⟩ hW' v' ≫ Y.openSubchart hW v =
          Y.openSubchart hW' (v' ≫ v) :=
        ObjectProperty.hom_ext _ (Y.obj.vertical_comp v v')
      rw [← he]
      exact hv'
    · exact congrArg (fun t => t.base z) (Spec.map_comp v.left.unop v'.left.unop)

/-- Characterizing lemma for `ZariskiChart.topology`. -/
theorem mem_topology (Y : ZariskiChart D) (S : Sieve Y) :
    S ∈ topology D Y ↔ Covers Y S := Iff.rfl

variable (D) in
/-- Zariski coverings are étale coverings. -/
theorem toEtale_coverPreserving :
    CoverPreserving (topology D) (EtaleChart.topology D) (toEtale D) where
  cover_preserve {Y S} hS := fun x => by
    obtain ⟨W, hW, v, hv, hx⟩ := hS x
    exact ⟨W, v, Sieve.image_mem_functorPushforward (toEtale D) S hv, hx⟩

/-- Two maps from `Z` to objects of the Zariski version factor through a common one with the index
of `Z`, namely the intersection of the two inverse images in `T_i`. -/
theorem exists_factor {Y₁ Y₂ : ZariskiChart D} {Z : EtaleChart D}
    (a₁ : Z ⟶ Y₁.obj) (a₂ : Z ⟶ Y₂.obj) :
    ∃ (O : ZariskiChart D) (c : Z ⟶ O.obj) (b₁ : O ⟶ Y₁) (b₂ : O ⟶ Y₂),
      c ≫ b₁.hom = a₁ ∧ c ≫ b₂.hom = a₂ ∧ IsIso c.indices := by
  have hT (i : I) : IsOpenImmersion (EtaleChart.whole D i).W.hom :=
    inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))
  have key (Y : ZariskiChart D) (a : Z ⟶ Y.obj) :
      ∃ (W : (chartScheme D Z.index).AffineEtale) (_ : IsOpenImmersion W.hom)
        (v : W ⟶ (EtaleChart.whole D Z.index).W) (c : Z ⟶ ⟨Z.index, W⟩)
        (b : (⟨Z.index, W⟩ : EtaleChart D) ⟶ Y.obj),
        c ≫ b = a ∧ c ≫ (EtaleChart.whole D Z.index).vertical v = Z.toWhole := by
    obtain ⟨W', v', g', hp, hq⟩ := EtaleChart.exists_isPullback
      (EtaleChart.wholeMap D a.indices) Y.obj.toWholeHom
    have hc : a ≫ (EtaleChart.whole D Y.obj.index).vertical Y.obj.toWholeHom =
        Z.toWhole ≫ EtaleChart.wholeMap D a.indices :=
      EtaleChart.hom_ext_of_open (hT _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact ⟨W', EtaleChart.open_of_isPullback hq Y.property (hT _) (hT _), v', hp.lift _ _ hc, g',
      hp.lift_fst _ _ hc, hp.lift_snd _ _ hc⟩
  obtain ⟨W₁, hW₁, v₁, c₁, b₁, h₁, e₁⟩ := key Y₁ a₁
  obtain ⟨W₂, hW₂, v₂, c₂, b₂, h₂, e₂⟩ := key Y₂ a₂
  obtain ⟨W, v, g, hp, hq⟩ := EtaleChart.exists_isPullback
    ((EtaleChart.whole D Z.index).vertical v₂) v₁
  have hc := e₁.trans e₂.symm
  refine ⟨⟨⟨Z.index, W⟩, EtaleChart.open_of_isPullback
    (Y' := ⟨Z.index, W₂⟩) (Y := EtaleChart.whole D Z.index) hq hW₁ (hT _) hW₂⟩, hp.lift _ _ hc,
    ObjectProperty.homMk (g ≫ b₁),
    ObjectProperty.homMk (EtaleChart.vertical ⟨Z.index, W₂⟩ v ≫ b₂), ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b₁) (hp.lift_fst _ _ hc)).trans h₁)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b₂) (hp.lift_snd _ _ hc)).trans h₂)
  · have h2 : c₂.indices = 𝟙 _ :=
      (Category.id_comp _).symm.trans (congrArg EtaleChart.Hom.indices e₂)
    have h3 : (hp.lift _ _ hc).indices = 𝟙 _ := (Category.id_comp _).symm.trans
      ((congrArg EtaleChart.Hom.indices (hp.lift_snd _ _ hc)).trans h2)
    exact (congrArg IsIso h3).mpr (inferInstanceAs (IsIso (𝟙 Z.index)))

variable (D) in
/-- Paper: Complete Proposition II.2.1.2.2, p. 159. An étale sheaf restricts to a Zariski sheaf on
the charts. -/
instance instIsContinuousToEtale :
    (toEtale D).IsContinuous (topology D) (EtaleChart.topology D) := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ (toEtale_coverPreserving D)
  intro P Z T x hx Y₁ Y₂ Z' f₁ f₂ g₁ g₂ hg₁ hg₂ h
  obtain ⟨O, c, b₁, b₂, h₁, h₂, hi⟩ := exists_factor f₁ f₂
  have hb : b₁ ≫ g₁ = b₂ ≫ g₂ := by
    refine ObjectProperty.hom_ext _ (EtaleChart.hom_ext_of_open Z.property ?_)
    have h3 : c ≫ b₁.hom ≫ g₁.hom = c ≫ b₂.hom ≫ g₂.hom :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₁.hom) h₁).trans (h.trans
        ((congrArg (· ≫ g₂.hom) h₂).symm.trans (Category.assoc _ _ _))))
    exact (cancel_mono c.indices).1 (congrArg EtaleChart.Hom.indices h3)
  have key {Y : ZariskiChart D} (b : O ⟶ Y) (a : Z' ⟶ Y.obj) (e : c ≫ b.hom = a)
      (y : P.obj.obj (op Y.obj)) :
      P.obj.map a.op y = P.obj.map c.op (P.obj.map b.hom.op y) := by
    subst e
    exact ConcreteCategory.congr_hom (P.obj.map_comp b.hom.op c.op) y
  exact (key b₁ f₁ h₁ _).trans ((congrArg (P.obj.map c.op) (hx b₁ b₂ hg₁ hg₂ hb)).trans
    (key b₂ f₂ h₂ _).symm)

end ZariskiChart


end Masullo.Foundations.ChartSite
