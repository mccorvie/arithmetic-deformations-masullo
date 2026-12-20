module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletions
public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.PartI.Chapter2.CrystallineSite.Witnesses
public import Masullo.PartI.Chapter3.Relative.RelativeSheafBridge
import Masullo.PartI.Chapter2.Globalisation.EnvelopeCompletionsExact_Imports

/-!
# Change of envelope: the sites, the complexes and the étale hypersheaves

Complete, Theorem I.2.3.5.1, p. 68 (proof pp. 68–69). Multiplication `B → F` from the algebra of
prime-power fractions to the prime-power Adams algebra induces isomorphisms `B/G_r ≅ F/G_r`. This
module states four consequences of the theorem for the maps induced by multiplication.

* `change_ringed_site`: the isomorphisms `B/G_r ≅ F/G_r` identify the ringed `q`-crystalline sites
  built with `B` and with `F` (clause "they identify the ringed sites").
* `change_cohomology`: the induced map `C_ℋ(A;B) → C_ℋ(A;F)` is an equivalence for every smooth
  finitely presented `ℤ`-algebra `A` (equation (I.2.3.5.2)).
* `change_cohomology_natural`: this equivalence is functorial in `A`.
* `change_hypersheaf`, `change_models`: it induces the corresponding equivalence of étale
  hypersheaves on a smooth `ℤ`-scheme `X`.

The site with envelope `F` is `CrisQF X`. It is built from the rings `F^a_V / G_r F^a_V`, the maps
of charts given by the substitutions `X_{b,v} ↦ X_{θ(b),u^*v}` and the scalars of `ℋ`, in the same
way as `CrisQ X` is built from `B^a_V / G_r B^a_V`. It is not defined by transport along `B ≅ F`.

The clauses on finite locally free crystals, on `q`-connections, on products and on the comparisons
of Chapter I.3 are not stated here.
-/

public section
noncomputable section

/-! ## Sites of étale charts of isomorphic diagrams of rings -/

namespace Masullo.Foundations.ChartSite.EtaleChart

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable {D D' : I ⥤ CommAlgCat.{u} A}

/-- The map of chart schemes `Spec(D'_i) ⟶ Spec(D_i)` induced by a map `α : D ⟶ D'` of diagrams of
algebras. -/
@[expose] def chartChange (α : D ⟶ D') (i : I) : chartScheme D' i ⟶ chartScheme D i :=
  Spec.map (CommRingCat.ofHom (α.app i).hom.toRingHom)

/-- The maps `chartChange α i` commute with the transition maps of the two diagrams. -/
theorem chartChange_natural (α : D ⟶ D') {i j : I} (g : i ⟶ j) :
    chartSchemeMap D' g ≫ chartChange α i = chartChange α j ≫ chartSchemeMap D g := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    (ConcreteCategory.congr_hom (α.naturality g) x).symm)

/-- For an isomorphism of diagrams the two maps of chart schemes compose to the identity of
`Spec D_i`. -/
theorem chartChange_comp_inv (e : D ≅ D') (i : I) :
    chartChange e.inv i ≫ chartChange e.hom i = 𝟙 _ := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_id _))
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    ConcreteCategory.congr_hom (e.hom_inv_id_app i) x)

/-- For an isomorphism of diagrams the two maps of chart schemes compose to the identity of
`Spec D'_i`. -/
theorem chartChange_inv_comp (e : D ≅ D') (i : I) :
    chartChange e.hom i ≫ chartChange e.inv i = 𝟙 _ := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_id _))
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app i) x)

/-- The map of chart schemes of an isomorphism of diagrams is an isomorphism. -/
instance instIsIsoChartChange (e : D ≅ D') (i : I) : IsIso (chartChange e.hom i) :=
  ⟨chartChange e.inv i, chartChange_inv_comp e i, chartChange_comp_inv e i⟩

/-- The map of chart schemes of the inverse of an isomorphism of diagrams is an isomorphism. -/
instance instIsIsoChartChangeInv (e : D ≅ D') (i : I) : IsIso (chartChange e.inv i) :=
  ⟨chartChange e.hom i, chartChange_comp_inv e i, chartChange_inv_comp e i⟩

/-- An étale chart `(i, W → Spec D_i)` of `D` gives the étale chart `(i, W → Spec D_i ≅ Spec D'_i)`
of `D'`. The scheme `W` is unchanged. -/
@[expose] def changeObj (e : D ≅ D') (Y : EtaleChart D) : EtaleChart D' :=
  haveI : Etale Y.W.hom := Y.W.prop
  ⟨Y.index, Scheme.AffineEtale.mk (Y.W.hom ≫ chartChange e.inv Y.index)⟩

/-- The structure map of the image of an étale chart. -/
theorem changeObj_hom (e : D ≅ D') (Y : EtaleChart D) :
    (changeObj e Y).W.hom = Y.W.hom ≫ chartChange e.inv Y.index := by rfl

/-- The square of a map of étale charts of `D` commutes after composition with `Spec D_i ≅ Spec
D'_i`. -/
theorem changeObj_w (e : D ≅ D') {Y' Y : EtaleChart D} (g : Y' ⟶ Y) :
    Spec.map g.pullback ≫ (changeObj e Y).W.hom =
      (changeObj e Y').W.hom ≫ chartSchemeMap D' g.indices := by
  change Spec.map g.pullback ≫ Y.W.hom ≫ chartChange e.inv Y.index =
    (Y'.W.hom ≫ chartChange e.inv Y'.index) ≫ chartSchemeMap D' g.indices
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chartChange e.inv Y.index) g.w).trans
    ((Category.assoc _ _ _).trans ((congrArg (Y'.W.hom ≫ ·)
      (chartChange_natural e.inv g.indices)).trans (Category.assoc _ _ _).symm)))

/-- The functor from étale charts of `D` to étale charts of `D'` given by composition with the
isomorphisms `Spec D_i ≅ Spec D'_i`. It does not change the map of indices or the map `W' → W`. -/
@[expose] def change (e : D ≅ D') : EtaleChart D ⥤ EtaleChart D' where
  obj := changeObj e
  map g := ⟨g.indices, g.pullback, changeObj_w e g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The components of the image of a map of étale charts. -/
theorem change_map_pullback (e : D ≅ D') {Y' Y : EtaleChart D} (g : Y' ⟶ Y) :
    ((change e).map g).indices = g.indices ∧ ((change e).map g).pullback = g.pullback :=
  ⟨rfl, rfl⟩

/-- A map between the images of two étale charts satisfies the condition for a map of étale charts
of `D`. -/
theorem ofChange_w (e : D ≅ D') {Y' Y : EtaleChart D} (g : (change e).obj Y' ⟶ (change e).obj Y) :
    Spec.map g.pullback ≫ Y.W.hom = Y'.W.hom ≫ chartSchemeMap D g.indices := by
  have h : Spec.map g.pullback ≫ Y.W.hom ≫ chartChange e.inv Y.index =
      (Y'.W.hom ≫ chartChange e.inv Y'.index) ≫ chartSchemeMap D' g.indices := g.w
  apply (cancel_mono (chartChange e.inv Y.index)).mp
  exact (Category.assoc _ _ _).trans (h.trans ((Category.assoc _ _ _).trans
    ((congrArg (Y'.W.hom ≫ ·) (chartChange_natural e.inv g.indices).symm).trans
      (Category.assoc _ _ _).symm)))

/-- The functor `change e` is fully faithful. -/
@[expose] def changeFullyFaithful (e : D ≅ D') : (change e).FullyFaithful where
  preimage g := ⟨g.indices, g.pullback, ofChange_w e g⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The functor `change e` is full. -/
instance instFullChange (e : D ≅ D') : (change e).Full := (changeFullyFaithful e).full

/-- The functor `change e` is faithful. -/
instance instFaithfulChange (e : D ≅ D') : (change e).Faithful := (changeFullyFaithful e).faithful

private theorem sw325_12_spec_id_comp {R : CommRingCat.{u}} {T : Scheme.{u}} (g : Spec R ⟶ T) :
    Spec.map (𝟙 R) ≫ g = g := by rw [Spec.map_id, Category.id_comp]

private theorem sw325_12_cancel {R : CommRingCat.{u}} {T T' : Scheme.{u}} (g : Spec R ⟶ T)
    {a : T ⟶ T'} {b : T' ⟶ T} (h : a ≫ b = 𝟙 T) : (g ≫ a) ≫ b = g := by
  rw [Category.assoc, h, Category.comp_id]

/-- The structure map of the image of an étale chart composed with `Spec D'_i ≅ Spec D_i` is the
original structure map. -/
theorem change_hom_comp (e : D ≅ D') (Y : EtaleChart D) :
    ((change e).obj Y).W.hom ≫ chartChange e.hom Y.index = Y.W.hom :=
  sw325_12_cancel Y.W.hom (chartChange_comp_inv e Y.index)

private theorem sw325_12_preimage_comp {R R' B : CommRingCat.{u}} (g : Spec B ⟶ Spec R)
    (r : R' ⟶ R) : Spec.preimage (g ≫ Spec.map r) = r ≫ Spec.preimage g := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]

private theorem sw325_12_round (e : D ≅ D') (Y : EtaleChart D') :
    (changeObj e (changeObj e.symm Y)).W.hom = Y.W.hom :=
  sw325_12_cancel Y.W.hom (chartChange_inv_comp e Y.index)

private theorem sw325_12_comp_id (Y : EtaleChart D) :
    Y.W.hom ≫ chartSchemeMap D (𝟙 Y.index) = Y.W.hom :=
  (congrArg (Y.W.hom ≫ ·) (chartSchemeMap_id D _)).trans (Category.comp_id _)

private def sw325_12_roundIso (e : D ≅ D') (Y : EtaleChart D') :
    changeObj e (changeObj e.symm Y) ≅ Y where
  hom := ⟨𝟙 _, 𝟙 _, (sw325_12_spec_id_comp _).trans
    ((sw325_12_round e Y).symm.trans (sw325_12_comp_id (changeObj e (changeObj e.symm Y))).symm)⟩
  inv := ⟨𝟙 _, 𝟙 _, (sw325_12_spec_id_comp _).trans
    ((sw325_12_round e Y).trans (sw325_12_comp_id Y).symm)⟩
  hom_inv_id := Hom.ext (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := Hom.ext (Category.id_comp _) (Category.id_comp _)

/-- The functor `change e` is essentially surjective, since `change e.symm` gives preimages. -/
instance instEssSurjChange (e : D ≅ D') : (change e).EssSurj where
  mem_essImage Y := ⟨changeObj e.symm Y, ⟨sw325_12_roundIso e Y⟩⟩

/-- The functor `change e` is an equivalence of categories. -/
instance instIsEquivalenceChange (e : D ≅ D') : (change e).IsEquivalence where

private theorem sw325_12_covers_map (e : D ≅ D') (Y : EtaleChart D) (s : Sieve Y)
    (h : Covers Y s) : Covers ((change e).obj Y) (s.functorPushforward (change e)) := by
  intro x
  obtain ⟨W, v, hv, hx⟩ := h x
  let Z : EtaleChart D := ⟨Y.index, W⟩
  have hw : Spec.map v.left.unop ≫ (changeObj e Y).W.hom = (changeObj e Z).W.hom :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ chartChange e.inv Y.index) (affineEtale_w v))
  let v' : (changeObj e Z).W ⟶ (changeObj e Y).W :=
    MorphismProperty.CostructuredArrow.homMk v.left trivial hw
  exact ⟨(changeObj e Z).W, v', Sieve.image_mem_functorPushforward (change e) s hv, hx⟩

private theorem sw325_12_covers_of_map (e : D ≅ D') (Y : EtaleChart D) (s : Sieve Y)
    (h : Covers ((change e).obj Y) (s.functorPushforward (change e))) : Covers Y s := by
  intro x
  obtain ⟨W, v, hv, hx⟩ := h x
  let Z' : EtaleChart D' := ⟨Y.index, W⟩
  let Z : EtaleChart D := changeObj e.symm Z'
  have h1 : Spec.map v.left.unop ≫ Y.W.hom ≫ chartChange e.inv Y.index = W.hom := affineEtale_w v
  have hw : Spec.map v.left.unop ≫ Y.W.hom = W.hom ≫ chartChange e.hom Y.index := by
    apply (cancel_mono (chartChange e.inv Y.index)).mp
    exact (Category.assoc _ _ _).trans (h1.trans (sw325_12_round e Z').symm)
  let u : Z.W ⟶ Y.W := MorphismProperty.CostructuredArrow.homMk v.left trivial hw
  refine ⟨Z.W, u, ?_, hx⟩
  have h2 : (change e).map (Y.vertical u) =
      (sw325_12_roundIso e Z').hom ≫ ((change e).obj Y).vertical v :=
    Hom.ext (Category.comp_id _).symm (Category.comp_id _).symm
  have h3 : s.functorPushforward (change e) ((change e).map (Y.vertical u)) := by
    rw [h2]
    exact Sieve.downward_closed _ hv _
  have h4 := (Sieve.fullyFaithfulFunctorGaloisCoinsertion (change e) Y).u_l_eq s
  rw [← h4]
  exact h3

/-- A sieve on an étale chart of `D` is covering if and only if its image generates a covering sieve
on the corresponding étale chart of `D'`. -/
theorem change_mem_topology (e : D ≅ D') (Y : EtaleChart D) (s : Sieve Y) :
    s.functorPushforward (change e) ∈ topology D' ((change e).obj Y) ↔ s ∈ topology D Y :=
  ⟨sw325_12_covers_of_map e Y s, sw325_12_covers_map e Y s⟩

/-- The functor `change e` identifies the topologies of the two categories of étale charts. -/
instance instIsDenseSubsiteChange (e : D ≅ D') :
    (change e).IsDenseSubsite (topology D) (topology D') where
  functorPushforward_mem_iff := change_mem_topology e _ _

/-- The scalars of the base ring on `Γ(W, 𝒪_W)` are the same for `W → Spec D_i` and for `W → Spec
D'_i`. -/
theorem change_scalars (e : D ≅ D') (Y : EtaleChart D) :
    scalars D' ((change e).obj Y) = scalars D Y := by
  have h : Spec.preimage (Y.W.hom ≫ chartChange e.inv Y.index) =
      CommRingCat.ofHom (e.inv.app Y.index).hom.toRingHom ≫ Spec.preimage Y.W.hom :=
    sw325_12_preimage_comp _ _
  refine RingHom.ext fun a => ?_
  refine (ConcreteCategory.congr_hom h (algebraMap A (D'.obj Y.index) a)).trans ?_
  exact congrArg (Spec.preimage Y.W.hom).hom ((e.inv.app Y.index).hom.commutes a)

/-- The identity of `Γ(W, 𝒪_W)` as an isomorphism between the algebras of sections of an étale chart
of `D` and of its image. -/
@[expose] def changeSectionsObj (e : D ≅ D') (Y : EtaleChart D) :
    algebraObj D Y ≅ algebraObj D' ((change e).obj Y) where
  hom := CommAlgCat.ofHom (R := A) (X := (algebraObj D Y : Type u))
    (Y := (algebraObj D' ((change e).obj Y) : Type u))
    (show algebraObj D Y →ₐ[A] algebraObj D' ((change e).obj Y) from
      { RingHom.id Y.W.left.unop with
        commutes' := fun a => (RingHom.congr_fun (change_scalars e Y) a).symm })
  inv := CommAlgCat.ofHom (R := A) (X := (algebraObj D' ((change e).obj Y) : Type u))
    (Y := (algebraObj D Y : Type u))
    (show algebraObj D' ((change e).obj Y) →ₐ[A] algebraObj D Y from
      { RingHom.id Y.W.left.unop with commutes' := RingHom.congr_fun (change_scalars e Y) })
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The structure algebras of the étale charts of `D` are the pullback along `change e` of those of
the étale charts of `D'`. The isomorphism is the identity of `Γ(W, 𝒪_W)` on every `W`. -/
@[expose] def changeSections (e : D ≅ D') :
    algebraSections D ≅ (change e).op ⋙ algebraSections D' :=
  NatIso.ofComponents (fun Y => changeSectionsObj e Y.unop) (fun _ => rfl)

/-- The isomorphism `changeSections e` is the identity on sections. -/
theorem changeSections_apply (e : D ≅ D') (Y : EtaleChart D) (x : Y.W.left.unop) :
    (changeSections e).hom.app (op Y) x = x := by rfl

end Masullo.Foundations.ChartSite.EtaleChart


/-! ## The chart rings built with `F` -/

namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.ToricPresentation Masullo.ADII.Site.ChartLabels Masullo.Foundations
  Masullo.Complete.Crystals Masullo.Complete.CrystallineSite

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Rings

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

private theorem sw325_12_pm_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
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

/-- The Habiro element `a_r` lies in `G_r F`, since it lies in `G_r B`. -/
theorem a_mem_GF {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T) (r : ℕ) :
    algebraMap P[e] (FV U) (algebraMap S P[e] (a r)) ∈ GF U r := by
  have h := a_mem_G U.fractional r
  rw [← GF_comap] at h
  exact (toF U).commutes _ ▸ h

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The map `F/G_n F ⟶ F'/G_m F'`, for `m ≤ n`, induced by
a map of presentations, as in `change_quotients`. -/
@[expose] def quotMapF {e k : ℕ} {T T' : Type} [CommRing T] [Algebra S T] [CommRing T']
    [Algebra S T'] {U : ToricPresentation e T} {V : ToricPresentation k T'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) {m n : ℕ} (h : m ≤ n) :
    FV U ⧸ GF U n →+* FV V ⧸ GF V m :=
  Ideal.quotientMap (GF V m) (mapF g) (change_quotients g h).choose_spec.choose

/-- The value of `quotMapF` on a residue class. -/
theorem quotMapF_mk {e k : ℕ} {T T' : Type} [CommRing T] [Algebra S T] [CommRing T']
    [Algebra S T'] {U : ToricPresentation e T} {V : ToricPresentation k T'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) {m n : ℕ} (h : m ≤ n) (z : FV U) :
    quotMapF g h (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (mapF g z) := by rfl

variable (X : Index R)

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The ring `F^a_V / G_r F^a_V` of the index `(U, V, a,
r)`. It replaces the ring `B^a_{U,V,r} = B^a_V / G_r B^a_V` of Definition I.2.1.1.1 when the site is
built with the envelope `F`. -/
@[expose] def ringF : CommRingCat.{0} :=
  CommRingCat.of (FV X.presentation ⧸ GF X.presentation X.chart.r.val)

/-- The residue map `F^a_V ⟶ F^a_V / G_r F^a_V`. -/
@[expose] def resF : FV X.presentation →+* ringF X :=
  Ideal.Quotient.mk (GF X.presentation X.chart.r.val)

/-- The residue map of `F^a_V / G_r F^a_V` is surjective. -/
theorem resF_surjective : Function.Surjective (resF X) := Ideal.Quotient.mk_surjective

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The map `B^a_V / G_r B^a_V ⟶ F^a_V / G_r F^a_V`
induced by multiplication, equation (I.2.3.5.1). -/
@[expose] def ringChange : X.ring →+* ringF X := quotG X.presentation X.chart.r.val

/-- On the class of an element of `B^a_V` the map `ringChange` is multiplication `B ⟶ F`. -/
theorem ringChange_res (b : X.presentation.toAmbient.Bf X.presentation.J) :
    ringChange X (X.res b) = resF X (toF X.presentation b) := by rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The map `B^a_V / G_r B^a_V ⟶ F^a_V / G_r F^a_V` is
bijective. -/
theorem ringChange_bijective : Function.Bijective (ringChange X) :=
  quotG_bijective X.presentation X.chart.r.val

variable {X} {Y Z : Index R}

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The map of presentations given by the substitution
`X_{b,v} ↦ X_{θ(b),u^*v}` of a map of indices. -/
@[expose] def substitutionMap (f : X ⟶ Y) :
    PresentationMap Y.presentation.toAmbient Y.presentation.J
      X.presentation.toAmbient X.presentation.J := (Index.ringMap_spec f).choose

/-- The map of presentations `substitutionMap f` is the substitution of variables of `f`. -/
theorem substitutionMap_toRingHom (f : X ⟶ Y) : (substitutionMap f).toRingHom =
    (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom :=
  (Index.ringMap_spec f).choose_spec.1

/-- The transition map of the rings `B^a_V / G_r` is induced by `substitutionMap f`. -/
theorem substitutionMap_res (f : X ⟶ Y) (x : Y.presentation.toAmbient.Bf Y.presentation.J) :
    (Index.ringMap f).hom (Y.res x) = X.res (fractionalMap (substitutionMap f) x) :=
  (Index.ringMap_spec f).choose_spec.2 x

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The map `F^b_W / G_s ⟶ F^a_V / G_r` of a map
of indices, induced by the substitution of variables acting on the fractions of `F`. -/
@[expose] def ringMapF (f : X ⟶ Y) : ringF Y ⟶ ringF X :=
  CommRingCat.ofHom (quotMapF (substitutionMap f)
    (show X.chart.r.val ≤ Y.chart.r.val from f.chart.precision))

/-- The map `ringMapF f` is induced by any map of presentations which is the substitution of
variables of `f`. -/
theorem ringMapF_res (f : X ⟶ Y)
    (g : PresentationMap Y.presentation.toAmbient Y.presentation.J
      X.presentation.toAmbient X.presentation.J)
    (hg : g.toRingHom = (MvPolynomial.rename (Index.Hom.labels f) (R := S)).toRingHom)
    (z : FV Y.presentation) :
    (ringMapF f).hom (resF Y z) = resF X (mapF g z) := by
  obtain rfl : substitutionMap f = g :=
    sw325_12_pm_ext ((substitutionMap_toRingHom f).trans hg.symm)
  rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The isomorphisms `B/G_r ≅ F/G_r` are compatible with
all maps of charts and with reduction in `r`. -/
theorem ringChange_ringMap (f : X ⟶ Y) (x : Y.ring) :
    ringChange X ((Index.ringMap f).hom x) = (ringMapF f).hom (ringChange Y x) := by
  obtain ⟨b, rfl⟩ := Index.res_surjective Y x
  rw [substitutionMap_res, ringChange_res, ringChange_res, toF_natural,
    ringMapF_res f _ (substitutionMap_toRingHom f)]

/-- The transition map of the identity is the identity. -/
theorem ringMapF_id (X : Index R) : ringMapF (𝟙 X) = 𝟙 (ringF X) := by
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  obtain ⟨x, rfl⟩ := (ringChange_bijective X).2 z
  rw [← ringChange_ringMap, Index.ringMap_id]
  rfl

/-- The transition maps of the rings `F^a_V / G_r` respect composition. -/
theorem ringMapF_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ringMapF (f ≫ g) = ringMapF g ≫ ringMapF f := by
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  obtain ⟨x, rfl⟩ := (ringChange_bijective Z).2 z
  rw [← ringChange_ringMap, Index.ringMap_comp]
  exact (ringChange_ringMap f _).trans (congrArg (ringMapF f).hom (ringChange_ringMap g x))

end Rings

section Scalars

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory} (X : Index R)

/-- The map from `ℤ[q]` to `F^a_V / G_r F^a_V`. -/
@[expose] def scalarSF : S →+* ringF X :=
  (resF X).comp ((algebraMap P[(X.a.len + 1) * X.chart.label.generators.val.card]
    (FV X.presentation)).comp (algebraMap S _))

/-- The element `a_r` is zero in `F^a_V / G_r F^a_V`. -/
theorem scalarSF_a : scalarSF X (Hab.a X.chart.r.val) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (a_mem_GF X.presentation X.chart.r.val)

/-- The map from `ℤ[q]/(a_r)` to `F^a_V / G_r F^a_V`. -/
@[expose] def scalarLevelF : S ⧸ habiroSystem.level X.chart.r.val →+* ringF X :=
  Ideal.Quotient.lift _ (scalarSF X) (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (scalarSF_a X))))

/-- The value of `scalarLevelF` on a residue class. -/
theorem scalarLevelF_mk (s : S) : scalarLevelF X (Ideal.Quotient.mk _ s) = scalarSF X s := by rfl

/-- The map from the Habiro ring to `F^a_V / G_r F^a_V` through `ℤ[q]/(a_r)`. -/
@[expose] def scalarF : Habiro →+* ringF X := (scalarLevelF X).comp (proj X.chart.r.val)

/-- The scalars of the Habiro ring act through `ℤ[q]/(a_r)`. -/
theorem scalarF_apply (x : Habiro) : scalarF X x = scalarLevelF X (proj X.chart.r.val x) := by rfl

/-- The isomorphism `B/G_r ≅ F/G_r` is linear over the Habiro ring. -/
theorem ringChange_scalar (x : Habiro) : ringChange X (X.scalar x) = scalarF X x := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj X.chart.r.val x)
  rw [Index.scalar_apply, scalarF_apply, ← hs, Index.scalarLevel_mk, scalarLevelF_mk,
    Index.scalarS_apply, ringChange_res]
  exact congrArg (resF X) ((toF X.presentation).commutes _)

/-- The ring `F^a_V / G_r F^a_V` as an algebra over the Habiro ring. -/
@[expose] def algebraF : CommAlgCat.{0} Habiro :=
  letI := (scalarF X).toAlgebra
  CommAlgCat.of Habiro (ringF X)

/-- The structure map of the Habiro algebra `F^a_V / G_r F^a_V`. -/
theorem algebraMap_algebraF : algebraMap Habiro (algebraF X) = scalarF X := by rfl

variable {X} {Y : Index R}

/-- The transition maps of the rings `F^a_V / G_r` are linear over the Habiro ring. -/
theorem ringMapF_scalar (f : X ⟶ Y) (x : Habiro) :
    (ringMapF f).hom (scalarF Y x) = scalarF X x := by
  rw [← ringChange_scalar, ← ringChange_scalar, ← ringChange_ringMap, Index.ringMap_scalar]

/-- The map `ringMapF f` as a map of algebras over the Habiro ring. -/
@[expose] def algebraHomF (f : X ⟶ Y) : algebraF Y ⟶ algebraF X :=
  CommAlgCat.ofHom (R := Habiro) (X := (algebraF Y : Type)) (Y := (algebraF X : Type))
    (show algebraF Y →ₐ[Habiro] algebraF X from
      { (ringMapF f).hom with commutes' := ringMapF_scalar f })

/-- The value of `algebraHomF`. -/
theorem algebraHomF_apply (f : X ⟶ Y) (z : ringF Y) :
    (algebraHomF f).hom z = (ringMapF f).hom z := by rfl

variable (X) in
/-- The map `B/G_r ⟶ F/G_r` as a map of algebras over the Habiro ring. -/
@[expose] def algebraChange : X.algebra ⟶ algebraF X :=
  CommAlgCat.ofHom (R := Habiro) (X := (X.algebra : Type)) (Y := (algebraF X : Type))
    (show X.algebra →ₐ[Habiro] algebraF X from
      { ringChange X with commutes' := ringChange_scalar X })

variable (X) in
/-- The value of `algebraChange`. -/
theorem algebraChange_apply (x : X.ring) : (algebraChange X).hom x = ringChange X x := by rfl

variable (X) in
/-- The map `B/G_r ⟶ F/G_r` is an isomorphism of algebras over the Habiro ring. -/
theorem isIso_algebraChange : IsIso (algebraChange X) :=
  (ConcreteCategory.isIso_iff_bijective (algebraChange X)).mpr (ringChange_bijective X)

variable (R) in
/-- Paper: Complete Definition I.2.1.1.1, p. 54. The algebras `F^a_V / G_r F^a_V` as a contravariant
functor of the index `(U, V, a, r)`. -/
@[expose] def indexAlgebrasF : (Index R)ᵒᵖ ⥤ CommAlgCat.{0} Habiro where
  obj X := algebraF X.unop
  map f := algebraHomF f.unop
  map_id X := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (ringMapF_id X.unop) x)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (ringMapF_comp g.unop f.unop) x)

variable (R) in
/-- Paper: Complete Definition I.2.1.1.1, p. 54. The diagram of the algebras `F^a_V / G_r F^a_V` on
the category of labels, degrees and precisions, as in `chartAlgebras` for `B`. -/
@[expose] def chartAlgebrasF : (Label R × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro :=
  towerIndex R ⋙ indexAlgebrasF R

/-- The value of `chartAlgebrasF` at an index. -/
theorem chartAlgebrasF_obj (X : Index R) : (chartAlgebrasF R).obj X.toTower = algebraF X := by rfl

/-- The value of `chartAlgebrasF` at a map of indices. -/
theorem chartAlgebrasF_map_apply (f : X ⟶ Y) (z : ringF Y) :
    ((chartAlgebrasF R).map (Index.toTowerMap f)).hom z = (ringMapF f).hom z := by rfl

variable (R) in
/-- The maps `B/G_r ⟶ F/G_r` as a natural transformation on the category of indices. -/
@[expose] def indexAlgebrasChange : indexAlgebras R ⟶ indexAlgebrasF R where
  app X := algebraChange X.unop
  naturality _ _ f := CommAlgCat.hom_ext (AlgHom.ext fun x => ringChange_ringMap f.unop x)

variable (R) in
/-- The natural transformation `indexAlgebrasChange` is an isomorphism. -/
theorem isIso_indexAlgebrasChange : IsIso (indexAlgebrasChange R) :=
  haveI (X : (Index R)ᵒᵖ) : IsIso ((indexAlgebrasChange R).app X) := isIso_algebraChange X.unop
  NatIso.isIso_of_isIso_app _

variable (R) in
/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplication identifies the whole diagram of charts
built with `B` with the one built with `F`. -/
@[expose] def chartAlgebrasChange : chartAlgebras R ≅ chartAlgebrasF R :=
  haveI := isIso_indexAlgebrasChange R
  Functor.isoWhiskerLeft (towerIndex R) (asIso (indexAlgebrasChange R))

/-- On every index `chartAlgebrasChange` is the map `B/G_r ⟶ F/G_r` induced by multiplication. -/
theorem chartAlgebrasChange_apply (X : Index R) (x : X.ring) :
    ((chartAlgebrasChange R).hom.app X.toTower).hom x = ringChange X x := by rfl

end Scalars

end Masullo.Complete.Globalisation

/-! ## The `q`-crystalline site with envelope `F` -/

namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.ToricPresentation Masullo.ADII.Site.ChartLabels Masullo.Foundations
  Masullo.Complete.Crystals Masullo.Complete.CrystallineSite

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Site

variable (X : SmSch)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The diagram of chart algebras `F^a_V / G_r F^a_V`
of a smooth scheme `X` over `ℤ`. -/
@[expose] def diagramF : (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro :=
  chartAlgebrasF (etaleRings X)

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The isomorphism of the diagrams of chart algebras of
`X` given by multiplication. -/
@[expose] def diagramChange : diagram X ≅ diagramF X := chartAlgebrasChange (etaleRings X)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The `q`-crystalline site of `X` built with the
envelope `F`. An object is an index `(U, V, a, r)` with an affine étale map `W → Spec(F^a_V / G_r
F^a_V)`. A map is a map of indices with a compatible map of the schemes `W`. Deviation: the print
defines the site with `B` and says in Theorem I.2.3.5.1 that `F` gives the same ringed site; this is
the definition with `F` in place of `B`. -/
@[expose] def CrisQF : Type 1 := ChartSite.EtaleChart (diagramF X)

/-- The category structure of the site built with `F`. -/
instance instCategoryCrisQF : Category.{0} (CrisQF X) :=
  inferInstanceAs (Category (ChartSite.EtaleChart (diagramF X)))

/-- The site built with `F` is essentially small. -/
instance instEssentiallySmallCrisQF : EssentiallySmall.{0} (CrisQF X) :=
  inferInstanceAs (EssentiallySmall.{0} (ChartSite.EtaleChart (diagramF X)))

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The topology of the site built with `F`: a covering
is a jointly surjective family of maps with the same index. -/
@[expose] def topologyF : GrothendieckTopology (CrisQF X) :=
  ChartSite.EtaleChart.topology (diagramF X)

variable {X} in
/-- The covering sieves of the site built with `F`. -/
theorem mem_topologyF (W : CrisQF X) (s : Sieve W) :
    s ∈ topologyF X W ↔ ∀ x : Spec W.W.left.unop,
      ∃ (W' : (ChartSite.chartScheme (diagramF X) W.index).AffineEtale) (v : W' ⟶ W.W),
        s (ChartSite.EtaleChart.vertical W v) ∧ x ∈ Set.range (Spec.map v.left.unop) := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The structure sheaf `(W → T_i) ↦ Γ(W, 𝒪_W)` of the
site built with `F`, with values in algebras over the Habiro ring. -/
@[expose] def structureAlgebrasF : (CrisQF X)ᵒᵖ ⥤ CommAlgCat.{0} Habiro :=
  ChartSite.EtaleChart.algebraSections (diagramF X)

/-- The structure algebras of the site built with `F` form a sheaf. -/
theorem structureAlgebrasF_isSheaf : Presheaf.IsSheaf (topologyF X) (structureAlgebrasF X) :=
  ChartSite.EtaleChart.algebraSections_isSheaf (diagramF X)

variable {X} in
/-- The index `(U, V, a, r)` of an object of the site built with `F`. -/
@[expose] def CrisQF.idx (W : CrisQF X) : Index (etaleRings X) :=
  ⟨⟨W.index.1.1, OrderDual.ofDual W.index.2⟩, W.index.1.2⟩

variable {X} in
/-- The scalars of the Habiro ring on `Γ(W, 𝒪_W)` come from `ℤ[q]/(a_r) ⟶ F^a_V / G_r F^a_V` and the
structure map of `W`. -/
theorem structureAlgebrasF_algebraMap (W : CrisQF X) (x : Habiro) :
    algebraMap Habiro ((structureAlgebrasF X).obj (op W)) x =
      (Spec.preimage W.W.hom).hom (scalarLevelF W.idx (proj W.idx.chart.r.val x)) := by rfl

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The functor between the sites built with `B` and with
`F` given by the isomorphisms of charts. It sends `(i, W → Spec(B^a_V / G_r))` to `(i, W →
Spec(B^a_V / G_r) ≅ Spec(F^a_V / G_r))`. -/
@[expose] def siteChange : CrisQ X ⥤ CrisQF X := ChartSite.EtaleChart.change (diagramChange X)

/-- The functor between the two sites is an equivalence of categories. -/
instance instIsEquivalenceSiteChange : (siteChange X).IsEquivalence :=
  ChartSite.EtaleChart.instIsEquivalenceChange (diagramChange X)

/-- The functor between the two sites identifies their topologies. -/
instance instIsDenseSubsiteSiteChange :
    (siteChange X).IsDenseSubsite (topology X) (topologyF X) :=
  ChartSite.EtaleChart.instIsDenseSubsiteChange (diagramChange X)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The identification of the structure sheaf of
the site built with `B` with the pullback of the structure sheaf of the site built with `F`. -/
@[expose] def structureChange : structureAlgebras X ≅ (siteChange X).op ⋙ structureAlgebrasF X :=
  ChartSite.EtaleChart.changeSections (diagramChange X)

variable {X} in
/-- The structure map of the image of `W` composed with the isomorphism `Spec(F^a_V / G_r) ≅
Spec(B^a_V / G_r)` given by multiplication is the structure map of `W`. -/
theorem siteChange_hom (W : CrisQ X) :
    ((siteChange X).obj W).W.hom ≫ Spec.map (CommRingCat.ofHom (ringChange W.idx)) = W.W.hom :=
  ChartSite.EtaleChart.change_hom_comp (diagramChange X) W

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause "They identify the ringed sites" for the
isomorphisms `B/G_r ≅ F/G_r` of (I.2.3.5.1). Let `X` be a smooth scheme over `ℤ`. The functor
`siteChange X`, from the `q`-crystalline site built with `B` to the one built with `F`, has the
following properties.

1. It is an equivalence of categories.

2. A sieve is covering if and only if its image is covering.

3. It keeps the index `i = (U, V, a, r)` and the scheme `W`. The structure map of the image,
followed by `Spec` of the isomorphism `B^a_V / G_r ≅ F^a_V / G_r` induced by multiplication, is the
structure map of `W`.

4. It keeps the two components of every map.

5. The isomorphism `structureChange X` of sheaves of algebras over the Habiro ring is the identity
of `Γ(W, 𝒪_W)` for every object `W`. -/
theorem change_ringed_site :
    (siteChange X).IsEquivalence ∧
    (∀ (W : CrisQ X) (s : Sieve W),
      s.functorPushforward (siteChange X) ∈ topologyF X ((siteChange X).obj W) ↔
        s ∈ topology X W) ∧
    (∀ W : CrisQ X, ((siteChange X).obj W).idx = W.idx ∧
      ((siteChange X).obj W).W.left = W.W.left ∧
      ((siteChange X).obj W).W.hom ≫ Spec.map (CommRingCat.ofHom (ringChange W.idx)) = W.W.hom) ∧
    (∀ {W' W : CrisQ X} (g : W' ⟶ W), ((siteChange X).map g).indices = g.indices ∧
      ((siteChange X).map g).pullback = g.pullback) ∧
    ∀ (W : CrisQ X) (x : (structureAlgebras X).obj (op W)),
      ((structureChange X).hom.app (op W)).hom x = x :=
  ⟨inferInstance, fun W s => ChartSite.EtaleChart.change_mem_topology (diagramChange X) W s,
    fun W => ⟨rfl, rfl, siteChange_hom W⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

end Site

end Masullo.Complete.Globalisation

/-! ## The Čech–Alexander complexes and the étale hypersheaves -/

namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.ToricPresentation

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
local notation "upZ" => ComplexShape.up ℤ

section Nerve

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The comparison of the Čech–Alexander objects
of a presentation built with `B` and with `F`. It is the map `envelopeComparison` induced by
multiplication in every degree. -/
@[expose] def cechChange {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T) :
    cech habiroData U ⟶ cech dataF U where
  app a := envelopeComparison (U.blocks a.len)
  naturality _ _ f := envelopeComparison_natural (blockPresentationMap U f.toOrderHom)

/-- In every degree `cechChange` is the comparison of the completed envelopes. -/
theorem cechChange_app {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)
    (a : SimplexCategory) : (cechChange U).app a = envelopeComparison (U.blocks a.len) := by rfl

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. Multiplication commutes with the substitutions
of variables given by a map of algebras and a choice of finite generating sets. -/
theorem cechChange_stageMap {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap habiroData f V W hw ≫ cechChange (stage B W) =
      cechChange (stage A V) ≫ stageMap dataF f V W hw := by
  apply NatTrans.ext
  funext a
  rw [NatTrans.comp_app, NatTrans.comp_app]
  obtain ⟨g, hgJ, hg, he⟩ := substitution_app habiroData (stage A V) (stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) a
  obtain ⟨g', hgJ', hg', he'⟩ := substitution_app dataF (stage A V) (stage B W)
    (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw) a
  obtain rfl : g = g' := sw325_12_pm_ext (hg.trans hg'.symm)
  refine (congrArg (· ≫ (cechChange (stage B W)).app a) he).trans
    (Eq.trans ?_ (congrArg ((cechChange (stage A V)).app a ≫ ·) he'.symm))
  exact envelopeComparison_natural g

/-- The comparison `cechChange` on the diagram of finite generating sets `V` of `A`. -/
@[expose] def stagesChange (A : SmoothZ) : stages habiroData A ⟶ stages dataF A where
  app V := cechChange (stage A V)
  naturality V W i := cechChange_stageMap (𝟙 A) V W (fun _ hx => leOfHom i hx)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The comparison of the cosimplicial algebras
built with `B` and with `F`, after the filtered colimit in `V`, as a natural transformation in the
smooth `ℤ`-algebra `A`. -/
@[expose] def commonChange : commonFunctor habiroData ⟶ commonFunctor dataF where
  app A := colimMap (stagesChange A)
  naturality A B f := by
    apply colimit.hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    have h1 : colimit.ι (stages habiroData A) V ≫ commonMap habiroData f ≫
        colimMap (stagesChange B) = (stageMap habiroData f V W hw ≫ cechChange (stage B W)) ≫
          colimit.ι (stages dataF B) W := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimMap (stagesChange B))
        (ι_commonMap habiroData f V W hw)).trans ((Category.assoc _ _ _).trans
          ((congrArg (stageMap habiroData f V W hw ≫ ·) (ι_colimMap (stagesChange B) W)).trans
            (Category.assoc _ _ _).symm)))
    have h2 : colimit.ι (stages habiroData A) V ≫ colimMap (stagesChange A) ≫
        commonMap dataF f = (cechChange (stage A V) ≫ stageMap dataF f V W hw) ≫
          colimit.ι (stages dataF B) W := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ commonMap dataF f)
        (ι_colimMap (stagesChange A) V)).trans ((Category.assoc _ _ _).trans
          ((congrArg (cechChange (stage A V) ≫ ·) (ι_commonMap dataF f V W hw)).trans
            (Category.assoc _ _ _).symm)))
    exact h1.trans ((congrArg (· ≫ colimit.ι (stages dataF B) W)
      (cechChange_stageMap f V W hw)).trans h2.symm)

/-- On the term of a generating set `V` the map `commonChange` is the comparison `cechChange`. -/
theorem ι_commonChange (A : SmoothZ) (V : generatingSets A.obj) :
    colimit.ι (stages habiroData A) V ≫ commonChange.app A =
      cechChange (stage A V) ≫ colimit.ι (stages dataF A) V :=
  ι_colimMap (stagesChange A) V

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. "multiplication is already an isomorphism on
each chart": the comparison of the cosimplicial algebras is an isomorphism. -/
theorem isIso_commonChange : IsIso commonChange := by
  have h (A : SmoothZ) : IsIso (commonChange.app A) := by
    have h1 (V : generatingSets A.obj) : IsIso ((stagesChange A).app V) := by
      have h2 (a : SimplexCategory) : IsIso ((cechChange (stage A V)).app a) :=
        isIso_envelopeComparison _
      exact NatIso.isIso_of_isIso_app (cechChange (stage A V))
    have h3 : IsIso (stagesChange A) := NatIso.isIso_of_isIso_app _
    exact inferInstanceAs (IsIso (colimMap (stagesChange A)))
  exact NatIso.isIso_of_isIso_app _

end Nerve

section Complexes

/-- Paper: Complete Definition I.1.6.1.1, p. 42, equation (I.1.6.1.3), and §I.2.3.5, p. 68. A
complex of modules over the Habiro ring which computes `C_ℋ(A;E)`, functorial in `A`. For `E =
habiroData` it is `habiroCohomologyComplex`. -/
@[expose] def envelopeCohomologyComplex (E : EnvelopeData) : SmoothZ ⥤ Cx :=
  totalComplexFunctor E ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ cyclotomicCompletionComplex

/-- For the envelope `B` the complex is the one used in §I.2.3. -/
theorem envelopeCohomologyComplex_habiroData :
    envelopeCohomologyComplex habiroData = habiroCohomologyComplex := by rfl

/-- Paper: Complete Definition I.1.6.1.1, p. 42, equation (I.1.6.1.3), and §I.2.3.5, p. 68. The
object `C_ℋ(A;E)` of the derived category of modules over the Habiro ring, for a choice of envelopes
`E` used in every degree. It is the derived completion for the ideals `(a_r)` of the total complex
of the cosimplicial algebra of `E`. We write `C_ℋ(A;B)` for `E = habiroData` and `C_ℋ(A;F)` for `E =
dataF`. -/
@[expose] def envelopeCohomology (E : EnvelopeData) : SmoothZ ⥤ D :=
  derivedTotalFunctor E ⋙ cyclotomicCompletionFunctor

/-- For the envelope `B` the object `C_ℋ(A;B)` is `C_ℋ(A)`. -/
theorem envelopeCohomology_habiroData : envelopeCohomology habiroData = habiroCohomology := by rfl

/-- The object `C_ℋ(A;E)` is the derived completion for the ideals `(a_r)` of the total complex of
`E`. -/
theorem envelopeCohomology_isCyclotomicCompletion (E : EnvelopeData) (A : SmoothZ) :
    IsCyclotomicCompletion (derivedTotal E A) ((envelopeCohomology E).obj A) :=
  isCyclotomicCompletion_obj _

/-- The comparison `commonChange` on total complexes. -/
@[expose] def totalChange : totalComplexFunctor habiroData ⟶ totalComplexFunctor dataF :=
  Functor.whiskerRight commonChange _

/-- The map of complexes computing `C_ℋ(A;B) ⟶ C_ℋ(A;F)` induced by multiplication. -/
@[expose] def cohomologyComplexChange : habiroCohomologyComplex ⟶ envelopeCohomologyComplex dataF :=
  Functor.whiskerRight totalChange
    (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ cyclotomicCompletionComplex)

/-- The comparison `commonChange` on total complexes in the derived category, before completion. -/
@[expose] def derivedTotalChange : derivedTotalFunctor habiroData ⟶ derivedTotalFunctor dataF :=
  Functor.whiskerRight totalChange
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Habiro) ⋙ DerivedCategory.Q)

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The map `C_ℋ(A;B) ⟶ C_ℋ(A;F)` of (I.2.3.5.2) induced
by multiplication, as a natural transformation in the smooth `ℤ`-algebra `A`. It is obtained from
`commonChange` by totalization and derived completion for the ideals `(a_r)`. -/
@[expose] def cohomologyChange : habiroCohomology ⟶ envelopeCohomology dataF :=
  Functor.whiskerRight derivedTotalChange cyclotomicCompletionFunctor

/-- The comparison of total complexes is an isomorphism. -/
theorem isIso_totalChange : IsIso totalChange :=
  haveI := isIso_commonChange
  inferInstanceAs (IsIso (Functor.whiskerRight commonChange _))

/-- The natural transformation `cohomologyComplexChange` is an isomorphism. -/
theorem isIso_cohomologyComplexChange : IsIso cohomologyComplexChange :=
  haveI := isIso_totalChange
  inferInstanceAs (IsIso (Functor.whiskerRight totalChange _))

/-- The natural transformation `cohomologyChange` is an isomorphism. -/
theorem isIso_cohomologyChange : IsIso cohomologyChange :=
  haveI := isIso_totalChange
  haveI : IsIso derivedTotalChange := inferInstanceAs (IsIso (Functor.whiskerRight totalChange _))
  inferInstanceAs (IsIso (Functor.whiskerRight derivedTotalChange _))

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause "For a smooth finitely presented `ℤ`-algebra
`A` the resulting equivalence `C_ℋ(A;B) ≅ C_ℋ(A;F)`", equation (I.2.3.5.2). The map
`cohomologyChange` is an isomorphism in the derived category of modules over the Habiro ring, and
the map of complexes `cohomologyComplexChange` which represents it on the functorial complexes is an
isomorphism. Smooth algebras are finitely presented by definition.

The last two parts say that this is the map induced by multiplication. Before completion it is the
map `derivedTotalChange` on total complexes. On the cosimplicial algebras it is, for each finite
generating set `V` and each degree `a`, the map `envelopeComparison` of the completions of `B^a_V`
and `F^a_V`, which is multiplication by `envelopeComparison_apply`. -/
theorem change_cohomology (A : SmoothZ) :
    IsIso (cohomologyChange.app A) ∧ IsIso (cohomologyComplexChange.app A) ∧
    cyclotomicCompletionUnit.app (derivedTotal habiroData A) ≫ cohomologyChange.app A =
      derivedTotalChange.app A ≫ cyclotomicCompletionUnit.app (derivedTotal dataF A) ∧
    ∀ (V : generatingSets A.obj) (a : SimplexCategory),
      (colimit.ι (stages habiroData A) V).app a ≫ (commonChange.app A).app a =
        envelopeComparison ((stage A V).blocks a.len) ≫ (colimit.ι (stages dataF A) V).app a :=
  ⟨haveI := isIso_cohomologyChange; inferInstance,
    haveI := isIso_cohomologyComplexChange; inferInstance,
    (cyclotomicCompletionUnit.naturality (derivedTotalChange.app A)).symm,
    fun V a => congrArg (fun t => t.app a) (ι_commonChange A V)⟩

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause "is functorial in `A`". For every map
`f : A ⟶ A'` of smooth `ℤ`-algebras the equivalences `C_ℋ(A;B) ≅ C_ℋ(A;F)` and
`C_ℋ(A';B) ≅ C_ℋ(A';F)` induced by multiplication commute with the maps induced by `f`. The same
holds for the complexes which compute them. The maps induced by `f` respect identities and
composition, since `envelopeCohomology` and `envelopeCohomologyComplex` are functors. -/
theorem change_cohomology_natural {A A' : SmoothZ} (f : A ⟶ A') :
    habiroCohomology.map f ≫ cohomologyChange.app A' =
      cohomologyChange.app A ≫ (envelopeCohomology dataF).map f ∧
    habiroCohomologyComplex.map f ≫ cohomologyComplexChange.app A' =
      cohomologyComplexChange.app A ≫ (envelopeCohomologyComplex dataF).map f :=
  ⟨cohomologyChange.naturality f, cohomologyComplexChange.naturality f⟩

end Complexes

open Masullo.ADII.Scholze.GlobalFibre (sheafify)
open Masullo.ADII.Scholze.RelativeSheafBridge (presheafComplex)

section Models

private theorem sw325_12_quasiIso_map {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (h : ∀ n, IsIso (G.map (HomologicalComplex.homologyMap f n))) :
    QuasiIso ((G.mapHomologicalComplex upZ).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := h n
  have e := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor A upZ n).map f) G
  have h1 : IsIso (ShortComplex.homologyMap
      (G.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor A upZ n).map f)) ≫
        ((L.sc n).mapHomologyIso G).hom) := by
    have h2 : IsIso (G.map (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor A upZ n).map f))) := h n
    exact (congrArg IsIso e).mpr (IsIso.comp_isIso' inferInstance h2)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((L.sc n).mapHomologyIso G).hom inferInstance h1

variable {C : Type*} [Category* C]

private def sw325_12_homologyIso (F : C ⥤ Cx) (n : ℤ) :
    ((presheafComplex upZ).obj F).homology n ≅ F ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents (fun U => ((((presheafComplex upZ).obj F).sc n).mapHomologyIso
      ((evaluation C (ModuleCat.{0} Habiro)).obj U)).symm) (fun {U V} g => by
    have h := NatTrans.app_homology ((evaluation C (ModuleCat.{0} Habiro)).map g)
      (((presheafComplex upZ).obj F).sc n)
    refine (congrArg (· ≫ _) h).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

private theorem sw325_12_homologyIso_natural {F F' : C ⥤ Cx} (φ : F ⟶ F') (n : ℤ) :
    HomologicalComplex.homologyMap ((presheafComplex upZ).map φ) n ≫
        (sw325_12_homologyIso F' n).hom =
      (sw325_12_homologyIso F n).hom ≫
        Functor.whiskerRight φ (HomologicalComplex.homologyFunctor _ _ n) := by
  apply NatTrans.ext
  funext U
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ upZ n).map ((presheafComplex upZ).map φ))
    ((evaluation C (ModuleCat.{0} Habiro)).obj U)

end Models

section Hypersheaves

variable (Y : SmSch)

/-- Paper: Complete §I.2.3.1, p. 63. The étale hypersheaf on `X` associated to a diagram of
complexes on the affine étale schemes over `X`, as an object of the derived category of sheaves of
modules over the Habiro ring on the small étale site of `X`. It is the class of the complex of
associated sheaves. Deviation: hypersheaves with values in the derived category are represented by
objects of the derived category of sheaves. The theorem `isIso_hypersheaf_unit` compares this object
with the models of `HyperModel`. -/
@[expose] def hypersheaf : ((Y.obj.AffineEtale)ᵒᵖ ⥤ Cx) ⥤
    DerivedCategory (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} Habiro)) :=
  presheafComplex (ComplexShape.up ℤ) ⋙
    (sheafify Y.obj Habiro).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

variable {Y} in
private theorem sw325_12_isIso_hypersheaf {G G' : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx} (φ : G ⟶ G')
    (h : IsLocalQuasiIso (Scheme.AffineEtale.topology Y.obj) φ) : IsIso ((hypersheaf Y).map φ) := by
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (sw325_12_quasiIso_map (sheafify Y.obj Habiro) _ fun n => ?_)
  have h1 : (Scheme.AffineEtale.topology Y.obj).W
      (HomologicalComplex.homologyMap ((presheafComplex upZ).map φ) n) :=
    (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (sw325_12_homologyIso G n)
      (sw325_12_homologyIso G' n) (sw325_12_homologyIso_natural φ n).symm)).mpr (h n)
  have h2 := ((Scheme.AffineEtale.topology Y.obj).W_iff _).mp h1
  exact Functor.map_isIso (Scheme.AffineEtale.sheafEquiv Y.obj (ModuleCat.{0} Habiro)).functor
    ((presheafToSheaf (Scheme.AffineEtale.topology Y.obj) (ModuleCat.{0} Habiro)).map
      (HomologicalComplex.homologyMap ((presheafComplex upZ).map φ) n))

variable {Y} in
/-- A map which induces isomorphisms on the associated sheaves of cohomology still does so after
composition with an isomorphism of diagrams on the left. -/
theorem isLocalQuasiIso_comp_of_isIso {J : GrothendieckTopology Y.obj.AffineEtale}
    {G G' G'' : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx} (α : G ⟶ G') [IsIso α] {β : G' ⟶ G''}
    (h : IsLocalQuasiIso J β) : IsLocalQuasiIso J (α ≫ β) := fun n => by
  have h1 : IsIso (Functor.whiskerRight α (HomologicalComplex.homologyFunctor
    (ModuleCat.{0} Habiro) upZ n)) := inferInstance
  rw [Functor.whiskerRight_comp]
  exact (MorphismProperty.cancel_left_of_respectsIso J.W _ _).mpr (h n)

/-- Paper: Complete §I.2.3.1, p. 63, with the envelope `F`. The rule `U ↦ C_ℋ(Γ(U, 𝒪_U);F)` on the
affine étale schemes over `X`. For the envelope `B` this is `chartRule`. -/
@[expose] def chartRuleF : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx :=
  Descent.chartRings Y ⋙ envelopeCohomologyComplex dataF

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. The map `C_ℋ(Γ(U, 𝒪_U);B) ⟶ C_ℋ(Γ(U, 𝒪_U);F)` induced
by multiplication, natural in the affine étale scheme `U` over `X`. -/
@[expose] def chartRuleChange : chartRule Y ⟶ chartRuleF Y :=
  Functor.whiskerLeft (Descent.chartRings Y) cohomologyComplexChange

/-- The natural transformation `chartRuleChange Y` is an isomorphism. -/
theorem isIso_chartRuleChange : IsIso (chartRuleChange Y) :=
  haveI := isIso_cohomologyComplexChange
  inferInstanceAs (IsIso (Functor.whiskerLeft (Descent.chartRings Y) cohomologyComplexChange))

variable {Y} in
/-- Paper: Complete §I.2.3.1, p. 63. The map from a diagram of complexes to a model of its
hypersheafification, in the sense of `HyperModel`, induces an isomorphism of the objects
`hypersheaf`. Since the terms of the model are sheaves, the model represents the hypersheaf. -/
theorem isIso_hypersheaf_unit {G : (Y.obj.AffineEtale)ᵒᵖ ⥤ Cx}
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) G) : IsIso ((hypersheaf Y).map M.unit) :=
  sw325_12_isIso_hypersheaf M.unit M.isLocal

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause "induces the corresponding equivalence of étale
hypersheaves". Let `X` be a smooth scheme over `ℤ`. The maps `C_ℋ(Γ(U, 𝒪_U);B) ⟶ C_ℋ(Γ(U, 𝒪_U);F)`
induced by multiplication, for `U` affine and étale over `X`, induce an isomorphism from the étale
hypersheaf associated to `U ↦ C_ℋ(Γ(U, 𝒪_U);B)` to the one associated to `U ↦ C_ℋ(Γ(U, 𝒪_U);F)`. -/
theorem change_hypersheaf : IsIso ((hypersheaf Y).map (chartRuleChange Y)) :=
  haveI := isIso_chartRuleChange Y
  inferInstance

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Clause "induces the corresponding equivalence of étale
hypersheaves", for the models of §I.2.3.1. Let `M` and `N` be models of the étale hypersheaves
associated to the rules for `B` and for `F`. There is a unique isomorphism between the objects which
they represent in the derived category of étale sheaves on `X` which is compatible with the map
`chartRuleChange` induced by multiplication. -/
theorem change_models (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRule Y))
    (N : HyperModel (Scheme.AffineEtale.topology Y.obj) (chartRuleF Y)) :
    ∃! e : (hypersheaf Y).obj M.val ≅ (hypersheaf Y).obj N.val,
      (hypersheaf Y).map M.unit ≫ e.hom =
        (hypersheaf Y).map (chartRuleChange Y) ≫ (hypersheaf Y).map N.unit := by
  have := isIso_hypersheaf_unit M
  have := isIso_hypersheaf_unit N
  have := change_hypersheaf Y
  refine ⟨(asIso ((hypersheaf Y).map M.unit)).symm ≪≫
    asIso ((hypersheaf Y).map (chartRuleChange Y)) ≪≫ asIso ((hypersheaf Y).map N.unit),
    ?_, fun e he => ?_⟩
  · exact IsIso.hom_inv_id_assoc ((hypersheaf Y).map M.unit) _
  · exact Iso.ext ((IsIso.eq_inv_comp ((hypersheaf Y).map M.unit)).mpr he)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. "Hypersheafification gives the assertion on
`X`." A model of the hypersheaf associated to the rule for `B`, for any topology on the affine étale
schemes over `X`, is a model of the hypersheaf associated to the rule for `F`, with the same complex
of sheaves. -/
@[expose] def changeModel {J : GrothendieckTopology Y.obj.AffineEtale}
    (M : HyperModel J (chartRule Y)) : HyperModel J (chartRuleF Y) :=
  haveI := isIso_chartRuleChange Y
  { M with
    unit := inv (chartRuleChange Y) ≫ M.unit
    isLocal := isLocalQuasiIso_comp_of_isIso _ M.isLocal }

/-- The complex of sheaves of `changeModel Y M` is the one of `M`. -/
theorem changeModel_val {J : GrothendieckTopology Y.obj.AffineEtale}
    (M : HyperModel J (chartRule Y)) : (changeModel Y M).val = M.val := by rfl

/-- The map to the model `changeModel Y M` is compatible with the map induced by multiplication. -/
theorem changeModel_unit {J : GrothendieckTopology Y.obj.AffineEtale}
    (M : HyperModel J (chartRule Y)) : chartRuleChange Y ≫ (changeModel Y M).unit = M.unit :=
  haveI := isIso_chartRuleChange Y
  IsIso.hom_inv_id_assoc (chartRuleChange Y) M.unit

end Hypersheaves

/-! ## Non-degenerate instances -/

section Witnesses

local notation "SmZ" => smoothRings.FullSubcategory

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Non-vacuity of `change_ringed_site`: for `X = Spec(ℤ)`
the site built with `F` has, in every degree `a` and precision `r ≥ 1`, an object with nonzero
structure ring. -/
theorem crisQF_specZ_object (a : SimplexCategory) (r : ℕ+) :
    ∃ W : CrisQF CrystallineSite.specZ, W.idx.a = a ∧ W.idx.chart.r = r ∧
      Nontrivial ((structureAlgebrasF CrystallineSite.specZ).obj (op W)) := by
  obtain ⟨W, -, -, h1, h2, h3⟩ := CrystallineSite.specZ_object a r
  exact ⟨(siteChange _).obj W, h1, h2, h3⟩

private theorem sw325_12_isZero_Q {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (L : CochainComplex A ℤ) (h : ∀ n, IsZero (L.homology n)) :
    IsZero (DerivedCategory.Q.obj L) := by
  have h1 : QuasiIso (0 : L ⟶ L) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
  have h2 : IsIso (DerivedCategory.Q.map (0 : L ⟶ L)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h1
  rw [Functor.map_zero] at h2
  exact (IsZero.iff_id_eq_zero _).mpr (isIsoZeroSelfEquiv _ h2)

private theorem sw325_12_isZero_of_restrict {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B')
    (K : CochainComplex (ModuleCat.{0} B') ℕ)
    (h : IsZero (DerivedCategory.Q.obj ((((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat))) :
    IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := by
  have h1 (n : ℕ) : IsZero (K.homology n) := by
    have h2 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) (n : ℤ)).obj
        (DerivedCategory.Q.obj ((((ModuleCat.restrictScalars f).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat))) :=
      Functor.map_isZero _ h
    have h3 := h2.of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) (n : ℤ)).app _).symm
    have h4 := h3.of_iso ((((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K).extendHomologyIso ComplexShape.embeddingUpNat
        (j := n) (j' := (n : ℤ)) rfl).symm
    have h5 : IsZero ((ModuleCat.restrictScalars.{0} f).obj (K.homology n)) :=
      h4.of_iso ((K.sc n).mapHomologyIso (ModuleCat.restrictScalars f)).symm
    have h6 : Subsingleton ((ModuleCat.restrictScalars.{0} f).obj (K.homology n)) :=
      ModuleCat.subsingleton_of_isZero h5
    have h7 : Subsingleton (K.homology n) := h6
    exact ModuleCat.isZero_of_subsingleton _
  refine sw325_12_isZero_Q _ fun n => ?_
  by_cases hn : ∃ m : ℕ, (m : ℤ) = n
  · obtain ⟨m, rfl⟩ := hn
    exact (h1 m).of_iso (K.extendHomologyIso ComplexShape.embeddingUpNat
      (j := m) (j' := (m : ℤ)) rfl)
  · exact (K.extend_exactAt ComplexShape.embeddingUpNat n fun m hm => hn ⟨m, hm⟩).isZero_homology

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Non-vacuity of `change_cohomology`: there is a smooth
`ℤ`-algebra `A` with `C_ℋ(A;F) ≠ 0`. -/
theorem envelopeCohomology_nonzero :
    ∃ A : SmZ, ¬ IsZero ((envelopeCohomology dataF).obj A) := by
  obtain ⟨-, -, A, -, -, -, -, -, -, hA, -⟩ := framedSpecialFibre_witness
  refine ⟨A, fun hz => hA ?_⟩
  have h1 : IsIso (cohomologyChange.app A) := (change_cohomology A).1
  have h2 : IsZero (habiroCohomology.obj A) := hz.of_iso (asIso (cohomologyChange.app A))
  let g : taylorCompletionFunctor.obj (habiroCohomology.obj A) ⟶
    TaylorNatural.restrictedCochains.obj A := TaylorNatural.completedComparison.hom.app A
  have hg : g = 0 := (taylorCompletionUnit_bijective (habiroCohomology.obj A)
    (TaylorNatural.restrictedCochains_complete A)).1 (h2.eq_of_src _ _)
  have h3 : IsIso (0 : taylorCompletionFunctor.obj (habiroCohomology.obj A) ⟶
      TaylorNatural.restrictedCochains.obj A) := hg ▸ (inferInstance : IsIso g)
  have h4 : IsZero (TaylorNatural.restrictedCochains.obj A) :=
    (IsZero.iff_id_eq_zero _).mpr (isIsoZeroEquiv _ _ h3).2
  exact sw325_12_isZero_of_restrict taylor (cochains.obj A) h4

end Witnesses

end Masullo.Complete.Globalisation
