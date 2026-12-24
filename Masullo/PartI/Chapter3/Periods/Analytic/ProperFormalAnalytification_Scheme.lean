module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_GenericFibre

/-!
# Analytification on schemes over K

The construction uses only an affine cover over the field, with no
properness or integral model hypothesis. On a model's algebraic generic
fibre, the chart identifications also identify the glued spaces.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of K)}
  {q : Z ⟶ Spec (CommRingCat.of K)} {s : W ⟶ Spec (CommRingCat.of K)}

local notation "η" => sp (Subring.subtype 𝒪[K])

/-- An affine open with a finite presentation over the field. -/
structure AlgebraicOpen {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  j : Spec (CommRingCat.of A) ⟶ Y
  [opened : AlgebraicGeometry.IsOpenImmersion j]
  base_eq : j ≫ p = sp (algebraMap K A)
  P : Presentation K A

attribute [instance] AlgebraicOpen.ring AlgebraicOpen.alg AlgebraicOpen.opened

/-- An affine cover over the field. -/
structure SchemeCover {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) where
  I : Type
  U : I → AlgebraicOpen p
  cover : ∀ y : Y, ∃ i, y ∈ Set.range (U i).j

/-- The unbounded analytic domain of an affine open. -/
@[expose] def AlgebraicOpen.window (U : AlgebraicOpen p) : Window (p ≫ η) where
  A := U.A
  j := U.j
  base_eq := by rw [← Category.assoc, U.base_eq, sp_comp]
  D := U.P.unbounded

namespace SchemeCover

variable (D : SchemeCover p) (E : SchemeCover q) (G : SchemeCover s)

/-- The analytification atlas of a scheme over K. -/
@[expose] def atlas : Atlas Y where
  I := D.I
  U := fun i => (D.U i).window.patch
  recognize := fun i j => (D.U i).window.recognizes (D.U j).window

/-- The algebraic analytification with its glued structure sheaf. -/
@[expose] def space := D.atlas.space

private theorem local_lift {B : Test} (x : B.space.obj) (a : Spec (CommRingCat.of B.R) ⟶ Y)
    (c : Pair.Hom (base K) B.pair) (ha : a ≫ p ≫ η = sp (c.toRingHom.comp (𝒪[K]).subtype)) :
    ∃ (i : D.I) (C : Test) (u : C.space ⟶ B.space)
      (f : C.space.obj ⟶ (D.U i).window.patch.X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      sp (Test.pull u).toRingHom ≫ a = (D.U i).window.patch.alg f := by
  let v := (B.valuations x).val
  let F := v.supp.ResidueField
  let ρ := algebraMap B.R F
  let b := sp ρ ≫ a
  obtain ⟨i, hi⟩ := D.cover (b (IsLocalRing.closedPoint F))
  have h : Set.range b ⊆ Set.range (D.U i).j := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map b.continuous).mem_open
      (D.U i).j.isOpenEmbedding.isOpen_range hi
  obtain ⟨t, ht⟩ := AlgebraicGeometry.Spec.map_surjective
    (AlgebraicGeometry.IsOpenImmersion.lift (D.U i).j b h)
  have he : b = sp t.hom ≫ (D.U i).j :=
    ((congrArg (fun k => k ≫ (D.U i).j) ht).trans
      (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ h)).symm
  exact ⟨i, (D.U i).window.near x a c ha ρ (ofValuation (residueFieldValuation v))
    (comap_algebraMap_residueField_ofValuation v) t.hom he (fun i => Fin.elim0 i)⟩

theorem covered (f : Y ⟶ Z) (hf : f ≫ q = p) : D.atlas.Covered E.atlas f := by
  intro i x
  let U := (D.U i).window
  obtain ⟨B, u, hu, ⟨y, hy⟩, _⟩ := Local.near U.patch.adic isOpen_univ (Set.mem_univ x)
  obtain ⟨c, hc⟩ := U.base_map u
  obtain ⟨j, C, k, v, hk, ⟨z, hz⟩, e⟩ := E.local_lift y (U.patch.alg u ≫ f) c
    (by rw [Category.assoc, ← Category.assoc f, hf, hc])
  have hz' : (k.hom ≫ u).base z = x := by rw [comp_base_apply, hz, hy]
  have ht : U.patch.Along (E.U j).window.patch f (k.hom ≫ u) v := by
    apply Patch.Along.of_eq
    rw [U.patch.res, Category.assoc]
    exact e
  exact ⟨j, C, k.hom ≫ u, v, (inferInstance : IsOpenImmersion (k.hom ≫ u)), ⟨z, hz'⟩, ht⟩

/-- Analytification of any morphism over K. -/
def map (f : Y ⟶ Z) (hf : f ≫ q = p) : D.space ⟶ E.space := (D.covered E f hf).map

theorem map_over (f : Y ⟶ Z) (hf : f ≫ q = p) : D.atlas.Over E.atlas f (D.map E f hf) :=
  (D.covered E f hf).over

theorem map_id : D.map D (𝟙 Y) (Category.id_comp p) = 𝟙 _ :=
  (D.covered D _ (Category.id_comp p)).map_id

theorem map_comp (f : Y ⟶ Z) (g : Z ⟶ W) (hf : f ≫ q = p) (hg : g ≫ s = q) :
    D.map E f hf ≫ E.map G g hg = D.map G (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  Atlas.Covered.map_comp _ _ _

/-- Independence of the affine cover and its coordinate choices. -/
def changeCover (D' : SchemeCover p) : D.space ≅ D'.space :=
  Atlas.comparison (D.covered D' _ (Category.id_comp p)) (D'.covered D _ (Category.id_comp p))

end SchemeCover

private theorem same_gluing {X T : AdicSpace.{0}} {I : Type} {U : I → PreAdicSpace.{0}}
    (a : ∀ i, U i ⟶ X.obj) (b : ∀ i, U i ⟶ T.obj)
    [∀ i, IsOpenImmersion (a i)] [∀ i, IsOpenImmersion (b i)]
    (ha : ∀ x : X.obj, ∃ i, x ∈ Set.range (a i).base)
    (hb : ∀ x : T.obj, ∃ i, x ∈ Set.range (b i).base)
    (he : ∀ i j (V : PreAdicSpace.{0}), isAdic V → ∀ (f : V ⟶ U i) (g : V ⟶ U j),
      f ≫ a i = g ≫ a j ↔ f ≫ b i = g ≫ b j) :
    ∃ e : X ≅ T, ∀ i, a i ≫ e.hom.hom = b i := by
  obtain ⟨u, hu⟩ := Local.glue X.property a b ha fun i j V h f g => (he i j V h f g).mp
  obtain ⟨v, hv⟩ := Local.glue T.property b a hb fun i j V h f g => (he i j V h f g).mpr
  refine ⟨⟨ObjectProperty.homMk u, ObjectProperty.homMk v, ?_, ?_⟩, hu⟩
  · apply ObjectProperty.hom_ext
    change u ≫ v = 𝟙 _
    apply hom_ext_of_jointly_surjective X.property.isSheafy a ha
    intro i
    rw [← Category.assoc, hu, hv, Category.comp_id]
  · apply ObjectProperty.hom_ext
    change v ≫ u = 𝟙 _
    apply hom_ext_of_jointly_surjective T.property.isSheafy b hb
    intro i
    rw [← Category.assoc, hv, hu, Category.comp_id]

namespace ModelCover

variable {t : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover t)

/-- The ordinary algebraic affine cover of the actual scheme over K. -/
@[expose] def genericCover : SchemeCover (pullback.snd t η) where
  I := D.I
  U i := {
    A := (D.U i).A
    j := (D.U i).fibreOpen
    base_eq := (D.U i).fibreOpen_snd
    P := (D.U i).P }
  cover := D.generic_cover

private theorem forget (i : D.I) {B : Test} (f : B.space.obj ⟶ (D.U i).P.affine.obj) :
    (D.genericCover.atlas.U i).alg f ≫ pullback.fst t η = ((D.atlas .algebraic).U i).alg f := by
  let u : B.space ⟶ (D.U i).P.affine := ObjectProperty.homMk f
  change (sp ((D.U i).P.functions u) ≫ (D.U i).fibreOpen) ≫ pullback.fst t η =
    sp ((D.U i).P.functions u) ≫ (D.U i).generic
  rw [Category.assoc, ModelOpen.fibreOpen_fst]

private theorem same_overlap (i j : D.I) (V : PreAdicSpace.{0}) (hV : isAdic V)
    (f : V ⟶ (D.U i).P.affine.obj) (g : V ⟶ (D.U j).P.affine.obj) :
    f ≫ D.genericCover.atlas.incl i = g ≫ D.genericCover.atlas.incl j ↔
      f ≫ (D.atlas .algebraic).incl i = g ≫ (D.atlas .algebraic).incl j := by
  have := field_localization (D.U i).π (D.U i).hπ
  have : AlgebraicGeometry.IsOpenImmersion η :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (D.U i).π
  constructor
  · intro h
    apply (D.atlas .algebraic).eq_of_match hV
    intro x
    obtain ⟨B, u, hu, hx, he⟩ := D.genericCover.atlas.match_of_eq hV h x
    rw [Category.comp_id] at he
    refine ⟨B, u, hu, hx, ?_⟩
    exact (Category.comp_id _).trans ((D.forget i _).symm.trans
      ((congrArg (fun k => k ≫ pullback.fst t η) he).trans (D.forget j _)))
  · intro h
    apply D.genericCover.atlas.eq_of_match hV
    intro x
    obtain ⟨B, u, hu, hx, he⟩ := (D.atlas .algebraic).match_of_eq hV h x
    rw [Category.comp_id] at he
    refine ⟨B, u, hu, hx, (Category.comp_id _).trans ?_⟩
    exact (cancel_mono (pullback.fst t η)).mp
      ((D.forget i _).trans (he.trans (D.forget j _).symm))

private theorem identify :
    ∃ e : D.genericCover.space ≅ D.analytification, ∀ i : D.I,
      D.genericCover.atlas.incl i ≫ e.hom.hom = (D.atlas .algebraic).incl i :=
  @same_gluing D.genericCover.space D.analytification D.I (fun i => (D.U i).P.affine.obj)
    D.genericCover.atlas.incl (D.atlas .algebraic).incl D.genericCover.atlas.incl_open
    (D.atlas .algebraic).incl_open
    D.genericCover.atlas.cover (D.atlas .algebraic).cover D.same_overlap

/-- The space on the algebraic side is obtained by the model-independent
construction on the generic fibre. This identification needs no properness. -/
def genericIso : D.genericCover.space ≅ D.analytification := D.identify.choose

theorem genericIso_chart (i : D.I) :
    D.genericCover.atlas.incl i ≫ D.genericIso.hom.hom = (D.atlas .algebraic).incl i :=
  D.identify.choose_spec i

theorem genericIso_over : D.genericCover.atlas.Over (D.atlas .algebraic)
    (pullback.fst t η) D.genericIso.hom := by
  intro i j T ht a b e
  have e' : a ≫ (D.atlas .algebraic).incl i = b ≫ (D.atlas .algebraic).incl j :=
    (congrArg (fun k => a ≫ k) (D.genericIso_chart i).symm).trans e
  intro x
  obtain ⟨B, u, hu, hx, he⟩ := (D.atlas .algebraic).match_of_eq ht e' x
  exact ⟨B, u, hu, hx, (D.forget i _).trans ((Category.comp_id _).symm.trans he)⟩

end ModelCover

end Masullo.Foundations.PrismaticSite.Analytification
