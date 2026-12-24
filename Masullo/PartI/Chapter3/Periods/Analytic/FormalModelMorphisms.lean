module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Limits
import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms_Imports

/-!
# Formal generic fibres and pro-étale change of base

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS §§5.2, 9.
A test in a bounded chart already extends over its plus ring. This supplies
the centre needed for formal morphisms even for a nonproper target.

For pro-étale base change we check continuity on generating families.
We use filtered colimits in the opposite category at the limit cuts of a
tower, and finite sets of simultaneous lifts to check joint surjectivity.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Analytification AnalyticSite AnalyticEtale ProEtale

section Formal

open PreAdicSpace Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} {r : W ⟶ Spec (CommRingCat.of 𝒪[K])}

section

local notation "σ" => Analytification.sp

private theorem valuationChart (E : ModelCover q) {F : Type} [Field F]
    (V : ValuationSubring F) (l : Spec (CommRingCat.of V) ⟶ Z) :
    ∃ (i : E.I) (t : (E.U i).R →+* F),
      σ t ≫ (E.U i).j = σ (algebraMap V F) ≫ l ∧ ∀ x, t x ∈ V := by
  obtain ⟨i, hi⟩ := E.cover (l (IsLocalRing.closedPoint V))
  let j := (E.U i).j
  have hs : Set.range l ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map l.continuous).mem_open
      j.isOpenEmbedding.isOpenMap.isOpen_range hi
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Spec.map_surjective
    (AlgebraicGeometry.IsOpenImmersion.lift j l hs)
  refine ⟨i, (algebraMap V F).comp a.hom, ?_, fun x => (a.hom x).property⟩
  rw [sp_comp, Category.assoc, show σ a.hom = _ from ha,
    AlgebraicGeometry.IsOpenImmersion.lift_fac]

private theorem chartBound (U : ModelOpen q) {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    (g : Spec (CommRingCat.of F) ⟶ Z) (k : K →+* F)
    (hg : g ≫ q = σ (k.comp (𝒪[K]).subtype)) (t : U.R →+* F)
    (e : σ t ≫ U.j = g) (ht : ∀ x, t x ∈ w.valuationSubring) :
    ∃ φ : U.A →+* F, g = σ φ ≫ U.generic ∧
      ∀ i, (ofValuation w).toValuativeRel.vle (φ ((U.domain .formal).z i)) 1 := by
  rw [← e, Category.assoc, U.base_eq, ← sp_comp] at hg
  have hu : IsUnit (t (algebraMap 𝒪[K] U.R U.π)) := by
    have h := DFunLike.congr_fun (sp_inj hg) U.π
    exact h.symm ▸ U.hπ.isUnit.map k
  let φ : U.A →+* F := IsLocalization.Away.lift (algebraMap 𝒪[K] U.R U.π) hu
  have hφ : φ.comp (algebraMap U.R U.A) = t :=
    RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  refine ⟨φ, ?_, ?_⟩
  · rw [ModelOpen.generic, ← Category.assoc, ← sp_comp, hφ, e]
  change ∀ i : Fin U.P.d, (ofValuation w).toValuativeRel.vle (φ (U.P.coord 0 i)) 1
  intro i
  have hz : U.P.coord 0 i = algebraMap U.R U.A (U.M.q (MvPolynomial.X i)) := by
    rw [U.M.gen]
    change algebraMap K U.A (U.P.π ^ 0) * _ = _
    rw [pow_zero, map_one, one_mul]
  rw [hz, ← RingHom.comp_apply, hφ, vle_ofValuation, map_one]
  exact ht _

private theorem boundedLift (E : ModelCover q) {B : Test} (x : B.space.obj)
    (a : Spec (CommRingCat.of B.R) ⟶ Z) (c : Pair.Hom (base K) B.pair)
    (ha : a ≫ q = σ (c.toRingHom.comp (𝒪[K]).subtype))
    (b : Spec (CommRingCat.of B.pair.plus) ⟶ Z) (hb : σ B.pair.plus.subtype ≫ b = a) :
    ∃ (i : E.I) (C : Test) (u : C.space ⟶ B.space)
      (f : C.space.obj ⟶ ((E.U i).window .formal).patch.X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      σ (Test.pull u).toRingHom ≫ a = ((E.U i).window .formal).patch.alg f := by
  let v := (B.valuations x).val
  let w := residueFieldValuation v
  let ρ := algebraMap B.R v.supp.ResidueField
  have hw : comap ρ (ofValuation w) = v := comap_algebraMap_residueField_ofValuation v
  have hρ (t : B.pair.plus) : ρ t ∈ w.valuationSubring := by
    have h : v.toValuativeRel.vle t 1 :=
      ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ t.property
    rw [← hw, comap_vle, map_one, vle_ofValuation, map_one] at h
    exact h
  let l := (ρ.comp B.pair.plus.subtype).codRestrict w.valuationSubring hρ
  obtain ⟨i, t, he, ht⟩ := valuationChart E w.valuationSubring (σ l ≫ b)
  rw [← Category.assoc, ← sp_comp] at he
  change _ = σ (ρ.comp B.pair.plus.subtype) ≫ b at he
  rw [sp_comp, Category.assoc, hb] at he
  have hg : (σ ρ ≫ a) ≫ q = σ ((ρ.comp c.toRingHom).comp (𝒪[K]).subtype) := by
    rw [Category.assoc, ha, RingHom.comp_assoc, ← sp_comp]
  obtain ⟨φ, e, hφ⟩ := chartBound (E.U i) w _ _ hg t he ht
  exact ⟨i, ((E.U i).window .formal).near x a c ha ρ (ofValuation w) hw φ e hφ⟩

end

variable (D : ModelCover p) (E : ModelCover q) (G : ModelCover r)

/-- Bounded source charts give integral centres in the target by composition. -/
theorem formalCovered (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (D.atlas .formal).Covered (E.atlas .formal) f := by
  intro i x
  let U := (D.U i).window .formal
  obtain ⟨B, u, hu, ⟨y, hy⟩, _⟩ := Local.near U.patch.adic isOpen_univ (Set.mem_univ x)
  obtain ⟨c, hc⟩ := U.base_map u
  obtain ⟨j, C, k, v, hk, ⟨z, hz⟩, e⟩ := boundedLift E y (U.patch.alg u ≫ f) c
    (by rw [Category.assoc, hf, hc]) (Specialization.integral (D.U i) u ≫ f)
    (by rw [← Category.assoc, Specialization.integral_generic])
  have hz' : (k.hom ≫ u).base z = x := by rw [comp_base_apply, hz, hy]
  refine ⟨j, C, k.hom ≫ u, v, (inferInstance : IsOpenImmersion (k.hom ≫ u)), ⟨z, hz'⟩, ?_⟩
  apply Patch.Along.of_eq
  change U.patch.alg (k.hom ≫ u) ≫ f = _
  rw [U.patch.res, Category.assoc]
  exact e

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. The morphism on glued
formal generic fibres associated to any map of the given integral models. -/
@[expose] def formalMap (f : Y ⟶ Z) (hf : f ≫ q = p) : D.rigid ⟶ E.rigid :=
  (formalCovered D E f hf).map

section

private theorem formalMap_congr {f g : Y ⟶ Z} {hf : f ≫ q = p} {hg : g ≫ q = p} (e : f = g) :
    formalMap D E f hf = formalMap D E g hg := by
  subst g
  rfl

end

theorem formalMap_id : formalMap D D (𝟙 Y) (Category.id_comp p) = 𝟙 D.rigid :=
  (formalCovered D D _ (Category.id_comp p)).map_id

theorem formalMap_comp (f : Y ⟶ Z) (g : Z ⟶ W) (hf : f ≫ q = p) (hg : g ≫ r = q) :
    formalMap D E f hf ≫ formalMap E G g hg =
      formalMap D G (f ≫ g) (by rw [Category.assoc, hg, hf]) :=
  Atlas.Covered.map_comp _ _ _

/-- Both maps use the same atlas construction. The coverage proofs are irrelevant. -/
theorem formalMap_eq_map [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalMap D E f hf = D.map E .formal f hf := by
  rfl

end Formal

section SmoothAffine

open AlgebraicGeometry (Spec)
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Raw" A:max =>
  𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : SmoothZ))
local notation "baseOf" A:max => Analytification.sp (algebraMap 𝒪[c.C] (Raw A))

/-- A single affine chart over the valuation ring, completed at p by the formal atlas. -/
def smoothModel (A : SmoothZ) : ModelCover (baseOf A) := by
  have : Algebra.Smooth ℤ A.obj := A.property
  have hp : Huber.IsPseudoUniformizer ((p.val : 𝒪[c.C]) : c.C) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo c
  exact ModelCover.ofAffineCover _ (p.val : 𝒪[c.C]) hp
    (fun _ : Unit => CommRingCat.of (Raw A)) (fun _ => 𝟙 _)
    (fun _ => Category.id_comp _) (fun x => ⟨(), x, rfl⟩)

variable {A B D : SmoothZ}

/-- The map of integral models before completion. -/
@[expose] def smoothModelMap (u : A ⟶ B) :
    Spec (CommRingCat.of (Raw B)) ⟶ Spec (CommRingCat.of (Raw A)) :=
  Analytification.sp ((qScalarExtension (.period c)).map u).hom.toRingHom

theorem smoothModelMap_over (u : A ⟶ B) :
    smoothModelMap c u ≫ baseOf A = baseOf B := by
  erw [smoothModelMap, ← sp_comp]
  exact congrArg Analytification.sp
    (RingHom.ext fun t => ((qScalarExtension (.period c)).map u).hom.commutes t)

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. Contravariance on all
smooth integral algebras, with the same formal generic fibres as for proper models. -/
@[expose] def smoothFormalMap (u : A ⟶ B) :
    (smoothModel c B).rigid ⟶ (smoothModel c A).rigid :=
  formalMap _ _ (smoothModelMap c u) (smoothModelMap_over c u)

theorem smoothFormalMap_id (A : SmoothZ) :
    smoothFormalMap c (𝟙 A) = 𝟙 (smoothModel c A).rigid := by
  have hid : smoothModelMap c (𝟙 A) = 𝟙 _ := by
    erw [smoothModelMap, CategoryTheory.Functor.map_id]
    exact AlgebraicGeometry.Spec.map_id _
  unfold smoothFormalMap
  exact (formalMap_congr _ _ (hg := Category.id_comp _) hid).trans (formalMap_id _)

theorem smoothFormalMap_comp (u : A ⟶ B) (v : B ⟶ D) :
    smoothFormalMap c (u ≫ v) = smoothFormalMap c v ≫ smoothFormalMap c u := by
  have hc : smoothModelMap c (u ≫ v) = smoothModelMap c v ≫ smoothModelMap c u := by
    erw [smoothModelMap, Functor.map_comp, smoothModelMap, smoothModelMap, ← sp_comp]
    rfl
  unfold smoothFormalMap
  rw [formalMap_comp]
  exact formalMap_congr _ _ hc

/-- The contravariant formal generic fibre functor on smooth ℤ-algebras. -/
@[expose] def smoothFormalFunctor : SmoothZᵒᵖ ⥤ AdicSpace.{0} where
  obj A := (smoothModel c A.unop).rigid
  map u := smoothFormalMap c u.unop
  map_id A := smoothFormalMap_id c A.unop
  map_comp u v := smoothFormalMap_comp c v.unop u.unop

/-- For a proper affine target the smooth algebra action is the original formal map. -/
theorem smoothFormalMap_eq_map [AlgebraicGeometry.IsProper (baseOf A)] (u : A ⟶ B) :
    smoothFormalMap c u = (smoothModel c B).map (smoothModel c A) .formal
      (smoothModelMap c u) (smoothModelMap_over c u) :=
  formalMap_eq_map _ _ _ _

end SmoothAffine

section FormalNaturality

open PreAdicSpace Specialization
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

section

open AlgebraicGeometry

/-- The separated equalizer contains the image of Spec of the test ring,
which is dense in Spec of its plus ring even for nonreduced tests. -/
private theorem plusPoints {B : Test} [IsSeparated q]
    {a b : Spec (CommRingCat.of B.pair.plus) ⟶ Z}
    (h : Analytification.sp B.pair.plus.subtype ≫ a =
      Analytification.sp B.pair.plus.subtype ≫ b)
    (x : PrimeSpectrum B.pair.plus) : a x = b x := by
  let ι := Analytification.sp B.pair.plus.subtype
  have base_eq : a ≫ q = b ≫ q := by
    obtain ⟨u, hu⟩ := Spec.map_surjective (a ≫ q)
    obtain ⟨v, hv⟩ := Spec.map_surjective (b ≫ q)
    have e := congrArg (fun t => t ≫ q) h
    rw [Category.assoc, Category.assoc, ← hu, ← hv] at e
    rw [← hu, ← hv]
    change ι ≫ Analytification.sp u.hom = ι ≫ Analytification.sp v.hom at e
    unfold ι at e
    rw [← sp_comp, ← sp_comp] at e
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun t =>
      Subtype.ext (DFunLike.congr_fun (sp_inj e) t)))
  have : IsDominant ι := by
    rw [isDominant_iff]
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical B.pair.plus.subtype).mpr
    intro t ht
    rw [show t = 0 from Subtype.ext ht]
    exact zero_mem _
  let A := Over.mk (a ≫ q)
  let D := Over.mk q
  let f : A ⟶ D := Over.homMk a
  let g : A ⟶ D := Over.homMk b base_eq.symm
  let j : Over.mk (ι ≫ a ≫ q) ⟶ A := Over.homMk ι
  have : IsSeparated D.hom := ‹IsSeparated q›
  have : IsDominant (equalizer.ι f g).left := by
    have he : j ≫ f = j ≫ g := by ext1; exact h
    apply +allowSynthFailures IsDominant.of_comp (equalizer.lift j he).left
    rwa [← Over.comp_left, equalizer.lift_ι]
  have hs := surjective_of_isDominant_of_isClosed_range (equalizer.ι f g).left
    (Scheme.Hom.isClosedEmbedding _).isClosed_range
  obtain ⟨y, rfl⟩ := hs.1 x
  exact congrArg (fun m : equalizer f g ⟶ D => m.left y) (equalizer.condition f g)

end

variable (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]

local notation "ball" U:max => Window.patch (ModelOpen.window U Side.formal)

/-- Specialization commutes with a model morphism, including affine targets. -/
theorem formalMap_specialization (f : Y ⟶ Z) (hf : f ≫ q = p) (x : D.rigid.obj) :
    specialMapOf f hf (specialization D x) =
      specialization E ((formalMap D E f hf).hom.base x) := by
  apply Subtype.ext
  change f (point D x) = point E ((formalMap D E f hf).hom.base x)
  obtain ⟨i, t, rfl⟩ := (D.atlas .formal).cover x
  obtain ⟨j, B, a, b, _, ⟨y, rfl⟩, h⟩ := formalCovered D E f hf i t
  obtain ⟨C, u, _, ⟨z, rfl⟩, e⟩ := h y
  let v : C.space.obj ⟶ (ball (D.U i)).X := u ≫ a
  let w : C.space.obj ⟶ (ball (E.U j)).X := u ≫ b
  have he : (v ≫ inclusion D i) ≫ (formalMap D E f hf).hom = w ≫ inclusion E j := by
    have eq := (formalCovered D E f hf).over.restrict (i := i) (j := j) B.space.property h
    exact (Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) eq).trans (Category.assoc _ _ _).symm))
  change f (point D ((v ≫ inclusion D i).base z)) =
    point E (((v ≫ inclusion D i) ≫ (formalMap D E f hf).hom).base z)
  rw [he, point_chart D i v z, point_chart E j w z]
  apply plusPoints (q := q) (a := integral (D.U i) v ≫ f)
    (b := integral (E.U j) w) (B := C)
  rw [← Category.assoc, integral_generic, integral_generic]
  exact e

/-- The specialization square on analytic charts for separated models. -/
def formalMap_spChange (f : Y ⟶ Z) (hf : f ≫ q = p) :
    sp E ⋙ baseChange (formalMap D E f hf) (rigid_analytic D) ≅
      formalOpenMap f hf ⋙ sp D :=
  NatIso.ofComponents (fun U =>
    openChangeIso (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
      (specialization E) (specialization D) (specialMapOf f hf)
      (formalMap_specialization D E f hf) U.down)
    (fun _ => openUnique (rigid_analytic D) (specialization D) _ _)

/-- The square of formal Zariski and pro-étale site functors for separated models. -/
def formalMap_νChange (f : Y ⟶ Z) (hf : f ≫ q = p) :
    ν_formal E ⋙ proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) ≅
      formalOpenMap f hf ⋙ ν_formal D :=
  Functor.isoWhiskerLeft (sp E)
    (νChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)) ≪≫
      Functor.isoWhiskerRight (formalMap_spChange D E f hf) (ν_X _ (rigid_analytic D))

end FormalNaturality

section Filtered

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (G : Ind C ⥤ B)

/-- It suffices to preserve the small filtered presentations by constants. -/
private def OnPresentations : Prop :=
  ∀ (I : Type) [SmallCategory I] [IsFiltered I] (F : I ⥤ C),
    PreservesColimit (F ⋙ Ind.yoneda) G

private theorem constants_ext (hG : OnPresentations G) {X : Ind C} {T : B}
    {f g : G.obj X ⟶ T}
    (h : ∀ {A : C} (a : Ind.yoneda.obj A ⟶ X), G.map a ≫ f = G.map a ≫ g) : f = g := by
  let U := X.presentation.F
  let c := (colimit.cocone (U ⋙ Ind.yoneda)).extend X.colimitPresentationCompYoneda.hom
  have hc : IsColimit c := (colimit.isColimit _).extendIso _
  have := hG _ U
  exact (isColimitOfPreserves G hc).hom_ext fun i => h (c.ι.app i)

variable {I : Type} [SmallCategory I] [IsFiltered I] {F : I ⥤ Ind C} {c : Cocone F}
    (s : Cocone (F ⋙ G))

private theorem agree {A : C} {i j : I} (a : Ind.yoneda.obj A ⟶ F.obj i)
    (b : Ind.yoneda.obj A ⟶ F.obj j) (e : a ≫ c.ι.app i = b ≫ c.ι.app j)
    (hc : IsColimit c) :
    G.map a ≫ s.ι.app i = G.map b ≫ s.ι.app j := by
  obtain ⟨k, r, t, ht⟩ := Rooted.eventually hc a b e
  rw [← s.w r, ← s.w t, Functor.comp_map, Functor.comp_map, ← Category.assoc,
    ← Category.assoc, ← G.map_comp, ← G.map_comp, ht]

private def descAt {A : C} (a : Ind.yoneda.obj A ⟶ c.pt) (hc : IsColimit c) :
    G.obj (Ind.yoneda.obj A) ⟶ s.pt :=
  G.map (Tower.factor hc a).choose_spec.choose ≫ s.ι.app (Tower.factor hc a).choose

private theorem descAt_eq {A : C} (a : Ind.yoneda.obj A ⟶ c.pt)
    {i : I} (b : Ind.yoneda.obj A ⟶ F.obj i) (hb : b ≫ c.ι.app i = a) (hc : IsColimit c) :
    descAt G s a hc = G.map b ≫ s.ι.app i :=
  agree G s _ b ((Tower.factor hc a).choose_spec.choose_spec.trans hb.symm) hc

private theorem descAt_comp {A D : C} (d : Ind.yoneda.obj A ⟶ Ind.yoneda.obj D)
    (a : Ind.yoneda.obj D ⟶ c.pt) (hc : IsColimit c) :
    G.map d ≫ descAt G s a hc = descAt G s (d ≫ a) hc := by
  obtain ⟨i, b, hb⟩ := Tower.factor hc a
  rw [descAt_eq G s a b hb hc, descAt_eq G s _ (d ≫ b) (by rw [Category.assoc, hb]) hc,
    G.map_comp, Category.assoc]

private theorem extendDesc (hG : OnPresentations G) (hc : IsColimit c) :
    ∃ f : G.obj c.pt ⟶ s.pt, ∀ {A : C} (a : Ind.yoneda.obj A ⟶ c.pt),
      G.map a ≫ f = descAt G s a hc := by
  let U := c.pt.presentation.F
  let d := (colimit.cocone (U ⋙ Ind.yoneda)).extend c.pt.colimitPresentationCompYoneda.hom
  have hd : IsColimit d := (colimit.isColimit _).extendIso _
  have := hG _ U
  let t : Cocone ((U ⋙ Ind.yoneda) ⋙ G) :=
    { pt := s.pt
      ι := { app := fun i => descAt G s (d.ι.app i) hc
             naturality := by
               intro i j r
               erw [Functor.const_obj_map, Category.comp_id, Functor.comp_map,
                 descAt_comp, d.w r] } }
  let l := isColimitOfPreserves G hd
  refine ⟨l.desc t, ?_⟩
  intro A a
  obtain ⟨i, b, rfl⟩ := Tower.factor hd a
  rw [G.map_comp, Category.assoc, ← descAt_comp]
  exact congrArg (G.map b ≫ ·) (l.fac t i)

/-- Descend the cocone along each map from a constant. Factorization through
a stage gives a candidate, and eventual equality makes it independent of
that stage. Constants also detect equality after applying the functor. -/
private theorem filteredPreservation (hG : OnPresentations G) :
    PreservesColimitsOfShape I G where
  preservesColimit {F} := by
    constructor
    intro c hc
    have existsDesc (s : Cocone (F ⋙ G)) :
        ∃ f : G.obj c.pt ⟶ s.pt, ∀ i, G.map (c.ι.app i) ≫ f = s.ι.app i := by
      obtain ⟨f, hf⟩ := extendDesc G s hG hc
      refine ⟨f, fun i => constants_ext G hG ?_⟩
      intro A a
      rw [← Category.assoc, ← G.map_comp, hf, descAt_eq G s _ a rfl hc]
    refine ⟨{ desc := fun s => (existsDesc s).choose
              fac := fun s i => (existsDesc s).choose_spec i
              uniq := ?_ }⟩
    intro s m hm
    apply constants_ext G hG
    intro A a
    obtain ⟨i, b, rfl⟩ := Tower.factor hc a
    change ∀ i, G.map (c.ι.app i) ≫ m = s.ι.app i at hm
    rw [Functor.map_comp, Category.assoc, Category.assoc, hm, (existsDesc s).choose_spec]

end Filtered

section Towers

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)

local notation "dual" => Functor.unop (Pro.map F : (Ind Cᵒᵖ)ᵒᵖ ⥤ (Ind Bᵒᵖ)ᵒᵖ)

private theorem mappedPresentations : OnPresentations dual := by
  intro I _ _ U
  let L : (Ind Cᵒᵖ)ᵒᵖ ⥤ (Ind Bᵒᵖ)ᵒᵖ := Pro.map F
  have : PreservesLimit (U ⋙ Ind.yoneda).op L :=
    preservesLimit_of_preserves_limit_cone (colimit.isColimit _).op
      (Pro.isLimitOfPresentation (F ⋙ constPro B) (U := U) (colimit.isColimit _))
  exact preservesColimit_unop _ L

variable [HasFiniteLimits B]

private theorem mapBlock {P : MorphismProperty (Ind Cᵒᵖ)} {Q : MorphismProperty (Ind Bᵒᵖ)}
    (h : P ≤ Q.inverseImage dual)
    {X Y : Ind Cᵒᵖ} {f : X ⟶ Y} (hf : P.transfiniteCompositions.{0} f) :
    Tower.blocks Q ((dual).map f) := by
  obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ _).mp hf
  have : PreservesColimitsOfShape J dual := filteredPreservation _ (mappedPresentations F)
  have : PreservesWellOrderContinuousOfShape J dual :=
    { preservesColimitsOfShape := fun j hj => by
        have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
        exact filteredPreservation _ (mappedPresentations F) }
  exact Tower.block (t.ofLE h).map

private theorem mapBlocks {P : MorphismProperty (Ind Cᵒᵖ)} {Q : MorphismProperty (Ind Bᵒᵖ)}
    (h : P ≤ Q.inverseImage dual) {X Y : Ind Cᵒᵖ} {f : X ⟶ Y} (hf : Tower.blocks P f) :
    Tower.blocks Q ((dual).map f) := by
  change (P.transfiniteCompositions.{0}).multiplicativeClosure f at hf
  induction hf with
  | of f hf => exact mapBlock F h hf
  | id =>
    rw [(dual).map_id]
    exact (Tower.blocks Q).id_mem _
  | comp_of f g _ hg ih =>
    rw [(dual).map_comp]
    exact (Tower.blocks Q).comp_mem _ _ ih (mapBlock F h hg)

end Towers

section AnalyticTowers

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h

/-- Base change preserves continuous well-ordered towers of relative finite
étale surjections, including the colimit at each limit cut on the ind side. -/
theorem finiteEtaleTower_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : Pro (AnalyticEtale X)} {a : U ⟶ V}
    (ha : FiniteEtaleTower (S hX) a) :
    FiniteEtaleTower (T hY) ((Pro.map (baseChange m hY)).map a) :=
  letI := AnalyticEtale.finiteLimits hY
  mapBlocks (baseChange m hY) (P := Tower.step (S hX).transition.op)
    (Q := Tower.step (T hY).transition.op)
    (fun {_ _} d hd => relativeTransition_change m hX hY (a := d.op) hd) (f := a.unop) ha

/-- Preservation of the relative pro-étale predicate on arbitrary pro-objects. -/
theorem isProEtale_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : Pro (AnalyticEtale X)} {a : U ⟶ V}
    (ha : IsProEtale (S hX) a) :
    IsProEtale (T hY) ((Pro.map (baseChange m hY)).map a) := by
  obtain ⟨W, t, e, ht, he, rfl⟩ := (isProEtale_iff _ a).mp ha
  exact (isProEtale_iff _ _).mpr ⟨_, _, _, finiteEtaleTower_change m hX hY ht,
    relativeEtale_change m hX hY he, (Functor.map_comp _ t e).symm⟩

end AnalyticTowers

section Mapped

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (F : C ⥤ B) {I : Type} [SmallCategory I] [IsCofiltered I] {X Y : Pro C}
    (A : Stages X I)

/-- The projections on a presentation after changing each of its stages. -/
@[expose] def mappedStages : Stages ((Pro.map F).obj X) I where
  F := A.F ⋙ F
  π := ((Cone.postcompose (Functor.whiskerLeft A.F (Pro.mapConst F).hom)).obj
    ((Pro.map F).mapCone (Cone.mk X A.π))).π
  lim := by
    let c : Cone (A.F ⋙ constPro C) := Cone.mk X A.π
    let t : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
    have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ A.lim
    refine (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft A.F (Pro.mapConst F))
      ((Pro.map F).mapCone c)).symm ?_
    exact Functor.Initial.isLimitWhiskerEquiv (unopUnop I) _
      (Pro.isLimitOfPresentation (F ⋙ constPro B) ht)

variable {A} {D : Stages Y I} {a : A.F ⟶ D.F} {f : X ⟶ Y}

/-- A level description of an arrow induces one for its image. -/
theorem mappedRepresents (ha : A.Represents D f a) :
    (mappedStages F A).Represents (mappedStages F D) ((Pro.map F).map f)
      (Functor.whiskerRight a F) := by
  intro i
  let e := (Pro.mapConst F).hom
  change (Pro.map F).map f ≫ (Pro.map F).map (D.π.app i) ≫ e.app _ =
    ((Pro.map F).map (A.π.app i) ≫ e.app _) ≫ (constPro B).map (F.map (a.app i))
  rw [← Category.assoc, ← Functor.map_comp, ha i, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg ((Pro.map F).map (A.π.app i) ≫ ·) (e.naturality (a.app i))

end Mapped

section PointComparison

variable {C : Type 1} [Category.{0} C] (S : Data C)
    {X Y : Pro C} {I : Type} [SmallCategory I] [IsCofiltered I]

local notation "H" => (Pro.space S.space ⋙ forget TopCat)

private def evalPoint {U : C} (a : X ⟶ (constPro C).obj U) :
    (H).obj X ⟶ (ProEtale.points S).obj U :=
  (H).map a ≫ (Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)).hom.app U

private theorem eval_comp {U V : C} (a : X ⟶ (constPro C).obj U) (b : U ⟶ V) :
    evalPoint S (a ≫ (constPro C).map b) = evalPoint S a ≫ (ProEtale.points S).map b := by
  let e : constPro C ⋙ H ≅ ProEtale.points S :=
    Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)
  unfold evalPoint
  erw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((H).map a ≫ ·) (e.hom.naturality b)

private theorem pointRep {A : Stages X I} {D : Stages Y I} {f : X ⟶ Y} {a : A.F ⟶ D.F}
    (ha : A.Represents D f a) (i : I) (x : (H).obj X) :
    (D.pointCone S).π.app i ((H).map f x) =
      (ProEtale.points S).map (a.app i) ((A.pointCone S).π.app i x) := by
  suffices e : (H).map f ≫ evalPoint S (D.π.app i) =
      evalPoint S (A.π.app i) ≫ (ProEtale.points S).map (a.app i) from
    ConcreteCategory.congr_hom e x
  erw [← eval_comp, ← ha i]
  unfold evalPoint
  erw [Functor.map_comp, Category.assoc]

private theorem factorsStage (A : Stages X I) {U : C} (a : X ⟶ (constPro C).obj U) :
    ∃ (i : I) (d : A.F.obj i ⟶ U), a = A.π.app i ≫ (constPro C).map d := by
  let c : Cone (A.F ⋙ constPro C) := Cone.mk X A.π
  let t : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ A.lim
  obtain ⟨i, b, hb⟩ := Tower.factor ht (A := op U) a.unop
  obtain ⟨d, rfl⟩ := Ind.yoneda.map_surjective b
  exact ⟨i.unop, d.unop, congrArg Quiver.Hom.op hb.symm⟩

variable (L : Pro C ⥤ Type) (e : constPro C ⋙ L ⟶ ProEtale.points S)

/-- A map to the inverse limit specified on all projections to constants. -/
private theorem existsPointMap (h : objects S X) :
    ∃ p : L.obj X ⟶ (H).obj X, ∀ {U : C} (a : X ⟶ (constPro C).obj U),
      p ≫ evalPoint S a = L.map a ≫ e.app U := by
  obtain ⟨J, _, _, A, _⟩ := Stages.of_mem S h
  let c := (Cone.postcompose (Functor.whiskerLeft A.F e)).obj (L.mapCone (Cone.mk X A.π))
  let l := A.pointLimit S
  refine ⟨l.lift c, ?_⟩
  intro U a
  obtain ⟨i, d, rfl⟩ := factorsStage A a
  have he : l.lift c ≫ evalPoint S (A.π.app i) = L.map (A.π.app i) ≫ e.app _ := l.fac c i
  erw [eval_comp, ← Category.assoc, he, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (L.map (A.π.app i) ≫ ·) (e.naturality d).symm

private def pointComparison : (objects S).ι ⋙ L ⟶ proPoints S where
  app X := (existsPointMap S L e X.property).choose
  naturality X Y f := by
    obtain ⟨J, _, _, A, _⟩ := Stages.of_mem S Y.property
    apply (A.pointLimit S).hom_ext
    intro i
    change (L.map f.hom ≫ _) ≫ evalPoint S (A.π.app i) =
      (_ ≫ (H).map f.hom) ≫ evalPoint S (A.π.app i)
    have he : (H).map f.hom ≫ evalPoint S (A.π.app i) =
        evalPoint S (f.hom ≫ A.π.app i) := by
      unfold evalPoint
      erw [Functor.map_comp, Category.assoc]
    erw [Category.assoc, Category.assoc, he, (existsPointMap S L e Y.property).choose_spec,
      (existsPointMap S L e X.property).choose_spec, Functor.map_comp, Category.assoc]

end PointComparison

section RelativePoints

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (S : Data C) (T : Data B) (F : C ⥤ B) (e : F ⋙ ProEtale.points T ⟶ ProEtale.points S)

local notation "L" => (Pro.map F ⋙ Pro.space T.space ⋙ forget TopCat)

private def compareConstants : constPro C ⋙ L ⟶ ProEtale.points S :=
  Functor.whiskerRight (Pro.mapConst F).hom (Pro.space T.space ⋙ forget TopCat) ≫
    Functor.whiskerLeft F
      (Functor.isoWhiskerRight (Pro.extendConst T.space) (forget TopCat)).hom ≫ e

private def comparePoints : (objects S).ι ⋙ L ⟶ proPoints S :=
  pointComparison S L (compareConstants S T F e)

variable {I : Type} [SmallCategory I] [IsCofiltered I] {X Y : (objects S).FullSubcategory}
    {A : Stages X.obj I} {D : Stages Y.obj I} {a : A.F ⟶ D.F} {f : X ⟶ Y}

private theorem comparePoints_app (A : Stages X.obj I) (i : I) (x : (L).obj X.obj) :
    (A.pointCone S).π.app i ((comparePoints S T F e).app X x) =
      e.app (A.F.obj i) (((mappedStages F A).pointCone T).π.app i x) := by
  let d := compareConstants S T F e
  have h := (existsPointMap S L d X.property).choose_spec (A.π.app i)
  let H := Pro.space T.space ⋙ forget TopCat
  let u := (Pro.map F).map (A.π.app i)
  let v := (Pro.mapConst F).hom.app (A.F.obj i)
  let b : constPro B ⋙ H ≅ ProEtale.points T :=
    Functor.isoWhiskerRight (Pro.extendConst T.space) (forget TopCat)
  have hn : (L).map (A.π.app i) ≫ d.app (A.F.obj i) =
      evalPoint T (u ≫ v) ≫ e.app (A.F.obj i) := by
    change H.map u ≫ H.map v ≫ b.hom.app _ ≫ e.app _ =
      (H.map (u ≫ v) ≫ b.hom.app _) ≫ e.app _
    rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact ConcreteCategory.congr_hom (h.trans hn) x

private def ChartLifts : Prop :=
  ∀ {U V : C} (d : U ⟶ V) (x : (ProEtale.points T).obj (F.obj V)) (y : (ProEtale.points S).obj U),
    e.app V x = (ProEtale.points S).map d y →
    let P := {z : (ProEtale.points T).obj (F.obj U) |
      (ProEtale.points T).map (F.map d) z = x ∧ e.app U z = y}
    P.Finite ∧ P.Nonempty

/-- Take the inverse limit of the fibres over the two prescribed points.
These fibres are finite even when the individual projections have infinite fibres. -/
private theorem liftAligned (h : ChartLifts S T F e) (ha : A.Represents D f.hom a)
    (x : (L).obj Y.obj) (y : (proPoints S).obj X)
    (hxy : (comparePoints S T F e).app Y x = (proPoints S).map f y) :
    ∃ z : (L).obj X.obj, (L).map f.hom z = x ∧ (comparePoints S T F e).app X z = y := by
  let c := (mappedStages F D).pointCone T
  let d := A.pointCone S
  let w := (mappedStages F A).pointCone T
  let p := Functor.whiskerRight (Functor.whiskerRight a F) (ProEtale.points T)
  let q := Functor.whiskerLeft A.F e
  let P (i : I) := {z : (ProEtale.points T).obj (F.obj (A.F.obj i)) |
    p.app i z = c.π.app i x ∧ q.app i z = d.π.app i y}
  have hP (i : I) : (P i).Finite ∧ (P i).Nonempty := by
    apply h (a.app i) (c.π.app i x) (d.π.app i y)
    exact (comparePoints_app S T F e D i x).symm.trans
      ((congrArg ((D.pointCone S).π.app i) hxy).trans (pointRep S ha i y))
  let W := (A.F ⋙ F) ⋙ ProEtale.points T
  let R : I ⥤ Type := {
    obj i := P i
    map {i j} t := ↾fun z => ⟨W.map t z.val, by
      constructor
      · exact (ConcreteCategory.congr_hom (p.naturality t) z.val).trans
          ((congrArg ((D.F ⋙ F ⋙ ProEtale.points T).map t) z.property.1).trans
            (ConcreteCategory.congr_hom (c.w t) x))
      · exact (ConcreteCategory.congr_hom (q.naturality t) z.val).trans
          ((congrArg ((A.F ⋙ ProEtale.points S).map t) z.property.2).trans
            (ConcreteCategory.congr_hom (d.w t) y))⟩
    map_id i := by
      ext z
      exact ConcreteCategory.congr_hom (W.map_id i) z.val
    map_comp r t := by
      ext z
      exact ConcreteCategory.congr_hom (W.map_comp r t) z.val }
  have (i : I) : Finite (R.obj i) := (hP i).1.to_subtype
  have (i : I) : Nonempty (R.obj i) := (hP i).2.to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system R
  obtain ⟨z, hz, _⟩ := (Types.isLimit_iff w).mp ⟨(mappedStages F A).pointLimit T⟩
    (fun i => (s i).val) (fun t => congrArg Subtype.val (hs t))
  refine ⟨z, ?_, ?_⟩
  · apply ((Types.isLimit_iff_bijective_sectionOfCone c).mp
      ⟨(mappedStages F D).pointLimit T⟩).1
    apply Subtype.ext
    funext i
    exact (pointRep T (mappedRepresents F ha) i z).trans
      ((congrArg (p.app i) (hz i)).trans (s i).property.1)
  · apply ((Types.isLimit_iff_bijective_sectionOfCone d).mp ⟨A.pointLimit S⟩).1
    apply Subtype.ext
    funext i
    exact (comparePoints_app S T F e A i z).trans
      ((congrArg (q.app i) (hz i)).trans (s i).property.2)

private theorem liftRelative (h : ChartLifts S T F e) (f : X ⟶ Y)
    (x : (L).obj Y.obj) (y : (proPoints S).obj X)
    (hxy : (comparePoints S T F e).app Y x = (proPoints S).map f y) :
    ∃ z : (L).obj X.obj, (L).map f.hom z = x ∧ (comparePoints S T F e).app X z = y := by
  obtain ⟨_, _, _, U, _⟩ := Stages.of_mem S X.property
  obtain ⟨_, _, _, V, _⟩ := Stages.of_mem S Y.property
  obtain ⟨_, _, _, _, _, _, _, a, ha⟩ := U.align V f.hom
  exact liftAligned S T F e h ha x y hxy

end RelativePoints

section AnalyticPoints

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h

private def projOnCharts (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    baseChange m hY ⋙ ProEtale.points (T hY) ⟶ ProEtale.points (S hX) :=
  let a : baseChange m hY ⋙ toAdic Y ⟶ toAdic X :=
    { app := proj m hY
      naturality := fun _ _ d => baseChange_proj m hY d }
  Functor.whiskerRight a (PreAdicSpace.isAdic.ι ⋙ PreAdicSpace.forgetToTop ⋙ forget TopCat)

private theorem chartLifting (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    ChartLifts (S hX) (T hY) (baseChange m hY) (projOnCharts m hX hY) := by
  intro U V d x y h
  have hV := (changeObj m hY V).etale.isLocallyNoetherianAnalytic_source hY
  exact ⟨finiteLifts (mapSquare m hY d) hV (etale_map hX d) x y h,
    exists_pullback_point (mapSquare m hY d) hV (etale_map hX d) x y h⟩

/-- Projection of a point of the changed tower, characterized by all chart projections. -/
def towerPointProjection (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    proChange m hX hY ⋙ proPoints (T hY) ⟶ proPoints (S hX) :=
  comparePoints (S hX) (T hY) (baseChange m hY) (projOnCharts m hX hY)

/-- Projecting a point and then evaluating at a stage gives the geometric
projection of the point at the corresponding pulled-back stage. -/
theorem towerPointProjection_stage (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U : AnalyticProEtale X hX}
    {I : Type} [SmallCategory I] [IsCofiltered I] (A : Stages U.obj I) (i : I)
    (x : (proPoints (T hY)).obj ((proChange m hX hY).obj U)) :
    (A.pointCone (S hX)).π.app i ((towerPointProjection m hX hY).app U x) =
      (proj m hY (A.F.obj i)).hom.base
        (((mappedStages (baseChange m hY) A).pointCone (T hY)).π.app i x) :=
  comparePoints_app (S hX) (T hY) (baseChange m hY) (projOnCharts m hX hY) (X := U) A i x

/-- Any compatible pair of points lifts across the change of base square.
This holds for all arrows, with no restriction on the indexing orders. -/
theorem proChange_lift (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : AnalyticProEtale X hX} (d : U ⟶ V)
    (x : (proPoints (T hY)).obj ((proChange m hX hY).obj V)) (y : (proPoints (S hX)).obj U)
    (h : (towerPointProjection m hX hY).app V x = (proPoints (S hX)).map d y) :
    ∃ z : (proPoints (T hY)).obj ((proChange m hX hY).obj U),
      (proPoints (T hY)).map ((proChange m hX hY).map d) z = x ∧
        (towerPointProjection m hX hY).app U z = y :=
  liftRelative _ _ _ _ (chartLifting m hX hY) d x y h

end AnalyticPoints

section Coverage

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "J" => families (arrows S) (proPoints S)

/-- The inclusion creates the particular pullbacks required by a covering. -/
private theorem sitePullback (G : FibreProducts S) {X Y Z : (objects S).FullSubcategory}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : arrows S f) :
    HasPullback f g ∧ PreservesLimit (cospan f g) (objects S).ι := by
  obtain ⟨h, _⟩ := arrows_pullback S G.closure f g hf
  let W : (objects S).FullSubcategory := ⟨_, h⟩
  let a : W ⟶ X := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let b : W ⟶ Y := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have sq : IsPullback ((objects S).ι.map a) ((objects S).ι.map b)
      ((objects S).ι.map f) ((objects S).ι.map g) := IsPullback.of_hasPullback f.hom g.hom
  have t : IsPullback a b f g := IsPullback.of_map (objects S).ι ((objects S).hom_ext sq.w) sq
  exact ⟨t.hasPullback, preservesLimit_of_preserves_limit_cone t.isLimit
    ((isLimitMapConePullbackConeEquiv _ t.w).symm sq.isLimit)⟩

private theorem hasFamilyPullbacks (G : FibreProducts S) : (J).HasPullbacks where
  hasPullbacks_of_mem g h :=
    ⟨fun hf => (sitePullback S G _ g ((mem_families _ _).mp h |>.1 hf)).1⟩

private theorem familyBaseChange (G : FibreProducts S) : (J).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι Z X} f h {Y} g {P} a b sq := by
    rw [family_iff] at h ⊢
    have t (i : ι) : IsPullback (b i).hom (a i).hom (f i).hom g.hom := by
      have := (sitePullback S G (f i) g (h.1 i)).2
      exact (sq i).flip.map (objects S).ι
    constructor
    · intro i
      exact (arrows_iff S G.closure _).mpr
        (MorphismProperty.of_isPullback (t i) (arrows_isProEtale S (h.1 i)))
    · intro y
      obtain ⟨i, x, hx⟩ := h.2 ((proPoints S).map g y)
      obtain ⟨z, _, hz⟩ := G.lift (f i) g (arrows_isProEtale S (h.1 i)) x y hx
      let H := Pro.space S.space
      refine ⟨i, H.map (t i).isoPullback.inv z, ?_⟩
      exact (ConcreteCategory.congr_hom (show H.map (t i).isoPullback.inv ≫
        H.map (a i).hom = H.map (pullback.snd (f i).hom g.hom) by
          rw [← H.map_comp, (t i).isoPullback_inv_snd]) z).trans hz

end Coverage

section Continuity

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h
local notation "coversOf" D:max => families (arrows D) (proPoints D)

/-- Base change carries each generating pro-étale family to a generating family. -/
theorem proChange_families (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale X hX} {R : Presieve V}
    (h : R ∈ (coversOf (S hX)) V) :
    R.map (proChange m hX hY) ∈ (coversOf (T hY)) ((proChange m hX hY).obj V) := by
  have := AnalyticEtale.finiteLimits hY
  have cl := analyticClosure Y hY
  erw [mem_families] at h ⊢
  constructor
  · rintro _ _ ⟨hd⟩
    apply (arrows_iff _ cl _).mpr
    exact isProEtale_change m hX hY (arrows_isProEtale _ (h.1 hd))
  · intro x
    obtain ⟨U, d, hd, y, hy⟩ := h.2 ((towerPointProjection m hX hY).app V x)
    obtain ⟨z, hz, _⟩ := proChange_lift m hX hY d x y hy.symm
    exact ⟨_, _, Presieve.map_map hd, z, hz⟩

/-- Check the sheaf condition on generating families. The ambient pro-functor
is left exact, and the full subcategories contain the pairwise pullbacks of
each covering family by closure. -/
private theorem continuousOfFamilies {C B : Type 1} [Category.{0} C] [Category.{0} B]
    [HasFiniteLimits C] [HasFiniteLimits B] (A : Data C) (D : Data B)
    (G : FibreProducts A) (H : FibreProducts D)
    (u : (objects A).FullSubcategory ⥤ (objects D).FullSubcategory)
    (v : Pro C ⥤ Pro B) [PreservesFiniteLimits v] (e : u ⋙ (objects D).ι = (objects A).ι ⋙ v)
    (h : coversOf A ≤ (coversOf D).comap u) :
    u.IsContinuous (ProEtaleSite A) (ProEtaleSite D) := by
  have := hasFamilyPullbacks A G
  have := hasFamilyPullbacks D H
  have := familyBaseChange A G
  have := familyBaseChange D H
  have : (coversOf A).PullbacksPreservedBy u := by
    constructor
    intro V R hR
    constructor
    intro U W d g hd _
    have := (sitePullback A G d g ((mem_families _ _).mp hR |>.1 hd)).2
    have : PreservesLimit (cospan d g) (u ⋙ (objects D).ι) := by
      rw [e]
      infer_instance
    exact preservesLimit_of_reflects_of_preserves u (objects D).ι
  exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy u _ _ h

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definition 9.1.
Analytic change of base is continuous on the entire pro-étale site. -/
instance proChangeContinuous (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    (proChange m hX hY).IsContinuous (ProEtale.analyticTopology X hX)
      (ProEtale.analyticTopology Y hY) := by
  have := AnalyticEtale.finiteLimits hX
  have := AnalyticEtale.finiteLimits hY
  have := baseChange_preservesFiniteLimits m hX hY
  exact continuousOfFamilies (S hX) (T hY) (analyticFibreProducts X hX)
    (analyticFibreProducts Y hY) (proChange m hX hY) (Pro.map (baseChange m hY)) rfl
    (fun _ _ h => proChange_families m hX hY h)

/-- In particular the pushforward of every covering sieve is covering. -/
theorem proChange_coverPreserving (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    CoverPreserving (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
      (proChange m hX hY) :=
  CoverPreserving.of_isContinuous _ _ _

end Continuity

end Masullo.Foundations.PrismaticSite.AOmega
