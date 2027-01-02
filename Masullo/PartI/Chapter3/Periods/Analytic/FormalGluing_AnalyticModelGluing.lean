module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_ProperModel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_AlgToAn
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Chart
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_FiniteMap
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Etale
public import Masullo.PartI.Chapter3.Periods.Analytic.VerySmallCover
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Geometry

/-!
# Smooth integral charts for the proper finite comparison

Paper: Complete I.3.5.3.1–3, pp. 102–104. The proper comparison in I.3.5.3.2
uses the generic fibre of the model over the integers of the p-adic field.
We construct a finite framed cover before base change, track its completion
by specialization, and identify the restriction of the comparison to each
bounded chart. Only the proper target is identified with its analytification.

The last sections give a conditional reduction by Mayer–Vietoris. Constructing
the compatible rows and identifying their global map remains an input.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticModel

open CategoryTheory Limits AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale
open scoped NormedField Valued TensorProduct

attribute [local instance] HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
local notation "Sm" => smoothZ.FullSubcategory
variable {N : ℕ+} {Z : Scheme.{0}} (g : Z ⟶ Base(N))

section Geometry

/-- Paper: Complete I.3.5.3.2, p. 103. Coordinates of any affine open before base change,
including an intersection. Smoothness is absolute over the integers. -/
@[expose] def integralRing (s : Smooth g) {U : Z.Opens} (h : IsAffineOpen U) : Sm where
  obj := Γ(Z, U)
  property := by
    have hs : Smooth (specZIsTerminal.from Z) := smoothSchemes_of_smooth g s
    have he : Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(Z, U))) =
        h.fromSpec ≫ specZIsTerminal.from Z := specZIsTerminal.hom_ext _ _
    have ht : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(Z, U)))) := by
      rw [he]
      infer_instance
    exact RingHom.smooth_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mp ht)

/-- Paper: Complete I.3.5.3.2, p. 103. A proper scheme over the arithmetic base has a
finite affine cover. Every nonempty family of labels gives a smooth affine intersection
with a finite distinguished refinement carrying very small frames. -/
theorem integral_cover (s : Smooth g) (h : IsProper g) :
    ∃ V : FiniteAffines Z, ∀ i : V.intersections,
      IsAffineOpen (V.meet i) ∧ Algebra.Smooth ℤ Γ(Z, V.meet i) ∧
      Nonempty (VerySmallCover (integralRing g s (V.affine_meet i))) := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨V⟩ := FiniteAffines.exists_cover g
  exact ⟨V, fun i => ⟨V.affine_meet i, (integralRing g s (V.affine_meet i)).property,
    exists_verySmallCover _⟩⟩

private theorem finite_union {L : Type} [DistribLattice L] [OrderBot L]
    (P Q : L → Prop) (empty : P ⊥)
    (glue : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (basic : ∀ U, Q U → P U) (meet : ∀ U V, Q U → Q V → Q (U ⊓ V))
    {ι : Type} (t : Finset ι) (U : ι → L) (h : ∀ i ∈ t, Q (U i)) : P (t.sup U) := by
  classical
  induction t using Finset.induction_on generalizing U with
  | empty => simpa only [Finset.sup_empty] using empty
  | @insert i t hi ih =>
    have a := h i (Finset.mem_insert_self ..)
    have b := fun j (hj : j ∈ t) => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert]
    apply glue _ _ (basic _ a) (ih U b)
    rw [Finset.sup_inf_distrib_left]
    exact ih _ fun j hj => meet _ _ a (b j hj)

private theorem framed_affine (s : Smooth g) (P : Z.Opens → Prop) (empty : P ⊥)
    (glue : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (basic : ∀ U : Z.Opens, IsAffineOpen U → VerySmallFrame Γ(Z, U) → P U)
    (U : Z.Opens) (h : IsAffineOpen U) : P U := by
  classical
  have : Algebra.Smooth ℤ Γ(Z, U) := (integralRing g s h).property
  obtain ⟨t, ht, hf⟩ := VerySmallFrame.finite_cover Γ(Z, U)
  let Q := fun V : Z.Opens => ∃ f : Γ(Z, U), V = Z.basicOpen f ∧
    Nonempty (VerySmallFrame (Localization.Away f))
  have hb : ∀ V, Q V → P V := by
    rintro _ ⟨f, rfl, ⟨F⟩⟩
    have := h.isLocalization_basicOpen f
    exact basic _ (h.basicOpen f) (F.transport
      (IsLocalization.algEquiv (Submonoid.powers f) _ Γ(Z, Z.basicOpen f)).toRingEquiv)
  have hm : ∀ V W, Q V → Q W → Q (V ⊓ W) := by
    rintro _ _ ⟨f, rfl, ⟨F⟩⟩ ⟨k, rfl, -⟩
    exact ⟨f * k, (Z.basicOpen_mul f k).symm, ⟨F.intersection k⟩⟩
  have he : t.sup (fun f => Z.basicOpen f) = U := by
    have e := h.iSup_basicOpen_eq_self_iff.mpr ht
    rw [iSup_subtype] at e
    rw [Finset.sup_eq_iSup]
    exact e
  exact he ▸ finite_union P Q empty glue hb hm t (fun f => Z.basicOpen f)
    (fun f hft => ⟨f, rfl, (hf f hft).2⟩)

/-- Paper: Complete I.3.5.3.2, p. 103. Two finite Mayer–Vietoris inductions suffice.
First take the framed principal opens in each affine and their products, then the
affine opens of the separated scheme and their intersections. -/
theorem induction_on_framed (s : Smooth g) (h : IsProper g) (P : Z.Opens → Prop)
    (empty : P ⊥) (glue : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (basic : ∀ U : Z.Opens, IsAffineOpen U → VerySmallFrame Γ(Z, U) → P U) : P ⊤ := by
  classical
  obtain ⟨V, -⟩ := integral_cover g s h
  have := V.separated
  let := Fintype.ofFinite V.ι
  have he : Finset.univ.sup V.opens = ⊤ := by
    rw [Finset.sup_eq_iSup]
    refine top_unique fun x _ => ?_
    obtain ⟨i, hi⟩ := V.covers x
    exact (le_iSup₂ (f := fun i (_ : i ∈ (Finset.univ : Finset V.ι)) => V.opens i)
      i (Finset.mem_univ _)) hi
  rw [← he]
  exact finite_union P IsAffineOpen empty glue (framed_affine g s P empty glue basic)
    (fun _ _ a b => a.inf b) _ V.opens fun i _ => V.affine i

end Geometry

variable {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "O" => 𝒪[ℂ_[p.val]]
local notation "c" => cyclo d
local notation "raw(" A ")" => O ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj (A : Sm))
local notation "a(" A ")" => sp (algebraMap O (raw(A)))
local notation "π" => pullback.fst g (ProperBetaBMS57.base d)
local notation "η" => sp (Subring.subtype O)

section Model

variable {A : Sm} (j : Spec A.obj ⟶ Z)

/-- Paper: Complete I.3.5.3.2, p. 103. The integral map from the scalar extension of
the chart into the pullback used by the application. -/
@[expose] def modelChart : Spec (CommRingCat.of (raw(A))) ⟶ pullback g (ProperBetaBMS57.base d) :=
  (integralSquare d g).lift (affineIntegralProjection c A ≫ j) a(A) (specZIsTerminal.hom_ext _ _)

theorem modelChart_over : modelChart g d j ≫ structureMap d g = a(A) :=
  (integralSquare d g).lift_snd _ _ _

/-- Base change of a chart, functorially also for all the intersections. -/
theorem modelChart_pullback :
    IsPullback (affineIntegralProjection c A) (modelChart g d j) j π := by
  refine IsPullback.of_bot ?_ ((integralSquare d g).lift_fst _ _ _).symm (integralSquare d g)
  erw [modelChart_over g d j, specZIsTerminal.hom_ext (j ≫ _) (specZIsTerminal.from (Spec A.obj))]
  exact affineIntegralPullback c A

private theorem open_of_square {X Y W T : Scheme.{0}} {f : X ⟶ Y} {u : X ⟶ W}
    {v : Y ⟶ T} {w : W ⟶ T} (sq : IsPullback f u v w) [IsOpenImmersion v] :
    IsOpenImmersion u := by
  rw [← sq.isoPullback_hom_snd]
  infer_instance

theorem modelChart_open [IsOpenImmersion j] : IsOpenImmersion (modelChart g d j) :=
  open_of_square (v := j) (modelChart_pullback g d j)

theorem modelChart_range [IsOpenImmersion j] :
    Set.range (modelChart g d j) = π ⁻¹' Set.range j := by
  rw [← (modelChart_pullback g d j).isoPullback_hom_snd]
  exact ((modelChart_pullback g d j).isoPullback.hom.surjective.range_comp (pullback.snd j π)).trans
    (IsOpenImmersion.range_pullbackSnd j π)

/-- The algebraic open on the generic fibre of the actual model. -/
@[expose] def genericChart :
    Spec (CommRingCat.of (Period.coordinates c A).D) ⟶ pullback (structureMap d g) η :=
  pullback.lift ((chartOpen c A).generic ≫ modelChart g d j) (genericStructure c A) (by
    erw [Category.assoc, modelChart_over g d j, genericStructure]
    exact (((chartOpen c A).window .algebraic).base_eq).trans (sp_comp _ _))

theorem genericChart_over :
    genericChart g d j ≫ pullback.snd (structureMap d g) η = genericStructure c A :=
  pullback.lift_snd _ _ _

theorem genericChart_fst :
    genericChart g d j ≫ pullback.fst (structureMap d g) η =
      (chartOpen c A).generic ≫ modelChart g d j :=
  pullback.lift_fst _ _ _

theorem genericChart_open [IsOpenImmersion j] : IsOpenImmersion (genericChart g d j) := by
  have hp : TauCeti.Huber.IsPseudoUniformizer ((p.val : O) : ℂ_[p.val]) := by
    rw [Subring.coe_natCast]
    exact Period.pseudo c
  have := field_localization _ hp
  have : IsOpenImmersion η := IsOpenImmersion.of_isLocalization (p.val : O)
  have : IsOpenImmersion (genericChart g d j ≫ pullback.fst (structureMap d g) η) := by
    rw [genericChart_fst]
    exact @IsOpenImmersion.comp _ _ _ _ _ (chartOpen c A).genericOpen (modelChart_open g d j)
  exact IsOpenImmersion.of_comp _ (pullback.fst (structureMap d g) η)

end Model

section Chart

variable {A : Sm} (j : Spec A.obj ⟶ Z)

/-- The presentation of the unbounded affine analytification. -/
def affineCover (A : Sm) : SchemeCover (genericStructure c A) where
  I := Unit
  U _ := { A := (Period.coordinates c A).D, j := 𝟙 _, base_eq := Category.id_comp _,
           P := (Period.coordinates c A).P }
  cover x := ⟨(), x, rfl⟩

/-- Paper: Complete I.3.5.3.2, p. 103. The chart map factors through the bound-one
domain. The algebraic restriction includes the map to the completed ring. -/
theorem comparison_square (s : Smooth g) (n : ℕ) :
    finiteEtaleMap (genericChart g d j) n ≫ finiteEtaleMap (sp (fibrePoint c A)) n ≫
      fibreComparison c A n =
    algToAn (model d g s).genericCover n ≫
      analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c A)
        (fibreChart c A (affineCover d A) ≫ (affineCover d A).map (model d g s).genericCover
          (genericChart g d j) (genericChart_over g d j)) n :=
  algToAn_chart_square_unconditional c A (affineCover d A) (model d g s).genericCover
    (genericChart g d j) (genericChart_over g d j) n

end Chart

section Recognition

open TauCeti TauCeti.PreAdicSpace

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {r : X ⟶ Spec (CommRingCat.of 𝒪[K])}
  {t : Y ⟶ Spec (CommRingCat.of 𝒪[K])} [IsProper t]
  (D : ModelCover r) (E : ModelCover t)

local notation "q" => sp (Subring.subtype 𝒪[K])

/-- Use explicit arrows for the comparison from the glued bounded atlas. -/
@[expose] def realization : E.rigid ≅ E.genericCover.space :=
  E.iso E .formal .algebraic ≪≫ E.genericIso.symm

private theorem recognize (i : D.I) (f : X ⟶ Y) (hf : f ≫ t = r)
    {B : Test} (u : B.space ⟶ ((D.U i).P.chart 0).space)
    (m : B.space ⟶ E.genericCover.space)
    (a : Spec (CommRingCat.of B.R) ⟶ pullback t q)
    (ha : a ≫ pullback.fst t q =
      sp ((Test.pull u).toRingHom.comp ((D.U i).P.point 0)) ≫ (D.U i).generic ≫ f)
    (hm : Agrees E.genericCover m (Spec.map (testFunctions B).inv ≫ a)) :
    u.hom ≫ (D.U i).chartIso.hom.hom ≫ (D.atlas .formal).incl i ≫
      (D.map E .formal f hf ≫ (realization E).hom).hom = m.hom := by
  have ho := (D.covered E .formal .formal f hf).over.comp
    (E.covered E .formal .algebraic _ (Category.id_comp t)).over
  rw [Category.comp_id] at ho
  have h0 : ((D.atlas .formal).U i).alg (B := B) (u.hom ≫ (D.U i).chartIso.hom.hom) ≫ f =
      a ≫ pullback.fst t q := by
    erw [ha, Patch.res _ (B := (D.U i).P.chart 0) (C := B)]
    have e : ((D.atlas .formal).U i).alg (B := (D.U i).P.chart 0)
        (D.U i).chartIso.hom.hom = sp ((D.U i).P.point 0) ≫ (D.U i).generic := by
      let U := D.U i
      change sp (U.P.eval 0 (U.chartIso.hom ≫ U.chartIso.inv)) ≫ U.generic = _
      rw [U.chartIso.hom_inv_id, Presentation.eval_id]
    erw [e, sp_comp, Category.assoc, Category.assoc, Category.assoc]
  have ee : (D.map E .formal f hf ≫ (realization E).hom) ≫ E.genericIso.hom =
      D.map E .formal f hf ≫ (E.iso E .formal .algebraic).hom := by
    erw [realization, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [← cancel_mono E.genericIso.hom.hom]
  have eeh := congrArg (fun z => z.hom) ee
  erw [ObjectProperty.FullSubcategory.comp_hom] at eeh
  erw [Category.assoc, Category.assoc, Category.assoc, eeh]
  apply hom_ext_of_forall_exists_isOpenImmersion B.space.property.isSheafy
  intro x
  obtain ⟨C, b, j, v, hb, hx, hv, he⟩ := hm x
  refine ⟨_, b.hom, hb, hx, ?_⟩
  have hvv : (E.genericCover.atlas.U j).alg v ≫ pullback.fst t q =
      ((E.atlas .algebraic).U j).alg v := by
    let z : C.space ⟶ (E.U j).P.affine := ObjectProperty.homMk v
    change (sp ((E.U j).P.functions z) ≫ (E.U j).fibreOpen) ≫ pullback.fst t q = _
    rw [Category.assoc, ModelOpen.fibreOpen_fst]
    rfl
  have h1 : ((D.atlas .formal).U i).alg (B := C)
      (b.hom ≫ u.hom ≫ (D.U i).chartIso.hom.hom) ≫ f = ((E.atlas .algebraic).U j).alg v := by
    rw [Patch.res, Category.assoc, h0, ← hvv, ← he, ← Category.assoc (evalAt b),
      evalAt_functions, Category.assoc]
    rfl
  have h2 := ho.restrict (i := i) (j := j) C.space.property (Patch.Along.of_eq h1)
  erw [← Category.assoc b.hom m.hom, hv, Category.assoc, E.genericIso_chart]
  erw [Category.assoc, Category.assoc] at h2
  exact h2

end Recognition

section Completed

variable {A : Sm} (j : Spec A.obj ⟶ Z)

private theorem point_eq {l : Nat.Primes} [Fact l.val.Prime] (C : Cyclo l)
    [PeriodPair C] (R : Sm) :
    fibrePoint C R = (Test.pull (B := fibreTest C R) (Period.coordinates C R).iso.inv).toRingHom.comp
      ((Period.coordinates C R).P.point 0) := by
  let X := Period.coordinates C R
  let S := 𝒪[C.C] ⊗[ℤ] R.obj
  refine IsLocalization.ringHom_ext (Submonoid.powers (l.val : S)) (RingHom.ext fun x => ?_)
  rw [RingHom.comp_apply, fibrePoint_apply, RingHom.comp_apply, RingHom.comp_apply, ← X.iso_apply]
  have h := Test.pull_comp (B := fibreTest C R) X.iso.inv X.iso.hom
  have e : X.iso.inv ≫ X.iso.hom = 𝟙 (fibreTest C R).space := X.iso.inv_hom_id
  have h1 := congrArg TauCeti.Huber.Pair.Hom.toRingHom h
  erw [e, Test.pull_id, TauCeti.Huber.Pair.Hom.toRingHom_comp] at h1
  exact DFunLike.congr_fun h1 _

/-- Paper: Complete I.3.5.3.2, p. 103. Pass from the affinoid through the bound-one
chart of the completed model and use the map of formal atlases into the proper model. -/
@[expose] def completedChart (s : Smooth g) [IsProper g] :
    affineGeneric c A ⟶ (model d g s).rigid :=
  (Period.coordinates c A).iso.inv ≫ (chartRigidIso c A).hom ≫
    @ModelCover.map _ _ _ _ _ _ _ _ (chartCover c A) (model d g s) (modelProper d g)
      .formal (modelChart g d j) (modelChart_over g d j)

/-- The map from the completion is the restriction of the analytic chart map,
after the explicit change from the formal to the algebraic atlas on the proper target. -/
theorem completedChart_eq (s : Smooth g) [IsProper g] :
    completedChart g d j s ≫ (realization (model d g s)).hom =
      fibreChart c A (affineCover d A) ≫ (affineCover d A).map (model d g s).genericCover
        (genericChart g d j) (genericChart_over g d j) := by
  let E := (model d g s).genericCover
  let m := fibreChart c A (affineCover d A) ≫ (affineCover d A).map E
    (genericChart g d j) (genericChart_over g d j)
  let a := sp (fibrePoint c A) ≫ genericChart g d j
  have hm : Agrees E m (Spec.map (testFunctions (fibreTest c A)).inv ≫ a) := by
    unfold a
    erw [← Category.assoc]
    exact (fibreChart_agrees c A (affineCover d A)).post (genericChart g d j)
      (genericChart_over g d j)
  have ha : a ≫ pullback.fst (structureMap d g) η =
      sp ((Test.pull (B := fibreTest c A) (Period.coordinates c A).iso.inv).toRingHom.comp
        ((Period.coordinates c A).P.point 0)) ≫ (chartOpen c A).generic ≫ modelChart g d j := by
    unfold a
    erw [Category.assoc, genericChart_fst, point_eq]
    rfl
  have h := @recognize _ _ _ _ _ _ _ _ (modelProper d g) (chartCover c A) (model d g s) () (modelChart g d j)
    (modelChart_over g d j) (fibreTest c A) (Period.coordinates c A).iso.inv m a ha hm
  apply ObjectProperty.hom_ext
  erw [completedChart, Category.assoc, Category.assoc]
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    chartRigidIso_hom, Category.assoc]
  exact h

end Completed

/-- Paper: Complete I.3.5.3.2, p. 103. Comparison square for the actual map of
completed models, including every affine overlap and each of its framed refinements. -/
theorem completed_square {A : Sm} (j : Spec A.obj ⟶ Z) (s : Smooth g) [IsProper g] (n : ℕ) :
    finiteEtaleMap (genericChart g d j) n ≫ finiteEtaleMap (sp (fibrePoint c A)) n ≫
      fibreComparison c A n =
    algToAn (model d g s).genericCover n ≫
      analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c A)
        (completedChart g d j s ≫ (realization (model d g s)).hom) n := by
  erw [completedChart_eq]
  exact comparison_square g d j s n

/-- Paper: Complete I.3.5.3.2, p. 103. Given the defining equality for the finite
component, the actual finite map restricts to the affinoid comparison after
the three algebraic pullbacks. -/
theorem finiteMap_square {A : Sm} (j : Spec A.obj ⟶ Z) (s : Smooth g) [IsProper g] (k n : ℕ)
    (he : algToAnEtale (model d g s).genericCover k n =
      (algToAn (model d g s).genericCover n).app (coefficients p k)) :
    (finiteEtaleMap (fibreIso d g).hom n).app (coefficients p k) ≫
      (finiteEtaleMap (genericChart g d j) n).app (coefficients p k) ≫
      (finiteEtaleMap (sp (fibrePoint c A)) n).app (coefficients p k) ≫
      (fibreComparison c A n).app (coefficients p k) =
    finiteMap d g s k n ≫
      (analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c A)
        (completedChart g d j s ≫ (realization (model d g s)).hom) n).app (coefficients p k) := by
  erw [finiteMap, Category.assoc, he]
  exact congrArg (fun a => (finiteEtaleMap (fibreIso d g).hom n).app (coefficients p k) ≫ a)
    (congrArg (fun u => u.app (coefficients p k)) (completed_square g d j s n))

section Centres

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open AOmega.Specialization (point centre integral integral_generic point_chart point_natural mem_centre)
open TauCeti.PreAdicSpace (comp_base_apply)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {X Y : Scheme.{0}} {r : X ⟶ Spec (CommRingCat.of 𝒪[K])}
    {t : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover r) (E : ModelCover t)

private theorem valued_centre {B : Test} (x : B.space.obj)
    {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    (ρ : B.R →+* F) (hw : comap ρ (ofValuation w) = (B.valuations x).val) :
    ∃ l : B.pair.plus →+* w.valuationSubring,
      (algebraMap w.valuationSubring F).comp l = ρ.comp B.pair.plus.subtype ∧
      sp l (IsLocalRing.closedPoint _) = centre B x := by
  have hb (b : B.pair.plus) : ρ b ∈ w.valuationSubring := by
    have h := ((mem_spa_iff _ _).mp (B.valuations x).property).2 _ b.property
    rw [← hw, comap_vle, map_one, vle_ofValuation, map_one] at h
    exact h
  let l := (ρ.comp B.pair.plus.subtype).codRestrict w.valuationSubring hb
  refine ⟨l, rfl, PrimeSpectrum.ext ?_⟩
  ext b
  change l b ∈ IsLocalRing.maximalIdeal _ ↔ b ∈ (centre B x).asIdeal
  rw [Valuation.mem_maximalIdeal_iff, mem_centre, ← hw, ← not_le, ← not_le,
    ← map_one (comap ρ (ofValuation w)).valuation, valuation_le_iff, comap_vle,
    vle_ofValuation, map_one, map_one]
  rfl

-- Localize only after checking integrality at the valuation centre.
private theorem bound (U : ModelOpen r) {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (b : U.R →+* F)
    (hb : ∀ x, b x ∈ w.valuationSubring)
    (hu : IsUnit (b (algebraMap 𝒪[K] U.R U.π))) :
    ∃ φ : U.A →+* F, sp φ ≫ U.generic = sp b ≫ U.j ∧
      ∀ i, (ofValuation w).toValuativeRel.vle (φ ((U.domain .formal).z i)) 1 := by
  let φ : U.A →+* F := IsLocalization.Away.lift (algebraMap 𝒪[K] U.R U.π) hu
  have hφ : φ.comp (algebraMap U.R U.A) = b := RingHom.ext (IsLocalization.Away.lift_eq _ hu)
  refine ⟨φ, ?_, ?_⟩
  · rw [ModelOpen.generic, ← Category.assoc, ← sp_comp, hφ]
  change ∀ i : Fin U.P.d, (ofValuation w).toValuativeRel.vle (φ (U.P.coord 0 i)) 1
  intro i
  have hz : U.P.coord 0 i = algebraMap U.R U.A (U.M.q (MvPolynomial.X i)) := by
    rw [U.M.gen]
    change algebraMap K U.A (U.P.π ^ 0) * _ = _
    rw [pow_zero, map_one, one_mul]
  rw [hz, ← RingHom.comp_apply, hφ, vle_ofValuation, map_one]
  exact hb _

private theorem valued_lift (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r)
    {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
    (y : Spec (CommRingCat.of w.valuationSubring) ⟶ Y)
    (hy : y (IsLocalRing.closedPoint _) ∈ Set.range f)
    (a : Spec (CommRingCat.of F) ⟶ Y)
    (ha : sp (algebraMap w.valuationSubring F) ≫ y = a)
    (k : K →+* F) (hk : a ≫ t = sp (k.comp (𝒪[K]).subtype)) :
    ∃ (i : D.I) (φ : (D.U i).A →+* F), a = sp φ ≫ (D.U i).generic ≫ f ∧
      ∀ j, (ofValuation w).toValuativeRel.vle (φ (((D.U i).domain .formal).z j)) 1 := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨i, z, hz⟩ := D.cover x
  let U := D.U i
  have hs : Set.range y ⊆ Set.range (U.j ≫ f) := by
    rintro _ ⟨u, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint u).map y.continuous).mem_open
      (U.j ≫ f).isOpenEmbedding.isOpen_range ⟨z, by rw [Scheme.Hom.comp_apply, hz, hx]⟩
  obtain ⟨b, he⟩ := Spec.map_surjective (IsOpenImmersion.lift (U.j ≫ f) y hs)
  let l := (algebraMap w.valuationSubring F).comp b.hom
  have hl : sp l ≫ U.j ≫ f = a := by
    unfold l
    rw [sp_comp, Category.assoc, show sp b.hom = _ from he,
      IsOpenImmersion.lift_fac, ha]
  have hu : IsUnit (l (algebraMap 𝒪[K] U.R U.π)) := by
    rw [← hl, Category.assoc, Category.assoc, hf, U.base_eq, ← sp_comp] at hk
    exact (DFunLike.congr_fun (sp_inj hk) U.π).symm ▸ U.hπ.isUnit.map k
  obtain ⟨φ, hφ, h⟩ := bound U w l (fun x => (b.hom x).property) hu
  exact ⟨i, φ, by rw [← Category.assoc, hφ, Category.assoc, hl], h⟩

private theorem lift_near (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r)
    (j : E.I) {B : Test} (u : B.space.obj ⟶ ((E.atlas .formal).U j).X) (x : B.space.obj)
    (hx : integral (E.U j) u (centre B x) ∈ Set.range f) :
    ∃ (i : D.I) (C : Test) (b : C.space ⟶ B.space)
      (v : C.space.obj ⟶ ((D.atlas .formal).U i).X), x ∈ Set.range b.hom.base ∧
      ((D.atlas .formal).U i).alg v ≫ f = ((E.atlas .formal).U j).alg (b.hom ≫ u) := by
  let V := (B.valuations x).val
  let w := residueFieldValuation V
  let ρ := algebraMap B.R V.supp.ResidueField
  have hw : comap ρ (ofValuation w) = V := comap_algebraMap_residueField_ofValuation V
  obtain ⟨l, hl, he⟩ := valued_centre x w ρ hw
  let a := ((E.atlas .formal).U j).alg u
  obtain ⟨k, hk⟩ := ((E.U j).window .formal).base_map u
  have ha : sp (algebraMap w.valuationSubring _) ≫ sp l ≫ integral (E.U j) u = sp ρ ≫ a := by
    erw [← Category.assoc, ← sp_comp, hl, sp_comp, Category.assoc, integral_generic (B := B)]
    rfl
  have hk1 : (sp ρ ≫ a) ≫ t = sp ((ρ.comp k.toRingHom).comp (𝒪[K]).subtype) := by
    rw [Category.assoc, RingHom.comp_assoc, sp_comp]
    exact congrArg (fun z => sp ρ ≫ z) hk
  obtain ⟨i, φ, hφ, hb⟩ := valued_lift D f hf w (sp l ≫ integral (E.U j) u) (by erw [Scheme.Hom.comp_apply, he]; exact hx)
    _ ha _ hk1
  have hc : a ≫ t = sp (k.toRingHom.comp (𝒪[K]).subtype) := hk
  let W := (D.U i).window .formal
  let T : Window t :=
    { A := W.A, j := W.j ≫ f, D := W.D,
      base_eq := by rw [Category.assoc, hf, W.base_eq] }
  obtain ⟨C, b, v, _, h, hv⟩ := T.near x a k hc ρ (ofValuation w) hw φ hφ hb
  refine ⟨i, C, b, v, h, ?_⟩
  rw [Patch.res]
  refine Eq.trans ?_ hv.symm
  let z : C.space ⟶ W.D.space := ObjectProperty.homMk v
  exact Category.assoc (sp (W.D.fn z)) W.j f

/-- Paper: Complete I.3.5.3.2, p. 103. An open immersion into a proper integral model
has formal image exactly the inverse image of its range under specialization. -/
theorem formal_range [IsSeparated r] [IsProper t] (f : X ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ t = r) (y : E.rigid.obj) :
    y ∈ Set.range (D.map E .formal f hf).hom.base ↔ point E y ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨point D x, point_natural D E f hf x⟩
  intro h
  obtain ⟨j, z, hz⟩ := (E.atlas .formal).cover y
  obtain ⟨B, u, _, ⟨x, hx⟩, _⟩ :=
    Local.near ((E.atlas .formal).U j).adic isOpen_univ (Set.mem_univ z)
  have he : (u ≫ AOmega.Specialization.inclusion E j).base x = y := by
    erw [comp_base_apply, hx]
    exact hz
  erw [← he, point_chart E j u x] at h
  obtain ⟨i, C, b, v, ⟨w, hw⟩, hv⟩ := lift_near D E f hf j u x h
  have h1 := (D.covered E .formal .formal f hf).over.restrict (i := i) (j := j)
    C.space.property (Patch.Along.of_eq hv)
  refine ⟨(v ≫ (D.atlas .formal).incl i).base w, ?_⟩
  erw [← comp_base_apply, Category.assoc, h1, Category.assoc, comp_base_apply, hw]
  exact he

private def extend (U : ModelOpen r) (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ t = r) :
    ModelOpen t :=
  { U with j := U.j ≫ f, opened := IsOpenImmersion.comp _ _,
           base_eq := by rw [Category.assoc, hf, U.base_eq] }

private def addChart (U : ModelOpen t) : ModelCover t where
  I := Option E.I
  U := fun i => i.elim U E.U
  cover y := by
    obtain ⟨i, hi⟩ := E.cover y
    exact ⟨some i, hi⟩

private theorem inclusion_open [IsProper t] (f : X ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ t = r) (i : D.I) :
    TauCeti.PreAdicSpace.IsOpenImmersion
      ((D.atlas .formal).incl i ≫ (D.map E .formal f hf).hom) := by
  let A := addChart E (extend (D.U i) f hf)
  have along : ((D.atlas .formal).U i).Along ((A.atlas .formal).U none) f (𝟙 _) (𝟙 _) := by
    intro x
    obtain ⟨B, u, hu, hx, _⟩ :=
      Local.near ((D.atlas .formal).U i).adic isOpen_univ (Set.mem_univ x)
    refine ⟨B, u, hu, hx, ?_⟩
    erw [Category.comp_id]
    let z : B.space ⟶ ((D.U i).domain .formal).space := ObjectProperty.homMk u
    change (sp (((D.U i).domain .formal).fn z) ≫ (D.U i).generic) ≫ f =
      sp (((D.U i).domain .formal).fn z) ≫ sp (algebraMap (D.U i).R (D.U i).A) ≫ (D.U i).j ≫ f
    rw [Category.assoc, ModelOpen.generic, Category.assoc]
  have he := (D.covered A .formal .formal f hf).over.restrict (i := i) (j := none)
    ((D.atlas .formal).U i).adic along
  erw [Category.id_comp, Category.id_comp] at he
  have h : D.map A .formal f hf ≫ (A.iso E .formal .formal).hom = D.map E .formal f hf := by
    have h1 := (D.covered A .formal .formal f hf).over.comp
      (A.covered E .formal .formal _ (Category.id_comp t)).over
    rw [Category.comp_id] at h1
    exact h1.unique (D.covered E .formal .formal f hf).over
  erw [← h, ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, he]
  exact @TauCeti.PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _
    ((A.atlas .formal).incl_open none) (inferInstanceAs
      (TauCeti.PreAdicSpace.IsOpenImmersion (A.iso E .formal .formal).hom.hom))

end Centres

section Images

open TauCeti
open AOmega.Specialization (point)

private theorem iso_range {X Y W : AdicSpace.{0}} (e : X ≅ Y) (m : Y ⟶ W) (w : W.obj) :
    w ∈ Set.range (e.hom ≫ m).hom.base ↔ w ∈ Set.range m.hom.base := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e.hom.hom.base x, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨e.inv.hom.base y, ?_⟩
    erw [← PreAdicSpace.comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom _
      e.inv (e.hom ≫ m), e.inv_hom_id_assoc]

variable {A : Sm} (j : Spec A.obj ⟶ Z) [IsOpenImmersion j] (s : Smooth g) [IsProper g]

/-- Paper: Complete I.3.5.3.2, p. 103. A completed integral open embeds as an open
adic subspace of the formal generic fibre of the proper model. -/
theorem completedChart_open : PreAdicSpace.IsOpenImmersion (completedChart g d j s).hom := by
  have := modelChart_open g d j
  have h := @inclusion_open _ _ _ _ _ _ _ _ (chartCover c A) (model d g s)
    (modelProper d g) (modelChart g d j) this (modelChart_over g d j) ()
  erw [completedChart, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    chartRigidIso_hom, Category.assoc]
  have ho : PreAdicSpace.IsOpenImmersion
      (AOmega.Specialization.inclusion (chartCover c A) () ≫
       (@ModelCover.map _ _ _ _ _ _ _ _ (chartCover c A) (model d g s) (modelProper d g)
        .formal (modelChart g d j) (modelChart_over g d j)).hom) := h
  have h₀ : PreAdicSpace.IsOpenImmersion (Period.coordinates c A).iso.inv.hom := inferInstance
  have h₁ : PreAdicSpace.IsOpenImmersion (chartOpen c A).chartIso.hom.hom := inferInstance
  exact @PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _ h₀
    (@PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _ h₁ ho)

/-- Paper: Complete I.3.5.3.2, p. 103. Membership is tested on the centre in the
original integral scheme. In particular the test applies to finite intersections. -/
theorem completedChart_mem (x : (model d g s).rigid.obj) :
    x ∈ Set.range (completedChart g d j s).hom.base ↔ π (point (model d g s) x) ∈ Set.range j := by
  have hi := modelChart_open g d j
  let e := (Period.coordinates c A).iso.symm ≪≫ chartRigidIso c A
  let m := @ModelCover.map _ _ _ _ _ _ _ _ (chartCover c A) (model d g s) (modelProper d g)
    .formal (modelChart g d j) (modelChart_over g d j)
  have eq : completedChart g d j s = e.hom ≫ m := (Category.assoc _ _ _).symm
  erw [eq, iso_range e m x]
  have hr := @formal_range _ _ _ _ _ _ _ _ (chartCover c A) (model d g s) inferInstance
    (modelProper d g) (modelChart g d j) hi (modelChart_over g d j) x
  erw [modelChart_range g d j] at hr
  exact hr

end Images

section FramedAtlas

open AOmega.Specialization (point)

private theorem mem_open (s : Smooth g) [IsProper g] {U : Z.Opens} (hu : IsAffineOpen U)
    (x : (model d g s).rigid.obj) :
    x ∈ Set.range (completedChart g d (A := integralRing g s hu) hu.fromSpec s).hom.base ↔
      π (point (model d g s) x) ∈ U := by
  have h := @completedChart_mem _ _ g _ _ d (integralRing g s hu) hu.fromSpec
    hu.isOpenImmersion_fromSpec s inferInstance x
  erw [hu.range_fromSpec] at h
  exact h

private theorem framed_cover (s : Smooth g) (h : IsProper g) :
    ∃ W : FiniteAffines Z, ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i)) := by
  let P (U : Z.Opens) := ∀ x ∈ U, ∃ V : Z.Opens, x ∈ V ∧ IsAffineOpen V ∧
    Nonempty (VerySmallFrame Γ(Z, V))
  have ht : P ⊤ := by
    refine induction_on_framed g s h P (fun _ hx => False.elim hx) ?_ ?_
    · rintro U V hu hv _ x (hx | hx)
      · exact hu x hx
      · exact hv x hx
    · exact fun U hu frame _ hx => ⟨U, hx, hu, ⟨frame⟩⟩
  choose V hv ha hf using fun x : Z => ht x trivial
  obtain ⟨D, -⟩ := integral_cover g s h
  obtain ⟨t, he⟩ := D.compact.elim_finite_subcover (fun x => (V x : Set Z))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  refine ⟨⟨D.separated, ↥t, fun i => V i, fun i => ha i, ?_⟩, fun i => hf i⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (he (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

/-- Paper: Complete I.3.5.3.2, p. 103. Finite framed cover of the original scheme
whose completed charts cover the actual rigid space. -/
theorem framed_atlas (s : Smooth g) [h : IsProper g] :
    ∃ W : FiniteAffines Z, (∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i))) ∧
      ∀ x : (model d g s).rigid.obj, ∃ i, x ∈ Set.range (completedChart g d
        (A := integralRing g s (W.affine i)) (W.affine i).fromSpec s).hom.base := by
  obtain ⟨W, hw⟩ := framed_cover g s h
  refine ⟨W, hw, fun x => ?_⟩
  obtain ⟨i, hi⟩ := W.covers (π (point (model d g s) x))
  exact ⟨i, (mem_open g d s (W.affine i) x).mpr hi⟩

/-- Paper: Complete I.3.5.3.2, p. 103. The completed chart of an affine intersection
has precisely the intersection of the completed images as range. -/
theorem completed_overlap (s : Smooth g) [IsProper g] (W : FiniteAffines Z)
    (t : W.intersections) (x : (model d g s).rigid.obj) :
    x ∈ Set.range (completedChart g d (A := integralRing g s (W.affine_meet t))
      (W.affine_meet t).fromSpec s).hom.base ↔
    ∀ i : t.val, x ∈ Set.range (completedChart g d (A := integralRing g s (W.affine i))
      (W.affine i).fromSpec s).hom.base := by
  refine (mem_open g d s (W.affine_meet t) x).trans ?_
  rw [← SetLike.mem_coe, FiniteAffines.meet, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  exact forall_congr' fun i => (mem_open g d s (W.affine i) x).symm

end FramedAtlas

section Descent

universe u

/-- A five-term portion of two exact sequences with commuting vertical maps. -/
@[expose] def ExactRows (A B C D E : Arrow AddCommGrpCat.{u}) : Prop :=
  ∃ (f : A.left →+ B.left) (k : B.left →+ C.left) (l : C.left →+ D.left)
    (m : D.left →+ E.left) (F : A.right →+ B.right) (K : B.right →+ C.right)
    (L : C.right →+ D.right) (M : D.right →+ E.right),
    F.comp A.hom.hom = B.hom.hom.comp f ∧ K.comp B.hom.hom = C.hom.hom.comp k ∧
    L.comp C.hom.hom = D.hom.hom.comp l ∧ M.comp D.hom.hom = E.hom.hom.comp m ∧
    Function.Exact f k ∧ Function.Exact k l ∧ Function.Exact l m ∧
    Function.Exact F K ∧ Function.Exact K L ∧ Function.Exact L M

private theorem middle {A B C D E : Arrow AddCommGrpCat.{u}} (h : ExactRows A B C D E)
    (ha : IsIso A.hom) (hb : IsIso B.hom) (hd : IsIso D.hom) (he : IsIso E.hom) :
    IsIso C.hom := by
  obtain ⟨f, k, l, m, F, K, L, M, r, t, v, w, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  rw [ConcreteCategory.isIso_iff_bijective] at ha hb hd he ⊢
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f k l m F K L M _ _ _ _ _ r t v w e₁ e₂ e₃ e₄ e₅ e₆ ha.surjective hb hd he.injective

/-- The vertical map on the two components of a Mayer–Vietoris row. -/
@[expose] def pair (A B : Arrow AddCommGrpCat.{u}) : Arrow AddCommGrpCat.{u} :=
  Arrow.mk (AddCommGrpCat.ofHom (A.hom.hom.prodMap B.hom.hom))

private theorem pair_iso {A B : Arrow AddCommGrpCat.{u}} (ha : IsIso A.hom) (hb : IsIso B.hom) :
    IsIso (pair A B).hom := by
  rw [ConcreteCategory.isIso_iff_bijective] at ha hb ⊢
  exact ha.prodMap hb

/-- Paper: Complete I.3.5.3.2, p. 103. Mayer–Vietoris compatibility for a comparison.
Index zero is the zero term before ordinary cohomology, and index n+1 is degree n.
No vanishing of higher cohomology on the overlaps is required. -/
@[expose] def MayerVietoris (F : Z.Opens → ℕ → Arrow AddCommGrpCat.{u}) : Prop :=
  (∀ n, IsIso (F ⊥ n).hom) ∧ (∀ U, IsIso (F U 0).hom) ∧
    ∀ U V n, ExactRows (pair (F U n) (F V n)) (F (U ⊓ V) n)
      (F (U ⊔ V) (n + 1)) (pair (F U (n + 1)) (F V (n + 1))) (F (U ⊓ V) (n + 1))

/-- Paper: Complete I.3.5.3.2, p. 103. Descend a comparison of cohomology theories
from the framed principal refinements to the entire smooth proper scheme. -/
theorem descend (s : Smooth g) (h : IsProper g) (F : Z.Opens → ℕ → Arrow AddCommGrpCat.{u})
    (mv : MayerVietoris F)
    (localIso : ∀ U : Z.Opens, IsAffineOpen U → VerySmallFrame Γ(Z, U) →
      ∀ n, IsIso (F U (n + 1)).hom) : ∀ n, IsIso (F ⊤ n).hom := by
  refine induction_on_framed g s h (fun U => ∀ n, IsIso (F U n).hom) mv.1 ?_ ?_
  · rintro U V hu hv hw (_ | n)
    · exact mv.2.1 _
    exact middle (mv.2.2 U V n) (pair_iso (hu n) (hv n)) (hw n)
      (pair_iso (hu _) (hv _)) (hw _)
  · rintro U hu frame (_ | n)
    · exact mv.2.1 _
    exact localIso U hu frame n

end Descent

section Applications

open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport

/-- Paper: Complete I.3.5.3.2, p. 103. The supported comparison on the integral
tensor rings descends as soon as its two rows satisfy Mayer–Vietoris. This does not
assert invariance of the punctured spectrum under completion. -/
theorem support_descent (s : Smooth g) (h : IsProper g) (k : ℕ)
    (F : Z.Opens → ℕ → Arrow AddCommGrpCat.{1}) (mv : MayerVietoris F)
    (chart : ∀ (U : Z.Opens) (_ : IsAffineOpen U) (_ : VerySmallFrame Γ(Z, U)) (n : ℕ),
      Nonempty (F U (n+1) ≅ Arrow.mk (HomologicalComplex.homologyMap
        ((supported p.val (etale.{0} (p.val ^ k))).map
          ((LiftConstants.unit p.val).app (CommRingCat.of (O ⊗[ℤ] Γ(Z, U))))) n))) :
    ∀ n, IsIso (F ⊤ n).hom := by
  refine descend g s h F mv ?_
  intro U hu frame n
  have : NeZero (p.val ^ k) := ⟨pow_ne_zero k p.property.ne_zero⟩
  have := Support.support_completion p.val (p.val ^ k) (CommRingCat.of (O ⊗[ℤ] Γ(Z, U)))
  exact (Arrow.isIso_hom_iff_isIso_of_isIso (chart U hu frame n).some.hom).mpr inferInstance

/-- Paper: Complete I.3.5.3.2, p. 103. Precise residual descent input at a fixed
coefficient level. The identifications are isomorphisms of arrows, so they constrain
the comparison maps as well as their source and target groups. -/
@[expose] def FormalDescent (s : Smooth g) (k : ℕ) : Prop :=
  ∃ F : Z.Opens → ℕ → Arrow AddCommGrpCat.{2}, MayerVietoris F ∧
    (∀ (U : Z.Opens) (hu : IsAffineOpen U) (_ : VerySmallFrame Γ(Z, U)) (n : ℕ),
      Nonempty (F U (n+1) ≅ Arrow.mk
        ((fibreComparison c (integralRing g s hu) n).app (coefficients p k)))) ∧
    ∀ n, Nonempty (F ⊤ (n+1) ≅ Arrow.mk (finiteMap d g s k n))

/-- Paper: Complete I.3.5.3.2, p. 103. Comparison on the actual model, conditional on
formal descent and framed affinoid comparison only at the given finite precision. -/
theorem finiteMap_iso (s : Smooth g) (h : IsProper g) (k : ℕ)
    (glue : FormalDescent g d s k)
    (framed : ∀ (A : Sm) (_ : VerySmallFrame A.obj) (n : ℕ),
      IsIso ((fibreComparison c A n).app (coefficients p k))) (n : ℕ) :
    IsIso (finiteMap d g s k n) := by
  obtain ⟨F, mv, localEq, globalEq⟩ := glue
  apply (Arrow.isIso_hom_iff_isIso_of_isIso (globalEq n).some.hom).mp
  apply descend g s h F mv
  intro U hu frame i
  exact (Arrow.isIso_hom_iff_isIso_of_isIso (localEq U hu frame i).some.hom).mpr
    (framed (integralRing g s hu) frame i)

end Applications

section Transport

private theorem analytic_iso {l : ℕ} [Fact l.Prime] {X Y : Scheme.{0}}
    {r : X ⟶ Spec (CommRingCat.of ℂ_[l])} {t : Y ⟶ Spec (CommRingCat.of ℂ_[l])}
    (D : SchemeCover r) (E : SchemeCover t) (e : X ≅ Y) (he : e.hom ≫ t = r) (n : ℕ) :
    IsIso (analyticPullback D E e.hom he n) := by
  have hi : e.inv ≫ r = t := by rw [← he, e.inv_hom_id_assoc]
  let u : D.space ≅ E.space :=
    { hom := D.map E e.hom he
      inv := E.map D e.inv hi
      hom_inv_id := by simp only [SchemeCover.map_comp, e.hom_inv_id, SchemeCover.map_id]
      inv_hom_id := by simp only [SchemeCover.map_comp, e.inv_hom_id, SchemeCover.map_id] }
  let A : FiniteStage.Chart D.space :=
    ⟨locallyNoetherian D, _, rfl, _, AnalyticEtale.baseIsTerminal (locallyNoetherian D)⟩
  let B : FiniteStage.Chart E.space :=
    ⟨locallyNoetherian E, _, rfl, _, AnalyticEtale.baseIsTerminal (locallyNoetherian E)⟩
  rw [analyticPullback_def]
  exact (A.transport B u n).isIso_inv

/-- Paper: Complete I.3.5.3.2, p. 103. The model map and the master comparison for
any presentation of the geometric generic fibre are equivalent tests. -/
theorem finiteMap_iff (s : Smooth g)
    (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N))) (k n : ℕ) :
    IsIso (finiteMap d g s k n) ↔ IsIso (algToAnEtale E k n) := by
  let D := (model d g s).genericCover
  have he : (fibreIso d g).hom ≫ pullback.snd g (EtaleComparison.padicSpec p N) =
      pullback.snd (structureMap d g) η := (pasted d g).isoPullback_hom_snd
  have ha := analytic_iso D E (fibreIso d g) he n
  have hi : IsIso ((analyticPullback D E (fibreIso d g).hom he n).app (coefficients p k)) :=
    ((@asIso _ _ _ _ _ ha).app (coefficients p k)).isIso_hom
  have e : finiteMap d g s k n = algToAnEtale E k n ≫
      (analyticPullback D E (fibreIso d g).hom he n).app (coefficients p k) :=
    algToAnEtale_natural D E (fibreIso d g).hom he k n
  rw [e]
  exact @isIso_comp_right_iff _ _ _ _ _ _ _ hi

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Smooth proper specialization of the finite
comparison field of the master assembly, for every cover of the geometric generic fibre. -/
theorem finiteComparison (s : Smooth g) (h : IsProper g)
    (E : SchemeCover (pullback.snd g (EtaleComparison.padicSpec p N)))
    (glue : ∀ k, FormalDescent g d s k)
    (framed : ∀ (A : Sm) (_ : VerySmallFrame A.obj) (n : ℕ), IsIso (fibreComparison c A n))
    (n : ℕ) : ProperBetaMaster.FiniteComparison p g E n := by
  intro k
  refine (finiteMap_iff g d s E k n).mp (finiteMap_iso g d s h k (glue k) ?_ n)
  intro A frame i
  have := framed A frame i
  infer_instance

end Transport

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticModel
