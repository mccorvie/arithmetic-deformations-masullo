module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Centres
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral

/-!
# Scalars on a formal generic fibre

The projections of the unit balls glue over the valuation ring. Pulling
back functions on the base affinoid gives the scalar map into integral
sections, and shows that p is a unit on all analytic charts over the fibre.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TopologicalSpace
open Analytification PreAdicSpace Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

namespace Specialization

local notation "ball" U:max => Window.patch (ModelOpen.window U Side.formal)

/-- The structural morphism on the generic fibre of an affine model open. -/
def chartBase (U : ModelOpen p) : (ball U).X ⟶ (ground K).space.obj :=
  (U.chartIso.inv ≫ U.P.incl 0 ≫ U.P.projection).hom

/-- The structural map on the chosen chart. -/
theorem chartBase_def (U : ModelOpen p) :
    chartBase U = (U.chartIso.inv ≫ U.P.incl 0 ≫ U.P.projection).hom := by rfl

section

private theorem chartBase_eq (U : ModelOpen p) {B : Test}
    (a : B.space.obj ⟶ (ball U).X) :
    (ball U).alg a ≫ p = sp ((Test.pull
      (ObjectProperty.homMk (a ≫ chartBase U) : B.space ⟶ (ground K).space)
      ).toRingHom.comp (𝒪[K]).subtype) := by
  let b : B.space ⟶ (U.domain .formal).space := ObjectProperty.homMk a
  have h : U.generic ≫ p = sp ((algebraMap K U.A).comp (𝒪[K]).subtype) :=
    (U.window .formal).base_eq
  change (sp ((U.domain .formal).fn b) ≫ U.generic) ≫ p = _
  rw [Category.assoc, h, ← sp_comp]
  apply congrArg sp
  apply RingHom.ext
  intro t
  change U.P.eval 0 (b ≫ U.chartIso.inv) (algebraMap K U.A t.val) =
    (Test.pull (b ≫ U.chartIso.inv ≫ U.P.incl 0 ≫ U.P.projection)).toRingHom t.val
  have e := U.P.projection_apply ((b ≫ U.chartIso.inv) ≫ U.P.incl 0) t.val
  rw [Presentation.functions_incl] at e
  rw [Category.assoc, Category.assoc] at e
  exact e.symm

private theorem ground_ext {B : Test} {r s : B.space ⟶ (ground K).space}
    (h : (Test.pull r).toRingHom.comp (𝒪[K]).subtype =
      (Test.pull s).toRingHom.comp (𝒪[K]).subtype) : r = s := by
  apply Test.pull_injective
  apply Pair.Hom.ext
  let a : K →+* B.R := (Test.pull r).toRingHom
  let b : K →+* B.R := (Test.pull s).toRingHom
  exact (show a = b from IsLocalization.ringHom_ext (nonZeroDivisors 𝒪[K]) h)

private theorem chartBase_compat (U : ModelOpen p) (V : ModelOpen q)
    (f : Y ⟶ Z) (hf : f ≫ q = p) {T : PreAdicSpace.{0}} (ht : isAdic T)
    {a : T ⟶ (ball U).X} {b : T ⟶ (ball V).X} (he : (ball U).Along (ball V) f a b) :
    a ≫ chartBase U = b ≫ chartBase V := by
  apply hom_ext_of_forall_exists_isOpenImmersion ht.isSheafy
  intro x
  obtain ⟨B, u, hu, hx, e⟩ := he x
  refine ⟨_, u, hu, hx, ?_⟩
  have h := congrArg (fun t => t ≫ q) e
  rw [Category.assoc, hf, chartBase_eq, chartBase_eq] at h
  let r : B.space ⟶ (ground K).space := ObjectProperty.homMk ((u ≫ a) ≫ chartBase U)
  let s : B.space ⟶ (ground K).space := ObjectProperty.homMk ((u ≫ b) ≫ chartBase V)
  have eq : r = s := ground_ext (sp_inj h)
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun k : B.space ⟶ (ground K).space => k.hom) eq

end

variable (D : ModelCover p) (E : ModelCover q)

section

private theorem base_exists : ∃ v : D.rigid.obj ⟶ (ground K).space.obj,
    ∀ i, inclusion D i ≫ v = chartBase (D.U i) := by
  apply Local.glue D.rigid.property (inclusion D) (fun i => chartBase (D.U i))
    (D.atlas .formal).cover
  intro i j T ht a b e
  exact chartBase_compat (D.U i) (D.U j) (𝟙 Y) (Category.id_comp p) ht
    ((D.atlas .formal).match_of_eq (i := i) (j := j) ht e)

end

/-- The structural adic map to Spa(K, 𝒪[K]). -/
def rigidBase : D.rigid ⟶ (ground K).space := ObjectProperty.homMk (base_exists D).choose

theorem rigidBase_chart (i : D.I) : inclusion D i ≫ (rigidBase D).hom = chartBase (D.U i) :=
  (base_exists D).choose_spec i

theorem rigidBase_natural [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    D.map E .formal f hf ≫ rigidBase E = rigidBase D := by
  apply ObjectProperty.hom_ext
  apply hom_ext_of_jointly_surjective D.rigid.property.isSheafy (inclusion D)
    (D.atlas .formal).cover
  intro i
  apply hom_ext_of_forall_exists_isOpenImmersion ((D.U i).window .formal).patch.adic.isSheafy
  intro x
  obtain ⟨j, B, a, b, ha, hx, h⟩ := D.covered E .formal .formal f hf i x
  change B.space.obj ⟶ (ball (D.U i)).X at a
  change E.I at j
  change B.space.obj ⟶ (ball (E.U j)).X at b
  have he : a ≫ inclusion D i ≫ (D.map E .formal f hf).hom = b ≫ inclusion E j :=
    (D.covered E .formal .formal f hf).over.restrict (i := i) (j := j) B.space.property h
  have hb := chartBase_compat (D.U i) (E.U j) f hf B.space.property h
  refine ⟨_, a, ha, hx, ?_⟩
  let m : D.rigid ⟶ E.rigid := D.map E .formal f hf
  change a ≫ inclusion D i ≫ m.hom ≫ (rigidBase E).hom =
    a ≫ inclusion D i ≫ (rigidBase D).hom
  change a ≫ inclusion D i ≫ m.hom = _ at he
  rw [← Category.assoc (inclusion D i),
    ← Category.assoc a, he, Category.assoc, rigidBase_chart, rigidBase_chart]
  exact hb.symm

section

private def baseScalars (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] :
    K →+* (ground K).space.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) :=
  let B := ground K
  let P := B.sheaf.exists_compatible_isSheaf.choose
  let hP := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  let f := (AdicSpace.ofPairIsoOfPresentation B.pair B.sheaf P hP).hom.hom
  presentationLimitAppTop P B.pair.plus
    B.pair.isRingOfIntegralElements.isPowerBounded_of_mem hP f

private theorem baseScalars_mem_plus (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a : 𝒪[K]) :
    baseScalars K a.val ∈ (ground K).space.obj.plusSubring ⊤ := by
  let B := ground K
  let P := B.sheaf.exists_compatible_isSheaf.choose
  let hP := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  let f := (AdicSpace.ofPairIsoOfPresentation B.pair B.sheaf P hP).hom.hom
  have h : a.val ∈ (base K).plus := by rw [base_plus]; exact a.property
  exact presentationLimitAppTop_mem_plus P B.pair.plus
    B.pair.isRingOfIntegralElements.isPowerBounded_of_mem hP f h

end

/-- Canonical scalars on the ground affinoid, defined explicitly via
`presentationLimitAppTop` on the chosen compatible presentation and restricted
to the valuation ring. -/
def groundScalars (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    𝒪[K] →+* adicPlus.obj (op (ground K).space) :=
  ((baseScalars K).comp (𝒪[K]).subtype).codRestrict
    ((ground K).space.obj.plusSubring ⊤) (baseScalars_mem_plus K)

/-- The canonical ground scalar map evaluates via `presentationLimitAppTop` on
the chosen compatible presentation of `ground K`. -/
theorem groundScalars_val (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a : 𝒪[K]) :
    (show (ground K).space.obj.plusSubring ⊤ from groundScalars K a).val =
    presentationLimitAppTop
      (ground K).sheaf.exists_compatible_isSheaf.choose (ground K).pair.plus
      (ground K).pair.isRingOfIntegralElements.isPowerBounded_of_mem
      (ground K).sheaf.exists_compatible_isSheaf.choose_spec.1
      (AdicSpace.ofPairIsoOfPresentation (ground K).pair (ground K).sheaf
        (ground K).sheaf.exists_compatible_isSheaf.choose
        (ground K).sheaf.exists_compatible_isSheaf.choose_spec.1).hom.hom a.val := by rfl

/-- The canonical input for the period sheaf on a model cover. -/
def scalars : 𝒪[K] →+* adicPlus.obj (op D.rigid) :=
  (adicPlus.map (rigidBase D).op).hom.comp (groundScalars K)

theorem scalars_natural [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (adicPlus.map (D.map E .formal f hf).op).hom.comp (scalars E) = scalars D := by
  let m : D.rigid ⟶ E.rigid := D.map E .formal f hf
  change (adicPlus.map m.op).hom.comp (scalars E) = scalars D
  have e : m ≫ rigidBase E = rigidBase D := rigidBase_natural D E f hf
  unfold scalars
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← op_comp, e]

/-- A nonzero integer of the field acts invertibly on all analytic functions. -/
theorem scalar_unit {X : AdicSpace.{0}} (u : X ⟶ (ground K).space)
    (l : ℕ) (hl : (l : K) ≠ 0) :
    IsUnit (l : X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤)) := by
  let r : K →+* X.obj.toRingPresheafedSpace.presheaf.obj (op ⊤) :=
    u.hom.appTop.comp (baseScalars K)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hl).map r

/-- Structural scalars on a model cover are pulled back from the canonical
ground scalars along the model base map. -/
theorem scalars_eq :
    scalars D = (adicPlus.map (rigidBase D).op).hom.comp (groundScalars K) := by
  rfl

end Specialization

end Masullo.Foundations.PrismaticSite.AOmega
