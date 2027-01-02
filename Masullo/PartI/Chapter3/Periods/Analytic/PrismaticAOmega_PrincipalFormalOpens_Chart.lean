module

public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Site

/-!
# Specialization in the coordinates of a smooth affine model

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. Let `E` be a smooth
`ℤ`-algebra. The bound-one chart of an algebraic presentation of `𝒪_C ⊗ E` covers the formal generic
fibre. On this chart the specialization of a point is the prime of the functions in `𝒪_C ⊗ E` of
absolute value less than one.

* `chartOpen`, `chartCover`: the affine model with the presentation of `Period.coordinates`.
* `coordinateRigidIso`: the resulting coordinates on the generic fibre of `smoothModel c E`.
* `coordinateRigidIso_natural`, `coordinateRigidIso_scalars`: compatibility with maps of smooth
  algebras and with scalars.
* `coordinateRigidIso_specialization`: the formula for the specialization map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber
open Analytification AnalyticSite ProEtale PreAdicSpace AOmega.Specialization
open AOmega.GlobalComparison
open AlgebraicGeometry (Scheme Spec)
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

private def openIso {X Y : AdicSpace.{0}} (f : X.obj ⟶ Y.obj)
    (hf : IsOpenImmersion f) (h : Function.Surjective f.base) : X ≅ Y := by
  let e : Y.obj ⟶ Y.obj := 𝟙 _
  have he : Set.range e.base ⊆ Set.range f.base := fun y _ => h y
  let g := IsOpenImmersion.lift f (𝟙 Y.obj) he
  have hg : g ≫ f = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨ObjectProperty.homMk f, ObjectProperty.homMk g,
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ hg⟩
  change f ≫ g = 𝟙 _
  rw [← cancel_mono f, Category.assoc, hg, Category.comp_id, Category.id_comp]

private theorem openIso_hom {X Y : AdicSpace.{0}} (f : X.obj ⟶ Y.obj)
    (hf : IsOpenImmersion f) (h : Function.Surjective f.base) :
    (openIso f hf h).hom.hom = f := rfl

private theorem comap_lt_one {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (v : Spv B) (a : A) :
    (ValuationSpectrum.comap φ v).valuation a < 1 ↔ v.valuation (φ a) < 1 := by
  rw [← not_le, ← not_le, ← map_one (ValuationSpectrum.comap φ v).valuation,
    ← map_one v.valuation, ValuationSpectrum.valuation_le_iff, ValuationSpectrum.valuation_le_iff,
    ValuationSpectrum.comap_vle, map_one]

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "O" => 𝒪[Cyclo.C c]
local notation "coord" => Period.coordinates c E
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)

/-- The affine model with the algebraic presentation of the period coordinates. -/
@[expose] def chartOpen : ModelOpen (Analytification.sp ψ) where
  R := O ⊗[ℤ] E.obj
  j := 𝟙 _
  base_eq := Category.id_comp _
  π := l.val
  hπ := by rw [Subring.coe_natCast]; exact Period.pseudo c
  A := (coord).D
  loc := by rw [map_natCast]; infer_instance
  P := (coord).P
  M := by rw [map_natCast]; exact (coord).M

/-- The cover of the affine model by itself. -/
@[expose] def chartCover : ModelCover (Analytification.sp ψ) where
  I := Unit
  U _ := chartOpen c E
  cover y := ⟨(), y, rfl⟩

private theorem chart_surjective :
    Function.Surjective (inclusion (chartCover c E) ()).base := fun y => by
  obtain ⟨⟨⟩, hy⟩ := ((chartCover c E).atlas .formal).cover y
  exact hy

/-- The bound-one chart is the whole generic fibre. -/
def chartRigidIso : ((coord).P.chart 0).space ≅ (chartCover c E).rigid :=
  (chartOpen c E).chartIso ≪≫
    openIso (X := ((chartOpen c E).domain .formal).space) (Y := (chartCover c E).rigid)
      (inclusion (chartCover c E) ()) (inclusion_open _ _) (chart_surjective c E)

theorem chartRigidIso_hom : (chartRigidIso c E).hom.hom =
    (chartOpen c E).chartIso.hom.hom ≫ inclusion (chartCover c E) () := by rfl

/-- The coordinates on the generic fibre of the chosen cover. -/
def coverRigidIso : (chartCover c E).rigid ≅ affineGeneric c E :=
  (chartRigidIso c E).symm ≪≫ (coord).iso

theorem chartRigidIso_cover :
    (chartRigidIso c E).hom ≫ (coverRigidIso c E).hom = (coord).iso.hom :=
  Iso.hom_inv_id_assoc _ _

/-- Paper: Complete I.3.5.3.1, p. 102. The coordinates on the generic fibre of the smooth affine
model given by the period chart. -/
def coordinateRigidIso : (smoothModel c E).rigid ≅ affineGeneric c E :=
  rigidChange c (smoothModel c E) (chartCover c E) ≪≫ coverRigidIso c E

section Scalars

private theorem coverRigidIso_scalars :
    (adicPlus.map (coverRigidIso c E).inv.op).hom.comp (scalars (chartCover c E)) =
      affineGenericScalars c E := by
  have he : (chartRigidIso c E).hom ≫ rigidBase (chartCover c E) =
      (coord).P.incl 0 ≫ (coord).P.projection := by
    let U := chartOpen c E
    apply ObjectProperty.hom_ext
    change (U.chartIso.hom.hom ≫ inclusion (chartCover c E) ()) ≫
      (rigidBase (chartCover c E)).hom = (U.P.incl 0 ≫ U.P.projection).hom
    erw [Category.assoc, rigidBase_chart, chartBase_def]
    exact congrArg (fun r : (U.P.chart 0).space ⟶ (ground c.C).space => r.hom)
      (U.chartIso.hom_inv_id_assoc (U.P.incl 0 ≫ U.P.projection))
  erw [affineGenericScalars_coordinate, scalars_eq, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
    ← Functor.map_comp, ← op_comp, coverRigidIso, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, he, Category.assoc]
  rfl

/-- The coordinates are compatible with the scalars of the glued generic fibre. -/
theorem coordinateRigidIso_scalars :
    (adicPlus.map (coordinateRigidIso c E).hom.op).hom.comp (affineGenericScalars c E) =
      scalars (smoothModel c E) := by
  erw [← coverRigidIso_scalars, ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← op_comp, coordinateRigidIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact PullbackClosure.formalMap_scalars c (smoothModel c E) (chartCover c E)
    (𝟙 _) (Category.id_comp _)

end Scalars

section Natural

variable {E} {B : smoothZ.FullSubcategory} (u : E ⟶ B)

local notation "X₀" => Period.coordinates c E
local notation "X₁" => Period.coordinates c B

private theorem boundedAlong :
    ((chartOpen c B).window .formal).patch.Along ((chartOpen c E).window .formal).patch
      (smoothModelMap c u) (chartOpen c B).chartIso.hom.hom
      (((X₀).boundedMap (X₁) u ≫ (chartOpen c E).chartIso.hom).hom) := by
  apply Patch.Along.of_eq (B := (X₁).P.chart 0)
  let v := (X₀).boundedMap (X₁) u
  let i := (chartOpen c E).chartIso
  let j := (chartOpen c B).chartIso
  change (Analytification.sp ((X₁).P.eval 0 (j.hom ≫ j.inv)) ≫
      Analytification.sp (algebraMap (O ⊗[ℤ] B.obj) (X₁).D) ≫ 𝟙 _) ≫ smoothModelMap c u =
    Analytification.sp ((X₀).P.eval 0 ((v ≫ i.hom) ≫ i.inv)) ≫
      Analytification.sp (algebraMap (O ⊗[ℤ] E.obj) (X₀).D) ≫ 𝟙 _
  have hv := congrArg ((X₀).P.functions (B := (X₁).P.chart 0)) ((X₀).boundedMap_incl (X₁) u)
  rw [Presentation.functions_incl, Presentation.functions_map, Presentation.functions_chart] at hv
  erw [j.hom_inv_id, Presentation.eval_id, Category.assoc v, i.hom_inv_id,
    Category.comp_id, Category.comp_id, Category.comp_id, hv, smoothModelMap,
    Category.assoc, ← sp_comp, ← sp_comp, ← sp_comp]
  apply congrArg Analytification.sp
  exact RingHom.ext fun z => congrArg ((X₁).P.point 0) (((X₀).genericMap_apply (X₁) u z).symm)

private theorem chartRigid_natural :
    (chartRigidIso c B).hom ≫
      formalMap (chartCover c B) (chartCover c E) _ (smoothModelMap_over c u) =
    (X₀).boundedMap (X₁) u ≫ (chartRigidIso c E).hom := by
  have h := (formalCovered (chartCover c B) (chartCover c E) _
    (smoothModelMap_over c u)).over.restrict (i := ()) (j := ()) ((X₁).P.chart 0).space.property
      (boundedAlong c u)
  apply ObjectProperty.hom_ext
  erw [← Category.assoc, ObjectProperty.FullSubcategory.comp_hom, Category.assoc] at h
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← Category.assoc]
  exact h

private theorem coverRigid_natural :
    formalMap (chartCover c B) (chartCover c E) _ (smoothModelMap_over c u) ≫
      (coverRigidIso c E).hom =
    (coverRigidIso c B).hom ≫ affineGenericMap c u := by
  rw [← cancel_epi (chartRigidIso c B).hom, ← Category.assoc, chartRigid_natural]
  change (_ ≫ (chartRigidIso c E).hom) ≫ (chartRigidIso c E).inv ≫ (X₀).iso.hom =
    (chartRigidIso c B).hom ≫ ((chartRigidIso c B).inv ≫ (X₁).iso.hom) ≫ _
  erw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc (chartRigidIso c B).inv,
    Iso.hom_inv_id_assoc]
  exact ((X₀).natural (X₁) u).symm

/-- The coordinates are natural for all maps of smooth algebras. -/
theorem coordinateRigidIso_natural :
    smoothFormalMap c u ≫ (coordinateRigidIso c E).hom =
      (coordinateRigidIso c B).hom ≫ affineGenericMap c u := by
  have h : smoothFormalMap c u ≫ (rigidChange c (smoothModel c E) (chartCover c E)).hom =
      (rigidChange c (smoothModel c B) (chartCover c B)).hom ≫
        formalMap (chartCover c B) (chartCover c E) _ (smoothModelMap_over c u) :=
    Atlas.comparison_natural _ _ _ _ (formalCovered _ _ _ (smoothModelMap_over c u))
      (formalCovered _ _ _ (smoothModelMap_over c u))
  change _ ≫ (rigidChange c (smoothModel c E) (chartCover c E)).hom ≫
      (coverRigidIso c E).hom =
    ((rigidChange c (smoothModel c B) (chartCover c B)).hom ≫ (coverRigidIso c B).hom) ≫ _
  erw [← Category.assoc, h, Category.assoc, Category.assoc, coverRigid_natural]

end Natural

section Point

/-- On the bound-one chart a function lies in the specialization of a point if its value has
absolute value less than one. -/
private theorem chart_point (f : O ⊗[ℤ] E.obj) (z : ((coord).P.chart 0).space.obj) :
    f ∈ (point (chartCover c E) ((chartRigidIso c E).hom.hom.base z)).asIdeal ↔
      (((coord).P.chart 0).valuations z).val.valuation
        ((coord).P.point 0 (algebraMap (O ⊗[ℤ] E.obj) (coord).D f)) < 1 := by
  let U := chartOpen c E
  have h := point_chart (chartCover c E) () (B := (coord).P.chart 0) U.chartIso.hom.hom z
  have h' : point (chartCover c E) ((chartRigidIso c E).hom.hom.base z) =
      integral U U.chartIso.hom.hom (centre ((coord).P.chart 0) z) := h
  rw [h']
  have hp : (U.domain .formal).fn U.chartIso.hom = (coord).P.point 0 := by
    change U.P.eval 0 (U.chartIso.hom ≫ U.chartIso.inv) = _
    rw [U.chartIso.hom_inv_id]
    exact Presentation.eval_id _ _
  obtain ⟨k, hk⟩ := AlgebraicGeometry.Spec.map_surjective (integral U U.chartIso.hom.hom)
  have hg := integral_generic U (B := (coord).P.chart 0) U.chartIso.hom.hom
  have ha : (Window.patch (U.window .formal)).alg U.chartIso.hom.hom =
      Analytification.sp (((coord).P.point 0).comp (algebraMap (O ⊗[ℤ] E.obj) (coord).D)) :=
    (congrArg (fun a : (coord).D →+* ((coord).P.chart 0).R => Analytification.sp a ≫
      Analytification.sp (algebraMap (O ⊗[ℤ] E.obj) (coord).D) ≫ 𝟙 _) hp).trans
      ((congrArg (Analytification.sp ((coord).P.point 0) ≫ ·) (Category.comp_id _)).trans
        (sp_comp _ _).symm)
  have hr : (((coord).P.chart 0).pair.plus.subtype).comp k.hom =
      ((coord).P.point 0).comp (algebraMap (O ⊗[ℤ] E.obj) (coord).D) :=
    sp_inj ((sp_comp _ _).trans ((congrArg (Analytification.sp
      ((coord).P.chart 0).pair.plus.subtype ≫ ·) hk).trans (hg.trans ha)))
  rw [← hk]
  have hv := mem_centre z (k.hom f)
  exact hv.trans (iff_of_eq (congrArg (fun t : ((coord).P.chart 0).R =>
    (((coord).P.chart 0).valuations z).val.valuation t < 1) (DFunLike.congr_fun hr f)))

/-- Paper: Complete I.3.5.3.1, p. 102; BMS §9. The specialization of a point of the generic fibre is
the prime of the functions in `𝒪_C ⊗ E` whose value has absolute value less than one. -/
theorem coordinateRigidIso_specialization (f : O ⊗[ℤ] E.obj)
    (x : (smoothModel c E).rigid.obj) :
    f ∈ (specialization (smoothModel c E) x).1.asIdeal ↔
      ((Period.test c E).valuations ((coordinateRigidIso c E).hom.hom.base x)).val.valuation
        (affineGeneric.coefficient c E (affineGeneric.modelTensor c E f)) < 1 := by
  let y := (rigidChange c (smoothModel c E) (chartCover c E)).hom.hom.base x
  have hs : (specialization (smoothModel c E) x).1 = (specialization (chartCover c E) y).1 :=
    congrArg Subtype.val (formalMap_specialization (smoothModel c E) (chartCover c E) (𝟙 _)
      (Category.id_comp _) x)
  let z := (chartRigidIso c E).inv.hom.base y
  have hz : (chartRigidIso c E).hom.hom.base z = y := by
    rw [← AdicSpace.comp_hom_base_apply, Iso.inv_hom_id]
    rfl
  have hw : (coordinateRigidIso c E).hom.hom.base x = (coord).iso.hom.hom.base z := by
    have h₁ : (coordinateRigidIso c E).hom.hom.base x = (coverRigidIso c E).hom.hom.base y :=
      AdicSpace.comp_hom_base_apply _ _ x
    have h₂ : ((chartRigidIso c E).hom ≫ (coverRigidIso c E).hom).hom.base z =
        (coverRigidIso c E).hom.hom.base ((chartRigidIso c E).hom.hom.base z) :=
      AdicSpace.comp_hom_base_apply _ _ z
    rw [h₁, ← hz, ← h₂]
    exact congrArg (fun a : ((coord).P.chart 0).space ⟶ affineGeneric c E => a.hom.base z)
      (chartRigidIso_cover c E)
  have hc := chart_point c E f z
  rw [hz] at hc
  rw [hs, hw, Test.valuations_apply (C := Period.test c E), Pair.Hom.spaComap_val]
  refine hc.trans ?_
  rw [← (coord).iso_apply f]
  exact (comap_lt_one (Test.pull (coord).iso.hom).toRingHom _ _).symm

end Point

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
