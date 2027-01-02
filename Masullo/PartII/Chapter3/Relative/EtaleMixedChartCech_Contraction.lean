module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartIntersection
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedContraction

/-!
# The chart category over an affine open

Complete II.3.5.2.2, p. 189. Intersection with a labelled open chart
is idempotent even with the labels retained. This gives a contraction for
any bounded below complex of diagrams restricted by this intersection.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits AlgebraicGeometry ChartIntersection
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [IsProper f] (V : Chart (fibreStructure f C)) [IsOpenImmersion V.U.hom]

section Geometry

private theorem ext_base {W D : Chart (fibreStructure f C)} {i j : W ⟶ D}
    (h : i.base.left.unop = j.base.left.unop) : i = j :=
  Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj h))

/-- The projection of an intersection with an open chart is epi in ring direction. -/
theorem projection_epi (W : Chart (fibreStructure f C)) : Epi ((p V).app W) := by
  let i := (p V).app W
  have : IsOpenImmersion (Spec.map i.base.left.unop) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback V W).flip inferInstance
  constructor
  intro D a b h
  apply ext_base
  apply Spec.map_injective
  apply (cancel_mono (Spec.map i.base.left.unop)).mp
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (congrArg (fun z : W ⟶ D ↦ z.base.left.unop) h)

/-- A chart which already maps to the open acquires no new labels on
intersecting with it. Its projection is an isomorphism of labelled charts. -/
theorem projection_isIso {W : Chart (fibreStructure f C)} (b : V ⟶ W) :
    IsIso ((p V).app W) := by
  let i := (p V).app W
  let j := (q V).app W
  let h := isPullback V W
  let w : 𝟙 _ ≫ W.U.hom = Spec.map b.base.left.unop ≫ V.U.hom :=
    (Category.id_comp _).trans (base_w b).symm
  let k := Spec.preimage (h.lift _ _ w)
  have l : i.base.left.unop ≫ k = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map k = _ from Spec.map_preimage _, h.lift_fst, Spec.map_id]
    rfl
  have r : j.base.left.unop ≫ k = b.base.left.unop := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map k = _ from Spec.map_preimage _, h.lift_snd]
  have wk : Spec.map k ≫ ((L V).obj W).U.hom = W.U.hom := by
    rw [← base_w i, ← Category.assoc, ← Spec.map_comp, l, Spec.map_id]
    exact Category.id_comp _
  let t : (L V).obj W ⟶ W :=
    { base := MorphismProperty.CostructuredArrow.homMk k.op trivial wk
      labels := by
        intro x hx
        rcases (mem_labels V W x).mp hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · change (i.base.left.unop ≫ k) y ∈ W.V
          rw [l]
          exact hy
        · change (j.base.left.unop ≫ k) y ∈ W.V
          rw [r]
          exact b.labels y hy }
  have ht : i ≫ t = 𝟙 W := ext_base l
  have : Epi i := projection_epi V W
  exact ⟨t, ht, (cancel_epi i).mp (by rw [← Category.assoc, ht]; exact (Category.id_comp i).trans (Category.comp_id i).symm)⟩

/-- Intersecting twice with the same labelled open has the same effect as once. -/
theorem intersection_isIso (W : Chart (fibreStructure f C)) :
    IsIso ((L V).map ((p V).app W)) := by
  have := projection_epi V W
  have e : (L V).map ((p V).app W) = (p V).app ((L V).obj W) :=
    (cancel_epi ((p V).app W)).mp ((p V).naturality ((p V).app W)).symm
  rw [e]
  exact projection_isIso V ((q V).app W)

end Geometry

section Sections

open DerivedCategory

variable {R : Type u} [CommRing R]
  (K : CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} R))

local notation "Charts" => Chart (fibreStructure f C)

/-- Restrict the diagram by intersecting each chart with the open. -/
@[expose] def onOpen : CochainComplex.Plus (Charts ⥤ ModuleCat.{u} R) :=
  (pullDiagram (L V) R).mapCochainComplexPlus.obj K

/-- Evaluation after intersecting gives a quasi-isomorphism at every chart. -/
theorem enlargement_quasiIso (W : Charts) :
    QuasiIso (((evaluation Charts (ModuleCat.{u} R)).map ((p V).app W)).mapCochainComplexPlus.app
      (onOpen V K)).hom := by
  let i := (((evaluation Charts (ModuleCat.{u} R)).map ((p V).app W)).mapCochainComplexPlus.app
    (onOpen V K)).hom
  have hi := intersection_isIso V W
  have : ∀ n, IsIso (i.f n) := fun n ↦
    inferInstanceAs (IsIso ((K.obj.X n).map ((L V).map ((p V).app W))))
  have : IsIso i := HomologicalComplex.Hom.isIso_of_components i
  exact inferInstanceAs (QuasiIso i)

/-- Paper: Complete II.3.5.2.2, p. 189. Over the open, the canonical
derived projection is an isomorphism, before removing the self-intersection. -/
@[expose] def openProjection :
    (derivedLimit R Charts).obj (Plus.Q.obj (onOpen V K)) ≅
      Plus.Q.obj (((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj
        (onOpen V K)) :=
  DerivedContraction.complexIso (p V) (q V) (onOpen V K) (enlargement_quasiIso V K)
    (fun n ↦ congrArg ((onOpen V K).obj.X n).map (p_eq_q V))

/-- Evaluation on the labelled open agrees with evaluation on its self-intersection. -/
@[expose] def selfIso :
    ((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj K ≅
      ((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj (onOpen V K) :=
  let i := (((evaluation Charts (ModuleCat.{u} R)).map ((p V).app V)).mapCochainComplexPlus.app K).hom
  haveI := projection_isIso V (𝟙 V)
  haveI : ∀ n, IsIso (i.f n) := fun n ↦
    inferInstanceAs (IsIso ((K.obj.X n).map ((p V).app V)))
  haveI : IsIso i := HomologicalComplex.Hom.isIso_of_components i
  let j := asIso i
  ObjectProperty.isoMk _ j

/-- Paper: Complete II.3.5.2.2, p. 189. The derived limit of a complex
restricted by intersection with an affine open is its value on that chart. -/
@[expose] def sectionsIso :
    (derivedLimit R Charts).obj (Plus.Q.obj (onOpen V K)) ≅
      Plus.Q.obj (((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj K) :=
  openProjection V K ≪≫ Plus.Q.mapIso (selfIso V K).symm

end Sections

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
