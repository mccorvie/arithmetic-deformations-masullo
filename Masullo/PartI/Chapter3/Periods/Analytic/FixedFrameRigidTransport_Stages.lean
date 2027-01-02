module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients

/-!
# Constant stages detect rigid base change

Use presentations by small cofiltered diagrams. Neither the presentation
nor a representative of a morphism between presentations has to be functorial.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {D : Type*} [Category* D] [HasCofilteredLimitsOfSize.{0,0} D]

section
variable {I : Type} [SmallCategory I] [IsCofiltered I] (U : I ⥤ C)

/-- The defining presentation cone, with the original indexing category. -/
@[expose] def constantsCone : Cone (U ⋙ constPro C) :=
  (colimit.cocone (U.op ⋙ Ind.yoneda)).op.whisker (opOp I)

/-- The formal pro-object is the limit of its constant stages. -/
def constantsLimit : IsLimit (constantsCone U) :=
  (Functor.Initial.isLimitWhiskerEquiv (opOp I) _).symm
    (colimit.isColimit (U.op ⋙ Ind.yoneda)).op

/-- Realization computes the limit of a cofiltered diagram of constants. -/
theorem extend_preserves (G : C ⥤ D) :
    PreservesLimit (U ⋙ constPro C) (Pro.extend G) :=
  preservesLimit_of_preserves_limit_cone (constantsLimit U)
    ((Functor.Initial.isLimitWhiskerEquiv (opOp I) _).symm
      (Pro.isLimitOfPresentation G (U := U.op) (colimit.isColimit _)))

/-- The same calculation after a stagewise functor. -/
theorem change_preserves (F : C ⥤ B) (G : B ⥤ D) :
    PreservesLimit (U ⋙ constPro C) (Pro.map F ⋙ Pro.extend G) := by
  have : PreservesLimit (U ⋙ constPro C) (Pro.map F) := extend_preserves U (F ⋙ constPro B)
  have := extend_preserves (U ⋙ F) G
  let e : (U ⋙ F) ⋙ constPro B ≅ (U ⋙ constPro C) ⋙ Pro.map F :=
    Functor.isoWhiskerLeft U (Pro.mapConst F).symm
  have := preservesLimit_of_iso_diagram (Pro.extend G) e
  infer_instance

end

section
variable {I J : Type} [SmallCategory I] [SmallCategory J]
    [IsCofiltered I] [IsCofiltered J]
    (L : Pro C ⥤ Pro C)
    (e : constPro C ⋙ L ≅ constPro C) (U : I ⥤ C) (V : J ⥤ C)

private def realized (a : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
    PreservesLimit (W ⋙ constPro C) L) (W : I ⥤ C) :
    IsLimit ((Cone.postcompose (Functor.isoWhiskerLeft W e).hom).obj
      (L.mapCone (constantsCone W))) :=
  have := a W
  (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft W e) _).symm
    (isLimitOfPreserves L (constantsLimit W))

private def atDiagram (h : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) L) : L.obj (Pro.ofDiagram U) ≅ Pro.ofDiagram U :=
  (realized L e h U).conePointUniqueUpToIso (constantsLimit U)

private theorem atDiagram_π (h : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) L) (i : I) :
    (atDiagram L e U h).hom ≫ Pro.π U i = L.map (Pro.π U i) ≫ e.hom.app (U.obj i) :=
  (realized L e h U).conePointUniqueUpToIso_hom_comp (constantsLimit U) i

private theorem atDiagram_natural (h : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) L) (f : Pro.ofDiagram U ⟶ Pro.ofDiagram V) :
    L.map f ≫ (atDiagram L e V h).hom = (atDiagram L e U h).hom ≫ f := by
  apply (constantsLimit V).hom_ext
  intro j
  obtain ⟨i, d, hd⟩ := Pro.stage_factor U V f j
  change (_ ≫ _) ≫ Pro.π V j = (_ ≫ _) ≫ Pro.π V j
  rw [Category.assoc, Category.assoc, atDiagram_π, ← Category.assoc, ← L.map_comp, hd,
    L.map_comp, Category.assoc, ← Category.assoc (atDiagram _ _ _ _).hom,
    atDiagram_π, Category.assoc, ← e.hom.naturality]
  rfl

/-- A composite preserving limits of constants is isomorphic to the identity
as soon as its restriction to the constants is. -/
theorem identity_of_constants
    (hL : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) L)
    (i : constPro C ⋙ L ≅ constPro C) :
    Nonempty (L ≅ 𝟭 (Pro C)) := by
  choose K cat cof A s using Pro.exists_presentation (C := C)
  let g (X : Pro C) := Classical.choice (s X)
  refine ⟨NatIso.ofComponents (fun X =>
    L.mapIso (g X) ≪≫ atDiagram L i (A X) hL ≪≫ (g X).symm) ?_⟩
  intro X Y f
  have d := atDiagram_natural L i (A X) (A Y) hL ((g X).inv ≫ f ≫ (g Y).hom)
  simp only [L.map_comp, Category.assoc] at d
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.id_map]
  rw [← cancel_epi (L.map (g X).inv), ← cancel_mono (g Y).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (L.map (g X).inv) (L.map (g X).hom), ← L.map_comp,
    Iso.inv_hom_id, L.map_id, Category.id_comp]
  exact d

end

/-- An isomorphism between the composite of two stage functors and the
identity induces the corresponding isomorphism of functors on pro-objects. -/
def mapComposite (F : C ⥤ B) (G : B ⥤ C) (e : F ⋙ G ≅ 𝟭 C) :
    Pro.map F ⋙ Pro.map G ≅ 𝟭 (Pro C) :=
  Classical.choice (identity_of_constants (Pro.map F ⋙ Pro.map G)
    (fun U => change_preserves U F (G ⋙ constPro C))
    (Functor.isoWhiskerRight (Pro.mapConst F) (Pro.map G) ≪≫
      Functor.isoWhiskerLeft F (Pro.mapConst G) ≪≫
      Functor.isoWhiskerRight e (constPro C)))

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid
