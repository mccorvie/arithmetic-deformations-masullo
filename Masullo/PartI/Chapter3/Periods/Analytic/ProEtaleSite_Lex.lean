module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Pro
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Lex_Imports

/-!
# Finite limits of extended functors

On the dual side, finite coproducts and parallel pairs admit simultaneous
filtered presentations. Taking colimits of the stagewise comparison gives
the result without a commutation hypothesis on the target category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

namespace Pro

section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{w} D]
  [HasCofilteredLimitsOfSize.{v,v} D] (F : C ⥤ D)
  {I : Type v} [SmallCategory I] [IsFiltered I] {U : I ⥤ Cᵒᵖ}

/-- Realization carries any presentation cocone, dualized, to a limit cone. -/
def isLimitOfPresentation {c : Cocone (U ⋙ Ind.yoneda)} (hc : IsColimit c) :
    IsLimit ((extend F).mapCone c.op) := by
  let e : U ⋙ yoneda ≅ (U ⋙ Ind.yoneda) ⋙ Ind.inclusion Cᵒᵖ :=
    Functor.isoWhiskerLeft U Ind.yonedaCompInclusion.symm
  let d := (Ind.inclusion Cᵒᵖ).mapCocone c
  let P := IndObjectPresentation.ofCocone (F := U) ((Cocone.precompose e.hom).obj d)
    ((IsColimit.precomposeHomEquiv e d).symm (isColimitOfPreserves _ hc))
  let α : (U ⋙ Ind.yoneda).op ⋙ extend F ≅ U.leftOp ⋙ F :=
    Functor.isoWhiskerLeft U.leftOp (extendConst F)
  refine IsLimit.postcomposeHomEquiv α _ ?_
  let H := diagram F (op c.pt)
  have : HasLimit H := hasLimitDiagram F (op c.pt)
  let t : Cone (U.leftOp ⋙ F) := (limit.cone H).whisker P.toCostructuredArrow.op
  have ht : IsLimit t :=
    (Functor.Initial.isLimitWhiskerEquiv P.toCostructuredArrow.op
      (limit.cone H)).symm (limit.isLimit H)
  apply IsLimit.ofIsoLimit ht
  refine Cone.ext (Iso.refl _) fun i => ?_
  erw [Iso.refl_hom, Category.id_comp]
  exact (extend_map_π F (c.ι.app i.unop).op
    (op (CostructuredArrow.mk (Ind.yonedaCompInclusion.inv.app (U.obj i.unop))))).symm

end

section

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{w} B]
  [HasFilteredColimitsOfSize.{v,v} B] (G : Ind A ⥤ B)

private def comparison (I : Type v) [SmallCategory I] [IsFiltered I]
    (h : ∀ U : I ⥤ A, PreservesColimit (U ⋙ Ind.yoneda) G) :
    (Functor.whiskeringRight I A B).obj (Ind.yoneda ⋙ G) ⋙ colim ≅ Ind.lim I ⋙ G :=
  letI := h
  NatIso.ofComponents (fun U => (preservesColimitIso G (U ⋙ Ind.yoneda)).symm) (by
    intro U V f
    apply colimit.hom_ext
    intro i
    change colimit.ι ((U ⋙ Ind.yoneda) ⋙ G) i ≫
        colimMap (Functor.whiskerRight (Functor.whiskerRight f Ind.yoneda) G) ≫
          (preservesColimitIso G (V ⋙ Ind.yoneda)).inv =
      colimit.ι ((U ⋙ Ind.yoneda) ⋙ G) i ≫ (preservesColimitIso G (U ⋙ Ind.yoneda)).inv ≫
        G.map (colimMap (Functor.whiskerRight f Ind.yoneda))
    rw [ι_colimMap_assoc, ι_preservesColimitIso_inv, ι_preservesColimitIso_inv_assoc,
      ← G.map_comp, ι_colimMap, G.map_comp]
    rfl)

variable [HasFiniteColimits A] [PreservesFiniteColimits (Ind.yoneda ⋙ G)]

private theorem preservesSimultaneous {I : Type v} [SmallCategory I] [IsFiltered I]
    {J : Type*} [SmallCategory J] [FinCategory J] (V : J ⥤ I ⥤ A)
    (h : ∀ U : I ⥤ A, PreservesColimit (U ⋙ Ind.yoneda) G) :
    PreservesColimit (V ⋙ Ind.lim I) G := by
  have : PreservesColimitsOfShape J (Ind.lim I ⋙ G) :=
    preservesColimitsOfShape_of_natIso (comparison G I h)
  exact preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves (Ind.lim I) (colimit.isColimit V))
    (isColimitOfPreserves (Ind.lim I ⋙ G) (colimit.isColimit V))

private theorem preservesDiscrete (α : Type v) [Fintype α]
    (h : ∀ (I : Type v) [SmallCategory I] [IsFiltered I] (U : I ⥤ A),
      PreservesColimit (U ⋙ Ind.yoneda) G) :
    PreservesColimitsOfShape (Discrete α) G := by
  refine ⟨fun {V} => ?_⟩
  let I := fun a : α => (V.obj ⟨a⟩).presentation.I
  let T : ∀ a, I a ⥤ A := fun a => (V.obj ⟨a⟩).presentation.F
  let W := Discrete.functor fun a => Pi.eval I a ⋙ T a
  let e : W ⋙ Ind.lim _ ≅ V := Discrete.natIso fun a =>
    Functor.Final.colimitIso (Pi.eval I a.as) (T a.as ⋙ Ind.yoneda) ≪≫
      Ind.colimitPresentationCompYoneda _
  have := preservesSimultaneous G W (h _)
  exact preservesColimit_of_iso_diagram G e

private theorem preservesFinite
    (h : ∀ (I : Type v) [SmallCategory I] [IsFiltered I] (U : I ⥤ A),
      PreservesColimit (U ⋙ Ind.yoneda) G) :
    PreservesFiniteColimits G := by
  have : PreservesFiniteCoproducts G := by
    refine ⟨fun n => ?_⟩
    have := preservesDiscrete G (ULift.{v} (Fin n)) h
    exact preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) G
  have : PreservesColimitsOfShape WalkingParallelPair G := by
    refine ⟨fun {V} => ?_⟩
    obtain ⟨P⟩ := nonempty_indParallelPairPresentation (V.obj WalkingParallelPair.zero).property
      (V.obj WalkingParallelPair.one).property
      ((Ind.inclusion _).map (V.map WalkingParallelPairHom.left))
      ((Ind.inclusion _).map (V.map WalkingParallelPairHom.right))
    let := P.ℐ
    let := P.hI
    have := preservesSimultaneous G (parallelPair P.φ P.ψ) (h _)
    exact preservesColimit_of_iso_diagram G
      (diagramIsoParallelPair V ≪≫ P.parallelPairIsoParallelPairCompIndYoneda).symm
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts G

end

section

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- An extension of a left exact functor to pro-objects is left exact. -/
instance extendLex {D : Type u'} [Category.{w} D] [HasCofilteredLimitsOfSize.{v,v} D]
    (F : C ⥤ D) [PreservesFiniteLimits F] : PreservesFiniteLimits (extend F) := by
  let L : (Ind Cᵒᵖ)ᵒᵖ ⥤ D := extend F
  have := preservesFiniteColimits_op F
  have : PreservesFiniteColimits (Ind.yoneda ⋙ L.rightOp) :=
    preservesFiniteColimits_of_natIso
      (show F.op ≅ Ind.yoneda ⋙ L.rightOp from NatIso.op (extendConst F))
  have : PreservesFiniteColimits L.rightOp := by
    apply preservesFinite L.rightOp
    intro I _ _ U
    have : PreservesLimit (U ⋙ Ind.yoneda).op L :=
      preservesLimit_of_preserves_limit_cone (colimit.isColimit _).op
        (isLimitOfPresentation F (U := U) (colimit.isColimit _))
    exact preservesColimit_rightOp _ L
  exact preservesFiniteLimits_of_rightOp L

/-- In particular, pro-completion takes left exact functors to left exact functors. -/
instance mapLex {E : Type u'} [Category.{v} E] (F : C ⥤ E) [PreservesFiniteLimits F] :
    PreservesFiniteLimits (map F) := extendLex (F ⋙ constPro E)

end

end Pro

end Masullo.Foundations.PrismaticSite.ProEtale
