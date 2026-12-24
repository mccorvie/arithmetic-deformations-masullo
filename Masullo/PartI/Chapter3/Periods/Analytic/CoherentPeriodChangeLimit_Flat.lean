module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Eval
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import StacksFrontier.CategoryTheory.Localization.LeftDerivedByResolutions
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Flat_Imports

/-!
# Valuewise derived extension of scalars on diagrams

Every complex of diagrams of modules receives a quasi-isomorphism from a
complex whose values are K-flat. The argument is that of Stacks 06YS for a
chaotic site, adapted from `StacksFrontier.Homology.KFlat.DiagramResolution`
(whose compiled form is not part of the present dependency snapshot): the
truncations are resolved compatibly by bounded above complexes of projective
diagrams and the colimit of the ladder is taken.

Valuewise extension of scalars inverts quasi-isomorphisms between such
complexes. Its total left derived functor exists and is computed by them.
After evaluation it is the derived extension of scalars of the values,
including all the arrows of the diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.CoherentChange

open CategoryTheory Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

section Resolution

variable {I : Type} [SmallCategory I] {R : Type} [CommRing R]

/-- All values of a complex of diagrams are K-flat complexes of modules. -/
@[expose] def PointwiseKFlat (K : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) : Prop :=
  ∀ i, CochainComplex.KFlat
    ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)

private theorem epi_pi {T : Type} {X Y : ModuleCat.{0} R} (f : X ⟶ Y) [Epi f] :
    Epi (Pi.lift fun (g : T) ↦ Pi.π (fun _ ↦ X) g ≫ f) := by
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective f).1 inferInstance
  have key : ∀ (Z : ModuleCat.{0} R) (z : (∏ᶜ fun _ : T => Z : ModuleCat.{0} R)) (g : T),
      (ModuleCat.piIsoPi (fun _ : T => Z)).hom z g = (Pi.π (fun _ : T => Z) g).hom z :=
    fun Z z g => congrArg (fun φ => φ.hom z) (ModuleCat.piIsoPi_hom_ker_subtype (fun _ => Z) g)
  have key' : ∀ (Z : ModuleCat.{0} R) (z : T → Z) (g : T),
      (Pi.π (fun _ : T => Z) g).hom ((ModuleCat.piIsoPi (fun _ : T => Z)).inv z) = z g :=
    fun Z z g => congrArg (fun φ => φ.hom z) (ModuleCat.piIsoPi_inv_kernel_ι (fun _ => Z) g)
  refine (ModuleCat.epi_iff_surjective _).2 fun y => ?_
  choose x hx using fun g => hf ((ModuleCat.piIsoPi (fun _ : T => Y)).hom y g)
  refine ⟨(ModuleCat.piIsoPi (fun _ : T => X)).inv x, ?_⟩
  apply (ModuleCat.piIsoPi (fun _ : T => Y)).toLinearEquiv.injective
  funext g
  change (ModuleCat.piIsoPi (fun _ : T => Y)).hom _ g =
    (ModuleCat.piIsoPi (fun _ : T => Y)).hom y g
  rw [key, ← hx g, ← key' X x g, ← ModuleCat.comp_apply, Pi.lift_comp_π, ModuleCat.comp_apply]

private theorem projective_eval (F : I ⥤ ModuleCat.{0} R) [Projective F] (k : I) :
    Projective (F.obj k) := by
  have : (evaluationRightAdjoint (ModuleCat.{0} R) k).PreservesEpimorphisms :=
    ⟨fun f _ => by
      rw [NatTrans.epi_iff_epi_app']
      exact fun _ => epi_pi f⟩
  exact (evaluationAdjunctionLeft (ModuleCat.{0} R) k).map_projective F inferInstance

/-- Stacks 06YS for a chaotic site, with K-flatness checked on the values. -/
theorem exists_pointwiseKFlat (G : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    ∃ (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) (f : P ⟶ G), PointwiseKFlat P ∧ QuasiIso f := by
  have : EnoughProjectives (I ⥤ ModuleCat.{0} R) :=
    Stacks.CategoryHomology.diagramsEnoughProjectives I (ModuleCat.{0} R)
  let P : ObjectProperty (I ⥤ ModuleCat.{0} R) := fun X => Projective X
  have : P.ContainsZero := ⟨_, isZero_zero _, (isZero_zero (I ⥤ ModuleCat.{0} R)).projective⟩
  have hsum : ∀ X Y : I ⥤ ModuleCat.{0} R, P X → P Y → P (X ⊞ Y) :=
    fun X Y (_ : Projective X) (_ : Projective Y) => inferInstanceAs (Projective (X ⊞ Y))
  have hcover : ∀ X : I ⥤ ModuleCat.{0} R, ∃ (Y : I ⥤ ModuleCat.{0} R) (_ : P Y)
      (p : Y ⟶ X), Epi p :=
    fun X => ⟨Projective.over X, (inferInstance : Projective (Projective.over X)),
      Projective.π X, inferInstance⟩
  obtain ⟨Q, q, g, hq, -, hle, hproj, -, hladder⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE P hsum hcover G
  let D := Functor.ofSequence g
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  let s : Cocone D := Cocone.mk G
    (NatTrans.ofSequence (fun n => q n ≫ G.ιTruncLE (n : ℤ)) (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hladder n).trans (Category.comp_id _).symm))
  let α : c.pt ⟶ G := hc.desc s
  refine ⟨c.pt, α, fun k => ?_,
    StacksDraft.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE
      q hq hc α fun n => hc.fac s n⟩
  let E : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
    ((evaluation I (ModuleCat.{0} R)).obj k).mapHomologicalComplex (ComplexShape.up ℤ)
  have hkQ : ∀ n, CochainComplex.KFlat (E.obj (Q n)) := by
    intro n
    have : (Q n).IsStrictlyLE (n : ℤ) := hle n
    have : CochainComplex.IsStrictlyLE (E.obj (Q n)) (n : ℤ) := by
      dsimp only [E]
      infer_instance
    have : ∀ i, Module.Flat R ((E.obj (Q n)).X i) := fun i => by
      have : Projective ((Q n).X i) := hproj n i
      have : Projective (((Q n).X i).obj k) := projective_eval _ k
      have : Module.Projective R (((Q n).X i).obj k) :=
        ModuleCat.projective_of_module_projective _
      exact (Module.Flat.of_projective : Module.Flat R (((Q n).X i).obj k))
    exact CochainComplex.KFlat.kFlat_of_flat (E.obj (Q n)) n
  exact CochainComplex.KFlat.of_iso (preservesColimitIso E D).symm
    (CochainComplex.KFlat.kFlat_colimit (D ⋙ E) hkQ)

end Resolution

section Extension

open CochainComplex.DerivedExtensionScalars

variable (I : Type) [SmallCategory I] {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)

/-- Valuewise extension of scalars of diagrams of modules. -/
@[expose] def extendValues : (I ⥤ ModuleCat.{0} R) ⥤ (I ⥤ ModuleCat.{0} S) :=
  (Functor.whiskeringRight I _ _).obj (ModuleCat.extendScalars.{0,0,0} g)

private instance extendScalars_additive_aux : (ModuleCat.extendScalars.{0,0,0} g).Additive := by
  let : (ModuleCat.extendScalars.{0,0,0} g).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).isLeftAdjoint
  exact CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits _; infer_instance)

/-- Valuewise extension of scalars is additive. -/
instance extendValues_additive : (extendValues I g).Additive where
  map_add {_ _ _ _} := NatTrans.ext (funext fun _ => (ModuleCat.extendScalars.{0,0,0} g).map_add)

/-- Valuewise extension of scalars on the homotopy category, followed by localization. -/
@[expose] def extendHomotopy :
    HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) ⥤
      DerivedCategory (I ⥤ ModuleCat.{0} S) :=
  (extendValues I g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

variable {I} in
private theorem resolutions (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :
    ∃ (Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (_ : PointwiseKFlat Y.as)
      (s : Y ⟶ X), (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) s := by
  obtain ⟨P, f, hP, hf⟩ := exists_pointwiseKFlat X.as
  exact ⟨(HomotopyCategory.quotient _ _).obj P, hP, (HomotopyCategory.quotient _ _).map f,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hf⟩

private theorem extend_inverts {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (s : X ⟶ Y) (hs : (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) s) (hX : PointwiseKFlat X.as) (hY : PointwiseKFlat Y.as) :
    IsIso ((extendHomotopy I g).map s) := by
  have : QuasiIso s.out :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s.out).1 (by
      rwa [HomotopyCategory.quotient_map_out s])
  have h : QuasiIso (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).map s.out) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    have : QuasiIso ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex
        (ComplexShape.up ℤ)).map s.out) :=
      (HomologicalComplex.quasiIso_iff_evaluation s.out).1 inferInstance i
    exact CochainComplex.DerivedTensor.KFlatDerived.quasiIso_extendScalars_map_of_kFlat g
      ((((evaluation I (ModuleCat.{0} R)).obj i).mapHomologicalComplex (ComplexShape.up ℤ)).map
        s.out) (hX i) (hY i)
  change IsIso (DerivedCategory.Qh.map ((extendValues I g).mapHomotopyCategory _ |>.map s))
  apply (DerivedCategory.isIso_Qh_map_iff _).2
  rw [← HomotopyCategory.quotient_map_out s, Functor.mapHomotopyCategory_map]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 h

/-- The derived functor exists pointwise, computed by valuewise K-flat complexes. -/
instance extendHomotopy_hasPointwiseLeftDerivedFunctor :
    (extendHomotopy I g).HasPointwiseLeftDerivedFunctor (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
  LeftDerivedByResolutions.hasPointwiseLeftDerivedFunctor_of_resolutions (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions _ (extend_inverts I g)

/-- Valuewise derived extension of scalars on coherent diagrams. -/
def extendDiagram : DerivedCategory (I ⥤ ModuleCat.{0} R) ⥤ DerivedCategory (I ⥤ ModuleCat.{0} S) :=
  (extendHomotopy I g).totalLeftDerived DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))

/-- The comparison to valuewise extension of scalars. -/
def extendDiagramCounit : DerivedCategory.Qh ⋙ extendDiagram I g ⟶ extendHomotopy I g :=
  (extendHomotopy I g).totalLeftDerivedCounit DerivedCategory.Qh (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))

/-- The comparison exhibits the total left derived functor. -/
instance extendDiagram_isLeftDerivedFunctor :
    (extendDiagram I g).IsLeftDerivedFunctor (extendDiagramCounit I g)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) := by
  unfold extendDiagram extendDiagramCounit
  infer_instance

/-- The comparison is invertible on valuewise K-flat complexes. -/
theorem extendDiagramCounit_isIso (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (hX : PointwiseKFlat X.as) : IsIso ((extendDiagramCounit I g).app X) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (fun X => PointwiseKFlat X.as) resolutions
    _ (extend_inverts I g) DerivedCategory.Qh _ _ X hX

section Eval

local notation "cofc" => HomologicalComplex.complexOfFunctorsToFunctorToComplex
  (T := I) (c := ComplexShape.up ℤ)

private def evalIsoLeft :
    HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙
        derivedEval I (ModuleCat.{0} R) ⋙
          (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor ≅
      cofc ⋙ (Functor.whiskeringRight I _ _).obj
        (DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor) :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _)
      (derivedEval I (ModuleCat.{0} R) ⋙
        (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor) ≪≫
    Functor.isoWhiskerRight (derivedEvalQ I _)
      ((Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor)

private def evalMiddle :
    cofc ⋙ (Functor.whiskeringRight I _ _).obj
        (DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{0,0,0} g).functor) ⟶
      (extendValues I g).mapHomologicalComplex _ ⋙ cofc ⋙
        (Functor.whiskeringRight I _ _).obj DerivedCategory.Q :=
  Functor.whiskerLeft cofc
    ((Functor.whiskeringRight I _ _).map (totalDerivedExtensionScalars.{0,0,0} g).comparison)

private def evalIsoRight :
    (extendValues I g).mapHomologicalComplex _ ⋙ cofc ⋙
        (Functor.whiskeringRight I _ _).obj DerivedCategory.Q ≅
      HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) ⋙ extendHomotopy I g ⋙
        derivedEval I (ModuleCat.{0} S) :=
  Functor.isoWhiskerLeft ((extendValues I g).mapHomologicalComplex _) (derivedEvalQ I _).symm ≪≫
    Functor.isoWhiskerLeft ((extendValues I g).mapHomologicalComplex _)
      (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm
        (derivedEval I (ModuleCat.{0} S))) ≪≫
    Functor.isoWhiskerRight ((extendValues I g).mapHomotopyCategoryFactors _).symm
      (DerivedCategory.Qh ⋙ derivedEval I (ModuleCat.{0} S))

/-- Chain-level comparison of the two evaluated functors, before passing to the homotopy
category. It uses the comparison of the derived extension of scalars of the values. -/
private def evalComparison :
    HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙
        derivedEval I (ModuleCat.{0} R) ⋙
          (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) ⋙ extendHomotopy I g ⋙
        derivedEval I (ModuleCat.{0} S) :=
  (evalIsoLeft I g).hom ≫ evalMiddle I g ≫ (evalIsoRight I g).hom

/-- The comparison on the homotopy category. -/
private def evalComparisonH :
    DerivedCategory.Qh ⋙ derivedEval I (ModuleCat.{0} R) ⋙
        (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor ⟶
      extendHomotopy I g ⋙ derivedEval I (ModuleCat.{0} S) :=
  CategoryTheory.Quotient.natTransLift _ (evalComparison I g)

private theorem evalComparison_isIso (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ)
    (hP : PointwiseKFlat P) : IsIso ((evalComparison I g).app P) := by
  have hc : IsIso ((evalMiddle I g).app P) := by
    have (i : I) : IsIso (((evalMiddle I g).app P).app i) :=
      (totalDerivedExtensionScalars.{0,0,0} g).comparison_isIso_of_kFlat _ (hP i)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ((evalIsoLeft I g).hom.app P ≫ (evalMiddle I g).app P ≫
      (evalIsoRight I g).hom.app P) := inferInstance
  exact this

private theorem evalComparisonH_isIso
    (X : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (hX : PointwiseKFlat X.as) :
    IsIso ((evalComparisonH I g).app X) := by
  change IsIso ((evalComparison I g).app X.as)
  exact evalComparison_isIso I g X.as hX

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
Valuewise derived extension of scalars evaluates to the derived extension of scalars of
the values, simultaneously for all indices and compatibly with all arrows of the diagram. -/
def extendDiagramEval :
    extendDiagram I g ⋙ derivedEval I (ModuleCat.{0} S) ≅
      derivedEval I (ModuleCat.{0} R) ⋙
        (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor := by
  have hF := LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions _ (extend_inverts I g) DerivedCategory.Qh
    (extendDiagram I g) (extendDiagramCounit I g) (derivedEval I (ModuleCat.{0} S))
  have hV : ∀ {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)} (s : X ⟶ Y),
      HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) s →
        PointwiseKFlat X.as → PointwiseKFlat Y.as →
          IsIso ((extendHomotopy I g ⋙ derivedEval I (ModuleCat.{0} S)).map s) := by
    intro X Y s hs hX hY
    have := extend_inverts I g s hs hX hY
    dsimp only [Functor.comp_map]
    infer_instance
  have hG := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions _ hV DerivedCategory.Qh _ (evalComparisonH I g)
    (evalComparisonH_isIso I g)
  exact Functor.leftDerivedNatIso _ _
    ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g) (derivedEval I (ModuleCat.{0} S)))
    (evalComparisonH I g)
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) (Iso.refl _)

/-- `extendDiagram` remains a left derived functor after post-composition with any functor. -/
theorem extendDiagram_isLeftDerivedFunctor_postcomp {H : Type*} [Category* H]
    (Ψ : DerivedCategory (I ⥤ ModuleCat.{0} S) ⥤ H) :
    (extendDiagram I g ⋙ Ψ).IsLeftDerivedFunctor
      ((DerivedCategory.Qh.associator (extendDiagram I g) Ψ).inv ≫
        Functor.whiskerRight (extendDiagramCounit I g) Ψ)
      (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions _ (extend_inverts I g) DerivedCategory.Qh
    (extendDiagram I g) (extendDiagramCounit I g) Ψ

/-- Compatibility of `extendDiagramEval` with `extendDiagramCounit` and the modulewise
derived extension comparison on a complex of diagrams. -/
theorem extendDiagramEval_hom_app_counit (P : CochainComplex (I ⥤ ModuleCat.{0} R) ℤ) :
    (extendDiagramEval I g).hom.app
        (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P)) ≫
      ((Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor).map
        ((derivedEval I (ModuleCat.{0} R)).map
          ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} R)).hom.app P) ≫
          (derivedEvalQ I (ModuleCat.{0} R)).hom.app P) ≫
      ((Functor.whiskeringRight I _ _).map
        (totalDerivedExtensionScalars.{0,0,0} g).comparison).app ((cofc).obj P) ≫
      (derivedEvalQ I (ModuleCat.{0} S)).inv.app
        (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
      (derivedEval I (ModuleCat.{0} S)).map
        ((DerivedCategory.quotientCompQhIso (I ⥤ ModuleCat.{0} S)).inv.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Qh.map
            (((extendValues I g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app P)) =
    (derivedEval I (ModuleCat.{0} S)).map
      ((extendDiagramCounit I g).app
        ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P)) := by
  have := extendDiagram_isLeftDerivedFunctor_postcomp I g (derivedEval I (ModuleCat.{0} S))
  have hV : ∀ {X Y : HomotopyCategory (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)} (s : X ⟶ Y),
      HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ) s →
        PointwiseKFlat X.as → PointwiseKFlat Y.as →
          IsIso ((extendHomotopy I g ⋙ derivedEval I (ModuleCat.{0} S)).map s) := by
    intro X Y s hs hX hY
    have := extend_inverts I g s hs hX hY
    dsimp only [Functor.comp_map]
    infer_instance
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (fun X => PointwiseKFlat X.as) resolutions _ hV DerivedCategory.Qh _ (evalComparisonH I g)
    (evalComparisonH_isIso I g)
  have h := Functor.leftDerivedNatTrans_app
    (extendDiagram I g ⋙ derivedEval I (ModuleCat.{0} S))
    (derivedEval I (ModuleCat.{0} R) ⋙
      (Functor.whiskeringRight I _ _).obj (totalDerivedExtensionScalars.{0,0,0} g).functor)
    ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (extendDiagramCounit I g) (derivedEval I (ModuleCat.{0} S)))
    (evalComparisonH I g)
    (HomotopyCategory.quasiIso (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ))
    (𝟙 _) ((HomotopyCategory.quotient (I ⥤ ModuleCat.{0} R) (ComplexShape.up ℤ)).obj P)
  change (extendDiagramEval I g).hom.app _ ≫ (evalComparison I g).app P = _ at h
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    NatTrans.id_app, Category.id_comp, Category.comp_id] at h
  simp only [evalComparison, evalIsoLeft, evalMiddle, evalIsoRight, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp, Category.assoc] at h ⊢
  exact h

end Eval

end Extension

end Masullo.Foundations.PrismaticSite.CoherentChange
