module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Localization
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Cohomology
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Direct

/-!
# Strict multiplicative décalage and derived diagrams

Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison of multiplicative
representatives uses BMS Proposition 6.7 and Bhatt Remark 5.11, p. 24.
The strict action and maps live in the companion files. Here we compare
the assembled underlying diagram to the derived décalage used in the
definition of AΩ. The coefficient lift reconciles the small operad model
with the universe of modules on the site.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage

open CategoryTheory HomologicalComplex Masullo.ADI.Scholze
open Masullo.Foundations.PrismaticSite DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section UniverseLift

variable {R : Type} [CommRing R] (μ : R) (K : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Termwise lift to the coefficient universe used for sheaves. -/
@[expose] def enlarge (R : Type) [CommRing R] :
    CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{1} (LargeRing R)) ℤ :=
  (largeMod R).mapHomologicalComplex (.up ℤ)

private def pairEquiv (i : ℤ) :
    (largeMod R).obj ((etaObj μ K).X i) ≃ₗ[LargeRing R]
      etaTerm (largeUp R μ) ((enlarge R).obj K) i where
  toFun z :=
    let x : etaTerm μ K i := (show ULift.{1} (etaTerm μ K i) from z).down
    ⟨(ULift.up x.val.1, ULift.up x.val.2),
      congrArg ULift.up x.property.1, congrArg ULift.up x.property.2⟩
  invFun z :=
    ULift.up (show etaTerm μ K i from
      ⟨((show ULift.{1} (K.X i) from z.val.1).down,
        (show ULift.{1} (K.X (i+1)) from z.val.2).down),
        congrArg ULift.down z.property.1, congrArg ULift.down z.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairIso : (enlarge R).obj (etaObj μ K) ≅
    etaObj (largeUp R μ) ((enlarge R).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i ↦ (pairEquiv μ K i).toModuleIso) ?_
  rintro i _ rfl
  change _ ≫ (etaObj _ _).d i (i+1) = (largeMod R).map ((etaObj μ K).d i (i+1)) ≫ _
  rw [etaObj_d, etaObj_d]
  rfl

/-- Lifting the coefficients commutes with the pair construction, naturally
in the entire complex. -/
def enlargeEtaIso : etaComplex μ ⋙ enlarge R ≅ enlarge R ⋙ etaComplex (largeUp R μ) :=
  NatIso.ofComponents (pairIso μ) (fun _ ↦ rfl)

/-- First projection of the lift of a pair in the décalage complex. -/
theorem enlargeEtaIso_fst (i : ℤ) (x : etaTerm μ K i) :
    (show etaTerm (largeUp R μ) ((enlarge R).obj K) i from
      (((enlargeEtaIso μ).hom.app K).f i).hom (ULift.up.{1} x)).val.1 =
      ULift.up.{1} x.val.1 := by
  rfl

end UniverseLift

section Diagrams

variable (S : Type 1) [SmallCategory S] {D : Type 1} [CommRing D] (c : D)

/-- The comparison with the free resolution is a quasi-isomorphism of
complexes of diagrams, with no regularity condition on the scalar. -/
theorem assemble_quasiIso (F : S ⥤ CochainComplex (ModuleCat.{1} D) ℤ) :
    QuasiIso ((assembleComplex S).map (Functor.whiskerLeft F (comparison c))) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro s
  exact comparison_quasiIso c (F.obj s)

/-- A natural isomorphism after assembly and passage to the derived category. -/
def diagramIso :
    assembleComplex S ⋙ Q ⋙ derivedEtaDiagram S c ≅
      (Functor.whiskeringRight _ _ _).obj (etaComplex c) ⋙ assembleComplex S ⋙ Q := by
  let t := Functor.whiskerRight ((Functor.whiskeringRight S _ _).map (comparison c))
    (assembleComplex S ⋙ Q)
  have : ∀ F, IsIso (t.app F) :=
    fun F ↦ (isIso_Q_map_iff_quasiIso _ _).mpr (assemble_quasiIso S c F)
  have := NatIso.isIso_of_isIso_app t
  let e := asIso t
  let d := Functor.isoWhiskerLeft (assembleComplex S)
    (Localization.fac _ (etaDiagram_inverts S c) Q)
  exact d ≪≫ e

end Diagrams

section StrictDiagrams

variable {R : CommRingCat.{0}} (S : Type 1) [SmallCategory S] (μ : R)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. For diagrams of regular
Barratt–Eccles algebras, apply strict multiplicative décalage on each open
and then assemble. Forgetting operations gives the derived décalage of
the original assembled complex, naturally in the diagram. -/
def diagramPresentation :
    (Functor.whiskeringRight S _ _).obj
        ((regularObjects μ).ι ⋙ BEAlgebra.forget R ⋙ enlarge R) ⋙
      assembleComplex S ⋙ Q ⋙ derivedEtaDiagram S (largeUp R μ) ≅
    (Functor.whiskeringRight S _ _).obj (etaFunctor μ ⋙ BEAlgebra.forget R ⋙ enlarge R) ⋙
      assembleComplex S ⋙ Q := by
  let U := (regularObjects μ).ι ⋙ BEAlgebra.forget R
  let d := Functor.isoWhiskerLeft ((Functor.whiskeringRight S _ _).obj (U ⋙ enlarge R))
    (diagramIso S (largeUp R μ))
  let e := (Functor.whiskeringRight S _ _).mapIso
    (Functor.isoWhiskerLeft U (enlargeEtaIso μ).symm)
  exact d ≪≫ Functor.isoWhiskerRight e (assembleComplex S ⋙ Q)

end StrictDiagrams

end Masullo.Complete.EInfinity.BEDecalage
